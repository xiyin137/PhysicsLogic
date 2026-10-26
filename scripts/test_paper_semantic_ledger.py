"""Adversarial regressions for current, displayed semantic identifier inventories."""

from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from html import escape
import io
import json
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

from paper_semantic_ledger import (
    HEADINGS, PARAGRAPH_LABELS,
    remove_legacy_semantic_updates, render_missing_groups, semantic_list_errors,
    synchronize_semantic_lists,
)


def regression_failures() -> list[str]:
    failures = []
    expected = {key: [f"entry{index}"] for index, key in enumerate(HEADINGS)}
    expected["primary theorems"] = ["first", "second"]

    def codes(names):
        return ', '.join(f'<code>{escape(name)}</code>' for name in names)

    def group(key, names):
        return (f'<div class="identifier-group"><h3>{HEADINGS[key]} ({len(names)})</h3>'
                f'<p class="identifier-run">{codes(names)}</p></div>')

    surrounding = ('<p id="custom">Keep the physical qualifications &amp; caveats.</p>'
                   '<svg><path d="M 0 0"/></svg><!-- Keep this note. -->')
    base = '<html><head></head><body><main>' + surrounding + '</main></body></html>'
    standard = base.replace('</main>', '<details id="semantic-traceability"><summary>Ledger</summary>'
                            + ''.join(group(key, names) for key, names in expected.items())
                            + '</details></main>')
    paragraphs = base.replace('</main>', '<section id="formal-ledger">'
                             + ''.join(f'<p><strong>{PARAGRAPH_LABELS[key]}:</strong> {codes(names)}.</p>'
                                       for key, names in expected.items()) + '</section></main>')
    managed = synchronize_semantic_lists(base, expected)
    for label, valid in (("standard", standard), ("paragraph", paragraphs), ("managed", managed)):
        if semantic_list_errors(valid, expected):
            failures.append(f"valid {label} semantic lists were rejected")
        second = synchronize_semantic_lists(valid, expected)
        if synchronize_semantic_lists(second, expected) != second or surrounding not in second:
            failures.append(f"{label} synchronization is not stable or changed scientific content")
    if managed.replace('      ' + render_missing_groups(expected) + '\n    ', '') != base:
        failures.append("managed semantic insertion changed surrounding bytes")

    mutations = {
        "missing": ('<code>second</code>', ''),
        "extra": ('<code>second</code>', '<code>second</code>, <code>extra</code>'),
        "duplicate": ('<code>second</code>', '<code>first</code>'),
        "order": ('<code>first</code>, <code>second</code>', '<code>second</code>, <code>first</code>'),
        "wrong group": ('<code>second</code>', '<code>entry1</code>'),
        "hidden code": ('<code>second</code>', '<code hidden>second</code>'),
        "nested code": ('<code>second</code>', '<span><code>second</code></span>'),
        "marked-up code": ('<code>second</code>', '<code><b>second</b></code>'),
        "attribute only": ('<code>second</code>', '<span data-name="second"></span>'),
        "heading count": ('theorems (2)', 'theorems (99)'),
        "hidden group": ('class="identifier-group"', 'class="identifier-group" style="display: none"'),
        "two headings": ('<h3>Primary', '<h3>Extra</h3><h3>Primary'),
        "empty code": ('<code>second</code>', '<code></code>'),
        "malformed tag": ('</details>', '</aside>'),
        "duplicate attribute": ('id="semantic-traceability"', 'id="semantic-traceability" id="other"'),
    }
    for label, (old, new) in mutations.items():
        mutated = standard.replace(old, new, 1)
        if mutated == standard or not semantic_list_errors(mutated, expected):
            failures.append(f"semantic list audit accepted {label}")
    for decoy in ('<p>second</p>', '<code>second</code>', '<!-- <code>second</code> -->',
                  '<script>"<code>second</code>"</script>', '<span data-name="second"></span>'):
        mutated = standard.replace('<code>second</code>', '', 1).replace('</main>', decoy + '</main>')
        if not semantic_list_errors(mutated, expected):
            failures.append("an identifier outside its complete list concealed an omission")

    historical = ('<div class="identifier-group"><h3>Primary semantic theorems before refinement (1)</h3>'
                  '<p class="identifier-run"><code>historical</code></p></div>')
    selected = ('<p class="identifier-run"><strong>Selected response setup:</strong> '
                '<code>first</code></p>')
    scoped = standard.replace(group("primary theorems", ["first", "second"]), historical)
    if not semantic_list_errors(scoped, expected):
        failures.append("historical lists satisfied a current inventory")
    repaired = synchronize_semantic_lists(scoped, expected)
    if historical not in repaired or semantic_list_errors(repaired, expected):
        failures.append("historical scope was erased or not supplemented")
    scoped = standard.replace('</p></div>', '</p>' + selected + '</div>', 1)
    if selected not in synchronize_semantic_lists(scoped, expected):
        failures.append("selected scientific annotation was erased")
    for separator in (' - ', ' and ', '<span aria-hidden="true"> · </span>'):
        alternate = standard.replace('<code>first</code>, <code>second</code>',
                                     '<code>first</code>' + separator + '<code>second</code>')
        if semantic_list_errors(alternate, expected):
            failures.append("a pure alternate identifier separator was rejected")
    multiline = standard.replace('<code>first</code>, <code>second</code>',
                                '<code>first</code></p>\n            <p class="identifier-run"><code>second</code>')
    multiline = multiline.replace('<code>second</code></p>', '<code>second</code></p>\n', 1)
    cleaned = synchronize_semantic_lists(multiline, expected)
    if any(line.rstrip() != line for line in cleaned.splitlines()) or semantic_list_errors(cleaned, expected):
        failures.append("surplus multiline list removal introduced trailing whitespace")

    unsafe = {
        "code anchor": standard.replace('<code>first</code>', '<code id="anchor">first</code>'),
        "list comment": standard.replace('<code>first</code>', '<!-- Keep --> <code>first</code>'),
        "custom heading": standard.replace('theorems (2)', 'theorems <span>(2)</span>'),
        "list annotation": standard.replace('<code>second</code>', '<code>second</code> only approximately'),
        "surplus anchor": standard.replace('<code>second</code></p>',
                          '</p><p id="anchor" class="identifier-run"><code>second</code></p>', 1),
        "managed prose": managed.replace('</section>', '<p>Keep this interpretation.</p></section>', 1),
        "managed comment": managed.replace('</section>', '<!-- Keep --></section>', 1),
        "managed anchor": managed.replace('<h2>Current', '<h2 id="anchor">Current', 1),
        "duplicate section": managed.replace('</main>', render_missing_groups(expected) + '</main>'),
        "marker mismatch": managed.replace('data-semantic-group="Atom"', 'data-semantic-group="ClaimId"'),
        "valueless marker": managed.replace('data-semantic-group="Atom"', 'data-semantic-group'),
        "outside marker": base.replace('</main>', '<div data-semantic-group="Atom">'
                          '<h3>Semantic atoms</h3></div></main>'),
    }
    for label, text in unsafe.items():
        try:
            synchronize_semantic_lists(text, expected)
            failures.append(f"semantic synchronization erased or accepted {label}")
        except ValueError:
            pass
    for label in ("duplicate section", "marker mismatch", "outside marker", "managed prose"):
        if not semantic_list_errors(unsafe[label], expected):
            failures.append(f"semantic audit accepted {label}")

    changed_expected = {**expected, "primary theorems": ["second", "new_result"]}
    for old in (standard, paragraphs, managed):
        updated = synchronize_semantic_lists(old, changed_expected)
        if semantic_list_errors(updated, changed_expected) or '<code>first</code>' in updated:
            failures.append("source additions/deletions failed to change the actual complete list")
    escaped = {"primary theorems": ['a&b', 'x<y', 'q"r']}
    if semantic_list_errors(synchronize_semantic_lists(base, escaped), escaped):
        failures.append("escaped semantic identifiers did not round-trip")
    if synchronize_semantic_lists(base, {}) != base:
        failures.append("an empty expected inventory changed unrelated content")

    legacy = ('<section id="formal-development-updates" class="appendix-section">'
              '<div class="section-head"><span class="section-number">B</span>'
              '<h2>Subsequent checked formal developments</h2></div>'
              '<p>The following source-grounded definitions, inference steps, or theorems '
              "were added after this edition's original reconstruction. They remain part "
              'of the formal argument and its explicit epistemic boundaries.</p>'
              '<p><strong>Additional checked paper-local implications:</strong> <code>first</code>.</p>'
              '</section>')
    if remove_legacy_semantic_updates(base.replace('</main>', legacy + '</main>')) != base:
        failures.append("safe legacy retirement changed unrelated content")
    isolated = '<main>\n    ' + legacy + '\n</main>'
    if remove_legacy_semantic_updates(isolated) != '<main>\n</main>':
        failures.append("legacy retirement left an indentation-only line")
    for note in ('<p>Preserve this qualification.</p>', '<!-- Important -->', '<svg><path/></svg>'):
        try:
            remove_legacy_semantic_updates(legacy.replace('</section>', note + '</section>'))
            failures.append("legacy retirement erased custom content")
        except ValueError:
            pass

    # Exercise both real file entry points, including a late failure after a
    # preceding edition has already been staged for repair.
    import check_html_papers as audit
    import sync_html_papers as sync
    from paper_route_details import RouteDetails
    inventory = {field: len(expected[key]) for field, key in audit.SEMANTIC_INVENTORY_FIELDS.items()}
    inventory["fidelityBoundaryCount"] = 1
    source = '\n'.join(f'def {name} := 0' for names in expected.values() for name in names)
    routes = (RouteDetails("entry6", "entry7", (), ("entry5",), ("entry4",)),)
    meaning_inventory = {
        "schemaVersion": 1,
        "scope": "Synthetic declarations for the semantic-ledger entry-point regression.",
        "nodes": [{"name": "Fixture.definition", "kind": "definition", "type": "Nat", "body": "0"}],
        "externalNodes": [],
    }
    with tempfile.TemporaryDirectory(prefix="physicslogic-semantic-ledger-") as temporary:
        directory = Path(temporary)
        first, second, catalog = (directory / name for name in ("First.html", "Second.html", "catalog.json"))
        stale = standard.replace('<code>second</code>', '', 1).replace('</main>', '<p>second</p></main>')
        first.write_text(stale)
        second.write_text(unsafe["list annotation"])
        catalog.write_text(json.dumps({"editions": [], "inventory": {}, "summary": {}}))
        originals = {path: path.read_bytes() for path in (first, second, catalog)}
        with (patch.multiple(audit, EDITIONS_ROOT=directory,
                             required_semantic_identifiers=lambda _stem: expected,
                             paper_semantic_inventory=lambda _stem: inventory,
                             source_text=lambda _stem: source),
              patch.multiple(sync, EDITIONS_ROOT=directory, CATALOG_PATH=catalog,
                             active_papers=lambda: ["First", "Second"],
                             required_semantic_identifiers=lambda _stem: expected,
                             paper_semantic_inventory=lambda _stem: inventory,
                             load_paper_inventories=lambda papers: {stem: meaning_inventory for stem in papers},
                             load_elaborated_routes=lambda _root, papers: {stem: routes for stem in papers})):
            errors = audit.audit_edition("First", "First.html")
            if not any("displayed identifiers disagree" in error for error in errors):
                failures.append("audit_edition ignored stale complete lists masked by prose")
            for flags in ([], ["--write"]):
                with patch.object(sys, "argv", ["sync_html_papers.py", *flags]), redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                    result = sync.main()
                if result != 1 or any(path.read_bytes() != content for path, content in originals.items()):
                    failures.append("late semantic-list rejection allowed partial synchronization writes")
            second.write_text(standard)
            for flags, expected_result in ((["--write"], 0), ([], 0)):
                with patch.object(sys, "argv", ["sync_html_papers.py", *flags]), redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                    result = sync.main()
                if result != expected_result:
                    failures.append("semantic-list entry-point repair did not stabilize")
            if audit.audit_edition("First", "First.html"):
                failures.append("real edition audit rejected synchronized fixture")
            if 'id="checked-route-details"' not in first.read_text():
                failures.append("semantic synchronization suppressed the route ledger")
    return failures


if __name__ == "__main__":
    failures = regression_failures()
    print('\n'.join(failures) if failures else "Semantic identifier-ledger regressions passed.")
    raise SystemExit(bool(failures))
