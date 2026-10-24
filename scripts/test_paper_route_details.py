"""Regression tests for displayed route semantics and fresh Lean data loading."""

from __future__ import annotations

import json
from pathlib import Path
from subprocess import CompletedProcess
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))

from paper_route_details import (
    EXPORT_PREFIX, RouteDetails, decode_routes, load_elaborated_routes,
    render_route_cards, render_route_section, route_detail_errors,
    synchronize_route_details,
)


def regression_failures() -> list[str]:
    failures = []
    routes = (
        RouteDetails("scope", "setup", (), ("select",), ("domain",)),
        RouteDetails("calibration", "measurement", ("scope",), ("read",), ("reading",)),
        RouteDetails("conclusion", "interpretation", ("scope", "calibration"),
                     ("compare", "interpret"), ("result", "qualification")),
    )
    raw = [route.to_json() for route in routes]
    source = ('<html><head><meta charset="utf-8"/></head><body><main>'
              '<p id="custom">Keep this scientific exposition &amp; qualification.</p>'
              '<svg><path d="M 0 0"/></svg><!-- checked-route-details is not an element -->'
              '</main></body></html>')
    updated = synchronize_route_details(source, routes)
    if route_detail_errors(updated, raw):
        failures.append("correct managed route fields were rejected")
    if synchronize_route_details(updated, routes) != updated:
        failures.append("managed route synchronization is not idempotent")
    if updated.replace("      " + render_route_section(routes) + "\n    ", "") != source:
        failures.append("managed synchronization changed surrounding exposition or diagrams")

    mutations = {
        "visible identifier": ('field="identifier"><code>scope', 'field="identifier"><code>calibration'),
        "kind": ('field="kind"><code>setup', 'field="kind"><code>measurement'),
        "predecessor": ('field="predecessors">none', 'field="predecessors"><code>scope</code>'),
        "step": ('field="steps"><code>select', 'field="steps"><code>read'),
        "output": ('field="outputs"><code>domain', 'field="outputs"><code>reading'),
        "predecessor order": ('field="predecessors"><code>scope</code>, <code>calibration',
                              'field="predecessors"><code>calibration</code>, <code>scope'),
        "step order": ('field="steps"><code>compare</code>, <code>interpret',
                       'field="steps"><code>interpret</code>, <code>compare'),
        "output order": ('field="outputs"><code>result</code>, <code>qualification',
                         'field="outputs"><code>qualification</code>, <code>result'),
        "extra field text": ('field="kind"><code>setup</code>',
                             'field="kind"><code>setup</code> but not setup'),
        "nested identifier markup": ('field="kind"><code>setup</code>',
                                     'field="kind"><code><b>setup</b></code>'),
        "attribute-only identifier": ('field="identifier"><code>scope</code>',
                                      'field="identifier">none'),
        "missing field": ('data-route-field="outputs"', 'data-other-field="outputs"'),
        "duplicate field": ('data-route-field="outputs"', 'data-route-field="steps"'),
        "no managed section": ('id="checked-route-details"', 'id="not-checked-route-details"'),
    }
    for label, (before, after) in mutations.items():
        mutated = updated.replace(before, after, 1)
        if mutated == updated or not route_detail_errors(mutated, raw):
            failures.append(f"displayed route audit accepted {label}")
    duplicated = updated.replace('</main>', render_route_section(routes) + '</main>')
    if not route_detail_errors(duplicated, raw):
        failures.append("duplicate managed sections were accepted")
    try:
        synchronize_route_details(duplicated, routes)
        failures.append("synchronization silently overwrote ambiguous managed sections")
    except ValueError:
        pass

    old = ('<article class="route-entry"><h3><code>scope</code></h3><p>'
           '<strong>Logical kind:</strong> <code>setup</code>. '
           '<strong>Required predecessor routes:</strong> none. '
           '<strong>Exported conclusions:</strong> <code>domain</code>.</p></article>')
    legacy = source.replace('</main>', old + '\n  ' + old + '</main>')
    migrated = synchronize_route_details(legacy, routes)
    if route_detail_errors(migrated, raw) or synchronize_route_details(migrated, routes) != migrated:
        failures.append("legacy route migration was incomplete or not idempotent")
    if source.split('<main>', 1)[1].split('</main>', 1)[0] not in migrated:
        failures.append("legacy migration lost surrounding scientific content")
    interleaved = legacy.replace('\n  ' + old, '<p>Do not erase this explanation.</p>' + old)
    try:
        synchronize_route_details(interleaved, routes)
        failures.append("legacy migration erased interleaved custom prose")
    except ValueError:
        pass
    internal_note = legacy.replace('</p></article>', ' Preserve this custom explanation.</p></article>', 1)
    try:
        synchronize_route_details(internal_note, routes)
        failures.append("legacy migration erased custom text inside a card")
    except ValueError:
        pass
    changed_legacy = migrated.replace('field="outputs"><code>domain', 'field="outputs"><code>reading', 1)
    if not route_detail_errors(changed_legacy, raw):
        failures.append("stale legacy output was masked by a correct managed appendix")

    invalid_records = [None, [], raw + [raw[0]],
                       [{**raw[0], "unknown": "value"}],
                       [{**raw[0], "kind": False}],
                       [{**raw[0], "steps": "select"}],
                       [{**raw[0], "outputs": [1]}]]
    for value in invalid_records:
        try:
            decode_routes(value)
            failures.append(f"malformed route data accepted: {value!r}")
        except ValueError:
            pass
    escaped = (RouteDetails('a&b', 'a<b', (), ('s"t',), ('q>r',)),)
    escaped_html = synchronize_route_details(source, escaped)
    if route_detail_errors(escaped_html, [route.to_json() for route in escaped]):
        failures.append("escaped source identifiers were not preserved")

    # The existing theorem-inventory appendix and the new route appendix must
    # remain independently replaceable as later physics declarations are added.
    import sync_html_papers as sync
    with patch("sync_html_papers.paper_semantic_inventory", return_value={"primaryTheoremCount": 1}), patch(
        "sync_html_papers.required_semantic_identifiers",
        return_value={"primary theorems": ["later_physics_theorem"]},
    ):
        first = synchronize_route_details(sync.synchronized_edition("Fixture", source), routes)
        second = synchronize_route_details(sync.synchronized_edition("Fixture", first), routes)
        third = synchronize_route_details(sync.synchronized_edition("Fixture", second), routes)
        if second.count('id="checked-semantic-identifiers"') != 1 or second != third:
            failures.append("managed theorem and route appendices duplicate or fail to stabilize")
        if route_detail_errors(second, raw) or "later_physics_theorem" not in second:
            failures.append("one managed appendix suppressed the other appendix's content")

    export = EXPORT_PREFIX + json.dumps([{"paper": "Fixture", "routes": raw}])
    root = Path("/read-only-fixture")
    with patch("paper_route_details.route_source_fingerprint", return_value="stable"), patch("paper_route_details.subprocess.run", side_effect=[
        CompletedProcess([], 0, "", ""), CompletedProcess([], 0, export, "")
    ]) as run:
        if load_elaborated_routes(root, ["Fixture"])["Fixture"] != routes:
            failures.append("fresh compiler export changed ordered route data")
        commands = [call.args[0] for call in run.call_args_list]
        if commands != [["lake", "build", "PhysicsLogic"],
                        ["lake", "env", "lean", "scripts/ExportPaperRoutes.lean"]]:
            failures.append("route export did not require a fresh production build first")
    with patch("paper_route_details.route_source_fingerprint", return_value="stable"), patch("paper_route_details.subprocess.run", return_value=CompletedProcess([], 1, "bad build", "")) as run:
        try:
            load_elaborated_routes(root, ["Fixture"])
            failures.append("failed build was accepted as a fresh export")
        except ValueError:
            pass
        if run.call_count != 1:
            failures.append("route export continued after a failed build")
    for output in ("", export + '\n' + export,
                   EXPORT_PREFIX + '[]', EXPORT_PREFIX + json.dumps([
                       {"paper": "Fixture", "routes": raw}, {"paper": "Fixture", "routes": raw}])):
        with patch("paper_route_details.route_source_fingerprint", return_value="stable"), patch("paper_route_details.subprocess.run", side_effect=[
            CompletedProcess([], 0, "", ""), CompletedProcess([], 0, output, "")
        ]):
            try:
                load_elaborated_routes(root, ["Fixture"])
                failures.append("malformed or incomplete compiler export was accepted")
            except ValueError:
                pass
    with patch("paper_route_details.route_source_fingerprint", side_effect=["before", "after"]), patch("paper_route_details.subprocess.run", side_effect=[
        CompletedProcess([], 0, "", ""), CompletedProcess([], 0, export, "")
    ]):
        try:
            load_elaborated_routes(root, ["Fixture"])
            failures.append("concurrent source edits were accepted as a fresh route export")
        except ValueError:
            pass
    return failures


if __name__ == "__main__":
    failures = regression_failures()
    print("\n".join(failures) if failures else "Displayed route-detail regressions passed.")
    raise SystemExit(bool(failures))
