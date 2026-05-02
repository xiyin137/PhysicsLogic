# Contributing To PhysicsLogic

PhysicsLogic is a Lean library for parsing the logic of theoretical-physics
papers. Contributions should make paper claims more faithfully typed, easier to
audit, or more honestly connected to proof boundaries.

## Authority Order

Use these files as the current contributor contract:

1. `AGENTS.md`
2. `agents_chat.md`
3. `docs/indexes/architecture-spec.md`
4. `docs/indexes/universe-policy.md`
5. `docs/indexes/notes-policy.md`

Older `agent.md`, `.claude/claude.md`, long archives, and historical plans are
context only. If they conflict with the files above, follow the files above.

## What Belongs

Keep a declaration only when it serves at least one paper-parsing role:

- vocabulary: typed primitives for paper objects such as states, operators,
  fields, manifolds, spectra, symmetries, or distributions;
- grammar: typed operations and formulas such as actions, contractions,
  derivatives, OPE data, beta functions, and invariants;
- sentences: theorem statements matching paper claims, with proofs where
  feasible and documented `sorry` boundaries where the mathematics is deferred;
- argument structure: dependencies between theorem statements that mirror the
  paper's reasoning;
- gap honesty: explicit assumptions, support ids, anchors, typed ledgers, or
  source boundaries that say what remains unproved.

Do not add declarations whose only purpose is catalog shape, label-only
source-claim ceremony, schema completeness, or arithmetic restatement of a
definition.

## Paper Benchmark Standard

`PhysicsLogic/Papers/` files are satisfactory only when the paper logic can be
reconstructed from Lean declarations alone.  A reader should be able to recover
the essential claim sequence, dependencies, support boundaries, and derivation
gaps by inspecting theorem signatures, typed argument-chain records, claim
headers, support ids, and faithfulness ledgers.

Docstrings, comments, notes, and summaries are allowed as orientation, but they
do not count as reconstruction evidence.  Reusable physics definitions discovered
while reconstructing a paper belong in domain modules; paper files may keep
paper-specific argument maps, source locators, and gap ledgers.

## Modeling Rules

- Keep object semantics correct: states and operators are not scalar numbers,
  and actions are functionals.
- Encode unresolved physics claims as `Prop` fields or theorem statements, not
  as `Bool` checklists.
- Prefer symmetry-aware interfaces: gauge, Lorentz, Euclidean, diffeomorphism,
  reparameterization, and related invariances should be typed when relevant.
- Do not hide formal semantics in `notes : String`; notes are commentary after
  typed fields, laws, support ids, or anchors exist.
- Do not define numerical-literal physics results as public constants. Use a
  formula over typed data plus a theorem, or state an honest documented gap.
- Do not build a private tensor-calculus, distribution-theory, or functional-
  derivative library here. Represent the paper's logical boundary with typed
  primitives and import external mathematical infrastructure when it exists.

## Proof And Gap Policy

- `axiom` declarations are forbidden.
- `sorry` is allowed only as an explicit typed gap. A theorem or lemma using
  `sorry` must have a docstring saying what is deferred and what would close
  the proof. The docstring explains the gap; the theorem statement or support
  boundary must still carry the formal content.
- Public theorems named after physics content must do physics work. Pure
  definitional arithmetic should be an `example`, a private lemma, or removed.
- Re-export wrappers such as `theorem foo := bar` are usually deleted; callers
  should use the underlying theorem directly.

## Required Local Checks

For a normal checkpoint, run:

```bash
scripts/audit_physicslogic.sh
```

After a successful Lean build in the same session, the cheaper structural pass
is:

```bash
scripts/audit_physicslogic.sh --skip-build
```

When Lean declarations change, regenerate the audit CSVs before the checkpoint
audit:

```bash
scripts/audit_definition_soundness.sh > docs/audits/definition_soundness.csv
scripts/audit_declaration_classification.sh > docs/audits/declaration_classification.csv
```

The default structural budgets are documented in
`docs/indexes/audit-commands.md`.

## Line-Read Rule

Before marking a file reviewed or rewritten, read every line of that file.
Grep hits, theorem counts, partial excerpts, and summaries do not count. Update
the running counters in `agents_chat.md` after each completed rewrite pass.

Generated audit CSVs may be mechanically refreshed, but do not mark them
semantically reviewed unless they have also been line-read end to end.
