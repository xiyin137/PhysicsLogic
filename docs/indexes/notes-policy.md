# Notes Field Policy

`notes : String := ""` is allowed only as commentary.  It must not carry the
physics semantics of a reusable library object.

## Allowed Uses

- Audit history and migration comments on registry or metadata records.
- Human-readable source comments when typed source identifiers already exist.
- Transitional warnings that point to a typed field, support id, theorem, or
  benchmark obligation in the same record.

## Disallowed Uses

- Encoding whether a construction is valid, derived, canonical, anomalous, or
  source-supported only in prose.
- Replacing a `Prop` law, equality, support record, `ParadigmId`,
  `FrameworkId`, `SupportId`, or `LeanAnchor`.
- Distinguishing trivial validation examples from canonical physics examples
  only by a sentence in a string.

## Migration Rule

When touching a physics-facing structure with a `notes` field, check whether
the note is carrying queryable semantics.  If so, add typed fields first:

- source/provenance semantics -> `SupportId`, paper id, section id, or
  `LeanAnchor`;
- source/literature input packages -> `SourceClaim` or `SourceClaimFor`, with a
  support id and an explicit proposition;
- paradigm/technical context -> `ParadigmId`, `FrameworkId`, or bridge data;
- validation scope -> a small Lean enum or audit structure;
- unresolved physics -> explicit `Prop` field or classified assumption token.

After typed data exists, the note may remain only as explanatory text.

Historical audit count on 2026-04-26:

- 129 default `notes : String := ""` fields under `PhysicsLogic/`;
- 201 total `notes` field declarations/assignments under `PhysicsLogic/`.

These counts are migration context, not the current product standard and not a
license to put new semantics in strings.  The same audit era reduced anonymous
`field : Prop` declarations under `PhysicsLogic/` to a small set of generic
formal carriers (`statement`, `premise`, `conclusion`, rigor gates, or abstract
support predicates), not source-facing physics flags.

The current rule is semantic, not numeric: touching a note-bearing interface
requires checking whether the prose is load-bearing and moving that content into
typed fields, laws, support ids, anchors, theorem statements, or local audit
data.

The first commentary-field reduction removed commentary fields from the
renormalization and path-integral regularization core.  These structures now
encode regulator, bare-action, scheme, coupling, and operator semantics through
typed fields only; any future explanatory prose must point back to such typed
data instead of becoming a load-bearing carrier.

The second reduction removed notes fields from the QFT framework taxonomy,
derivative-expansion EFT, nonperturbative Wilsonian, QCD-sector, and Standard
Model EFT-classification layer.  In those modules the UV/completion status,
validity regime, support ids, source claims, and mode/coherence theorems are
the semantic carriers.
