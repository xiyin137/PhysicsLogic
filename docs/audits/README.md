# PhysicsLogic Audits

This directory contains tracked audit artifacts for the balanced development
campaign.

The CSV files are generated inventories used by local audits.  They count as
rewrite deltas when regenerated, but they are not semantic review input unless
they have been line-read end to end.  Current policy lives in `AGENTS.md`,
`agents_chat.md`, and `docs/indexes/`.

`definition_soundness.csv` is the S1 typed-declaration inventory. It is a
first-pass mechanical scan over structures, classes, and inductives, not a
final quality judgment. Rows marked `fix` or `needs-review` seed the human
soundness audit for faithfulness, non-vacuity, coherence, honest gaps, and
reader usefulness.

`declaration_classification.csv` is the Pass 1 four-layer inventory over every
Lean declaration in `PhysicsLogic/`. It classifies declarations as primitives,
instances, formulas, substantive/coherence theorems, wrappers, theatre, or
typed-gap discharges. Rows with `layer_violation = yes` are candidates for
deletion, derivation, or replacement by an honest support boundary.
