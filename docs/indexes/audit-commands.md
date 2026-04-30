# PhysicsLogic Local Audit Commands

PhysicsLogic does not use CI.  Development checkpoints should be audited
locally before a commit.

## Standard Checkpoint Audit

```bash
scripts/audit_physicslogic.sh
```

This runs:

- `lake build PhysicsLogic`
- `lake build PhysicsLogicTest`
- `git diff --check`
- placeholder scans for `sorry`, `axiom`, theorem-shaped `_via_assumption`,
  `Bool`, `Classical.choose`, trivial `True` placeholders, and blanket
  unused-variable linter masks
- an AQFT locality scan that keeps `Axioms.lean` on Mathlib multiplication
  notation rather than old `net.mul` projection sites
- notes-field drift budgets, currently capped at 129 default notes fields and
  201 total notes declarations/assignments under `PhysicsLogic/`
- theorem pass-through scans for proofs that only re-export an assumption
- bare-`Prop` field scans, allowing only audited structural claim slots
- generated CSV freshness checks for `docs/audits/definition_soundness.csv`
  and `docs/audits/declaration_classification.csv`

## Current Budgets

The default local audit budgets are intentionally non-increase gates:

- audit script length: at most 200 lines
- `sorry` occurrences under `PhysicsLogic/` and `PhysicsLogicTest.lean`: at most
  `MAX_SORRY_COUNT`, default `2`
- declaration classifications `Theatre`, `Wrapper`, `LiteralPhysicsResult`,
  and `GapDischarge`: `0`
- declaration classification `ArithmeticOnDefinition`: at most
  `MAX_ARITHMETIC_ON_DEFINITION`, default `0`
- declaration `layer_violation=yes`: `0`
- notes-field drift budgets: 129 default `notes : String := ""` fields and
  201 total notes declarations/assignments under `PhysicsLogic/`

After changing Lean declarations, regenerate the CSV inventories before the
checkpoint audit:

```bash
scripts/audit_definition_soundness.sh > docs/audits/definition_soundness.csv
scripts/audit_declaration_classification.sh > docs/audits/declaration_classification.csv
```

## Fast Audit After a Successful Build

```bash
scripts/audit_physicslogic.sh --skip-build
```

Use this only when the Lean targets have already been rebuilt in the same
session.  It preserves the no-CI workflow while making repeated structural
audits cheap during large rewrites.

## Physics Review Intent

The audit script is not a substitute for physics review.  Its job is to keep
the repository from drifting back into known failure modes:

- theorem declarations that merely rename assumptions;
- Boolean checklists where unresolved physics claims should be `Prop`-typed;
- `True` placeholders or existential-choice escapes standing in for content;
- prose-only notes carrying hidden source status, assumptions, validation
  restrictions, or derivational content;
- accidental placeholder declarations in library code.

Substantive prose notes should be classified with
`PhysicsLogic.PaperLogic.NoteSemanticClass` and closed by pointing to a typed
Lean replacement through `PhysicsLogic.PaperLogic.NotesAuditRecord`.
