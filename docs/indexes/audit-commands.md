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
- coordination checks that `agents_chat.md` and `AGENTS.md` still carry the
  active rewrite policy
- placeholder scans for `axiom`, `Bool`, `Classical.choose`, direct `True`
  placeholders, trivial `True` lambdas, theorem-shaped `_via_assumption`, and
  stale theorem pass-through names
- `bash scripts/audit_semantic_patterns.sh --self-test` plus
  `bash scripts/audit_semantic_patterns.sh`; the self-test checks in-memory
	  negative fixtures for empty paper ledgers, unresolved theorem/support
	  anchors, unconstrained `Prop` or function-to-`Prop` fields, redundant
	  proposition-plus-iff field pairs, raw assumption closures, and decorative
	  theorem parameters, plus derivation-theorem shape fixtures; the repo audit
	  applies those checks to the active Lean sources
- `bash scripts/audit_paper_content_boundaries.sh`, which requires every active
  paper reader record to expose a nonempty content-boundary ledger with derived
  content, argument-shape coverage for listed derivation theorems, explicit
  supports/captures for supplied or assumed content, and a Witten-specific guard
  against marking the benchmark as passing while its known source boundaries
  remain open
- `bash scripts/audit_opaque_type_fields.sh`, which requires opaque
  universe-typed structure fields to be law-bearing, boundary-backed, or
  explicitly named as paper-level input carriers rather than anonymous type
  placeholders
- a `sorry` budget check plus a docstring requirement for theorem/lemma
  declarations that still contain `sorry`
- generated CSV freshness checks for `docs/audits/definition_soundness.csv`
  and `docs/audits/declaration_classification.csv`
- declaration-classification budgets for known failure modes

## Current Budgets

The default local audit budgets are intentionally non-increase gates:

- audit script length: at most 200 lines
- `sorry` occurrences under `PhysicsLogic/` and `PhysicsLogicTest.lean`: at most
  `MAX_SORRY_COUNT`, default `2`
- declaration classifications `Theatre`, `Wrapper`, `LiteralPhysicsResult`,
  and `GapDischarge`: `0`
- declaration classification `ArithmeticOnDefinition`: at most
  `MAX_ARITHMETIC_ON_DEFINITION`, default `0`
- declaration classification `SorryStub`: reported and expected to stay at `0`
- declaration `layer_violation=yes`: `0`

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
session.  It preserves the local-only workflow while making repeated structural
audits cheap during large rewrites.

## Physics Review Intent

The audit script is not a substitute for physics review.  It checks structural
health: names resolve, ledgers are nonempty, derivation theorems have the right
shape, and content-boundary records expose supplied inputs.  It cannot decide
whether a paper's computation has really been derived or whether a
`derivedInLean` classification is physically faithful.  Its job is to keep the
repository from drifting back into known failure modes:

- theorem declarations that merely rename assumptions;
- Boolean checklists where unresolved physics claims should be `Prop`-typed;
- `True` placeholders or existential-choice escapes standing in for content;
- paper reconstruction records with empty ledgers;
- paper reconstruction records missing explicit argument chains, typed argument
  ledgers, theorem inventories, required ledgers, main conclusion theorem, or
  derivation theorem inventory;
- paper reconstruction records missing content-boundary ledgers that separate
  derived Lean content from supplied parameters, source boundaries, physics
  assumptions, external mathematics, and argument-shape-only composition;
- paper reconstruction records whose content-boundary ledger omits an
  argument-shape entry for a listed derivation theorem, or whose passing status
  still relies on supplied parameters, physics assumptions, or external
  mathematics;
- opaque `Type` fields without local laws, support/source-boundary vocabulary,
  or explicit paper-input carrier naming;
- paper derivation theorems without docstrings, tactic blocks, visible
  parameters, named `have` proof steps, or reader-ledger references;
- unresolved paper `libraryTheorem` anchors;
- unresolved paper argument-ledger dependencies, produced claims, support ids,
  and closed theorem/source gaps;
- paper argument ledgers that claim to close a raw `AssumptionId` instead of
  keeping that assumption as support or discharging it through a theorem
  boundary;
- arbitrary `Prop` or `T -> Prop` fields outside explicit source/claim
  boundaries;
- theorem parameters that hide decorative assumptions behind underscore names;
- prose-only notes carrying hidden source status, assumptions, validation
  restrictions, or derivational content;
- accidental placeholder declarations in library code.

Substantive prose notes should be classified with
`PhysicsLogic.PaperLogic.NoteSemanticClass` and closed by pointing to a typed
Lean replacement through `PhysicsLogic.PaperLogic.NotesAuditRecord`.
