# External Encoding Test Worksheet

Use this worksheet for one non-contributor paper-encoding run.  It records
evidence for usability; it is not itself a claim that the selected paper is
content-complete.

## Run Identity

- Date:
- Repository commit:
- External reviewer:
- Reviewer background:
- Selected new paper:
- Selected paper claim:
- Mature benchmark consulted:
- Materials provided:
  - `AGENTS.md`
  - `docs/indexes/physicist-quickstart.md`
  - `docs/indexes/papers.md`
  - this worksheet
  - one mature paper benchmark under `PhysicsLogic/Papers/`

## Ground Rules

- The reviewer should not rely on private project memory or contributor-only
  explanations.
- The reviewer should classify the result as either argument-shape only or
  content-bearing.
- Missing mathematical or physical content should become an explicit typed
  support/source boundary, physics assumption, external mathematics input, or
  supplied parameter.
- A theorem that only transports a supplied paper input must not be recorded as
  the paper's computation.
- A paper reader record should not be marked passing unless a reader can
  reconstruct the argument from Lean declarations, typed ledgers, source/support
  boundaries, theorem inventories, and explicit gaps.

## Timing Log

| Step | Start | Stop | Notes |
|---|---:|---:|---|
| Find reusable substrate | | | |
| Identify paper inputs and boundaries | | | |
| Add or adapt declarations | | | |
| Write derivation theorem | | | |
| Populate reader reconstruction record | | | |
| Run build and audits | | | |
| Explain remaining gaps | | | |

## Substrate Search

- Files inspected:
- Reusable domain objects found:
- Missing reusable substrate:
- Decision:
  - [ ] argument-shape benchmark
  - [ ] content-bearing benchmark

## Declarations And Boundaries

| Declaration | Role | Boundary classification | Evidence |
|---|---|---|---|
| | | | |

Record each source assumption that became a typed support/source boundary:

| Paper statement | Lean boundary declaration | Replacement target |
|---|---|---|
| | | |

## Reader Reconstruction Evidence

- Argument-chain record:
- Typed argument ledger:
- Main conclusion theorem:
- Derivation theorem(s):
- Content-boundary entries:
- Theorem inventory:
- Blocking gaps:
- Blocking-gap captures:
- Required ledgers:

Can the reviewer recover the paper argument without comments, prose notes, or
private explanation?

- [ ] yes
- [ ] no

If no, record the missing declaration-level evidence:

## Build And Audit Results

Commands run:

```text
lake build PhysicsLogic.Papers PhysicsLogic.PaperLogic PhysicsLogic PhysicsLogicTest
scripts/audit_declaration_classification.sh --summary
scripts/audit_definition_soundness.sh --summary
scripts/audit_opaque_type_fields.sh --summary
scripts/audit_physicslogic.sh --skip-build
git diff --check
```

Results:

## Outcome

- Argument-shape usability:
  - [ ] pass
  - [ ] fail
- Content-bearing usability:
  - [ ] pass
  - [ ] fail
  - [ ] not attempted

Blockers:

Friction notes:

Follow-up repository changes:
