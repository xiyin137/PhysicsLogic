# PhysicsLogic Completion Plan

Date: 2026-05-03

This is the canonical roadmap for finishing the current overhaul.  It should be
read with `AGENTS.md`, `blueprint.md`, `docs/indexes/next-stage-plan.md`,
`docs/indexes/mission-readiness-audit.md`, and `docs/indexes/paper-coverage.md`.

## Current State

PhysicsLogic has moved past the first cleanup phase.  The active branch no
longer has paper `sorry` bodies, wrapper classifications, raw
`PropStatementDef` declarations, arithmetic-on-definition public theorems, or
single-constructor witness shells in the generated audits.  The paper reader
harness also now requires flat inventories plus typed argument ledgers.

The repo is not complete.  The remaining work is semantic: prove that the
interfaces are load-bearing by completing paper reconstructions, canonical
instances, bridge checks, and non-vacuity review.  `WittenConstraints.lean`
must stay marked as a failing reconstruction until the Lean declarations alone
recover Witten's index argument.

## Completion Definition

The overhaul is complete only when all of the following hold:

- `lake build PhysicsLogic PhysicsLogicTest` passes from a clean checkout.
- `scripts/audit_physicslogic.sh --skip-build` passes, including the semantic
  pattern audit.
- Generated declaration and definition audits are fresh.
- All public paper reader records have nonempty typed argument ledgers whose
  dependencies, produced claims, support ids, theorem anchors, and closed gaps
  resolve to Lean declarations or explicit source/support boundaries.
- `WittenConstraints.readerReconstruction.status` can honestly be `passes`.
- Active paper coverage is restored or explicitly archived with soundness
  justification; deleted unsound paper experiments are not silently counted as
  coverage.
- Canonical physics examples exercise the major reusable interfaces instead of
  validating only metadata.
- Remaining support/source boundaries have stable ids, propositions, source
  locators where applicable, and replacement targets for future local proofs.

## Phase 1: Audit And Ledger Gates

Purpose: make known bad patterns hard to reintroduce.

Tasks:

- Keep `scripts/audit_semantic_patterns.sh` as a first-class audit gate.
- Extend it so paper ledger dependencies, produced claims, support ids,
  closed-gap ids, and theorem anchors resolve structurally, not only by name
  presence.
- Add regression fixtures or small negative examples for:
  - empty `argumentLedger`;
  - bad `libraryTheorem` anchors;
  - unconstrained `Prop` fields outside source/claim boundaries;
  - decorative underscore theorem parameters;
  - bare proposition plus iff-field pairs.
- Keep `scripts/audit_physicslogic.sh` under its 200-line budget by placing
  semantic detectors in focused helper scripts.
- Refresh `docs/indexes/audit-commands.md` whenever the audit gate changes.

Acceptance:

- A deliberately broken paper reader record fails the semantic audit.
- A paper `libraryTheorem` not present in the declaration CSV fails the audit.
- All active paper records expose nonempty `argumentChain`,
  `argumentLedger`, `theoremInventory`, and `requiredLedgers`.

## Phase 2: Witten Reconstruction To Passing

Purpose: finish the main paper benchmark.

Tasks:

- Keep paper-specific ordering and source ledgers in
  `PhysicsLogic/Papers/WittenConstraints.lean`.
- Keep reusable machinery in domain modules, primarily
  `PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean`,
  `BoundaryConditions.lean`, `Compactification.lean`, `SYM4d.lean`,
  `PairedSpectrum.lean`, and
  `PhysicsLogic/QFT/GaugeTheory/FlatConnectionsOnTori.lean`.
- Replace remaining support-only parts of the Witten index calculation with
  theorem-bearing boundaries where feasible:
  - true SUSY oscillator or equivalent spectral Witten-index data;
  - SU(N) T^3 quantized vacuum-sector count;
  - regulator preservation from periodic boundary data to the index system;
  - beta-independence and analytic-control transport;
  - continuum regulated-vacuum to target-theory vacuum bridge;
  - nonzero-index obstruction to spontaneous SUSY breaking.
- Make every Witten argument-ledger dependency point to a previous step, a
  support id, or a theorem inventory entry.
- Run a cold reader reconstruction test: a reviewer should be able to recover
  the Witten argument from Lean declarations without docstrings or prose notes.

Acceptance:

- `WittenConstraints.readerReconstruction.status = passes` only after the
  cold reconstruction test succeeds.
- The Witten ledger has no orphan dependency, produced claim, support id, or
  closed gap.
- The paper file owns no reusable physics definition that belongs in a domain
  module.

## Phase 3: Weinberg-Witten And Paper Corpus

Purpose: raise paper coverage without reintroducing unsound benchmark files.

Tasks:

- Complete the Weinberg-Witten current branch to match the stress-branch
  derivation quality.
- Finish forward-limit bridge use and selected tensor/current mode nonzero
  lemmas where the paper argument needs them.
- For AMPS, Coleman2D, cTheorem, Kolmogorov, and VafaWitten, review whether
  each file is theorem-carrier, partial argument map, or full reconstruction.
- Expand ledgers for every active paper so their status is reproducible from
  declarations, not from a prose maturity label.
- Restore paper-corpus coverage only with sound files.  Former paper
  experiments may return when they satisfy the paper benchmark standard.

Acceptance:

- `docs/indexes/paper-coverage.md` has no ambiguous maturity row.
- Every active paper has a reader reconstruction record whose status matches
  what the declarations actually expose.
- Deleted paper experiments are either restored with typed ledgers or listed as
  archived coverage debt.

## Phase 4: Canonical Instance Program

Purpose: prove that the domain interfaces are physically useful.

Priority instances:

- Schwarzschild from coordinates:
  explicit metric, exterior domain, connection, curvature, vacuum EFE boundary
  or proof, horizon identity, and black-hole instance only after horizon data
  exists.
- Free Klein-Gordon/Wightman:
  nonzero smeared two-point distribution, positivity/spectrum/covariance
  support or proofs, and a Wightman-to-AQFT bridge client.
- Infinite-dimensional SUSY harmonic oscillator:
  real spectrum, supercharge/Hamiltonian relation, positive-energy pairing, and
  Witten index from spectral data.
- U(1) Maxwell:
  gauge field, curvature, action, field equations, gauge-invariant observables,
  and a framework/status realization beyond the affine partial example.
- Standard Model/QCD:
  representation content, covariant derivatives, Yukawa/Higgs data,
  anomaly checks, and renormalization hooks.

Acceptance:

- Each canonical instance has local tests that inspect real laws or computed
  consequences.
- No canonical example is promoted if it only validates a zero/trivial case
  while claiming general coverage.
- `mission-readiness-audit.md` records the definition-accuracy dependencies
  for every promoted instance.

## Phase 5: Definition Soundness And Source Boundaries

Purpose: finish the non-vacuity and support-boundary cleanup.

Tasks:

- Drive definition-soundness `needs-review` rows down by focused lane reviews.
- For each reviewed structure/class/inductive, classify whether it is:
  - data-bearing and nonempty for a real reason;
  - law-bearing with meaningful equations or inequalities;
  - a legitimate source/support boundary;
  - a candidate for deletion or replacement.
- Remove generic support packages that only re-label a source.
- Prefer direct hypotheses, law-bearing fields, `SourceClaimFor`, or typed gap
  records over assumption-wrapper ceremony.
- Migrate high-risk `notes : String` semantics into typed fields or ledgers.
- Prefer `Quantity dimension` for new unit-facing work.

Acceptance:

- New `needs-review` rows require an explicit reason in the coordination log.
- No note-bearing structure adds load-bearing prose without a typed migration.
- Source/support ids resolve to real propositions and replacement targets.

## Phase 6: Bridge And Limit Interfaces

Purpose: make cross-framework arguments explicit enough for paper parsing.

Tasks:

- Extend `IsLimitOf` from the existing SUSY cutoff-trace client to:
  - Wightman boundary/continuum limits;
  - Wightman-AQFT bridge limits;
  - EFT/UV matching limits.
- Add bridge records only when a concrete example or paper step uses them.
- Keep Wightman-Schwinger/OS, Lagrangian-Hamiltonian, classical-quantum, and
  gauge-quotient-to-observable bridges typed and source-aware.

Acceptance:

- Every promoted cross-lane paper step has a bridge record or explicit support
  boundary.
- Bridge records carry maps/laws, not slogans.

## Phase 7: String-Theory And Long-Tail Lanes

Purpose: keep broad coverage without source-package theatre.

Tasks:

- Continue replacing string source packages with formula substrate,
  theorem-bearing examples, source locators, or explicit typed gaps.
- Return to deferred string lanes only when the next declaration can expose a
  concrete map, equation, law, finite carrier, moduli relation, amplitude
  identity, or support boundary.
- Avoid public theorem exports that only unfold formula arithmetic.

Acceptance:

- StringTheory modules do not regain generic source-claim packages.
- Formula checks that are only arithmetic remain local examples unless they
  support a reusable theorem boundary.

## Release Gate

Before calling the overhaul complete:

```bash
lake build PhysicsLogic PhysicsLogicTest
scripts/audit_definition_soundness.sh > docs/audits/definition_soundness.csv
scripts/audit_declaration_classification.sh > docs/audits/declaration_classification.csv
scripts/audit_declaration_classification.sh --summary
scripts/audit_definition_soundness.sh --summary
scripts/audit_physicslogic.sh --skip-build
git diff --check
```

Then run a human paper-reconstruction review for Witten and at least one
non-Witten paper.  The repo is not complete if the reviewer needs docstrings,
comments, note strings, or external memory to recover the argument flow.
