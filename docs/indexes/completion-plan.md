# PhysicsLogic Completion Plan

Date: 2026-05-06

This is the canonical roadmap for finishing the current overhaul.  It should be
read with `AGENTS.md`, `blueprint.md`, `docs/indexes/next-stage-plan.md`,
`docs/indexes/foundational-source-design.md`,
`docs/indexes/mission-readiness-audit.md`, `docs/indexes/paper-coverage.md`,
and `docs/indexes/physicist-quickstart.md`.

## Current State

PhysicsLogic has moved past the first cleanup phase.  The active branch no
longer has paper `sorry` bodies, wrapper classifications, raw
`PropStatementDef` declarations, arithmetic-on-definition public theorems, or
single-constructor witness shells in the generated audits.  The paper reader
harness also now requires flat inventories, typed argument ledgers, and
explicit derivation-theorem slots for active paper reconstructions.

The repo is not complete.  The priority has changed from structural polish to
content honesty.  The current artifact should be described as typed scaffolding
for paper arguments plus selected proof-bearing islands, not as a
proof-complete encoding of the active papers.  Every paper benchmark must now
separate argument shape from paper content: locally derived Lean results,
supplied parameters, source boundaries, physics assumptions, and external
mathematics must be named in the reader record.  `WittenConstraints.lean` must
stay marked as a failing reconstruction until the Lean declarations derive
Witten's index calculation itself, not merely the consequence of a supplied
`gaugeRank`.

The latest review shifts the production center of gravity.  Paper-harness
work remains necessary, but it is no longer sufficient.  The next stage must
build mechanics and statistical-mechanics foundations from the local lecture
notes recorded in `docs/indexes/foundational-source-design.md`, then refactor
paper benchmarks onto those source-aligned domain modules.

There are two completion horizons:

- Scope-corrected completion: the repository is honest and useful as a typed
  shape/scaffolding catalog for physics-paper arguments.  This requires
  documentation, content-boundary ledgers, and audit gates to prevent
  proof-content overclaims.
- Content-bearing completion: selected paper benchmarks actually compute or
  prove the paper content they advertise.  Bell/CHSH is the current exemplar;
  Weinberg-Witten is the next plausible target; Witten 1982 remains a long-term
  flagship project.

## Completion Definition

The overhaul is complete only when all of the following hold:

- `lake build PhysicsLogic PhysicsLogicTest` passes from a clean checkout.
- `scripts/audit_physicslogic.sh --skip-build` passes, including the semantic
  pattern audit.
- Generated declaration and definition audits are fresh.
- All public paper reader records have nonempty typed argument ledgers whose
  dependencies, produced claims, support ids, theorem anchors, and closed gaps
  resolve to Lean declarations or explicit source/support boundaries.
- Every active paper reader record exposes a `mainConclusionTheorem` and
  nonempty `derivationTheorems`; each derivation theorem states the benchmark
  conclusion and has visible named hypotheses and proof steps composing the
  paper argument.
- Every active paper reader record exposes nonempty `contentBoundaries` that
  distinguish derived Lean content from supplied parameters, source
  boundaries, physics assumptions, external mathematics, and
  argument-shape-only composition; supplied parameters, physics assumptions,
  and external mathematics must carry supports or gap captures.
- Documentation never treats zero Lean `axiom` declarations, zero `sorry`
  bodies, or audit-green structural checks as proof that paper computations are
  encoded.
- `WittenConstraints.readerReconstruction.status` can honestly be `passes`.
- Active paper coverage is restored or explicitly archived with soundness
  justification; deleted unsound paper experiments are not silently counted as
  coverage.
- Canonical physics examples exercise the major reusable interfaces instead of
  validating only metadata.
- Remaining support/source boundaries have stable ids, propositions, source
  locators where applicable, and replacement targets for future local proofs.

## Phase 0: Foundational Source Alignment

Purpose: make the library substrate physically faithful before promoting more
paper benchmarks.

Tasks:

- Continue the line-read source study of `/Users/xiyin/mechanics` and
  `/Users/xiyin/statmech`; the tracked study state and pending source corpus
  are recorded in `docs/indexes/foundational-source-design.md`.
- Land a minimal `ClassicalMechanics` root whose first public records follow
  the mechanics notes: configuration spaces, paths, action functionals,
  admissible variations, boundary data, Euler-Lagrange residuals, regular
  Legendre transforms, Hamiltonian systems, symplectic forms, Poisson brackets,
  and canonical transformations.
- Land the continuum and fluids records needed by Kolmogorov-style paper
  clients: material/spatial fields, balance laws, constitutive closures,
  weak forms, correlation diagnostics, and limiting residual records.
- Land a minimal `StatisticalMechanics` root whose first public records follow
  the statistical mechanics notes: algebraic states, finite density
  representations, tensor factorizations, partial-trace expectation
  identities, entropy taxonomy, coarse-graining records, finite ensemble
  calculations, thermodynamic representation records, and response forms.
- Treat unread statistical mechanics Volume II material as a blocker before
  claiming phase-transition, renormalization, critical-phenomena, topological
  matter, or nonequilibrium coverage.
- Refactor active papers to consume these domain modules instead of owning
  reusable mechanics, fluids, entropy, ensemble, or response definitions.

Acceptance:

- `docs/indexes/foundational-source-design.md` is current about which source
  notes have been read and which remain pending.
- Mechanics and statistical-mechanics roots expose typed structures with laws,
  supports, and theorem boundaries, not scalar labels or theorem-shaped
  wrappers.
- Paper coverage rows identify which source-aligned substrate each promoted
  benchmark depends on.
- No paper is promoted to content-bearing status merely because its argument
  shape ledger is nonempty.

## Phase 1: Audit And Ledger Gates

Purpose: make known bad patterns hard to reintroduce.

Tasks:

- Keep `scripts/audit_semantic_patterns.sh` as a first-class audit gate.
- Extend it so paper ledger dependencies, produced claims, support ids,
  closed-gap ids, and theorem anchors resolve structurally, not only by name
  presence.
- Enforce that every active paper reader-reconstruction record exposes a main
  conclusion theorem and derivation-theorem inventory, not only flat theorem
  lists.
- Enforce that every active paper reader-reconstruction record exposes a
  nonempty content-boundary ledger, not only a dependency ledger.
- Keep top-level documentation aligned with the scope-corrected framing:
  PhysicsLogic verifies paper-argument shape automatically, while
  paper-content faithfulness requires derived theorem content and human review.
- Enforce a lightweight derivation-theorem shape check: docstring, tactic
  block, visible non-hidden parameters where applicable, named `have` proof
  steps, and references back to reader-theorem or ledger names.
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
- Paper records fail the semantic audit if their derivation-theorem fields are
  missing or empty.
- Paper records fail the local audit if their content-boundary field is missing
  or empty.
- Paper records fail the local audit if a listed derivation theorem is not
  represented by an `argumentShape` content-boundary entry.
- Public documentation fails review if it presents source/support tokens as
  discharged proofs or presents shape-only benchmarks as proof-bearing paper
  encodings.
- A paper record marked `passes` fails the local audit if it still contains
  supplied parameters, physics assumptions, or external mathematics in its
  content-boundary ledger.
- Witten cannot be marked `passes` while the current `rankLabeledAt`,
  SU(N)-sector-count, regulator-preservation, analytic-control, or
  continuum-vacuum source boundaries remain classified as non-derived content.
- Derivation theorem records fail the semantic audit if they collapse back to a
  docstring-free or proof-step-free theorem wrapper.

## Phase 2: Witten Reconstruction To Passing

Purpose: finish the main paper benchmark.

Tasks:

- Treat the current Witten file as an argument-shape encoding until the
  SU(N) index count is genuinely constructed or explicitly replaced by a
  documented long-term content project.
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
- Prioritize the SU(N) `T^3` flat-sector count: the current
  `rankLabeledAt` route accepts `gaugeRank` and uses a constant projection to a
  classical base, so it must remain classified as supplied content rather than
  a derivation of Witten's dual-Coxeter-number computation.
- Make every Witten argument-ledger dependency point to a previous step, a
  support id, or a theorem inventory entry.
- Keep the conditional Witten main derivation theorem in sync with the typed
  ledger: its hypotheses must expose the remaining source boundaries, and its
  named `have` steps must compose the T3 boundary setup, finite paired-spectrum
  trace cancellation, SU(N) sector reduction, regulator bridge, analytic
  control, continuum-vacuum transfer, and final obstruction.
- Run a cold reader reconstruction test: a reviewer should be able to recover
  the Witten argument from Lean declarations without docstrings or prose notes.
- Use `docs/indexes/physicist-quickstart.md` as the protocol for external
  paper-shape and paper-content tests; the result must be recorded before
  mission-ready completion is claimed.

Acceptance:

- `WittenConstraints.readerReconstruction.status = passes` only after the
  cold reconstruction test succeeds.
- The content-boundary ledger for Witten no longer classifies the SU(N) sector
  count, regulator preservation, analytic control, or continuum-vacuum bridge
  as derived unless the corresponding Lean theorem actually derives it.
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
