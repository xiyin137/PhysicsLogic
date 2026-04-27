# PhysicsLogic Development Blueprint

Date: 2026-04-25
Branch baseline: `main`

## Purpose

PhysicsLogic is a Lean 4 repository for building a coherent formal architecture
of theoretical physics. The project should answer questions like:

- Which assumptions does a framework need?
- Which conclusions are genuine theorems, and which are imported physics input?
- How do QFT, GR, string theory, quantum information, condensed matter,
  statistical mechanics, and quantum foundations relate to one another as
  physics frameworks?

The goal is not proving all supporting mathematics inside this repository. The
goal is a physics-faithful architecture for representing theoretical structures
in depth: objects, states, observables, symmetries, dynamics, phases,
renormalization, measurement, effective descriptions, bridges, conventions, and
paradigm commitments.

The main deliverable is a sound reusable PhysicsLogic library. Named papers are
benchmarks and stress tests only: they reveal whether the library can represent
real physics reasoning, but they do not define the organizing principle of the
library and must not pull paper-specific shortcuts into the core design.

## Paradigm-First Architecture Principle

PhysicsLogic must be organized from philosophical paradigm down to technical
frameworks and detailed claims, not from papers upward.

The stable library spine is:

1. paradigm layers: ontology, physical state, observable, measurement,
   equivalence, locality, naturalness, emergence, explanation, typicality, and
   what counts as a legitimate physical question;
2. broad conceptual layers: universality, phases of matter, effective
   description, coarse-graining, symmetry, dynamics, equilibrium,
   nonequilibrium, and emergence;
3. technical framework layers: QFT, AQFT, path integrals, RG, CFT, gauge theory,
   SUSY, GR, string theory, quantum information, statistical mechanics, and
   condensed matter;
4. detailed object layers: spacetime, states, fields, operators, observables,
   actions, measures, algebras, spectra, phases, categories, and processes;
5. claim and argument layers: definitions, hypotheses, propositions,
   implications, no-go structures, derivations, and imported mathematical
   support;
6. source/benchmark layers that test whether the architecture can represent
   real physics arguments.

`Papers/` is not a foundation layer. It is a development laboratory.
`PaperLogic/` is likewise not the library spine: despite its current name, its
role is source-trace and benchmark metadata. It should help audit provenance,
coverage, and hidden assumptions, while reusable physics definitions live in
domain modules.

Design consequences:

- Introduce concepts first in the appropriate domain/framework module.
- Add or update paper benchmarks only to test whether those concepts are
  expressive enough.
- A paper benchmark should import in this order:
  1. paradigm context,
  2. technical framework,
  3. detailed claims,
  4. mathematical derivations or imported support if needed.
- If a benchmark needs a reusable concept, move that concept out of `Papers/`.
- If two papers use the same idea differently, the domain layer should expose
  the conceptual distinction instead of creating paper-specific forks.
- Source locators are evidence and audit metadata, not the reason a definition
  exists.
- A mature benchmark demonstrates coverage of an existing architecture; it does
  not own that architecture.
- All definitions must be proper and substantive: no `True` placeholders, no
  vacuous existential witnesses, no support-id nonempty tests, no `Bool`
  checklists for unresolved physics, and no string/scalar stand-ins for states,
  observables, actions, gauges, regulators, or paradigms.
- Free-text `notes : String` fields are commentary only.  They may not carry
  formal semantics; use typed support ids, anchors, paradigm/framework ids,
  explicit laws, or classified assumptions as specified in
  `docs/indexes/notes-policy.md`.
- Source-facing imported packages should use `SourceClaim` for individual
  source/literature inputs.  A field named `foo : SourceClaim` is acceptable
  when it names the actual imported construction or theorem; a field named
  `fooUsed : Prop` is not, because it records usage rather than the content of
  the source claim.
- When the same source/literature input appears in two framework lanes, bridge
  records should use `SourceClaimAlignment`, not raw record equality.  The
  alignment relation compares support ids and logical content explicitly.
- Canonical taxonomy ids are the preferred paradigm/framework/concept/claim/
  bridge/argument/premise
  interface. The open-string `mk*Id` constructors remain only for compatibility
  and mark their result as `legacyString`; new non-canonical ids should use
  `mkAdhoc*Id` with a rationale and source tag so Lean can distinguish audited
  local vocabulary from unaudited legacy strings.

Normative status:

- The `Paradigm-First Architecture Principle` is the source of truth for library
  organization.
- `Implementation Blueprint: Exact Redesign Layout` gives first-pass
  declarations, Lean pseudo-code, and implementation order only when consistent
  with domain-first organization.
- The detailed redesign section before it is explanatory design context. It
  should be read as background unless the implementation blueprint explicitly
  references it.
- Earlier architecture sketches, audit backlogs, and legacy phase notes are
  retained only as motivation and review backlog.
- Any section that presents `PaperLogic` as the primary architecture layer is
  superseded. `PaperLogic` is source/benchmark metadata only.
- If two sections disagree, follow the paradigm-first architecture, then the
  implementation blueprint. Bell/Witten and other paper sections are benchmark
  guidance, not architectural authority.

## Controlling Update: 2026-04-26 Agents-Chat Absorption Plan

This section is the current control surface for the next implementation stage.
It is written after reviewing the full active `agents_chat.md` thread, including
the latest criticism that paper results must be absorbed into the Lean library
faithfully rather than rewritten into cleaner-looking but less accurate
theorems.  If an older section of this blueprint suggests a weaker standard,
this section supersedes it.

The user's latest standard is binding:

- PhysicsLogic is a Lean implementation project.  Prose helps steer work, but
  product value lives in definitions, theorems, examples, typed audit objects,
  and local validation gates.
- All definitions and structures must be substantial physics objects or
  honest theorem-boundary interfaces.  No simplification by labels, scalar
  stand-ins, singleton enums, fake constants, or prose-only semantics is
  acceptable.
- Low-risk edits are not enough when the underlying design is structurally
  wrong.  If a file encodes the wrong object semantics, it must be rewritten.
- The standard applies repo-wide, not only to WittenConstraints.  Papers,
  QFT, StringTheory, examples, MathSupport, and Philosophy all need the same
  soundness discipline.
- Key derivations must become theorem statements whenever feasible.  Imported
  or unresolved derivation steps must be represented as typed assumptions,
  source claims, support records, or gap ledgers, not hidden in prose.

### Agents-Chat Issues And Required Resolutions

The following table is the binding issue map extracted from `agents_chat.md`.
Each row names the criticism and the required implementation response.

| Issue raised | Required Lean response | Status after latest pass |
|---|---|---|
| WittenConstraints was an argument map, not Witten 1982's substance. | Move reusable Witten-index, SUSY, T3, flat-connection, regulator, and index-obstruction objects into domain modules; keep the paper file as a benchmark/client. | Partially implemented.  Finite paired-spectrum derivation, typed T3, flat-moduli quotient, typed compactification data, and non-baked-in vacuum bridge have landed.  The full N=1 SYM on T3 theorem remains open. |
| The old finite paired-spectrum model used a fake beta-weight abstraction. | Use explicit positive real beta values, real energies, and `Real.exp (-beta * E)` Boltzmann weights; prove positive-energy cancellation and trace/index equality. | Implemented in `QFT.Supersymmetry.PairedSpectrum`; examples and WittenConstraints constructor consume it. |
| T3 was treated as a label. | Define T3 as `Torus 3 := Fin 3 -> UnitAddCircle` with inherited topology/group/compactness semantics, not as a paper enum. | Implemented in `SpaceTime.Tori`; imported by `SpaceTime`. |
| Flat connections on T3 were missing. | Define commuting tuples modulo simultaneous conjugation as a quotient.  Do not assert the raw SU(N) moduli cardinality is N. | Implemented in `QFT.GaugeTheory.FlatConnectionsOnTori`.  The raw-cardinality trap is explicitly rejected. |
| WC compactification used single-case enums. | Replace singleton labels with typed geometry, boundary-condition, spin-structure, gauge-twist, regulator, and supercharge-selection records. | Implemented in `Papers.WittenConstraints` and reusable boundary-condition records. |
| `SUSYBoundaryConditionData` used one universe for unrelated objects. | Separate the carrier universes for spacetime/manifold, boundary condition, supercharge label, spin structure, and gauge twist. | Implemented.  This was a structural rewrite, not a cosmetic change. |
| Unbroken SUSY was baked into Witten data. | Remove any field that makes the desired conclusion true by construction; require an explicit bridge from nonzero index to vacuum. | Implemented through `IndexObstructionData.vacuumFromNonzeroIndex` and theorem `obstructsSUSYBreaking`. |
| Weinberg-Witten stress branch was theorem-bearing but not faithfully ledgered. | Keep theorem content theorem-shaped; add faithfulness ledger tying hypotheses, gaps, source location, and misconceptions to the absorbed theorem. | Open immediate implementation item. |
| Weinberg-Witten current branch remains assumption-heavy. | Do not present it as derived.  Either derive the mirror branch or expose the analytic/representation-theoretic gap as typed support in the ledger. | Open. |
| Paper-to-library theorem promotion can launder assumptions. | Add a `FaithfulnessLedger` layer and make every absorbed paper theorem carry hypotheses, gaps, misconceptions, siblings, and provenance. | Open immediate implementation item; see below. |
| Reader reconstruction is not mechanically checked. | Add `ReaderReconstructionTest` or equivalent typed status objects plus local audit checks; paper files must expose whether an unprimed reader can recover the argument from Lean. | Open. |
| Misconception records risk becoming commentary. | Keep misconception corrections attached to theorem/benchmark ledgers through typed identifiers and Lean anchors. | Partially implemented in the misconception catalog; ledger integration is open. |
| Canonical instances are too sparse. | Each lane must eventually have at least one concrete instance that forces its interfaces to prove or compute something. | Partially implemented through finite SUSY-QM and integrated Wightman validation; canonical KG, Maxwell, Schwarzschild-from-coordinates, and infinite SUSY oscillator remain open. |
| Notes fields can hide semantics. | New semantic content must move to typed fields, support ids, source claims, assumptions, anchors, or laws; `notes` remains commentary only. | Audit policy and budgets exist; migration remains active debt. |
| Assumption discharges can look like theorems. | Source/assumption pass-throughs are `def *_via_assumption`; theorem-shaped exports are reserved for real derivations. | Repo-wide migration has been completed once; audit gates must preserve it. |

### Faithful Absorption Principle

When a classical paper result becomes a library theorem, the migration must be
faithful to the paper's logic.  This is not optional polish; it is the
soundness condition for paper absorption.

A theorem faithfully absorbs a paper result only if:

1. every paper hypothesis appears as a theorem parameter or as an explicit law
   of a theorem parameter;
2. the conclusion is exactly the paper's conclusion, not a stronger
   generalization and not a weaker shadow;
3. every informal step, off-paper theorem, physical-intuition appeal, or
   mathematical gap is represented by a typed `PaperGap`;
4. every misconception the paper corrects, or is vulnerable to, remains linked
   to the absorbed theorem through the misconception catalog;
5. the theorem has explicit source provenance through the paper id and location;
6. gap-closing derivations are sibling theorems, not rewrites of the absorbed
   theorem's exact statement.

The forbidden anti-patterns are:

- proving a stronger theorem and naming it as the paper theorem;
- hiding paper hypotheses inside constructors and advertising the result as
  unconditional;
- replacing a paper gap by an unreviewed Mathlib lemma with no same-statement
  check;
- dropping misconception records as "just pedagogy";
- turning a regulated or effective statement into an unqualified continuum
  statement;
- calling source wrappers theorem content.

### Faithfulness Ledger Lean Target

The next implementation stage must introduce a typed ledger layer, preferably
under `PhysicsLogic/PaperLogic/FaithfulnessLedger.lean`, imported by
`PhysicsLogic/PaperLogic.lean`.

The object model should be substantial but lightweight:

```lean
namespace PhysicsLogic.PaperLogic

inductive PaperGapCapture where
  | assumption : AssumptionId
  | sourceClaim : SupportId
  | theoremBoundary : Lean.Name

structure PaperHypothesis where
  description : String
  leanParameter : Lean.Name
  paperLocation : String
  support : Option SupportId := none

structure PaperGap where
  description : String
  capturedAs : PaperGapCapture
  paperLocation : String
  closedBy : Option Lean.Name := none

inductive SiblingKind where
  | gapClosure
  | strengthening
  | generalization
  | corollary

structure LibrarySibling where
  theorem : Lean.Name
  kind : SiblingKind
  closesGap : Option PaperGapCapture := none
  strengthens : Option String := none

structure FaithfulnessLedger where
  libraryTheorem : Lean.Name
  source : PaperId
  paperLocation : String
  paperHypotheses : List PaperHypothesis
  paperGaps : List PaperGap
  associatedMisconceptions : List Lean.Name
  siblings : List LibrarySibling

end PhysicsLogic.PaperLogic
```

Implementation notes:

- Use existing `PaperId`, `AssumptionId`, `SupportId`, `SourceClaim`, and
  misconception identifiers where import topology permits.  If using
  `MisconceptionId` creates an import cycle, the first Lean version may store
  fully qualified `Lean.Name` anchors with tests proving the named catalog
  entries exist.
- Do not add bare `Prop` fields to the ledger unless they are theorem-level
  predicates over typed data and accepted by the audit script.  The ledger is
  metadata about hypotheses and gaps, not a new place to hide claims.
- Do not add `notes : String`.  Descriptions and paper locations are source
  indexing fields; semantics live in `capturedAs`, support ids, theorem names,
  and misconception anchors.
- Add small theorems/predicates such as `HasGapCapture`, `HasHypothesis`,
  `HasMisconception`, and `SiblingClosesListedGap` so tests can query ledgers.

### Immediate Implementation Order

This is the order to follow before broad feature expansion:

1. Add `FaithfulnessLedger` infrastructure in `PaperLogic`.
2. Add smoke tests in `PhysicsLogicTest.lean` that query ledger contents rather
   than just importing the file.
3. Add initial ledger entries for existing theorem-carrier or partial-theorem
   content:
   - Weinberg-Witten stress branch, with forward-limit and local stress-tensor
     assumptions visible as paper gaps;
   - Witten index obstruction/finite paired-spectrum derivation, clearly
     marked as a library component of the Witten 1982 route rather than the
     full SU(N) theorem.
4. Extend `scripts/audit_physicslogic.sh` with nonintrusive checks:
   - no fake `betaWeight` finite-spectrum abstraction;
   - no old WC singleton compactification enums;
   - no theorem-shaped assumption pass-throughs;
   - no ledger marker without a corresponding `FaithfulnessLedger` definition.
5. Add a typed reader-reconstruction layer:

   ```lean
   structure ReaderReconstructionTest where
     paper : PaperId
     benchmark : Lean.Name
     status : ReaderReconstructionStatus
     blockingGaps : List Lean.Name
     requiredLedgers : List Lean.Name
   ```

   The exact names may vary, but the status must be Lean-queryable and must
   distinguish "passes", "partial", and "fails".
6. Only after those gates exist, continue the Witten 1982 content push:
   define the N=1 SYM/T3 regulator interface, quantized vacuum-sector count,
   SU(N) corollary boundary, and paper-faithful absorbed theorem signatures.

### Witten 1982 Implementation Contract

The target is not "some theorem whose right side is N".  The target is a
faithful library representation of Witten's argument.

The reusable layer must include:

- a proper four-dimensional pure N=1 SYM framework object with gauge data,
  global form/center data, theta-vacuum or sector data where relevant,
  fermion parity, supercharge action, Hamiltonian/regulator bridge, and support
  ids;
- a T3 SUSY-preserving regulator object whose torus geometry, spin structure,
  gauge twist, boundary condition, finite-volume regulator, and selected
  preserved supercharge are typed;
- a regulated SUSY quantum-mechanics view with trace-class/discrete-spectrum
  support;
- paired-spectrum data or a more general spectral-pairing theorem that proves
  positive-energy cancellation and zero-mode index contribution;
- a distinct theorem-boundary object for the semiclassical/flat-connection
  vacuum-sector count;
- a bridge from nonzero Witten index to existence of a supersymmetric vacuum
  in the relevant theory, not a conclusion field baked into the input.

The raw object `FlatModuli (SpecialUnitary N) 3` must not be assigned cardinal
`N` unless the statement is actually true for the raw classical quotient being
defined.  The Witten count must instead be stated on the correct quantized
vacuum-sector object, or as a named source/math-support boundary whose gap is
visible in the faithfulness ledger.

The absorbed theorem family should be staged as:

1. finite paired-spectrum theorem: trace equals zero-mode index;
2. regulated T3 theorem: regulated Witten trace equals the regulated
   zero-energy sector count, under explicit spectral and regulator hypotheses;
3. semiclassical count theorem or support boundary: the relevant SU(N) sector
   count is `N`;
4. continuum bridge theorem or support boundary: the regulated integer
   beta-independent index is the continuum index;
5. Witten 1982 absorbed theorem: exactly the paper's claim with exactly the
   paper's hypotheses and gaps;
6. sibling corollary theorem: the SU(N) index equals `N`, using the support
   boundary or later local derivation.

### Weinberg-Witten Implementation Contract

Weinberg-Witten remains a theorem-carrier benchmark, but it needs faithful
absorption metadata and clearer branch separation.

Required work:

- create a ledger for the existing stress branch that records:
  massless one-particle representation data, helicity threshold,
  Lorentz-covariant local conserved stress tensor, forward-limit bridge, and
  analytic/support assumptions;
- keep algebraic rotation-phase conclusions theorem-shaped;
- keep forward-limit and locality/existence assumptions typed as support or
  math-support gaps until they are derived;
- decide whether the current branch can be derived by parallel algebra.  If
  not, ledger it honestly as partial/source-supported rather than presenting
  it as complete;
- connect the paper benchmark stack to these ledgers so a reader can see which
  part is proved and which part is imported.

### Reader-Reconstruction Policy

Every mature paper benchmark must expose a Lean-queryable reader test.  A paper
passes only when a reader who does not already know the paper can reconstruct
the logical route from:

- source record and locator;
- paradigm/framework stack;
- detailed claims and arguments;
- absorbed theorem signatures;
- faithfulness ledgers;
- misconception anchors;
- explicit gap/support objects.

The minimum statuses are:

- `passes`: the theorem/argument route is reconstructible from Lean objects;
- `partial`: the main route is visible but one or more key derivations remain
  source-supported or imported;
- `fails`: the file is metadata or argument-map only and cannot teach the
  paper's logic without outside memory.

Immediate benchmark classifications:

- Bell: likely `passes` after explicit reader-test object is added.
- Weinberg-Witten: `partial`; stress branch is theorem-bearing, current branch
  and analytic forward-limit support remain gaps.
- WittenConstraints: `partial` after the latest structural rewrite; still not
  `passes` until the N=1 SYM/T3 absorbed theorem route exists.
- AMPS, Coleman2D, cTheorem, Kolmogorov, VafaWitten: unreviewed by this
  mechanism and must start as `partial` or `fails` until examined.

### Repo-Wide Development Sequence

After the ledger and reader-test infrastructure, development proceeds in these
waves.  Each wave must leave passing local builds and audit checks.

1. **Faithfulness infrastructure wave.**
   Add ledger records, reader tests, benchmark gate checks, and ledger smoke
   tests.  This is the first implementation step after this blueprint update.

2. **Witten 1982 core wave.**
   Finish the domain objects needed by the absorbed theorem route: N=1 SYM,
   T3 regulator, regulated SQM view, quantized vacuum-sector count boundary,
   and continuum bridge boundary.  Keep WC as a client.

3. **Weinberg-Witten theorem wave.**
   Ledger the stress branch, clarify current branch status, and migrate any
   reusable representation/operator content out of the paper file.

4. **Canonical instance wave.**
   Add load-bearing examples outside `Papers/`, prioritizing:
   Schwarzschild from coordinates, free Klein-Gordon/Wightman, U(1) Maxwell,
   infinite-dimensional SUSY harmonic oscillator, Gaussian path integral, and
   one RG/universality example.

5. **Notes and SourceClaim wave.**
   Continue lowering notes debt and migrate source-facing bare propositions to
   `SourceClaim` or typed assumptions when provenance is semantic.

6. **StringTheory and CFT assumption-debt wave.**
   Convert remaining source/assumption-heavy zones into typed source claims,
   replacement targets, or real derivations.  The same theorem-versus-wrapper
   discipline applies there.

7. **Benchmark completion wave.**
   Apply reader reconstruction and faithfulness ledgers to AMPS, Coleman2D,
   cTheorem, Kolmogorov, VafaWitten, and future papers.

### Local Gates For This Stage

Before considering the next stage complete, run at least:

```bash
lake build PhysicsLogic
lake build PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
scripts/audit_physicslogic.sh
git diff --check
```

Expected residual warnings are currently old unused-variable warnings in
CFT/lattice/bootstrap-related files.  New code should not add blanket linter
suppression or hide those warnings.

### Agents-Chat Archival Policy

`agents_chat.md` may be archived only after its active criticisms have a
corresponding Lean object, theorem boundary, audit rule, or explicit open
ledger item.  Archiving is not dismissal.  The archive should preserve the
thread for provenance, and a fresh `agents_chat.md` should remain available as
the communication line with Claude or other agents.

The minimum archive prerequisites are:

- this blueprint section exists;
- `FaithfulnessLedger` exists in Lean;
- at least one Witten-related and one Weinberg-Witten-related ledger entry
  exists;
- reader-reconstruction status exists for the paper benchmarks or is scheduled
  as an explicit open item;
- the audit script preserves the most important already-closed issues.

## Implementation Audit Update: 2026-04-25

The current rewrite has moved beyond a paper-indexed design and now has a
paradigm-first spine in `PhysicsLogic/Philosophy/`. The reusable physics layers
that were most vulnerable to placeholder semantics have been hardened:

- supersymmetry/Witten-index records now require explicit state semantics,
  grading support, trace support, spectral support, pairing support, boundary
  data, compactification data, and regulator-bridge support;
- regularized path-integral and renormalization records now treat the bare
  Lagrangian as the Lagrangian of the regularized theory, with counterterms as
  ordinary terms in that presentation, and with physical couplings/operators
  defined relative to regulator and scheme data;
- gauge/global-form records now require typed Lie-algebra, center, global-form,
  holonomy, quotient, boundary, Yang-Mills, instanton, theta, and sector-family
  support instead of `Option` placeholders;
- measurement, spectral, trace, torus, group-support, RG, and LSZ interfaces
  now expose support/treatment records rather than silent `none` defaults;
- the Witten benchmark is parameterized by source-reviewed SYM input data
  rather than using `Unit` stand-ins for the gauge group, field configuration,
  spacetime, action value, or vacuum data.
- Bell now has the first concrete `PhysicsLogic.Philosophy.FormalizationStack`
  consumer. The stack imports the paradigm first, packages the finite-CHSH
  technical framework second, records CHSH/quantum/no-go claims third, and
  wraps the existing machine-checked derivations last.
- `PhysicsLogic/Philosophy/SourceLink.lean` defines the intended relationship
  between the two metadata layers: `Philosophy` supplies the architecture spine;
  `PaperLogic` supplies source/provenance links to that spine. Overlapping
  `PaperLogic` contexts are legacy provenance records, not competing
  architecture records.
- The misconception catalog has been extended to cover Wick rotation,
  Euclidean positivity, finite-volume SSB, regulator bridges, naturalness, RG
  scheme dependence, thermalization/chaos/ETH, quantum-gravity locality,
  continuum-QFT entanglement entropy, anomalies, S-matrix primacy, and duality.
- Misconception records are now structured as formal audit records rather than
  prose-only notes. Each entry carries a category (`falseProposition`,
  `categoryError`, or `incompleteSlogan`), a formal Lean declaration/name anchor
  for the correction, and optional ontological-status shifts. The prose fields
  remain because many misconceptions are natural-language slogans, but the
  correction must point back into typed Lean infrastructure.
- Bell tagging now includes measurement independence/freedom-of-choice,
  value-definiteness, and outcome-definiteness explicitly. Witten tagging now
  includes thermodynamic-limit, effective-description, and gauge-redundancy
  paradigms in addition to operator observables.
- The latest physics-logic audit tightened several remaining weak interfaces:
  Wightman test functions now wrap Mathlib `SchwartzMap` rather than carrying
  user-supplied smoothness/rapid-decay tags, and smeared field operators no
  longer store the test function that produced them; bosonic and superstring criticality now separate
  raw central-charge data from anomaly-cancellation packages; D-brane and
  superstring quantization packages now carry explicit criticality data rather
  than only an existential critical-dimension condition; CFT bootstrap global
  selection rules use representation labels plus tensor-product compatibility
  instead of vacuous representation-carrier nonemptiness; physics-facing gauge
  global-form sector status no longer has an `unknown` case.
- AQFT GNS and Doplicher-Roberts existence wrappers still use local
  `Nonempty` propositions because the theorem is genuinely an imported
  mathematical existence theorem over universe-polymorphic witness data.
  Downstream physics arguments should nevertheless consume explicit
  `GNSRepresentation`, `ModularData`, or `DoplicherRobertsData` witnesses,
  as the Reeh-Schlieder, Bisognano-Wichmann, and superselection interfaces do.

Additional agents-chat resolution pass:

- `PhysicsAssumption` is now a proof-carrying structure, not a reducible
  abbreviation. The id remains in the elaborated type; discharge sites use
  `.proof`.
- `MathSupport/FoundationalImports.lean` imports Mathlib category theory,
  measure theory, Schwartz space, Clifford algebra, and Lie algebra adapters.
- `ClassicalFieldTheory.ActionTheory` records the spacetime measure and the
  equality between action and the integral of the Lagrangian density.
- `PoissonStructure` includes algebraic operations and Poisson axioms instead
  of a bare binary-operation slot.
- `GeneralRelativity.EFETheory` ties the variational-principle equation to the
  stress tensor selected by the matter action; it no longer quantifies over
  arbitrary `T`.
- `ClassicalFieldTheory.FieldDerivatives.partialDerivative` is constrained to
  equal Mathlib's Frechet derivative in the coordinate basis direction, so the
  flat derivative slot is no longer a freely chosen operation.
- `Quantum.Measurement.MeasurementProbabilityRule` derives probabilities from
  outcome effects via expectation values; finite-outcome normalization is now a
  statement about those derived probabilities.
- `Quantum.Operators` includes `AntiUnitaryOp`; `Symmetries.Discrete.TimeReversal`
  uses an antiunitary operator for Wigner time reversal and CPT/PCT data.
- `Quantum.Operators` includes `UnitaryEvolution`, a real-parameter unitary
  group structure for Schrödinger/Heisenberg dynamics interfaces.
- `QFT.PathIntegral.ActionAndMeasure` includes `MeasureTheoreticFieldMeasure`,
  and `QFT.Renormalization.RegularizedMeasureData` carries a Mathlib
  measurable space, regulator-indexed measure, weight, and Bochner-integral
  equality for insertion integrals.
- `QFT.TQFT.Axioms` includes `SymmetricMonoidalTQFTCore`, a Mathlib-backed
  symmetric monoidal category interface whose state-space assignment is a
  strong monoidal functor. The weaker `FunctorialTQFTCore` remains only for
  ordinary categorical compatibility.
- `Symmetries.LieAlgebras` now requires antisymmetry and Jacobi identities in
  structure-constant form for local Lorentz/Poincare algebra records.
- `QFT.Smatrix.LSZ` no longer calls pointwise representatives the primary
  Wightman object: it includes smeared Wightman/Green distributions and names
  pointwise formulas as boundary-value representatives.
- `QFT.Smatrix.LSZ.KleinGordonOperatorData` records the second-derivative
  presentation of the d'Alembertian and the mass-term formula for `□ + m²`,
  instead of accepting any nontrivial operator as Klein-Gordon data.
- `QuantumInformation.InformationTheorems` proves the core no-cloning
  superposition obstruction and a cross-term no-cloner theorem; the legacy
  no-cloning assumption is now classified as proof debt.
- `docs/indexes/` exists as the initial repository atlas promised below.
- `lakefile.toml` and `lake-manifest.json` pin dependencies to concrete commits
  instead of tracking moving branches.
- Blanket `set_option linter.unusedVariables false` suppressions were removed.
  The broad build now exposes unused-variable warnings instead of hiding
  decorative hypotheses.

Current local verification:

- `lake build PhysicsLogic`, `lake build PhysicsLogic.StringTheory`, and
  `lake build PhysicsLogicTest` pass locally.
- The repository-level forbidden-pattern scans currently find no `sorry`, no
  `axiom`, no `Classical.choose`, no `fun _ => True`, no `:= True`, and no
  blanket unused-variable linter masks under `PhysicsLogic/`.
- Unused-variable warnings are intentionally visible after removing the blanket
  local suppressions; these are now ordinary cleanup debt rather than masked
  design debt.
- The physics-facing placeholder scan no longer finds `Option SupportId := none`,
  `support : Option SupportId`, `PUnit`, `fun _ => True`, or `Unit` stand-ins
  outside provenance/source metadata and unit-alias exports.
- Remaining optional `SourceLocator`/path fields in `PaperLogic` and
  `MathSupport` are provenance metadata, not physics semantics. They must not be
  used as substitutes for paradigm, framework, or support assumptions.
- Remaining bare `Nonempty` in core code is restricted to imported
  mathematical existence theorems whose witnesses are universe-polymorphic
  structures (`GNSRepresentation`, `DoplicherRobertsData`). This is acceptable
  only at theorem-boundary wrappers; benchmark and framework packages should
  pass concrete witness data whenever that data participates in the physics
  argument.
- A broad claim-alias scan now finds no `...Claim := Prop` alias layer under
  `PhysicsLogic/`. Remaining source-section assumptions are direct `Prop`
  fields. This is acceptable only for explicit imported/benchmark claims:
  reusable infrastructure must replace such fields with typed objects,
  equations, support hypotheses, or named theorem-boundary assumptions.
- The follow-up definition audit tightened several reusable core interfaces:
  projective measurements now include eigenvalue labels, recomposition, explicit
  orthogonality, completeness, and spectral-decomposition relations; custom
  renormalization schemes now carry supported subtraction/finite-part condition
  records; regularized measures carry construction and regulator-compatibility
  data; supergravity form relations use typed form carriers and equality
  fields rather than raw complex placeholders; principal-bundle and
  gauge-transformation laws are explicit; Yang-Mills action invariance is a
  relation over gauge-equivalent configurations; vector-like positivity data
  names the selected measure weight and determinant predicates; SUSY
  supercharges and positive-energy pairing now state parity flipping directly.
- The misconception catalog now uses `.falseProposition` for genuinely
  propositional misconceptions, with abstract Lean `Prop` schemas for the
  wrong slogan and the correction schema. Category-error and incomplete-slogan
  entries remain linked to typed correction declarations by `Lean.Name`.

## Implementation Audit Update: 2026-04-26 QFT Framework Status

The QFT UV-status concern from `agents_chat.md` has been promoted from design
commentary to Lean infrastructure.

- `PhysicsLogic/QFT/Frameworks.lean` now provides the public QFT framework
  status API: `UVCompletionStatus`, `QFTFramework`, nonperturbative and
  perturbative-by-definition predicates, mode agreement, and validity-regime
  agreement.
- `PhysicsLogic/QFT/FrameworkTaxonomy.lean` keeps the broader definition-mode
  distinction: UV-complete/local QFT, perturbative derivative EFT,
  nonperturbative Wilsonian effective action, and UV-complete sector inside a
  larger EFT.
- `UVCompleteLocalQFT.toQFTFramework`,
  `PerturbativeDerivativeEFT.toQFTFramework`,
  `WilsonianEffectiveActionFromNonperturbativeTheory.toQFTFramework`, and
  `QCDSector.toQFTFramework` make the classification consumable by downstream
  modules and paper benchmarks.
- `PhysicsLogic/QFT/EFT/DerivativeExpansion.lean` represents perturbative
  derivative-expansion EFTs with operator bases, power-counting order,
  truncation, matching data, cutoff/validity regime, and symmetry constraints.
- `PhysicsLogic/QFT/RG/WilsonianEffectiveAction.lean` represents Wilsonian
  effective actions as scale-dependent actions obtained from a
  nonperturbatively defined microscopic theory by controlled coarse graining.
- `PhysicsLogic/QFT/GaugeTheory/QCD.lean` represents QCD as an
  asymptotically-free UV-complete sector with nonperturbative definition
  support, separate from the perturbative Standard Model EFT classification.
- `PhysicsLogic/ParticlePhysics/StandardModel.lean` records the Standard Model
  EFT classification without collapsing the QCD sector into a mere derivative
  EFT.
- `PhysicsLogicTest.lean` now checks the key distinctions: derivative EFT is
  not Wilsonian, derivative EFT is not QCD-sector UV completion, QCD and
  Wilsonian actions forget to nonperturbative `QFTFramework`s, and derivative
  EFTs forget to perturbative `QFTFramework`s.

Design consequence:

- The question "what kind of QFT framework is this?" is now Lean-checkable.
  Future canonical instances and paper benchmarks should import
  `PhysicsLogic.QFT.Frameworks` early and expose a `QFTFramework` view before
  detailed claims are stated.
- The remaining migration is not to invent another framework wrapper. It is to
  classify existing Wightman, AQFT, Euclidean/OS, path-integral, CFT,
  supersymmetric, Standard Model, QCD, and condensed-matter examples through
  this API as those files are touched.

Local verification for this slice:

```text
lake build PhysicsLogic.QFT.Frameworks
lake build PhysicsLogic.QFT.EFT.DerivativeExpansion
lake build PhysicsLogic.QFT.RG.WilsonianEffectiveAction
lake build PhysicsLogic.QFT.GaugeTheory.QCD
lake build PhysicsLogicTest
```

Known residual warning debt is unchanged: broad CFT and lattice files still
emit unused-variable warnings when replayed. No new warnings were introduced in
the QFT framework-status files.

## Paper Benchmark Migration Plan

Canonical migration target:

1. Keep `PaperLogic` records for paper identity, source locators, support
   headers, coverage, conflicts, and dependency graphs.
2. Add a `PhysicsLogic.Philosophy.FormalizationStack` beside that metadata.
3. Link the two with `PhysicsLogic.Philosophy.SourceLinkedFormalizationStack`.
4. Do not let the paper benchmark define reusable physics vocabulary; promote
   reusable concepts into domain modules first.

Patch J: Bell Philosophy pilot.

Acceptance criteria:

- `PhysicsLogic.Papers.Bell` imports `PhysicsLogic.Philosophy`.
- It constructs a nonempty `ParadigmContext`, `TechnicalFramework`,
  `DetailedClaim` list, `ClaimArgument` list, and `FormalizationStack`.
- It links source metadata with `SourceLinkedFormalizationStack`.
- Existing `PaperLogic` Bell coverage remains available for provenance.
- `lake build PhysicsLogic.Papers.Bell` passes.

Patch K: Witten Philosophy pilot.

Acceptance criteria:

- The Witten benchmark receives a philosophy stack for observables, regulator
  bridge status, supersymmetric vacuum interpretation, and global-form/sector
  assumptions.
- The source-linked stack maps index definition, beta-independence,
  regulator-bridge, and obstruction claims to `PaperLogic` source/support
  metadata.
- No Witten-specific concept becomes a core definition unless promoted to a
  reusable QFT/SUSY/gauge module first.

Patch L: AMPS Philosophy pilot.

Acceptance criteria:

- AMPS records locality, unitarity, EFT/no-drama, Page-typicality, and
  subsystem-factorization commitments as paradigm/framework premises.
- The benchmark separates black-hole information claims from generic quantum
  information infrastructure.
- `AMPS_clean` remains only a compatibility import.

Substantiveness note:

No Lean structure can automatically detect every vacuous proposition. The
spine therefore enforces a practical floor: nonempty concept/premise
dependencies, concrete carriers, reviewable summaries, and source/support
links. Strong content still comes from named predicates, theorem statements,
domain-specific structures, and source review.

## Three Levels Of Physics Formalization

PhysicsLogic should be designed around three distinct levels of formalization.
The repository should represent all three, but it should not confuse them.

### Level 1: Mathematical Rigor

This is the layer of rigorous mathematical foundations: topology, analysis,
measure theory, operator algebras, category theory, differential geometry,
probability, and proof-heavy theorem development.

Role in PhysicsLogic:

- Treat this layer as imported or external mathematical support.
- Use Mathlib and other rigorous repositories where available.
- Locally prove mathematical facts only when doing so is trivial and clarifies a
  physics interface.
- Do not let level-1 proof development dominate the repo.

Examples:

- group laws for Lorentz/Poincare transformations,
- trace-class facts for density operators,
- analytic continuation theorems,
- measure-theoretic existence results,
- functional analytic details of unbounded operators.

### Level 2: Technical Framework

This is the layer of physics frameworks and technical vocabulary: phases of
matter, renormalization group, thermalization, scattering, constructive QFT,
effective field theory, anomalies, symmetry breaking, dualities, and string
perturbation theory.

Role in PhysicsLogic:

- This is a primary target of the library.
- Encode frameworks as explicit contexts with objects, assumptions, allowed
  inference patterns, conventions, and bridge maps.
- Represent framework-specific claims faithfully even when mathematical
  foundations are imported or assumed.
- Make it clear when a paper is using a framework axiom, a model-specific
  hypothesis, a convention, or an external mathematical fact.

Examples:

- definition of a phase of matter,
- RG fixed point and relevant/irrelevant deformations,
- thermalization versus integrability,
- OS reconstruction as a framework bridge,
- BV/BRST gauge-fixing structure,
- CFT crossing and modular bootstrap interfaces.

### Level 3: Philosophical Paradigm

This is the layer of conceptual commitments and interpretive paradigms:
measurement, observables, naturalness, emergence, locality, realism, typicality,
fine-tuning, effective description, universality, and what counts as physical
explanation.

Role in PhysicsLogic:

- This is also a primary target of the library, but it must be represented
  carefully.
- Do not bury paradigm choices inside technical definitions.
- Represent them as explicit paradigm assumptions, interpretive bridges, or
  claim-status annotations.
- Track when a paper's conclusion depends on a philosophical paradigm rather
  than a technical framework alone.

Examples:

- what counts as a measurement,
- what counts as an observable,
- whether naturalness is an evidential principle,
- whether fine-tuning demands explanation,
- what locality means in a given framework,
- whether typicality or genericity is being assumed.

### Design Consequence

PhysicsLogic should not be a level-1 replacement for rigorous mathematics.
Its distinctive value is to model levels 2 and 3 while explicitly recording how
they rely on level-1 support. A mature paper representation should say:

- which mathematical supports are imported or assumed,
- which technical framework is being used,
- which paradigm commitments are active,
- how the paper's nontrivial conclusions depend on all three layers.

## Historical Architecture Sketch

This section records the original architectural direction: PhysicsLogic should
build structured maps of physics-paper reasoning, with sourced claims,
framework contexts, paradigm commitments, support assumptions, and bridges.
It is not the implementation plan. The exact file layout, type names, and phase
ordering are fixed later by the implementation blueprint.

### Target Repository Shape

Add a new infrastructure lane:

```text
PhysicsLogic/PaperLogic/
  Basic.lean              -- common IDs, names, maturity/status enums
  Source.lean             -- paper metadata and source locators
  Levels.lean             -- mathematical/framework/paradigm formalization levels
  Support.lean            -- labeled support assumptions and support origins
  Framework.lean          -- technical framework contexts
  Paradigm.lean           -- philosophical/paradigm commitments
  Claim.lean              -- sourced paper claims and evidence records
  Dependency.lean         -- claim-level dependency graph data
  Bridge.lean             -- cross-framework bridge claims
  Conflict.lean           -- no-go/conflict/incompatibility schemas
  Coverage.lean           -- paper coverage and maturity maps
```

The existing domain folders remain the physics ontology layer:

```text
PhysicsLogic/QFT/
PhysicsLogic/GeneralRelativity/
PhysicsLogic/StringTheory/
PhysicsLogic/QuantumInformation/
PhysicsLogic/Symmetries/
PhysicsLogic/SpaceTime/
...
```

`PhysicsLogic/Papers/` remains a testing ground:

```text
PhysicsLogic/Papers/
  Bell.lean               -- test no-go/conflict schema
  AMPS.lean               -- test framework + paradigm commitments
  WittenConstraints.lean  -- library stress test: Witten index in 4d N=1 SYM
  WeinbergWitten.lean     -- test theorem/no-go/source-locator mapping
deprecated/
  Papers/
    GlimmJaffe/           -- ignored archive of constructive framework/external math support test
    Phi4_2D.lean          -- ignored archive of bridge from constructive framework to QFT claims
    Charge4eTSC.lean      -- ignored archive of topological/condensed-matter test
```

### Core IDs And Levels

Introduce stable IDs for claims, frameworks, paradigms, support records, and
papers. They may remain string-backed for grep friendliness, but physics-logical
ids must also carry provenance: canonical ids are enumerated, ad-hoc ids carry
rationale/source tags, and legacy open-string constructors are explicit audit
debt.

Representative Lean shape:

```lean
abbrev PaperId := String
abbrev SupportId := String

structure AuditedId (Canonical : Type) where
  value : String
  canonical : Option Canonical := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString

abbrev ClaimId := AuditedId CanonicalClaimId
abbrev FrameworkId := AuditedId CanonicalFrameworkId
abbrev ParadigmId := AuditedId CanonicalParadigmId
abbrev BridgeId := AuditedId CanonicalBridgeId
abbrev ArgumentId := AuditedId CanonicalArgumentId
abbrev PremiseId := AuditedId CanonicalPremiseId

inductive FormalizationLevel where
  | mathematicalRigor
  | technicalFramework
  | philosophicalParadigm
```

Design rule:

- Level 1 is support infrastructure.
- Level 2 and Level 3 are primary PhysicsLogic content.
- Every major paper claim should identify which levels it uses.

### Source Provenance

Every source-derived claim should be traceable to the paper.

Representative Lean shape:

```lean
structure SourceLocator where
  paper : PaperId
  sectionName : Option String := none
  theoremLabel : Option String := none
  equationLabel : Option String := none
  page : Option String := none
  notePath : Option String := none
  description : String
```

Design rule:

- A paper claim without a source locator is an interpretive or library claim,
  not a direct paper claim.
- Direct source claims and interpretive bridges should not be conflated.

### Support Origins

Replace the single conceptual bucket "physics assumption" with support origins.
Keep the existing `PhysicsAssumption` for compatibility, but do new paper-facing
work through categorized support.

Representative Lean shape:

```lean
inductive SupportOrigin where
  | sourcePremise              -- explicitly assumed by the paper
  | technicalFramework         -- part of a technical framework
  | philosophicalParadigm      -- conceptual/philosophical stance
  | convention                 -- normalization, sign, units, naming convention
  | mathematicalSupport        -- mathematical support assumed/imported/proved
  | physicsLiterature          -- result imported from another physics paper
  | bridge                     -- cross-framework translation assumption
  | modelingChoice             -- formalizer/modeling choice
```

For paper-level use, add a signature-visible support wrapper:

```lean
structure SupportToken (id : SupportId) (origin : SupportOrigin) (P : Prop) : Prop where
  proof : P
```

This is intentionally small: it adds no new proof power, but it keeps support
origin and ID visible in theorem signatures. Projection lemmas should make it
easy to use:

```lean
theorem SupportToken.use {id origin P} (h : SupportToken id origin P) : P := h.proof
```

Design rule:

- Level-1 facts use `SupportOrigin.mathematicalSupport`.
- Level-2 framework assumptions use `SupportOrigin.technicalFramework` or
  `SupportOrigin.physicsLiterature`.
- Level-3 conceptual assumptions use `SupportOrigin.philosophicalParadigm`.

### Technical Framework Contexts

Level-2 frameworks should be explicit objects that paper claims can cite.

Representative Lean shape:

```lean
structure FrameworkContext where
  id : FrameworkId
  name : String
  objects : List String
  axioms : List SupportId
  conventions : List SupportId
  externalMath : List SupportId
  allowedBridges : List String
  notes : String
```

Examples:

- `wightmanQFT`
- `haagKastlerAQFT`
- `osterwalderSchraderEuclideanQFT`
- `wilsonianRG`
- `thermalizationFramework`
- `topologicalPhaseFramework`
- `perturbativeStringTheory`
- `semiclassicalGravity`
- `bvBrstGaugeTheory`

Design rule:

- Major claims should state their framework context.
- Framework contexts should not silently include paradigm commitments.

### Paradigm Contexts

Level-3 commitments should be first-class. These are not "less formal"; they
are different kinds of formal objects.

Representative Lean shape:

```lean
structure ParadigmContext where
  id : ParadigmId
  name : String
  commitments : List SupportId
  rejectedAlternatives : List String
  interpretiveRole : String
  notes : String
```

Examples:

- operational measurement paradigm,
- algebraic observables paradigm,
- naturalness as evidential principle,
- Wilsonian naturalness,
- locality as microcausality,
- locality as subsystem factorization,
- typicality/genericity assumptions,
- effective-description paradigm.

Design rule:

- If a paper's conclusion depends on what counts as measurement, observable,
  natural, local, generic, or explanatory, record that dependence explicitly.

### Claim Records

Claims should be structured nodes with source, level, framework, paradigm,
dependencies, and faithfulness metadata.

Representative Lean shape:

```lean
inductive ClaimRole where
  | definition
  | hypothesis
  | lemma
  | mainTheorem
  | corollary
  | noGo
  | bridge
  | interpretation
  | example
  | conventionFix

inductive ClaimStatus where
  | sourceLocated
  | normalized
  | formalized
  | tested
  | sourceReviewed

inductive FaithfulnessStatus where
  | verbatim
  | normalized
  | weakened
  | strengthened
  | interpretive
  | needsSourceReview

structure ClaimHeader where
  id : ClaimId
  paper : PaperId
  source : SourceLocator
  role : ClaimRole
  status : ClaimStatus
  faithfulness : FaithfulnessStatus
  levels : List FormalizationLevel := []
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  dependencies : List ClaimId := []
  supports : List SupportId := []
  summary : String

structure FormalClaim (P : Prop) where
  header : ClaimHeader
  statementName : String := ""
```

Evidence can be attached separately:

```lean
inductive EvidenceKind where
  | sourceText
  | leanStatement
  | importedTheorem
  | externalReview

structure ClaimEvidence where
  claim : ClaimId
  kind : EvidenceKind
  source : Option SourceLocator := none
  referenceName : Option Lean.Name := none
  summary : String
```

Design rule:

- A Lean theorem can be evidence for a claim, but a claim can also be
  source-located, externally supported, or intentionally deferred.
- This avoids pretending that "not fully proved in Lean" means "not represented."

### Framework Bridges

Bridge claims deserve a dedicated interface because much of physics-paper logic
depends on translating between frameworks.

Representative Lean shape:

```lean
structure FrameworkBridge where
  id : String
  sourceFramework : FrameworkId
  targetFramework : FrameworkId
  transportedObjects : List String
  transportedClaims : List ClaimId
  supports : List SupportId
  validityConditions : List SupportId
  lossesOrCaveats : List String
  summary : String
```

Examples:

- Osterwalder-Schrader reconstruction: Euclidean Schwinger functions to
  Wightman QFT.
- Wick rotation: Lorentzian path integral to Euclidean model.
- BV to BRST: master equation to BRST cohomology.
- AdS/CFT dictionary: string/gravity data to CFT operators.
- RG-to-critical-phenomena bridge: microscopic theory to universality class.

Design rule:

- Bridge modules should expose bridge records, not just conjunction packages.
- Losses and validity conditions are part of the logical content.

### No-Go And Conflict Arguments

No-go arguments should expose their assumption set and escape routes.

Representative Lean shape:

```lean
structure ConflictHeader where
  id : ClaimId
  source : SourceLocator
  frameworks : List FrameworkId
  paradigms : List ParadigmId
  assumptions : List SupportId
  intermediateClaims : List ClaimId
  contradictionTarget : String
  escapeHatches : List String
  status : ClaimStatus
  summary : String

structure FormalConflict (P : Prop) where
  header : ConflictHeader
  claim : FormalClaim P
```

Examples:

- Bell: locality/realism/statistical assumptions versus quantum predictions.
- AMPS: unitarity, effective field theory, equivalence principle, monogamy.
- Weinberg-Witten: Lorentz covariance, conserved current/stress tensor, massless
  high-spin particles.
- Coleman/Mermin-Wagner style: low-dimensional symmetry breaking obstructions.
- Anomaly cancellation: consistency conditions for gauge/gravity systems.

Design rule:

- The interesting object is not only `False`; it is the named inconsistent set.

### Paper Coverage Maps And File Manifests

Every paper used as a serious test should have both a coverage object and a
paper-file manifest.  Coverage says which source material is represented;
the manifest says what kind of formalization the file currently is.

Representative Lean shape:

```lean
inductive PaperMaturity where
  | stub
  | argumentMap
  | interfaceThreaded
  | partiallyProved
  | theoremCarrier

structure PaperCoverage where
  paper : PaperId
  maturity : Maturity
  sections : List String
  claims : List ClaimId
  supports : List SupportId
  frameworks : List FrameworkId
  paradigms : List ParadigmId
  bridges : List String
  omittedMaterial : List String
  notes : String

structure PaperFileManifest where
  paper : PaperRecord
  maturity : PaperMaturity
  coverage : PaperCoverage
  claims : List ManifestClaim
  bridges : List BridgeHeader
  graph : DependencyGraph
  reusableTypeDebt : List Lean.Name := []
  theorems : List Lean.Name := []
  claims_listed_in_coverage :
    claims.map ManifestClaim.id = coverage.claims
  theoremCarrier_claim_anchors_listed :
    maturity = PaperMaturity.theoremCarrier →
      claims.map (fun c => c.statementAnchor) = theorems.map some
  theoremCarrier_no_reusableTypeDebt :
    maturity = PaperMaturity.theoremCarrier → reusableTypeDebt = []
```

Design rule:

- `Papers/` files should not be judged by theorem count alone.
- A mature representation needs coverage, dependencies, framework context, and
  source faithfulness.
- Theorem-carrier paper files import reusable physics interfaces from the
  library; they do not own reusable state/operator/stress-tensor structures.

### Local Indexes

Generated or manually maintained local indexes should make the repository
usable as a paper-logic atlas.

Target indexes:

```text
docs/indexes/claims.md
docs/indexes/papers.md
docs/indexes/frameworks.md
docs/indexes/paradigms.md
docs/indexes/supports.md
docs/indexes/bridges.md
docs/indexes/conflicts.md
docs/indexes/paper-coverage.md
```

Questions these indexes should answer:

- Which papers use a given framework?
- Which claims depend on a given paradigm commitment?
- Which conclusions rely on external mathematical support?
- Which bridges are used by which papers?
- Which paper modules are only test sketches?
- What source sections remain unrepresented?

### Migration Strategy

Stage 1: Add infrastructure without disrupting current modules.

- Add `PhysicsLogic/PaperLogic/`.
- Keep `PhysicsAssumption` unchanged for compatibility.
- Add `SupportToken`, `FormalClaim`, `FrameworkContext`, `ParadigmContext`,
  `FrameworkBridge`, `FormalConflict`, and `PaperCoverage`.
- Add a `PhysicsLogic/PaperLogic.lean` aggregator.

Stage 2: Create pilot records for existing paper testbeds.

- `Bell`: conflict schema and paradigm assumptions.
- `AMPS`: conflict schema plus measurement/locality/subsystem paradigms.
- `WeinbergWitten`: no-go schema plus Lorentz/QFT framework context.
- Archived Glimm-Jaffe material: constructive-QFT framework and external math
  support schema review, without making the archive an active build target.
- One string bridge: AdS3/CFT2 or singularity-CFT bridge.

Stage 3: Reclassify assumptions.

- Add support categories.
- Mark level-1 support as external/imported math support.
- Mark level-2 assumptions as framework axioms or literature results.
- Mark level-3 assumptions as paradigm commitments.

Stage 4: Refactor paper files to use claim records.

- Keep existing theorem statements where useful.
- Add claim nodes and evidence records near theorem declarations.
- Add coverage maps per paper module.
- Make paper maturity explicit.

Stage 5: Build local indexes.

- Start with manually maintained markdown indexes.
- Later add local scripts if the conventions stabilize.
- Do not make hosted automation part of the design.

### Success Criteria For The Redesign

The redesign is working when a user can inspect a paper module and answer:

- What source paper and section is this claim from?
- Is this a definition, hypothesis, theorem, no-go result, or interpretation?
- Is it level 1, level 2, level 3, or a combination?
- Which technical framework is active?
- Which paradigm commitments are active?
- Which assumptions and bridges does it depend on?
- Is the Lean proposition verbatim, normalized, weakened, strengthened, or
  interpretive?
- Is this file a test sketch or a mature logical map?
- Which parts of the paper remain unrepresented?

That is the standard PhysicsLogic should optimize for.

## Current Baseline

- `lake build PhysicsLogic` passes as the unified local target.
- `lake build PhysicsLogicTest` passes as the local smoke target.
- Current census:
  - The exact file/line counts should be regenerated before release notes; the
    tree has grown substantially during the redesign.
  - 0 Lean `axiom` declarations.
  - 0 Lean `sorry` placeholders under `PhysicsLogic/`.
  - 251 registered physical assumptions in `ASSUMPTIONS.md`.
- Strict local entry point: `PhysicsLogic.lean`, importing Philosophy,
  MathSupport, Core, Examples, Papers, and StringTheory.
- `PhysicsLogic/Papers/` is currently a testing ground for developing the
  PhysicsLogic library itself. The files are useful probes for representation
  patterns, but they are not yet satisfactory representations of the full
  logical content of the papers in question.
- The local `test/` audit files are ignored by git and are partly stale. They
  remain useful as historical review material, but must not be treated as the
  current source of truth without rechecking the code.
- This blueprint assumes local, developer-run validation only. No hosted build
  automation is part of the plan.

## Non-Negotiable Invariants

1. No Lean `axiom` declarations anywhere in `PhysicsLogic/`.
2. No new `sorry` in non-Papers modules.
3. No raw string literals as `PhysicsAssumption` IDs; use `AssumptionId.*`.
4. No unresolved physics claims encoded as `Bool` checklists.
5. No `True` placeholders or vacuous `Prop` fields in core structures.
6. No computational results smuggled into structure fields or package
   definitions when they should be theorems.
7. Actions are functionals on configuration spaces, and generic QFT/path-integral
   actions may be complex-valued.
8. States, operators, algebras, measures, fields, and spacetime objects should
   keep their semantic roles. Avoid scalar stand-ins for non-scalar objects.
9. Prefer symmetry-aware interfaces: Lorentz/Poincare, gauge, diffeomorphism,
   Euclidean invariance, conformal invariance, modular invariance.
10. Build the narrowest affected target first, then the broader target.

## Detailed Redesign Reference

This section is the detailed design reference. It turns the philosophy above
into module boundaries, record types, theorem-signature conventions, and
migration steps. It explains the design, but it is not the final authority for
exact first-pass declarations.

For implementation, follow the later `Implementation Blueprint: Exact Redesign
Layout` section. If this reference section and the implementation blueprint
disagree, the implementation blueprint wins.

### Core Architectural Decision

Add `PhysicsLogic/PaperLogic/` as a metadata and reasoning-infrastructure
kernel. It should be part of the strict non-Papers library, but it should not
import domain-heavy physics modules. This keeps the dependency graph acyclic and
lets paper modules attach metadata to existing physics declarations without
pulling paper-specific content back into Core.

Target dependency shape:

```text
PhysicsLogic.Assumptions
PhysicsLogic.Units
        |
        v
PhysicsLogic.PaperLogic
        |
        v
PhysicsLogic.Core aggregator

Domain modules:
  PhysicsLogic.QFT
  PhysicsLogic.GeneralRelativity
  PhysicsLogic.Quantum
  PhysicsLogic.QuantumInformation
  PhysicsLogic.StringTheory
  ...

Paper modules:
  PhysicsLogic.Papers.*
    import PaperLogic + selected domain modules
```

Rules:

- `PaperLogic` may import basic Mathlib/Std data and lightweight utility
  modules. It must not import `PhysicsLogic.Assumptions`; the assumption
  registry may import `PaperLogic.Support` after the metadata layer exists.
- `PaperLogic` must not import `PhysicsLogic.Papers.*`.
- `PaperLogic` should avoid importing domain modules unless a later,
  deliberately typed companion layer is introduced.
- Domain modules should expose physically meaningful objects and propositions.
- Paper modules should bind source claims to domain objects through
  `PaperLogic` records.
- Reusable physics concepts discovered in `Papers/` should migrate to domain
  modules; source-specific claim graphs remain in `Papers/`.

Aggregator plan:

```lean
-- PhysicsLogic/PaperLogic.lean
import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Dependency
import PhysicsLogic.PaperLogic.Bridge
import PhysicsLogic.PaperLogic.Conflict
import PhysicsLogic.PaperLogic.Coverage
```

```lean
-- PhysicsLogic/Core.lean
import PhysicsLogic.PaperLogic
import PhysicsLogic.SpaceTime
import PhysicsLogic.Symmetries
-- existing domain imports continue here
```

### Complete Target Layout

The rewrite should converge to a layered layout. The point is not to move files
for its own sake; the point is that every declaration should have an obvious
home before implementation starts.

```text
PhysicsLogic/
  Assumptions.lean
  Units.lean
  Core.lean
  PaperLogic.lean

  PaperLogic/
    Basic.lean
    Source.lean
    Levels.lean
    Support.lean
    Framework.lean
    Paradigm.lean
    Claim.lean
    Dependency.lean
    Bridge.lean
    Conflict.lean
    Coverage.lean
    Catalog/
      Frameworks.lean
      Paradigms.lean

  MathSupport/
    Basic.lean
    Spectral.lean
    Trace.lean
    Torus.lean
    Groups.lean

  SpaceTime/
  Symmetries/
  Quantum/
  QuantumInformation/

  ClassicalFieldTheory/
    GaugeTheory.lean
    GaugeTheory/
      Bundles.lean
      FlatConnections.lean
      Holonomy.lean
      BoundaryConditions.lean

  QFT/
    Frameworks.lean
    GaugeTheory.lean
    GaugeTheory/
      YangMills.lean
      VectorLike.lean
      Instantons.lean
      ThetaVacua.lean
      GlobalForms.lean
    Supersymmetry.lean
    Supersymmetry/
      Basic.lean
      Algebra.lean
      QuantumMechanics.lean
      Index.lean
      MultipletPairing.lean
      BoundaryConditions.lean
      Compactification.lean
      SYM4d.lean
      WittenIndex.lean
    Wightman/
    AQFT/
    Euclidean/
    PathIntegral/
    Renormalization/
    RG/
    CFT/
    BV/
    TQFT/
    Smatrix/

  GeneralRelativity/
  StringTheory/

  Papers/
    Bell.lean
    AMPS.lean
    WittenConstraints.lean
    WeinbergWitten.lean
    Coleman2D.lean
    cTheorem.lean
    VafaWitten.lean
    Kolmogorov.lean

docs/
  development.md
  indexes/
    claims.md
    papers.md
    frameworks.md
    paradigms.md
    supports.md
    bridges.md
    conflicts.md
    paper-coverage.md

references/
  papers/
    witten-1982-constraints-supersymmetry-breaking/
    witten-2000-supersymmetric-index-4d-gauge-theories/
    ...
```

Layout rules:

- `PaperLogic/` is metadata infrastructure. It defines schemas, not physics.
- `MathSupport/` is a thin classification layer for imported or deferred
  mathematical facts. It must not become a theorem-proving project.
- `Quantum/` contains ordinary quantum-mechanical objects: states, operators,
  measurements, density operators, and Hilbert-space abstractions.
- `QFT/Supersymmetry/` contains reusable supersymmetry framework vocabulary:
  supercharges, grading, Hamiltonian relations, Witten index, compactification,
  and pairing arguments.
- `QFT/GaugeTheory/` contains reusable gauge-theory vocabulary: gauge groups,
  global forms, bundles, holonomies, flat connections, theta data, and
  Yang-Mills-specific objects.
- `ClassicalFieldTheory/GaugeTheory/` may keep classical bundle and connection
  data that is not specifically quantum. `QFT/GaugeTheory/` imports and
  specializes it when needed.
- `Papers/` contains source-specific claim graphs and paper-specific theorem
  statements. It tests the library; it does not define the library's core
  semantics.
- `references/` is a source cache and reading aid, not a Lean import path.

Library-first rule:

- If Witten 1982 needs a reusable concept, add it under `QFT/Supersymmetry/`,
  `QFT/GaugeTheory/`, `Quantum/`, `MathSupport/`, or `PaperLogic/`.
- Only Witten-specific source locators, claim nodes, and paper-local dependency
  maps belong in `Papers/WittenConstraints.lean`.
- No core definition should be shaped narrowly around one paper unless the
  paper is exposing a genuinely reusable physics framework concept.

### Layer Ownership

Each layer has a narrow responsibility.

```text
Layer 0: imported mathematics
  Mathlib and external repositories.
  Role: support, not the main work of this repo.

Layer 1: project support metadata
  Assumptions, PaperLogic, MathSupport.
  Role: classify support and provenance.

Layer 2: physical object ontology
  Units, spacetime, symmetries, quantum states/operators, fields, actions,
  gauge data, algebras, bundles, measures.
  Role: make the objects physically meaningful.

Layer 3: technical frameworks
  Wightman QFT, AQFT, Euclidean/OS QFT, path integrals, RG, CFT, BV/BRST,
  TQFT, supersymmetric QFT, semiclassical gravity, perturbative strings.
  Role: state assumptions and allowed inferences of each framework.

Layer 4: bridges
  OS reconstruction, Wick rotation, BV-to-BRST, RG-to-universality,
  worldsheet-to-spacetime, AdS/CFT dictionaries, semiclassical gravity to
  quantum information.
  Role: record what is transported and what is lost.

Layer 5: paper claim graphs
  Source locators, paper-specific assumptions, claim metadata, coverage maps,
  evidence records.
  Role: parse papers faithfully and expose hidden assumptions.

Layer 6: indexes and audit docs
  Human-facing markdown indexes and local audit summaries.
  Role: make the library searchable and reviewable.
```

No layer may silently collapse into another:

- A mathematical theorem debt item is not a physics postulate.
- A technical framework axiom is not a philosophical paradigm.
- A source-paper claim is not automatically a reusable library theorem.
- A bridge assumption is not a framework definition.
- A successful Lean proof is evidence for a claim, not a substitute for source
  provenance.

### Library Soundness Gates

PhysicsLogic soundness means faithful typed representation of physics reasoning
with explicit support, not full internal proof of every mathematical theorem.
Each reusable module should pass these gates before it is treated as hardened
library infrastructure.

Gate 1: object soundness.

- The main objects have the right physical kind.
- States are states, operators are operators, actions are functionals, bundles
  are bundle/holonomy data, and boundary conditions are boundary data.
- Scalar placeholders are allowed only in toy examples and must not leak into
  reusable framework interfaces.

Gate 2: assumption soundness.

- Every unresolved input is a `Prop`-typed support claim.
- The support origin is explicit: mathematical support, technical framework,
  physics literature, philosophical paradigm, convention, bridge, source
  premise, or modeling choice.
- New core code does not add unlabeled physical premises.

Gate 3: source soundness.

- Source-derived claims have source locators.
- Direct source claims, normalized statements, and formalizer interpretations
  have different metadata.
- A paper test may be incomplete, but it must say what is incomplete.

Gate 4: framework soundness.

- A theorem states the framework in which it is meaningful.
- Symmetry and invariance assumptions use the right action.
- Boundary conditions, global forms, spin structures, and gauge sectors are not
  hidden in prose.

Gate 5: bridge soundness.

- Cross-framework translations are bridge records.
- The bridge records validity conditions and losses.
- Conclusions that depend on a bridge list that bridge as a dependency.

Gate 6: implementation soundness.

- Strict reusable modules contain no `axiom`.
- Strict reusable modules contain no new `sorry`.
- No unresolved claim is encoded as a `Bool` checklist.
- No `True` placeholder appears in a core structure field.
- Local validation is performed with targeted builds and local scans.

Representative Lean shape for module contracts:

```lean
namespace PhysicsLogic.PaperLogic

inductive LibraryLane where
  | metadata
  | mathSupport
  | physicalObjects
  | technicalFramework
  | bridge
  | paperTest
  | documentation
deriving DecidableEq, Repr

inductive ModuleMaturity where
  | sketch
  | interfaceCandidate
  | paperTested
  | hardened
  | sourceAudited
deriving DecidableEq, Repr

structure ModuleContract where
  moduleName : Lean.Name
  lane : LibraryLane
  maturity : ModuleMaturity
  allowedImports : List Lean.Name
  exportedConcepts : List String
  forbiddenPatterns : List String
  requiredPaperTests : List PaperId
  notes : String
deriving Repr

end PhysicsLogic.PaperLogic
```

Design rule:

- `paperTested` means paper modules exercise the interface; it does not mean the
  paper module owns the interface.
- `hardened` means the interface survived semantic review, not merely that it
  builds.
- `sourceAudited` is for paper-facing claims and source-derived framework
  statements.
- `forbiddenPatterns` is documentation in the first pass. Local `rg` scans are
  the checking mechanism until a real parser or linter is worth adding.

### Aggregator Layout

Add aggregators only when they express a stable layer boundary.

```lean
-- PhysicsLogic/MathSupport.lean
import PhysicsLogic.MathSupport.Basic
import PhysicsLogic.MathSupport.Spectral
import PhysicsLogic.MathSupport.Trace
import PhysicsLogic.MathSupport.Torus
import PhysicsLogic.MathSupport.Groups
```

```lean
-- PhysicsLogic/QFT/Supersymmetry.lean
import PhysicsLogic.QFT.Supersymmetry.Basic
import PhysicsLogic.QFT.Supersymmetry.Algebra
import PhysicsLogic.QFT.Supersymmetry.QuantumMechanics
import PhysicsLogic.QFT.Supersymmetry.Index
import PhysicsLogic.QFT.Supersymmetry.MultipletPairing
import PhysicsLogic.QFT.Supersymmetry.BoundaryConditions
import PhysicsLogic.QFT.Supersymmetry.Compactification
import PhysicsLogic.QFT.Supersymmetry.SYM4d
import PhysicsLogic.QFT.Supersymmetry.WittenIndex
```

```lean
-- PhysicsLogic/QFT/GaugeTheory.lean
import PhysicsLogic.QFT.GaugeTheory.YangMills
import PhysicsLogic.QFT.GaugeTheory.VectorLike
import PhysicsLogic.QFT.GaugeTheory.Instantons
import PhysicsLogic.QFT.GaugeTheory.ThetaVacua
import PhysicsLogic.QFT.GaugeTheory.GlobalForms
```

Aggregator rules:

- `PhysicsLogic.Core` imports strict reusable library modules.
- `PhysicsLogic.Papers` imports active paper testbeds only.
- Ignored archives are never imported.
- `references/` is never imported.

### MathSupport Design

`MathSupport` should be a classification and interface layer for facts the repo
does not intend to prove. It should not duplicate Mathlib.

Representative Lean shape:

```lean
namespace PhysicsLogic.MathSupport

structure MathSupportClaim (P : Prop) where
  id : PaperLogic.SupportId
  status : PaperLogic.SupportStatus
  source : Option PaperLogic.SourceLocator := none
  statementSummary : String

structure TraceClassSupport (H : Type u) where
  Operator : Type v
  actsOn : Operator -> H -> H
  traceClass : Operator -> Prop
  heatKernelOperator : Type w
  heatKernelTraceExists : heatKernelOperator -> Prop
  cyclicityWhenNeeded : TraceCyclicitySupport
  source : Option PaperLogic.SourceLocator := none

structure DiscreteSpectrumSupport (H : Type u) where
  Energy : Type v
  eigenstate : Energy -> H -> Prop
  spectralCoverage : Prop
  finiteMultiplicity : Energy -> Prop
  lowEnergyWindow : Energy -> Prop
  lowEnergySubspaceFinite : Prop
  source : Option PaperLogic.SourceLocator := none

end PhysicsLogic.MathSupport
```

Design rule:

- Use `MathSupportClaim` when the fact is not the paper's physical content.
- Use paper-level `SupportToken` when the source paper itself assumes or argues
  for a mathematical-looking condition as part of its physics.
- Treat the Mathlib version recorded by `lake-manifest.json` as the support
  baseline. During local maintenance reviews, check whether deferred
  mathematical support can be promoted to imported support without changing the
  physics-facing theorem statements.

### Supersymmetry Core Design

The library needs a reusable supersymmetry lane before Witten 1982, or any
similar paper, can be parsed faithfully. The first pass should model the algebra
and index infrastructure at the level needed for paper logic, not full
operator-algebra rigor.

Representative Lean shape:

```lean
namespace PhysicsLogic.QFT.Supersymmetry

inductive FermionParity where
  | bosonic
  | fermionic
deriving DecidableEq, Repr

structure Z2GradedStateSpace where
  id : String
  State : Type u
  parity : State -> FermionParity
  stateSpaceName : String
  bosonicSector : State -> Prop
  fermionicSector : State -> Prop
  bosonicSector_sound :
    ∀ state, bosonicSector state -> parity state = FermionParity.bosonic
  fermionicSector_sound :
    ∀ state, fermionicSector state -> parity state = FermionParity.fermionic
  sectorComplete : ∀ state, bosonicSector state ∨ fermionicSector state
  gradingOperator : Option (State -> State) := none
  gradingSupport : Option PaperLogic.SupportId := none

structure SUSYQuantumMechanics where
  states : Z2GradedStateSpace
  Hamiltonian : states.State -> states.State
  supercharge : states.State -> states.State
  adjointSupercharge : states.State -> states.State

def SuperchargeOdd (sys : SUSYQuantumMechanics) : Prop :=
  ∀ s, sys.states.parity (sys.supercharge s) ≠ sys.states.parity s

def HamiltonianEven (sys : SUSYQuantumMechanics) : Prop :=
  ∀ s, sys.states.parity (sys.Hamiltonian s) = sys.states.parity s

structure SUSYQuantumMechanicsSupport (sys : SUSYQuantumMechanics) where
  superchargeOdd : PaperLogic.SupportId
  hamiltonianEven : PaperLogic.SupportId
  algebraClosesOnHamiltonian : PaperLogic.SupportId
  energyNonnegative : PaperLogic.SupportId

structure WittenIndexData (sys : SUSYQuantumMechanics) where
  beta : Type
  positiveBeta : beta -> Prop
  indexValue : beta -> ℤ
  traceFormula : (b : beta) -> positiveBeta b -> Prop

def WittenIndexBetaIndependent
    (sys : SUSYQuantumMechanics) (idx : WittenIndexData sys) : Prop :=
  ∀ b₁ b₂,
    idx.positiveBeta b₁ -> idx.positiveBeta b₂ ->
      idx.indexValue b₁ = idx.indexValue b₂

structure WittenIndexSupport
    (sys : SUSYQuantumMechanics) (idx : WittenIndexData sys) where
  traceFormula : PaperLogic.SupportId
  betaIndependence : PaperLogic.SupportId
  positiveEnergyPairing : PaperLogic.SupportId
  zeroEnergyDifference : PaperLogic.SupportId

structure DeformationInvariantIndex (sys : SUSYQuantumMechanics) where
  parameterSpace : Type u
  systemAt : parameterSpace -> SUSYQuantumMechanics
  preservationSupport : parameterSpace -> PaperLogic.SupportId
  noStatesEscapeAtInfinity : PaperLogic.SupportId
  indexConstant : PaperLogic.SupportId

end PhysicsLogic.QFT.Supersymmetry
```

Design rule:

- The pairing argument is a theorem or support claim about positive-energy
  states, not a definition of the index.
- Trace-class and discreteness conditions are support records.
- Noncompact state spaces require explicit "no states escape" hypotheses.

### Gauge And Torus Data Design

The Witten test also exercises gauge-theory data that physics papers often use
implicitly.

Representative Lean shape:

```lean
namespace PhysicsLogic.QFT.GaugeTheory

structure GaugeGroupData where
  Carrier : Type u
  groupStructure : Group Carrier
  LieAlgebra : Type v
  GlobalForm : Type w
  Center : Type x
  lieBracket : Option (LieAlgebra -> LieAlgebra -> LieAlgebra)
  centerEmbedding : Option (Center -> Carrier)
  lieAlgebraLabel : String
  globalFormLabel : String
  centerLabel : Option String
  dualCoxeterNumber : Option Nat

structure GaugeGroupSupport (G : GaugeGroupData) where
  simple : PaperLogic.SupportId
  compact : PaperLogic.SupportId
  connected : PaperLogic.SupportId

def PairwiseCommute {G : Type u} [Group G] (U : Fin 3 -> G) : Prop :=
  ∀ i j, U i * U j = U j * U i

structure FlatThreeTorusBundle (G : Type u) [Group G] where
  holonomy : Fin 3 -> G
  flatness : PairwiseCommute holonomy
  quotientByConjugation : PaperLogic.SupportId
  topologicalSector : String

def CentralEmbedding {G Z : Type u} [Group G] [Group Z]
    (ι : Z -> G) : Prop :=
  ∀ z g, ι z * g = g * ι z

structure TwistedHolonomyTriple (G Z : Type u) [Group G] [Group Z] where
  holonomy : Fin 3 -> G
  centralEmbedding : Z -> G
  twist : Fin 3 -> Fin 3 -> Z
  twistCentral : CentralEmbedding centralEmbedding
  almostCommuting :
    ∀ i j,
      holonomy i * holonomy j * (holonomy i)⁻¹ * (holonomy j)⁻¹ =
        centralEmbedding (twist i j)
  cocycleCondition : PaperLogic.SupportId

structure ThreeTorusBoundaryCondition where
  SpinStructure : Type u
  GaugeTwist : Type v
  spatialSpinStructure : SpinStructure
  fermionsPeriodicInSpace : PaperLogic.SupportId
  fermionsPeriodicInTimeForIndex : PaperLogic.SupportId
  gaugeTwist : Option GaugeTwist
  preservesSupercharge : PaperLogic.SupportId

end PhysicsLogic.QFT.GaugeTheory
```

Design rule:

- Ordinary commuting holonomies and twisted/almost-commuting holonomies are
  different objects.
- Boundary conditions are framework data. They are not comments.
- Global form of the gauge group and center data must be explicit whenever the
  paper's index depends on them.

### Witten 1982 Test Module Layout

The Witten module is a test of the reusable library, not a special-purpose
foundation. It should be split conceptually even if it starts as one Lean file.
This is the target shape:

```text
PhysicsLogic/Papers/WittenConstraints.lean

namespace PhysicsLogic.Papers.WittenConstraints
  namespace Meta
    paper
    source locators
    support headers
    claim headers
    dependency graph
    coverage map

  namespace FrameworkData
    compact spatial regulator
    supersymmetry-preserving spin structure
    finite-volume Hilbert space
    4d N=1 SYM data
    T^3 gauge bundle sectors
    twisted boundary-condition data

  namespace Claims
    Witten index definition
    β-independence
    positive-energy cancellation
    nonzero index obstructs SUSY breaking
    semiclassical small-volume computation
    T^3/twisted-sector contribution
    final source-stated index formula
```

Target imports:

```lean
import PhysicsLogic.PaperLogic
import PhysicsLogic.QFT.Supersymmetry
import PhysicsLogic.QFT.GaugeTheory
import PhysicsLogic.Quantum
```

The Witten test file should not import the 2000 Witten paper. The 2000 TeX source
in `references/` is supporting reading material only.

Initial metadata IDs:

```text
paper.witten.constraints_susy_breaking.1982

claim.witten1982.index_definition
claim.witten1982.beta_independence
claim.witten1982.positive_energy_pairing
claim.witten1982.nonzero_index_obstructs_susy_breaking
claim.witten1982.compact_torus_regulator
claim.witten1982.twisted_boundary_conditions
claim.witten1982.sym_index_4d_n1_sym

support.witten1982.trace_class_heat_operator
support.witten1982.discrete_finite_volume_spectrum
support.witten1982.supersymmetry_preserving_boundary_conditions
support.witten1982.no_continuum_escape
support.witten1982.semiclassical_small_volume_validity
support.witten1982.born_oppenheimer_reduction
support.witten1982.gauge_bundle_sector_classification
support.witten1982.twisted_boundary_conditions_preserve_susy
support.witten1982.finite_volume_to_physical_theory

bridge.witten1982.regulator_to_sym

framework.qft.supersymmetric_quantum_mechanics
framework.qft.four_d_n1_sym
framework.qft.sym_on_three_torus
framework.qft.flat_g_bundles_on_t3
```

Representative paper-level Lean shape:

```lean
namespace PhysicsLogic.Papers.WittenConstraints

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT.Supersymmetry
open PhysicsLogic.QFT.GaugeTheory

namespace FrameworkData

structure FourDimensionalN1SYM where
  gaugeGroup : GaugeGroupData
  spacetimeDimension : ℕ := 4
  FieldConfiguration : Type u
  ActionValue : Type v
  actionFunctional : FieldConfiguration -> ActionValue
  Vacuum : Type w
  isSupersymmetricVacuum : Vacuum -> Prop

def HasSupersymmetricVacuum (sym : FourDimensionalN1SYM) : Prop :=
  ∃ v, sym.isSupersymmetricVacuum v

def SupersymmetrySpontaneouslyBroken (sym : FourDimensionalN1SYM) : Prop :=
  ¬ HasSupersymmetricVacuum sym

structure FourDimensionalN1SYMSupport (sym : FourDimensionalN1SYM) where
  minimalSupersymmetry : SupportId
  pureYangMillsMatterContent : SupportId
  hasGaugino : SupportId
  actionFunctionalWellFormed : SupportId

structure CompactifiedSYMRegulator (sym : FourDimensionalN1SYM) where
  spatialManifoldName : String := "T^3"
  timeManifoldName : String := "R or S^1"
  boundaryCondition : ThreeTorusBoundaryCondition
  finiteVolumeHilbertSpace : Type u
  regulatorPreservesSUSY : SupportId
  gaugeSectors : Type v
  sectorBundleData : gaugeSectors -> SupportId

structure WittenIndexFramework (sym : FourDimensionalN1SYM) where
  regulator : CompactifiedSYMRegulator sym
  susyQM : SUSYQuantumMechanics
  indexData : WittenIndexData susyQM
  relatesRegulatorToSYM : SupportId

def regulatorToSYMBridgeHeader : BridgeHeader :=
	  { id := mkCanonicalBridgeId .witten1982RegulatorToSym
	    sourceFramework := PhysicsLogic.PaperLogic.Catalog.Frameworks.susy_quantum_mechanics
	    targetFramework := PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_four_d_n1_sym
    transportedObjects :=
      [{ sourceName := "compactified finite-volume supersymmetric quantum mechanics"
         targetName := "four-dimensional N=1 supersymmetric Yang-Mills theory"
         role := "regulator-to-target framework relation"
         caveat := some "Requires boundary-condition, no-escape, and finite-volume interpretation support." }]
    transportedClaims :=
      [mkCanonicalClaimId .witten1982NonzeroIndexObstructsSUSYBreaking,
       mkAdhocClaimId "claim.witten1982.sym_index_4d_n1_sym"
         "paper-benchmark claim awaiting canonical taxonomy intake"
         "WittenConstraints benchmark blueprint"]
    supports :=
      [mkSupportId "support.witten1982.finite_volume_to_physical_theory",
       mkSupportId "support.witten1982.no_continuum_escape",
       mkSupportId "support.witten1982.supersymmetry_preserving_boundary_conditions"]
    validityConditions :=
      [mkSupportId "support.witten1982.twisted_boundary_conditions_preserve_susy",
       mkSupportId "support.witten1982.gauge_bundle_sector_classification"]
    lossesOrCaveats :=
      ["The finite-volume regulated calculation is not definitionally equal to the unregulated four-dimensional theory.",
       "The source-review pass must distinguish Witten's direct claims from later standard reinterpretations."]
    faithfulness := "needsSourceReview"
    summary := "Bridge from compactified/regulator index computation to the four-dimensional SYM claim."
    notes := "" }

end FrameworkData

namespace Meta

def paperId : PaperId :=
  { value := "paper.witten.constraints_susy_breaking.1982" }

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "Witten1982Constraints" }
    title := "Constraints on Supersymmetry Breaking"
    authors := ["Edward Witten"]
    year := 1982
    venue := some "Nuclear Physics B202, 253-316"
    sourcePath := some
      "references/papers/witten-1982-constraints-supersymmetry-breaking/witten-1982-constraints-supersymmetry-breaking.pdf"
    notePath := none
    summary := "Introduces and uses the supersymmetric index to constrain supersymmetry breaking." }

def indexDefinitionSource : SourceLocator :=
  { paper := paperId
    relation := SourceRelation.normalizedFormalStatement
    page := none
    description := "Definition of the supersymmetric index as a graded trace." }

end Meta

namespace Claims

def WittenIndexDefined
    (sym : FrameworkData.FourDimensionalN1SYM)
    (fw : FrameworkData.WittenIndexFramework sym) : Prop :=
  ∀ (b : fw.indexData.beta) (hb : fw.indexData.positiveBeta b),
    fw.indexData.traceFormula b hb

def IndexObstructsSUSYBreaking
    (sym : FrameworkData.FourDimensionalN1SYM)
    (fw : FrameworkData.WittenIndexFramework sym) : Prop :=
  (∃ (b : fw.indexData.beta),
    fw.indexData.positiveBeta b ∧ fw.indexData.indexValue b ≠ 0) ->
    ¬ FrameworkData.SupersymmetrySpontaneouslyBroken sym

def SourceStatedSYMIndexFormula
    (sym : FrameworkData.FourDimensionalN1SYM)
    (fw : FrameworkData.WittenIndexFramework sym)
    (expectedIndex : ℤ) : Prop :=
  ∃ (b : fw.indexData.beta),
    fw.indexData.positiveBeta b ∧ fw.indexData.indexValue b = expectedIndex

end Claims

end PhysicsLogic.Papers.WittenConstraints
```

The last two definitions are intentionally schematic in the blueprint. During
implementation, they must be replaced by non-vacuous propositions before the
file is considered beyond `exampleSketch`.

### Witten 1982 Hidden-Assumption Checklist

The Witten test is successful only if the following assumptions are explicit
metadata or hypotheses.

Mathematical support:

- Trace of `(-1)^F exp(-βH)` exists in the regulated system.
- The finite-volume spectrum is discrete with appropriate finite
  multiplicities.
- Positive-energy states can be paired by supercharges.
- Zero-energy states are normalizable.
- Continuity/deformation arguments do not lose states to infinity.

Technical framework assumptions:

- The regulator preserves the relevant supersymmetry.
- The spatial compactification is physically legitimate for computing the
  index.
- Fermion spin structures and periodic boundary conditions are chosen to define
  the index, not a thermal partition function.
- Gauge-bundle sectors over `T^3` are correctly classified.
- Twisted boundary conditions preserve the chosen supercharge.
- Semiclassical or Born-Oppenheimer reduction is valid in the regime used.
- The small-volume computation can be transported to the desired physical
  regime.

Paradigm assumptions:

- Gauge transformations are redundancies; only gauge-invariant states count.
- Boundary conditions may be used as probes of the same physical theory only
  under explicit invariance assumptions.
- A nonzero index is interpreted as obstruction to spontaneous supersymmetry
  breaking, not as a full classification of vacua.
- The finite-volume regulated calculation is evidential for the unregulated
  field theory only with stated caveats.

Paper-coverage requirements:

- Record source locators by page and local description, because the 1982 PDF is
  an image scan.
- Separate Witten's direct claims from later standard reinterpretations.
- Treat Witten 2000 as a companion paper for refined `T^3` and flat-bundle
  machinery, not as the primary test source.
- Mark every formula whose source locator has not been manually reviewed as
  `needsSourceReview`.

### Implementation Dependency Order

The complete layout should be implemented in this order. The guiding principle
is minimal reusable infrastructure first, then the smallest paper test, then
larger framework lanes. Bell comes before Witten because it validates the
claim/support/conflict/coverage schema without requiring supersymmetry,
gauge-theory, or mathematical-support infrastructure.

```text
1. Minimal PaperLogic skeleton needed by Bell:
   Basic, Levels, Source, Support, Claim, Dependency, Conflict, Coverage
2. Papers.Bell metadata-only spine
3. Papers.Bell conflict records and coverage map
4. Catalog IDs and assumption-registry classification
5. MathSupport skeleton
6. QFT.Supersymmetry.Basic + Algebra
7. QFT.Supersymmetry.QuantumMechanics + Index
8. QFT.GaugeTheory minimal global-form and torus-bundle data
9. QFT.Supersymmetry.Compactification + BoundaryConditions
10. Papers.WittenConstraints metadata-only file
11. Papers.WittenConstraints framework data, claim records, coverage map,
    and dependency graph
12. AMPS/WeinbergWitten/VafaWitten/cTheorem/Coleman2D retrofit
13. Docs indexes
```

Do not start with proof cleanup. Start with faithful object and assumption
layout.

### Complete File Contract Matrix

This matrix is the implementation map. A module should not be added unless it
has a clear row here or clearly refines one of these rows.

#### Support And Metadata Layer

| Module | Owns | May Import | Must Not Import | Hardening Tests |
| --- | --- | --- | --- | --- |
| `PhysicsLogic.Assumptions` | Stable assumption IDs, registry entries, compatibility `PhysicsAssumption` | `PhysicsLogic.Units`, `PhysicsLogic.PaperLogic.Support` after migration | `Papers`, domain-heavy modules | All assumptions categorized; raw string assumption IDs absent |
| `PhysicsLogic.PaperLogic.Basic` | Typed IDs, names, maturity enums, module contract enums | basic Mathlib | domain modules, `Papers` | IDs not interchangeable; names are grep-friendly |
| `PhysicsLogic.PaperLogic.Source` | Paper records, citation keys, source locators, source relation taxonomy | `PaperLogic.Basic` | domain modules | Every paper claim can carry page/section/equation data |
| `PhysicsLogic.PaperLogic.Levels` | Three-level formalization profile | `PaperLogic.Basic` | domain modules | Claims can use multiple levels without conflation |
| `PhysicsLogic.PaperLogic.Support` | Support origins/statuses, support headers, signature-visible support tokens | `Source` | `Assumptions`, `Papers` | IDs/origins remain visible in theorem signatures |
| `PhysicsLogic.PaperLogic.Framework` | Technical framework contexts, object descriptions, invariance vocabulary | `Support`, `Levels` | domain modules unless metadata-only | Frameworks list assumptions and invariances explicitly |
| `PhysicsLogic.PaperLogic.Paradigm` | Philosophical/paradigm contexts and axes | `Support`, `Levels` | domain modules | Measurement/locality/naturalness commitments are explicit |
| `PhysicsLogic.PaperLogic.Claim` | Claim headers, formal claims, evidence records | `Source`, `Support`, `Framework`, `Paradigm` | domain modules | Theorem evidence and source-claim metadata are separated |
| `PhysicsLogic.PaperLogic.Dependency` | Claim/support/framework/paradigm/bridge dependency graph | `Claim`, `Support`, `Bridge` metadata | domain modules | Dependency edges distinguish logical, framework, paradigm, and bridge dependencies |
| `PhysicsLogic.PaperLogic.Bridge` | Cross-framework bridge schema | `Framework`, `Claim`, `Support` | concrete domain modules in first pass | Bridges record validity conditions and information loss |
| `PhysicsLogic.PaperLogic.Conflict` | No-go/conflict schema and escape hatches | `Claim`, `Dependency`, `Bridge` | domain modules | AMPS/Bell/Weinberg-Witten-style inconsistent sets are representable |
| `PhysicsLogic.PaperLogic.Coverage` | Paper coverage maps and section status | `Claim`, `Source`, `Dependency` | domain modules | Paper maturity is queryable and honest |
| `PhysicsLogic.PaperLogic.Catalog.Frameworks` | Shared framework IDs and metadata records | `PaperLogic.Framework` | domain modules in first pass | Framework IDs reused across papers |
| `PhysicsLogic.PaperLogic.Catalog.Paradigms` | Shared paradigm IDs and metadata records | `PaperLogic.Paradigm` | domain modules | Paradigm commitments can be queried globally |

#### MathSupport Layer

| Module | Owns | May Import | Must Not Own | Hardening Tests |
| --- | --- | --- | --- | --- |
| `PhysicsLogic.MathSupport.Basic` | Status taxonomy for imported/deferred/local mathematical support | `PaperLogic.Support` | physics framework axioms | Mathematical support is not presented as physics input |
| `PhysicsLogic.MathSupport.Spectral` | Discrete spectrum, finite multiplicity, ground-state support schemas | `MathSupport.Basic`, `Quantum` lightly | spectral theorem development | Witten index tests can cite spectrum assumptions |
| `PhysicsLogic.MathSupport.Trace` | Trace-class, graded trace, heat-kernel trace support schemas | `MathSupport.Basic`, `Quantum` lightly | full trace-class operator theory | Trace assumptions are explicit and source-independent |
| `PhysicsLogic.MathSupport.Torus` | Torus topology/cohomology support schemas needed by physics modules | `MathSupport.Basic` | full algebraic topology | Gauge torus modules can cite external support |
| `PhysicsLogic.MathSupport.Groups` | Lie group/global-form/center support schemas | `MathSupport.Basic`, `Symmetries` lightly | full Lie theory formalization | Gauge group metadata avoids fake proofs |

Design rule:

- `MathSupport` records support interfaces and source/proof status. It should
  almost never contain long theorem-proving developments.

#### Physical Object Layer

| Module | Owns | Must Preserve | Paper Tests |
| --- | --- | --- | --- |
| `PhysicsLogic.Units` | Semantic unit aliases and unit-system conventions | units are not untyped scalars when dimensions matter | all domain modules |
| `PhysicsLogic.SpaceTime` | spacetime points, causal structure, metric data, conformal data | causal/metric assumptions are explicit | Weinberg-Witten, AMPS |
| `PhysicsLogic.Symmetries` | Lorentz/Poincare/super-Poincare/discrete symmetry interfaces | group actions and invariance statements are not slogans | Weinberg-Witten, WittenConstraints |
| `PhysicsLogic.Quantum` | states, operators, measurements, density operators, expectation values | states/operators are not scalar stand-ins | Bell, AMPS, WittenConstraints |
| `PhysicsLogic.QuantumInformation` | entropy, channels, correlations, entanglement, information theorems | entropy inequalities are support/theorems, not hidden axioms | AMPS |
| `PhysicsLogic.ClassicalFieldTheory` | classical fields, actions, Euler-Lagrange, Noether, gauge fields | actions are functionals; Noether data are typed | WittenConstraints, VafaWitten |

#### Gauge-Theory Layer

| Module | Owns | Key Types | Paper Tests |
| --- | --- | --- | --- |
| `ClassicalFieldTheory/GaugeTheory/Bundles` | gauge-group and principal-bundle-shaped metadata | `GaugeGroupData`, `PrincipalBundleData`, `GaugeTransformationData` | WittenConstraints |
| `ClassicalFieldTheory/GaugeTheory/FlatConnections` | connection data and flatness support | `ConnectionData`, `FlatConnectionData` | WittenConstraints, VafaWitten |
| `ClassicalFieldTheory/GaugeTheory/Holonomy` | commuting and almost-commuting holonomy tuples | `CommutingHolonomyTuple`, `TwistedHolonomyTuple`, `HolonomySectorData` | WittenConstraints, VafaWitten |
| `ClassicalFieldTheory/GaugeTheory/BoundaryConditions` | spin and gauge boundary-condition interfaces | `GaugeBoundaryConditionData`, `ThreeTorusBoundaryCondition` | WittenConstraints |
| `QFT/GaugeTheory/YangMills` | quantum Yang-Mills framework data | `YangMillsTheoryData`, `PureYangMillsData` | WittenConstraints, VafaWitten |
| `QFT/GaugeTheory/VectorLike` | vector-like gauge theory assumptions and positivity contexts | `VectorLikeGaugeTheory`, `PositivityContext` | VafaWitten |
| `QFT/GaugeTheory/Instantons` | instanton-number and semiclassical sector metadata | `InstantonSectorData`, `InstantonMeasureSupport` | WittenConstraints |
| `QFT/GaugeTheory/ThetaVacua` | theta angle and vacuum-sector data | `ThetaAngleData`, `ThetaVacuumData` | VafaWitten, WittenConstraints |
| `QFT/GaugeTheory/GlobalForms` | global forms, center fluxes, torus sector families | `GaugeGlobalFormData`, `CenterFluxData`, `GaugeSectorFamily` | WittenConstraints |

Representative Lean shape:

```lean
namespace PhysicsLogic.QFT.GaugeTheory

structure GaugeGlobalFormData where
  id : String
  gaugeGroup : ClassicalFieldTheory.GaugeTheory.GaugeGroupData
  simplyConnectedCoverLabel : Option String
  quotientCenterLabel : Option String
  globalFormSupport : PaperLogic.SupportId
  lineOperatorCaveats : List String

structure GaugeSectorFamily where
  id : String
  globalForm : GaugeGlobalFormData
  Sector : Type v
  sectorSupport : Sector -> PaperLogic.SupportId
  twistedSectorStatus : TwistedSectorStatus := TwistedSectorStatus.unknown
  twistedSectorSupport : Option PaperLogic.SupportId := none
  classificationSupport : PaperLogic.SupportId

structure YangMillsTheoryData where
  id : String
  gaugeGroup : ClassicalFieldTheory.GaugeTheory.GaugeGroupData
  FieldConfiguration : Type v
  Curvature : Type u
  ActionDensity : Type v
  ActionValue : Type w
  curvatureOf : FieldConfiguration -> Curvature
  curvatureQuadraticDensity : Curvature -> ActionDensity
  integrateActionDensity : ActionDensity -> ActionValue
  actionFunctional : FieldConfiguration -> ActionValue
  gaugeEquivalence : FieldConfiguration -> FieldConfiguration -> Prop
  yangMillsActionFormula :
    ∀ cfg,
      actionFunctional cfg =
        integrateActionDensity (curvatureQuadraticDensity (curvatureOf cfg))
  actionGaugeInvariant :
    ∀ cfg cfg',
      gaugeEquivalence cfg cfg' -> actionFunctional cfg = actionFunctional cfg'
  spacetimeDimension : Nat

end PhysicsLogic.QFT.GaugeTheory
```

#### Supersymmetry Layer

| Module | Owns | Key Types | Paper Tests |
| --- | --- | --- | --- |
| `QFT/Supersymmetry/Basic` | fermion parity, grading, supersymmetric state-space metadata | `FermionParity`, `Z2GradedStateSpace` | WittenConstraints |
| `QFT/Supersymmetry/Algebra` | supercharges, Hamiltonian relation, central-charge slots | `SupersymmetryAlgebraData` | WittenConstraints |
| `QFT/Supersymmetry/QuantumMechanics` | supersymmetric quantum mechanics framework | `SUSYQuantumMechanics` | WittenConstraints |
| `QFT/Supersymmetry/Index` | Witten index data and support assumptions | `WittenIndexData`, `IndexSupport` | WittenConstraints |
| `QFT/Supersymmetry/MultipletPairing` | positive-energy boson/fermion pairing claims | `PositiveEnergyPairingData` | WittenConstraints |
| `QFT/Supersymmetry/BoundaryConditions` | SUSY-preserving spin/boundary conditions | `SUSYBoundaryConditionData` | WittenConstraints |
| `QFT/Supersymmetry/Compactification` | compactification and finite-volume regulator data | `SupersymmetricCompactification` | WittenConstraints |
| `QFT/Supersymmetry/SYM4d` | four-dimensional `N = 1` SYM framework data | `FourDimensionalN1SYMData` | WittenConstraints |
| `QFT/Supersymmetry/WittenIndex` | reusable theorem statements about index invariance and obstruction | `IndexObstructionClaim`, `IndexInvarianceClaim` | WittenConstraints |

Representative Lean shape:

```lean
namespace PhysicsLogic.QFT.Supersymmetry

structure SupersymmetryAlgebraData (State : Type u) where
  supercharges : Type v
  actsOnState : supercharges -> State -> State
  Hamiltonian : State -> State
  fermionParity : State -> FermionParity
  centralTerms : List String

def OddSupercharges {State : Type u} (alg : SupersymmetryAlgebraData State) : Prop :=
  ∀ Q s, alg.fermionParity (alg.actsOnState Q s) ≠ alg.fermionParity s

structure SupersymmetryAlgebraSupport
    {State : Type u} (alg : SupersymmetryAlgebraData State) where
  oddSupercharges : PaperLogic.SupportId
  anticommutatorClosesOnHamiltonian : PaperLogic.SupportId

structure IndexSupport (sys : SUSYQuantumMechanics) where
  traceSupport : PaperLogic.SupportId
  spectrumSupport : PaperLogic.SupportId
  pairingSupport : PaperLogic.SupportId
  deformationSupport : Option PaperLogic.SupportId := none

structure IndexObstructionClaim (sys : SUSYQuantumMechanics) where
  indexData : WittenIndexData sys
  nonzeroIndexSupport : PaperLogic.SupportId
  unbrokenSupersymmetryPredicate : String
  proofStatus : PaperLogic.ClaimStatus

end PhysicsLogic.QFT.Supersymmetry
```

Design rule:

- `IndexObstructionClaim` should not define "unbroken supersymmetry." It should
  connect a reusable definition of unbroken supersymmetry to the index support.

#### QFT Framework Layer

| Module Family | Owns | Hardening Direction | Paper Tests |
| --- | --- | --- | --- |
| `QFT/Wightman` | Lorentzian operator-valued distribution framework | classify deferred theorem inputs | WeinbergWitten |
| `QFT/AQFT` | local algebra framework, representations, superselection | expose algebraic-observable paradigm | AMPS, future AQFT tests |
| `QFT/Euclidean` | Schwinger functions, OS axioms, reflection positivity | OS bridge metadata | VafaWitten, archived Glimm-Jaffe |
| `QFT/PathIntegral` | action/measure/path-integral formal interfaces | complex actions and Euclidean restrictions separated | VafaWitten, StringTheory |
| `QFT/Renormalization` | regularized measures, bare Lagrangians, coupling/operator renormalization | counterterms as term roles; physical couplings/operators defined by prescriptions | cTheorem, future perturbative QFT tests |
| `QFT/RG` | scales, flows, fixed points, c/a/F-theorem interfaces | naturalness and monotonicity support explicit | cTheorem |
| `QFT/CFT` | conformal kinematics, Virasoro, bootstrap, modularity | crossing/modularity assumptions categorized | cTheorem, StringTheory |
| `QFT/BV` | BV/BRST gauge-fixing framework | algebraic versus physical gauge assumptions separated | StringTheory |
| `QFT/TQFT` | bordisms, categories, modular tensor categories | categorical support versus phase interpretation separated | future topological phases |
| `QFT/Smatrix` | scattering states, LSZ/Haag-Ruelle data | asymptotic-state assumptions explicit | WeinbergWitten |

#### Bridge Layer

| Bridge | Source | Target | Must Record | Tests |
| --- | --- | --- | --- | --- |
| OS reconstruction | Euclidean QFT | Wightman QFT | reflection positivity, Euclidean invariance, growth bounds, reconstruction caveats | archived Glimm-Jaffe, future constructive QFT |
| Wick rotation | Lorentzian path integral | Euclidean path integral | contour/analyticity/support caveats | VafaWitten, QFT path-integral modules |
| BV to BRST | BV master equation | BRST cohomology | gauge-fixing choice, cohomological equivalence conditions | StringTheory/BV |
| RG to universality | microscopic model | universality class | relevant/irrelevant assumptions, basin caveats | cTheorem, condensed matter tests |
| Semiclassical gravity to QI | black-hole EFT | entropy/entanglement claims | subsystem factorization, observer assumptions, EFT validity | AMPS |
| Worldsheet to spacetime | worldsheet CFT/string perturbation | spacetime scattering/effective theory | BRST cohomology, modular integration, background assumptions | StringTheory |
| AdS/CFT dictionary | gravity/string background | boundary CFT | operator map, large-N/strong-coupling limits, protected-sector caveats | StringTheory |

Bridge acceptance:

- Every bridge has a `BridgeHeader`.
- Every paper conclusion using a bridge lists it as a dependency.
- Every bridge states losses/caveats even when the working proposition is an
  implication.

#### Paper Test Layer

| Paper File | Tests Library Areas | It Should Not Own |
| --- | --- | --- |
| `Papers/Bell.lean` | conflict schema, finite quantum measurement data, locality paradigm | reusable quantum measurement framework |
| `Papers/WittenConstraints.lean` | supersymmetry index, gauge global forms, compactification, hidden assumptions | reusable SUSY or gauge-theory definitions |
| `Papers/WeinbergWitten.lean` | no-go schema, Wightman/Smatrix/stress-tensor interfaces, analytic bridge metadata | reusable Wightman theorem statements |
| `Papers/AMPS.lean` | paradigm-heavy conflict sets, QI/semiclassical-gravity bridge | reusable entropy inequalities |
| `Papers/VafaWitten.lean` | vector-like gauge theory, Euclidean positivity, symmetry-breaking assumptions | reusable positivity framework |
| `Papers/Coleman2D.lean` | low-dimensional obstruction, IR assumptions, distributional support | reusable CFT/RG definitions |
| `Papers/cTheorem.lean` | RG monotonicity, positivity support, source faithfulness | reusable RG framework |
| `Papers/Kolmogorov.lean` | probability support as mathematical infrastructure | core probability library |

#### Documentation And Index Layer

| File | Owns | Update Trigger |
| --- | --- | --- |
| `README.md` | project scope, build targets, strict/paper split | target changes, new major module lane |
| `ASSUMPTIONS.md` | assumption/support catalog | registry changes |
| `docs/development.md` | local workflow and module-addition guide | workflow changes |
| `docs/indexes/claims.md` | claim atlas | new claim records |
| `docs/indexes/frameworks.md` | framework atlas | new framework contexts |
| `docs/indexes/paradigms.md` | paradigm atlas | new paradigm contexts |
| `docs/indexes/supports.md` | support/assumption atlas | new support headers |
| `docs/indexes/bridges.md` | bridge atlas | new bridge records |
| `docs/indexes/conflicts.md` | no-go/conflict atlas | new conflict records |
| `docs/indexes/paper-coverage.md` | paper maturity and coverage map | paper coverage changes |

### Complete Rewrite Work Packages

These work packages are the intended implementation units. Each package should
be small enough to build locally and review semantically, while still producing
a coherent library improvement. They are grouped views of the authoritative
patch queue below, not a separate chronology.

#### Package P0: Stabilize Current Baseline

Purpose:

- Confirm the active library still builds after deprecated paper material is
  outside the Lean source tree.
- Make the first code patch reviewable by separating current cleanup and
  architecture-documentation changes from the rewrite itself.
- Record current counts and known paper-test debt.

Tasks:

1. Keep `deprecated/` ignored and outside active imports.
2. Confirm `PhysicsLogic.Papers.lean` imports only active paper tests.
3. Confirm current `sorry` occurrences are confined to `Papers/`.
4. Document the current reference cache in `references/papers/README.md`.
5. Keep `blueprint.md` as the architecture source of truth.
6. Commit or explicitly stage the deprecated-paper cleanup, `.gitignore`,
   `README.md`, `PhysicsLogic/Papers.lean`, and `blueprint.md` before starting
   the PaperLogic rewrite.

Acceptance:

- `PhysicsLogic.Core`, `PhysicsLogic.Papers`, and `PhysicsLogic` build locally.
- Active Lean source contains no references to archived paper modules.
- Current paper-test incompleteness is documented as paper-test debt, not core
  library failure.
- The working tree clearly separates baseline cleanup from new implementation
  patches.

#### Package P1: PaperLogic Skeleton

Purpose:

- Provide the typed metadata kernel for support, provenance, claim graphs,
  frameworks, paradigms, bridges, conflicts, and coverage.

Files:

```text
PhysicsLogic/PaperLogic.lean
PhysicsLogic/PaperLogic/Basic.lean
PhysicsLogic/PaperLogic/Source.lean
PhysicsLogic/PaperLogic/Levels.lean
PhysicsLogic/PaperLogic/Support.lean
PhysicsLogic/PaperLogic/Framework.lean
PhysicsLogic/PaperLogic/Paradigm.lean
PhysicsLogic/PaperLogic/Claim.lean
PhysicsLogic/PaperLogic/Dependency.lean
PhysicsLogic/PaperLogic/Bridge.lean
PhysicsLogic/PaperLogic/Conflict.lean
PhysicsLogic/PaperLogic/Coverage.lean
```

Tasks:

1. Add typed IDs and the minimal status/origin enums listed in taxonomy discipline.
2. Add source locators and paper records.
3. Add support origins, support headers, and `SupportToken`.
4. Add claim, dependency, bridge, conflict, and coverage records.
5. Add minimal helper predicates and projection lemmas.
6. Add `PhysicsLogic.PaperLogic` to `PhysicsLogic.Core`.

Acceptance:

- The skeleton builds without importing paper modules.
- The skeleton contains no domain-specific physics shortcuts.
- A toy claim can be represented with source, support, framework, and coverage
  metadata.

#### Package P2: Bell Paper Pilot

Purpose:

- Validate the minimal `PaperLogic` schema on the smallest serious paper test
  before building Witten-specific infrastructure.

File:

```text
PhysicsLogic/Papers/Bell.lean
```

Tasks:

1. Add a `Meta` namespace with `paperId`, `paper`, source locators, support
   headers, claim headers, dependency graph, and coverage.
2. Record locality, hidden-variable realism, outcome definiteness, and quantum
   singlet prediction as explicit support metadata.
3. Attach `FormalClaim` records to CHSH, quantum prediction, and no-go
   statements that already exist or can be stated locally.
4. Add a `FormalConflict` record for the named inconsistent set.
5. Keep reusable quantum-measurement vocabulary out of `Papers/Bell.lean`;
   move it to `Quantum/` if the pilot exposes a genuine missing interface.

Acceptance:

- Bell builds as a `representationTest`.
- The Bell pilot uses only the minimal `PaperLogic` subset unless a missing
  declaration is clearly justified by the paper.
- The result becomes the concrete guide for the next paper test.

#### Package P3: Catalog And Registry Classification

Purpose:

- Make framework and paradigm IDs stable and queryable without forcing every
  module to invent its own strings.

Files:

```text
PhysicsLogic/PaperLogic/Catalog/Frameworks.lean
PhysicsLogic/PaperLogic/Catalog/Paradigms.lean
PhysicsLogic/Assumptions.lean
ASSUMPTIONS.md
```

Tasks:

1. Add framework IDs for Wightman QFT, AQFT, Euclidean/OS QFT, Wilsonian RG,
   CFT, finite-dimensional quantum mechanics, supersymmetric quantum mechanics,
   `4d N = 1` SYM, semiclassical gravity, and perturbative string theory.
2. Add paradigm IDs for measurement, observables, locality, naturalness,
   effective description, gauge redundancy, and finite-volume inference.
3. Keep bridge and paper catalogs out of the first pass unless two paper tests
   demonstrate that shared bridge or paper metadata must move there.
4. Extend assumption registry entries with support origin/status.
5. Update `ASSUMPTIONS.md`.

Acceptance:

- Every existing `AssumptionId.*` has an origin and status.
- Mathematical support is distinguishable from physics framework input.
- Paper modules can cite catalog IDs rather than raw strings.

#### Package P4: MathSupport Thin Layer

Purpose:

- Give the library a principled way to refer to mathematics it imports or
  assumes without pretending to prove it internally.

Files:

```text
PhysicsLogic/MathSupport.lean
PhysicsLogic/MathSupport/Basic.lean
PhysicsLogic/MathSupport/Spectral.lean
PhysicsLogic/MathSupport/Trace.lean
PhysicsLogic/MathSupport/Torus.lean
PhysicsLogic/MathSupport/Groups.lean
```

Tasks:

1. Add `MathSupportClaim` using `PaperLogic.SupportStatus`.
2. Add trace support schemas for graded traces and heat-kernel traces.
3. Add spectral support schemas for discrete spectra, finite multiplicities,
   and normalizable zero-energy states.
4. Add torus support schemas for `T^n`, flat bundles, cohomology labels, and
   spin structures, without proving topology.
5. Add group support schemas for centers, global forms, maximal tori, and
   commuting tuples.

Acceptance:

- Witten-index infrastructure can cite trace/spectrum support explicitly.
- Gauge-theory modules can cite torus/group classification support explicitly.
- `MathSupport` remains a support layer, not a replacement for Mathlib.

#### Package P5: Supersymmetry Core

Purpose:

- Build reusable supersymmetry infrastructure independent of Witten 1982.

Files:

```text
PhysicsLogic/QFT/Supersymmetry.lean
PhysicsLogic/QFT/Supersymmetry/Basic.lean
PhysicsLogic/QFT/Supersymmetry/Algebra.lean
PhysicsLogic/QFT/Supersymmetry/QuantumMechanics.lean
PhysicsLogic/QFT/Supersymmetry/Index.lean
PhysicsLogic/QFT/Supersymmetry/MultipletPairing.lean
PhysicsLogic/QFT/Supersymmetry/BoundaryConditions.lean
PhysicsLogic/QFT/Supersymmetry/Compactification.lean
PhysicsLogic/QFT/Supersymmetry/SYM4d.lean
PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean
```

Tasks:

1. Define fermion parity and graded state-space metadata.
2. Define supersymmetry algebra data with supercharges, Hamiltonian, parity,
   closure relation, and optional central terms.
3. Define supersymmetric quantum mechanics as a framework object.
4. Define Witten index data with trace formula, beta independence, positive
   energy cancellation, and zero-energy difference claims.
5. Define positive-energy pairing support.
6. Define supersymmetry-preserving boundary-condition data.
7. Define compactification/regulator data.
8. Define `4d N = 1` SYM framework data at the abstraction level needed by
   paper logic.
9. Define index obstruction and index invariance claim records.

Acceptance:

- The Witten index can be stated without importing a paper module.
- The distinction between index definition, trace support, pairing support, and
  interpretation as SUSY-breaking obstruction is explicit.
- Boundary conditions and compact regulators are typed data, not prose.

#### Package P6: Gauge And Torus Core

Purpose:

- Provide reusable gauge-theory and torus-sector infrastructure needed by
  supersymmetric gauge theory, Vafa-Witten, and future QFT paper tests.

Files:

```text
PhysicsLogic/ClassicalFieldTheory/GaugeTheory.lean
PhysicsLogic/ClassicalFieldTheory/GaugeTheory/Bundles.lean
PhysicsLogic/ClassicalFieldTheory/GaugeTheory/FlatConnections.lean
PhysicsLogic/ClassicalFieldTheory/GaugeTheory/Holonomy.lean
PhysicsLogic/ClassicalFieldTheory/GaugeTheory/BoundaryConditions.lean
PhysicsLogic/QFT/GaugeTheory.lean
PhysicsLogic/QFT/GaugeTheory/YangMills.lean
PhysicsLogic/QFT/GaugeTheory/VectorLike.lean
PhysicsLogic/QFT/GaugeTheory/Instantons.lean
PhysicsLogic/QFT/GaugeTheory/ThetaVacua.lean
PhysicsLogic/QFT/GaugeTheory/GlobalForms.lean
```

Tasks:

1. Add gauge bundle and local trivialization metadata.
2. Add flat connection and holonomy data.
3. Add ordinary commuting holonomy triples.
4. Add almost-commuting/twisted holonomy triples.
5. Add global form, center, and flux label data.
6. Add Yang-Mills framework data with action-as-functional semantics.
7. Add vector-like gauge theory and positivity contexts.
8. Add instanton and theta-vacuum metadata.

Acceptance:

- `T^3` gauge sectors can be represented without paper-local hacks.
- Twisted boundary conditions and almost-commuting holonomies are separate from
  ordinary commuting holonomies.
- Vafa-Witten and WittenConstraints can share gauge-theory vocabulary.

#### Package P7: Witten 1982 Paper Test

Purpose:

- Stress-test the reusable library on a paper with many hidden assumptions.

File:

```text
PhysicsLogic/Papers/WittenConstraints.lean
```

Tasks:

1. Add `Meta.paper` and source locators for the 1982 PDF scan.
2. Add support headers for trace, spectrum, pairing, compact regulator,
   boundary conditions, gauge sectors, semiclassical reduction, and
   finite-volume inference.
3. Add framework data connecting `4d N = 1` SYM to compactified supersymmetric
   quantum mechanics.
4. Add claim records for index definition, beta independence, positive-energy
   cancellation, nonzero-index obstruction, and source-stated SYM index.
5. Add dependency graph.
6. Add coverage map with omitted material and `needsSourceReview` markers.
7. Manually review the 1982 PDF scan before promoting beyond
   `representationTest`; every checklist item must be tied to a source locator,
   companion-literature note, or formalizer-interpretation marker.
8. Move any reusable concept discovered here back into `QFT/Supersymmetry`,
   `QFT/GaugeTheory`, `MathSupport`, or `PaperLogic`.

Acceptance:

- The paper file contains no reusable core definitions that should live
  elsewhere.
- Every hidden assumption appears as support metadata or an explicit theorem
  hypothesis.
- The paper can be incomplete while still being an honest test of the library.

#### Package P8: Existing Paper Retrofitting

Purpose:

- Use existing active paper modules to test the same library interfaces from
  different angles.

Order:

1. `WeinbergWitten`: Lorentzian QFT/no-go/analytic bridge test.
2. `AMPS`: paradigm-heavy conflict test.
3. `VafaWitten`: Euclidean positivity/vector-like gauge theory test.
4. `cTheorem`: RG monotonicity and source-faithfulness test.
5. `Coleman2D`: low-dimensional obstruction and distributional-support test.
6. `Kolmogorov`: probability-as-support test.

Acceptance:

- Each active paper file has a `Meta` namespace with paper record, main claim
  records, support headers, and coverage map.
- No paper file is judged mature by theorem count alone.
- Reusable concepts discovered during retrofit migrate to library modules.

#### Package P9: Local Indexes And Development Docs

Purpose:

- Make the library navigable as a physics-logic atlas.

Files:

```text
docs/development.md
docs/indexes/claims.md
docs/indexes/papers.md
docs/indexes/frameworks.md
docs/indexes/paradigms.md
docs/indexes/supports.md
docs/indexes/bridges.md
docs/indexes/conflicts.md
docs/indexes/paper-coverage.md
```

Tasks:

1. Add a local development workflow page.
2. Add manually maintained indexes after the first paper metadata pass.
3. Record current module maturity.
4. Record known semantic debts separately from proof debts.
5. Keep index entries short enough to maintain by hand until local generation is
   worth adding.

Acceptance:

- A contributor can locate a framework, support assumption, bridge, or paper
  claim without grepping the whole repository.
- Documentation reflects the current checkout.

#### Package P10: Soundness Review Pass

Purpose:

- Audit hardened library modules for semantic correctness.

Tasks:

1. Review object semantics in every new core module.
2. Check that unresolved content is `Prop`-typed support, not `Bool`.
3. Check that action-like objects are functionals.
4. Check that states/operators/bundles/holonomies retain their semantic roles.
5. Check that mathematical support is classified as mathematical support.
6. Check that framework claims are not silently paradigm claims.
7. Check that paper tests do not own reusable library semantics.

Acceptance:

- Reviewed modules have `ModuleContract` maturity at least
  `interfaceCandidate`.
- Paper-tested modules can be promoted to `paperTested`.
- Hardened modules have no known critical semantic flaw left undocumented.

### API And Namespace Contracts

The rewrite should follow stable namespaces from the beginning. Renaming public
names later will make source locators, indexes, and paper coverage harder to
maintain.

#### Namespace Rules

```text
PhysicsLogic.PaperLogic
PhysicsLogic.PaperLogic.Catalog
PhysicsLogic.MathSupport
PhysicsLogic.QFT.GaugeTheory
PhysicsLogic.QFT.Supersymmetry
PhysicsLogic.Papers.<PaperName>
PhysicsLogic.Papers.<PaperName>.Meta
PhysicsLogic.Papers.<PaperName>.FrameworkData
PhysicsLogic.Papers.<PaperName>.Claims
PhysicsLogic.Papers.<PaperName>.Evidence
```

Rules:

- `Meta` contains paper records, source locators, claim headers, support
  headers, dependency graph, and coverage.
- `FrameworkData` contains paper-specific instantiations of reusable framework
  types.
- `Claims` contains paper-specific propositions and theorem statements.
- `Evidence` connects Lean declarations to `FormalClaim` records.
- Reusable definitions discovered in `FrameworkData` or `Claims` must move into
  a library lane before the paper is promoted beyond `representationTest`.

#### Required Declarations For Every Paper Test

Every serious paper test should eventually expose the following declarations.
Names may vary slightly, but the shape should not.

```lean
namespace PhysicsLogic.Papers.SomePaper.Meta

def paperId : PaperLogic.PaperId := ...
def paper : PaperLogic.PaperRecord := ...

def mainSources : List PaperLogic.SourceLocator := ...
def supportHeaders : List PaperLogic.SupportHeader := ...
def claimHeaders : List PaperLogic.ClaimHeader := ...
def dependencyEdges : List PaperLogic.DependencyEdge := ...
def dependencyGraph : PaperLogic.DependencyGraph := ...
def coverage : PaperLogic.PaperCoverage := ...

end PhysicsLogic.Papers.SomePaper.Meta
```

Paper-test acceptance:

- `paper.sourcePath` points to `references/papers/...` when a local source cache
  exists.
- Every main theorem-like declaration has a corresponding `FormalClaim`.
- Every paper-specific assumption appears in `supportHeaders`.
- Every hidden framework or paradigm commitment appears in dependencies.
- `coverage.omittedMaterial` is nonempty unless the paper is truly source
  reviewed.

#### Required Declarations For Reusable Framework Modules

Every reusable framework module should eventually expose a `ModuleContract` and
at least one framework context or typed object interface.

Representative shape:

```lean
namespace PhysicsLogic.QFT.Supersymmetry

def moduleContractIndex : PaperLogic.ModuleContract :=
  { moduleName := ``PhysicsLogic.QFT.Supersymmetry.Index
    lane := PaperLogic.LibraryLane.technicalFramework
    maturity := PaperLogic.ModuleMaturity.interfaceCandidate
    allowedImports :=
      [``PhysicsLogic.PaperLogic, ``PhysicsLogic.MathSupport]
    exportedConcepts :=
      ["WittenIndexData", "IndexSupport", "IndexObstructionClaim"]
    forbiddenPatterns :=
      ["axiom", "sorry", "Bool claim fields", "True placeholders"]
    requiredPaperTests :=
      [{ value := "paper.witten.constraints_susy_breaking.1982" }]
    notes := "Reusable Witten-index framework; paper-specific source claims live in Papers." }

end PhysicsLogic.QFT.Supersymmetry
```

Design rule:

- Contracts are metadata and can start as ordinary `def`s.
- A missing contract does not block initial sketches, but no module should be
  marked `hardened` without one.

#### Public API Stability Levels

Use these labels in module comments and `ModuleContract.notes`.

```text
internalSketch
  May change freely. Do not cite from paper metadata.

candidateAPI
  Reasonable to use in one paper test. Expect revision.

paperTestedAPI
  Exercised by at least one serious paper test and semantic review.

hardenedAPI
  Stable enough for other modules and docs indexes.
```

Rules:

- `PaperLogic.Basic`, `Source`, `Support`, `Claim`, and `Coverage` should reach
  `hardenedAPI` before broad paper retrofitting.
- `QFT.Supersymmetry.Index` and `QFT.GaugeTheory.GlobalForms` should reach
  `paperTestedAPI` only after the Witten 1982 test.
- `Bridge` APIs should reach `paperTestedAPI` only after at least one real
  bridge-heavy paper test.

### Data Invariant Contracts

These invariants are not all enforced by Lean in the first pass, but the design
should make them easy to audit.

#### IDs

- IDs are stable once introduced.
- IDs are lowercase dotted strings.
- IDs include a lane prefix: `paper`, `claim`, `support`, `framework`,
  `paradigm`, or `bridge`.
- Paper-local IDs include a paper namespace component.
- Registry IDs are not changed to improve wording; add a new ID and deprecate
  the old one when semantics change.

Examples:

```text
paper.witten.constraints_susy_breaking.1982
claim.witten1982.index_definition
support.witten1982.trace_class_heat_operator
framework.qft.four_d_n1_sym
paradigm.gauge.redundancy
bridge.qft.os_to_wightman
```

#### Source Locators

- `SourceRelation.directStatement` means the paper directly says the claim.
- `SourceRelation.normalizedFormalStatement` means the Lean proposition is a
  faithful normalization.
- `SourceRelation.formalizerInterpretation` means the source does not directly
  assert the claim in that form.
- Image scans may use page-level locators with local descriptions.
- A paper test may not be marked `sourceReviewed` while important locators are
  `needsSourceReview`.

#### Support

- `SupportToken id origin P` is used when the ID/origin must remain visible in
  the theorem signature.
- Existing `PhysicsAssumption AssumptionId.* P` remains acceptable for
  compatibility, but new paper-test APIs should prefer `SupportToken`.
- Support origin must match role:
  - `mathematicalSupport` for imported, external, or locally proved math,
  - `technicalFramework` or `physicsLiterature` for framework input,
  - `philosophicalParadigm` for conceptual assumptions,
  - `bridge` for cross-framework translation assumptions,
  - `convention` for units, signs, normalizations, spin structures, and
    boundary-condition conventions.

#### Claims

- `FormalClaim P` should use a proposition `P` that is meaningful without
  reading the metadata.
- Metadata explains provenance, status, and dependencies; it does not rescue a
  meaningless proposition.
- A Lean theorem attached to a claim requires a corresponding `ClaimEvidence`
  with `EvidenceKind.leanStatement`.
- `FaithfulnessStatus.strengthened` requires notes explaining why the stronger
  statement is justified.
- `FaithfulnessStatus.weakened` requires notes explaining what source content is
  missing.

#### Coverage

- `PaperCoverage.maturity` must not exceed the weakest important source section.
- A paper with no dependency graph cannot be `logicComplete`.
- A paper with source locators only in reading notes cannot be `sourceReviewed`.
- A paper with major omitted definitions cannot be `frameworkComplete`.

### Minimal Helper API

The implementation should include small helper constructors only where they
reduce boilerplate without hiding semantics.

Representative helpers:

```lean
namespace PhysicsLogic.PaperLogic

def mkPaperId (s : String) : PaperId := { value := s }
def mkSupportId (s : String) : SupportId := { value := s }
def mkConflictId (s : String) : ConflictId := { value := s }

/-- Compatibility constructor: marks the result as legacy audit debt. -/
def mkClaimId (s : String) : ClaimId := PhysicsLogic.Philosophy.mkClaimId s

def mkCanonicalClaimId (id : CanonicalClaimId) : ClaimId :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId id

def mkAdhocClaimId (s rationale sourceTag : String) : ClaimId :=
  PhysicsLogic.Philosophy.mkAdhocClaimId s rationale sourceTag

def mkCanonicalBridgeId (id : CanonicalBridgeId) : BridgeId :=
  PhysicsLogic.Philosophy.mkCanonicalBridgeId id

def mkAdhocBridgeId (s rationale sourceTag : String) : BridgeId :=
  PhysicsLogic.Philosophy.mkAdhocBridgeId s rationale sourceTag

def sourcePage
    (paper : PaperId) (relation : SourceRelation)
    (page description : String) : SourceLocator :=
  { paper := paper
    relation := relation
    page := some page
    description := description }

def paperClaim
    (id : ClaimId) (source : SourceLocator) (role : ClaimRole)
    (status : ClaimStatus) (faithfulness : FaithfulnessStatus)
    (summary : String) (P : Prop) : FormalClaim P :=
  { header :=
      { id := id
        paper := source.paper
        source := source
        role := role
        status := status
        faithfulness := faithfulness
        summary := summary } }

def ClaimHeader.hasSupport (claim : ClaimHeader) (support : SupportId) : Prop :=
  support ∈ claim.supports

def ClaimHeader.usesFramework (claim : ClaimHeader) (framework : FrameworkId) : Prop :=
  framework ∈ claim.frameworks

def ClaimHeader.usesParadigm (claim : ClaimHeader) (paradigm : ParadigmId) : Prop :=
  paradigm ∈ claim.paradigms

def ClaimHeader.dependsOn (claim : ClaimHeader) (dependency : ClaimId) : Prop :=
  dependency ∈ claim.dependencies

end PhysicsLogic.PaperLogic
```

Helper rule:

- Helpers may fill empty lists for early sketches, but serious paper tests must
  replace those empty fields with real dependencies before promotion.
- For `partialFormalMap` and higher, `Maturity.requiresClaimDependencies`
  applies: main claim headers should have nonempty framework/support/dependency
  metadata unless the coverage notes explain why the claim is genuinely
  dependency-free.

### Paper Test Promotion Criteria

Paper files move through maturity levels only when these conditions are met.

```text
exampleSketch
  Builds and contains at least one meaningful proposition or theorem.

representationTest
  Has paper metadata, at least one source locator, at least one support header,
  and at least one formal claim.

sourceInventoried
  Main sections have source locators and omitted material is listed.

partialFormalMap
  Main claims have propositions, support dependencies, and framework contexts.

frameworkComplete
  Reusable framework concepts have been moved out of the paper file.

logicComplete
  Main dependency graph is present and no major hidden assumption is untracked.

sourceReviewed
  Source locators and faithfulness statuses have been checked against the source.
```

Promotion rule:

- A paper can be an excellent test fixture without being `logicComplete`.
- A paper's low maturity is acceptable if the missing pieces are explicit.
- The order is `exampleSketch < representationTest < sourceInventoried <
  partialFormalMap < frameworkComplete < logicComplete < sourceReviewed`.
  `PaperCoverage.maturity` should not exceed the weakest important source
  section under this order.

### Module Contracts

The first implementation pass should create these files with stable public
interfaces and minimal proofs.

```text
PhysicsLogic/PaperLogic/
  Basic.lean
  Source.lean
  Levels.lean
  Support.lean
  Framework.lean
  Paradigm.lean
  Claim.lean
  Dependency.lean
  Bridge.lean
  Conflict.lean
  Coverage.lean
  Catalog/
    Frameworks.lean
    Paradigms.lean
```

The `Catalog/` files should start small. They are for standard reusable IDs and
plain metadata, not for domain definitions.

### Basic.lean

Purpose: common IDs, names, stable tags, and small status enums.

Use typed wrappers around strings for new APIs. Keep string-backed IDs for grep
friendliness, but do not let paper IDs, claim IDs, framework IDs, and support
IDs be accidentally interchangeable.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

structure PaperId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure ClaimId where
  value : String
  canonical : Option CanonicalClaimId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure SupportId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure FrameworkId where
  value : String
  canonical : Option CanonicalFrameworkId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure ParadigmId where
  value : String
  canonical : Option CanonicalParadigmId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure BridgeId where
  value : String
  canonical : Option CanonicalBridgeId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure ConflictId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure HumanName where
  short : String
  full : String
deriving Repr, Inhabited

inductive Maturity where
  | scratch
  | exampleSketch
  | representationTest
  | sourceInventoried
  | partialFormalMap
  | frameworkComplete
  | logicComplete
  | sourceReviewed
deriving DecidableEq, Repr

def Maturity.rank : Maturity -> ℕ
  | .scratch => 0
  | .exampleSketch => 1
  | .representationTest => 2
  | .sourceInventoried => 3
  | .partialFormalMap => 4
  | .frameworkComplete => 5
  | .logicComplete => 6
  | .sourceReviewed => 7

def Maturity.le (a b : Maturity) : Prop :=
  a.rank ≤ b.rank

def Maturity.requiresClaimDependencies (m : Maturity) : Prop :=
  Maturity.le Maturity.partialFormalMap m

end PhysicsLogic.PaperLogic
```

ID naming convention:

```text
paper.bell.1964
paper.amps.2013
paper.weinberg_witten.1980

claim.bell.chsh_inequality
claim.bell.no_finite_lhvt_singlet
claim.amps.inconsistent_quadruple
claim.ww.current_branch_helicity_bound

support.qm.singlet_pauli_correlation
support.ww.lorentz_covariant_current
support.os.reflection_positivity

framework.qft.wightman
framework.qft.aqft_haag_kastler
framework.qft.euclidean_os
framework.rg.wilsonian
framework.string.perturbative_worldsheet

paradigm.locality.microcausality
paradigm.observables.algebraic
paradigm.measurement.operational
paradigm.naturalness.wilsonian

bridge.qft.os_to_wightman
bridge.qft.wick_rotation
bridge.string.ads_cft_dictionary
```

### Levels.lean

Purpose: represent the three-level philosophy without making the levels
mutually exclusive.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

inductive FormalizationLevel where
  | mathematicalRigor
  | technicalFramework
  | philosophicalParadigm
deriving DecidableEq, Repr

structure LevelProfile where
  levels : List FormalizationLevel
  primaryLevel : FormalizationLevel
  explanation : String
deriving Repr

def LevelProfile.uses (profile : LevelProfile)
    (level : FormalizationLevel) : Prop :=
  level ∈ profile.levels

end PhysicsLogic.PaperLogic
```

Design rule:

- Use `mathematicalRigor` for imported or external support.
- Use `technicalFramework` for physics frameworks and technical vocabulary.
- Use `philosophicalParadigm` for conceptual commitments.
- Claims may use more than one level. Most important paper claims will.

### Source.lean

Purpose: make provenance exact enough to review against the paper.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

structure CitationKey where
  value : String
deriving DecidableEq, Repr, Inhabited

inductive SourceRelation where
  | directStatement
  | paraphrase
  | normalizedFormalStatement
  | formalizerInterpretation
  | importedLiterature
  | readingNoteIndex
deriving DecidableEq, Repr

structure PaperRecord where
  id : PaperId
  citationKey : CitationKey
  title : String
  authors : List String
  year : ℕ
  venue : Option String := none
  sourcePath : Option String := none
  notePath : Option String := none
  summary : String
deriving Repr

structure SourceLocator where
  paper : PaperId
  relation : SourceRelation
  sectionName : Option String := none
  subsection : Option String := none
  theoremLabel : Option String := none
  definitionLabel : Option String := none
  equationLabel : Option String := none
  page : Option String := none
  notePath : Option String := none
  description : String
deriving Repr

def SourceLocator.isDirect (loc : SourceLocator) : Prop :=
  loc.relation = SourceRelation.directStatement

end PhysicsLogic.PaperLogic
```

Design rule:

- A direct paper claim uses `directStatement`, `paraphrase`, or
  `normalizedFormalStatement`.
- A formalizer bridge, modeling choice, or philosophical reading uses
  `formalizerInterpretation`.
- Reading notes can guide source review, but source locators should point to the
  source paper whenever possible.

### Support.lean

Purpose: replace the undifferentiated "assumption" bucket with typed support
records while preserving compatibility with `PhysicsAssumption`. Use
orthogonal origin and status fields rather than a growing list of overlapping
kinds.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

inductive SupportOrigin where
  | sourcePremise
  | technicalFramework
  | philosophicalParadigm
  | convention
  | mathematicalSupport
  | physicsLiterature
  | bridge
  | modelingChoice
deriving DecidableEq, Repr

inductive SupportStatus where
  | active
  | provisional
  | deferred
  | deprecated
  | toReclassify
deriving DecidableEq, Repr

structure SupportHeader where
  id : SupportId
  origin : SupportOrigin
  status : SupportStatus
  source : Option SourceLocator := none
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  summary : String
  notes : String := ""
deriving Repr

structure SupportToken
    (id : SupportId) (origin : SupportOrigin) (P : Prop) : Prop where
  proof : P

theorem SupportToken.use {id origin P}
    (h : SupportToken id origin P) : P :=
  h.proof

def SupportHeader.isLevelOne (s : SupportHeader) : Prop :=
  s.origin = SupportOrigin.mathematicalSupport

def SupportHeader.isFrameworkSupport (s : SupportHeader) : Prop :=
  s.origin = SupportOrigin.technicalFramework ∨
  s.origin = SupportOrigin.physicsLiterature

def SupportHeader.isParadigmSupport (s : SupportHeader) : Prop :=
  s.origin = SupportOrigin.philosophicalParadigm

end PhysicsLogic.PaperLogic
```

Compatibility plan:

- Keep proof-carrying `PhysicsAssumption id P` tokens for existing code.
- Add metadata mapping from `AssumptionId.*` strings to `SupportHeader`.
- Use `SupportToken` for new paper-claim APIs where the ID must remain visible
  in theorem signatures.
- Treat this as signature-level traceability. Projection through `.use` returns
  `P`, so downstream propositions no longer carry the support ID unless the
  token itself remains in the theorem signature or claim evidence metadata.
- Do not migrate all existing assumptions mechanically at once. First classify
  them in the registry; then migrate call sites where traceability matters.

Example theorem style:

```lean
open PhysicsLogic.PaperLogic

theorem uses_os_reconstruction
    (h_os : SupportToken
      { value := "support.os.reconstruction" }
      SupportOrigin.bridge
      OSReconstructionClaim) :
    WightmanReconstructionClaim :=
  by
    exact os_reconstruction_projection h_os.use
```

### Framework.lean

Purpose: make technical frameworks first-class while keeping domain types in
domain modules.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

inductive FrameworkObjectRole where
  | stateSpace | operator | observable | fieldConfiguration | actionFunctional
  | measure | symmetryGroup | gaugeData | boundaryCondition | regulator
  | parameter | other

inductive EquivalenceRelationKind where
  | gaugeEquivalence | diffeomorphism | reparameterization
  | unitaryEquivalence | fieldRedefinition | schemeChange | duality
  | quotientByConjugation | other

inductive InvarianceKind where
  | gauge | diffeomorphism | lorentz | poincare | euclidean | translation
  | rotation | conformal | supersymmetry | brst | globalInternal | other

inductive ValidityRegimeKind where
  | exact | perturbative | semiclassical | effective | finiteVolume
  | continuumLimit | lowEnergy | highEnergy | thermal | sourceSpecified | other

structure FrameworkObject where
  name : HumanName
  role : FrameworkObjectRole
  semantics : String
  equivalenceRelations : List EquivalenceRelationKind := []
  caveats : List String := []
deriving Repr

structure FrameworkContext where
  id : FrameworkId
  name : HumanName
  levelProfile : LevelProfile
  source : Option SourceLocator := none
  objects : List FrameworkObject := []
  invariances : List InvarianceKind := []
  conventions : List SupportId
  supports : List SupportId
  validityRegime : List ValidityRegimeKind := []
  notes : String
deriving Repr

structure FrameworkInstance (ctx : FrameworkContext) (Theory : Type u) where
  theory : Theory
  objectRealizationSupport : List SupportId
  axiomSupport : List SupportId
  invarianceSupport : List SupportId

end PhysicsLogic.PaperLogic
```

Design rule:

- `FrameworkContext` records metadata and dependency shape.
- Domain modules define actual physics objects, such as `WightmanQFT`,
  `RGFramework`, `TQFTAxioms`, or `ActionFunctional`.
- A paper module can introduce a `FrameworkInstance` when a concrete domain
  object is being used as evidence for a source claim.

Initial framework catalog:

```text
framework.qft.wightman
framework.qft.aqft_haag_kastler
framework.qft.euclidean_os
framework.qft.path_integral_lorentzian
framework.qft.path_integral_euclidean
framework.qft.wilsonian_rg
framework.qft.cft_2d
framework.qft.bv_brst
framework.qft.tqft
framework.qft.smatrix
framework.gr.classical_lorentzian
framework.gr.semiclassical
framework.quantum.finite_dimensional
framework.quantum.measurement_operational
framework.qi.entanglement_entropy
framework.string.perturbative_worldsheet
framework.string.ads_cft
framework.string.dbrane_effective
```

### Paradigm.lean

Purpose: keep philosophical commitments explicit rather than hidden inside
technical definitions.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

inductive ParadigmAxis where
  | measurement | observable | locality | realism | naturalness
  | effectiveDescription | emergence | gaugeRedundancy | typicality
  | explanation | sourceSpecified | other

structure ParadigmCommitment where
  id : ParadigmId
  name : HumanName
  axis : ParadigmAxis
  summary : String
  source : Option SourceLocator := none
  supports : List SupportId := []
  caveats : List String := []
deriving Repr

structure ParadigmContext where
  id : ParadigmId
  name : HumanName
  commitments : List SupportId
  rejectedAlternatives : List String
  interpretiveRole : String
  notes : String
deriving Repr

end PhysicsLogic.PaperLogic
```

Initial paradigm catalog:

```text
paradigm.measurement.operational
paradigm.measurement.projective_quantum
paradigm.observables.algebraic
paradigm.observables.local_operator
paradigm.locality.microcausality
paradigm.locality.subsystem_factorization
paradigm.locality.no_superluminal_signaling
paradigm.realism.hidden_variables
paradigm.naturalness.wilsonian
paradigm.naturalness.evidential
paradigm.emergence.effective_field_theory
paradigm.typicality.generic_initial_state
paradigm.explanation.universality
```

Design rule:

- If a conclusion changes when "measurement", "observable", "locality",
  "naturalness", "generic", or "explanation" is understood differently, the
  relevant paradigm ID must appear in the claim metadata.

### Claim.lean

Purpose: provide a uniform representation for paper claims without pretending
that every represented claim has a Lean proof.

Use two layers:

1. `ClaimHeader`: queryable metadata.
2. `FormalClaim P`: a typed Lean proposition plus a header.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

inductive ClaimRole where
  | definition
  | hypothesis
  | lemma
  | mainTheorem
  | corollary
  | noGo
  | bridge
  | interpretation
  | example
  | conventionFix
deriving DecidableEq, Repr

inductive ClaimStatus where
  | sourceLocated
  | normalized
  | formalized
  | tested
  | sourceReviewed
deriving DecidableEq, Repr

inductive FaithfulnessStatus where
  | verbatim
  | normalized
  | weakened
  | strengthened
  | interpretive
  | needsSourceReview
deriving DecidableEq, Repr

structure ClaimHeader where
  id : ClaimId
  paper : PaperId
  source : SourceLocator
  role : ClaimRole
  status : ClaimStatus
  faithfulness : FaithfulnessStatus
  levels : List FormalizationLevel := []
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  supports : List SupportId := []
  dependencies : List ClaimId := []
  summary : String
  notes : String := ""
deriving Repr

structure FormalClaim (P : Prop) where
  header : ClaimHeader
  statementName : String := ""

abbrev FormalClaim.Statement {P : Prop} (_claim : FormalClaim P) : Prop := P

inductive EvidenceKind where
  | sourceText
  | leanStatement
  | importedTheorem
  | externalReview
deriving DecidableEq, Repr

structure ClaimEvidence where
  claim : ClaimId
  kind : EvidenceKind
  source : Option SourceLocator := none
  referenceName : Option Lean.Name := none
  summary : String
  notes : String := ""

end PhysicsLogic.PaperLogic
```

Design rule:

- A theorem can provide evidence for a claim, but it is not the same thing as
  the claim metadata.
- A source claim can be located and dependency-mapped before it is proved.
- Claim status moves monotonically from `sourceLocated` to `normalized` to
  `formalized` to `tested` to `sourceReviewed`.
- Paper files should define claim metadata near the theorem or assumption that
  represents it.

### Dependency.lean

Purpose: expose claim-level dependencies that imports and Lean terms do not make
easy to query.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

inductive DependencyEndpoint where
  | claim : ClaimId -> DependencyEndpoint
  | support : SupportId -> DependencyEndpoint
  | framework : FrameworkId -> DependencyEndpoint
  | paradigm : ParadigmId -> DependencyEndpoint
  | bridge : BridgeId -> DependencyEndpoint
deriving DecidableEq, Repr

inductive DependencyKind where
  | uses
  | assumes
  | normalizesFrom
  | importsResult
  | bridgesThrough
  | conflictsWith
deriving DecidableEq, Repr

structure DependencyEdge where
  source : DependencyEndpoint
  target : DependencyEndpoint
  kind : DependencyKind
  locator : Option SourceLocator := none
  notes : String := ""
deriving Repr

structure DependencyGraph where
  nodes : List DependencyEndpoint
  edges : List DependencyEdge
  notes : String := ""
deriving Repr

def DependencyGraph.hasEdge
    (graph : DependencyGraph) (source target : DependencyEndpoint) : Prop :=
  ∃ edge ∈ graph.edges, edge.source = source ∧ edge.target = target

def DependencyGraph.NoDangling (graph : DependencyGraph) : Prop :=
  ∀ edge ∈ graph.edges, edge.source ∈ graph.nodes ∧ edge.target ∈ graph.nodes

end PhysicsLogic.PaperLogic
```

Design rule:

- Graph well-formedness must be a concrete predicate over the graph data, not a
  bare `Prop` field supplied by the user.
- Local scripts may compute reports using booleans, but the library should not
  encode unresolved physical statements as boolean checklists.

### Bridge.lean

Purpose: represent framework translations as audited logical objects.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

structure TransportedObject where
  name : HumanName
  sourceDescription : String
  targetDescription : String
  preservedStructure : List String := []
  lostStructure : List String := []
  notes : String := ""
deriving Repr

structure BridgeHeader where
  id : BridgeId
  sourceFrameworks : List FrameworkId
  targetFrameworks : List FrameworkId
  paradigms : List ParadigmId := []
  source : Option SourceLocator := none
  transportedObjects : List TransportedObject := []
  supports : List SupportId := []
  validityConditions : List SupportId := []
  caveats : List String := []
  summary : String
  notes : String := ""
deriving Repr

structure BridgeClaim (P : Prop) where
  header : BridgeHeader
  dependencies : DependencyGraph
  statementName : String := ""
deriving Repr

structure BridgeCaveat where
  bridge : BridgeId
  source : Option SourceLocator := none
  summary : String
  affectedClaims : List ClaimId := []
  notes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
```

Initial bridge targets:

```text
bridge.qft.os_to_wightman
bridge.qft.wick_rotation
bridge.qft.bv_to_brst
bridge.qft.rg_to_universality_class
bridge.string.ads_cft_dictionary
bridge.string.worldsheet_to_spacetime_smatrix
bridge.gr.qft_curved_background_semiclassical
```

Design rule:

- A bridge record must say what is transported, under which support
  assumptions, and what is lost.
- Bridges are often the deepest logical content in a physics paper; do not hide
  them as anonymous hypotheses.

### Conflict.lean

Purpose: normalize no-go, obstruction, anomaly, and inconsistency arguments.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

structure EscapeHatch where
  kind : String
  target : DependencyEndpoint
  description : String
deriving Repr

structure ConflictHeader where
  id : ClaimId
  source : SourceLocator
  frameworks : List FrameworkId
  paradigms : List ParadigmId
  assumptions : List DependencyEndpoint
  intermediateClaims : List ClaimId
  contradictionTarget : String
  escapeHatches : List EscapeHatch
  status : ClaimStatus
  summary : String
  notes : String := ""
deriving Repr

structure FormalConflict (P : Prop) where
  header : ConflictHeader
  claim : FormalClaim P

structure InconsistentFamily where
  header : ConflictHeader
  members : List DependencyEndpoint
  notes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
```

Canonical use:

- Bell: hidden variables, locality, outcome definiteness, quantum predictions.
- AMPS: unitarity, effective field theory outside the horizon, equivalence
  principle, monogamy/subsystem assumptions.
- Weinberg-Witten: Lorentz covariance, conserved current or stress tensor,
  massless high-spin one-particle states.
- Coleman/c-theorem style modules: low-dimensional symmetry or monotonicity
  obstruction assumptions.
- Anomaly cancellation: consistency requires a constrained assumption set.

Design rule:

- The central object is not merely `False`; it is the named set of commitments
  whose joint inconsistency is the paper's logical content.

### Coverage.lean

Purpose: define what it means to have parsed a paper.

Representative Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

structure SectionCoverage where
  locator : SourceLocator
  representedClaims : List ClaimId := []
  representedSupports : List SupportId := []
  omittedMaterial : List String := []
  maturity : Maturity
  notes : String := ""
deriving Repr

structure PaperCoverage where
  paper : PaperId
  maturity : Maturity
  sections : List SectionCoverage := []
  claims : List ClaimId := []
  supports : List SupportId := []
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  bridges : List BridgeId := []
  conflicts : List ConflictId := []
  omittedMaterial : List String := []
  notes : String := ""
deriving Repr

def PaperCoverage.hasClaim (coverage : PaperCoverage) (claim : ClaimId) : Prop :=
  claim ∈ coverage.claims

def PaperCoverage.hasSupport
    (coverage : PaperCoverage) (support : SupportId) : Prop :=
  support ∈ coverage.supports

def PaperCoverage.usesFramework
    (coverage : PaperCoverage) (framework : FrameworkId) : Prop :=
  framework ∈ coverage.frameworks

def PaperCoverage.usesParadigm
    (coverage : PaperCoverage) (paradigm : ParadigmId) : Prop :=
  paradigm ∈ coverage.paradigms

end PhysicsLogic.PaperLogic
```

Design rule:

- A paper representation is not mature because it has one theorem.
- A mature file needs source coverage, claim inventory, assumptions, dependency
  map, framework context, paradigm context, and omitted-material notes.

### Catalog Files

`PaperLogic/Catalog/Frameworks.lean` and
`PaperLogic/Catalog/Paradigms.lean` should provide shared IDs and reusable
metadata. They should not become a dumping ground for the actual physics
definitions.

Representative first-pass Lean shape:

```lean
namespace PhysicsLogic.PaperLogic.Catalog

def wightmanQFTId : FrameworkId :=
  { value := "framework.qft.wightman" }

def microcausalityParadigmId : ParadigmId :=
  { value := "paradigm.locality.microcausality" }

end PhysicsLogic.PaperLogic.Catalog
```

Implementation note:

- Start catalog files with IDs only.
- Promote an ID to a full `FrameworkContext` or `ParadigmContext` record only
  after at least one paper test needs the extra metadata.
- Fill support lists as the support registry is classified.
- Avoid circular imports by keeping catalog records metadata-only.

### Canonical Paper Module Template

Every serious `Papers/` file should eventually use this shape. Existing theorem
code may remain, but metadata and coverage should be placed in a local `Meta`
namespace.

```lean
import PhysicsLogic.PaperLogic
import PhysicsLogic.PaperLogic.Catalog.Frameworks
import PhysicsLogic.PaperLogic.Catalog.Paradigms
import PhysicsLogic.QFT.Wightman

namespace PhysicsLogic.Papers.Example

open PhysicsLogic.PaperLogic

namespace Meta

def paperId : PaperId :=
  { value := "paper.example.2026" }

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "Example2026" }
    title := "Example Paper"
    authors := ["A. Physicist"]
    year := 2026
    venue := none
    sourcePath := none
    notePath := none
    summary := "Test paper for claim-graph representation." }

def mainSource : SourceLocator :=
  { paper := paperId
    relation := SourceRelation.normalizedFormalStatement
    sectionName := some "2"
    theoremLabel := some "Main result"
    description := "Normalized statement of the main implication." }

def mainClaimHeader : ClaimHeader :=
  { id := { value := "claim.example.main" }
    paper := paperId
    source := mainSource
    role := ClaimRole.mainTheorem
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [FormalizationLevel.technicalFramework]
    frameworks := [{ value := "framework.qft.wightman" }]
    paradigms := []
    supports := []
    dependencies := []
    summary := "Main source claim in normalized form." }

def mainClaim (P : Prop) : FormalClaim P :=
  { header := mainClaimHeader
    statementName := `main_claim }

def coverage : PaperCoverage :=
  { paper := paperId
    maturity := Maturity.representationTest
    sections := []
    claims := [mainClaimHeader.id]
    supports := []
    frameworks := [{ value := "framework.qft.wightman" }]
    paradigms := []
    bridges := []
    omittedMaterial := []
    notes := "Initial representation test; review source section 3 and attach dependency graph." }

end Meta

theorem main_claim {P : Prop} (h : P) : P := h

def main_claim_evidence {P : Prop} (_h : P) :
    ClaimEvidence :=
  { claim := (Meta.mainClaim P).header.id
    kind := EvidenceKind.leanStatement
    referenceName := some ``main_claim
    summary := "Toy evidence shape; real files attach concrete theorem names." }

end PhysicsLogic.Papers.Example
```

Concrete pattern for Bell:

```lean
namespace PhysicsLogic.Papers.Bell.Meta

def bell1964 : PaperRecord := ...

def localitySupport : SupportHeader :=
  { id := { value := "support.bell.locality" }
    origin := SupportOrigin.philosophicalParadigm
    status := SupportStatus.active
    source := some localitySource
    frameworks := []
    paradigms := [{ value := "paradigm.locality.no_superluminal_signaling" }]
    summary := "Alice's outcome is independent of Bob's setting and conversely." }

def chshClaim : FormalClaim
    (∀ (theory : Bell.LHVT) (a a' b b' : Bell.Setting),
      |Bell.chsh_parameter (Bell.lhvt_correlation theory) a a' b b'| ≤ 2) :=
  { header := chshHeader
    statementName := `Bell.chsh_inequality }

def bellConflict : FormalConflict
    (¬ (∃ theory : Bell.LHVT,
      ∀ a b, Bell.lhvt_correlation theory a b =
        Bell.quantum_correlation_singlet a b)) :=
  { header := bellConflictHeader
    claim := noFiniteLhvtClaim }

end PhysicsLogic.Papers.Bell.Meta
```

### Theorem Signature Conventions

Use these conventions when implementing or rewriting physics claims.

1. Use ordinary theorem hypotheses for proved mathematical facts already
   available in context.
2. Use `PhysicsAssumption AssumptionId.* P` for existing compatibility APIs.
3. Use `SupportToken id origin P` for new paper-level assumptions where the ID
   and support origin must remain visible.
4. Use concrete predicates or support tokens for framework claims, not `Bool`
   flags or vacuous bare-`Prop` fields.
5. Put source metadata beside the theorem, not in the theorem name alone.

Preferred new style:

```lean
theorem paper_claim
    (ctx : SomeFrameworkData)
    (h_framework : SupportToken frameworkSupportId SupportOrigin.technicalFramework
      (FrameworkAxiomsHold ctx))
    (h_paradigm : SupportToken paradigmSupportId SupportOrigin.philosophicalParadigm
      (ParadigmCommitmentHolds ctx))
    (h_math : SupportToken mathSupportId SupportOrigin.mathematicalSupport
      (ExternalMathInput ctx)) :
    PaperConclusion ctx := by
  exact derive_conclusion h_framework.use h_paradigm.use h_math.use
```

Acceptable compatibility style:

```lean
theorem existing_claim
    (h_phys : PhysicsAssumption AssumptionId.someStableId P) : P := by
  exact h_phys.proof
```

Anti-patterns:

```lean
-- Bad: unresolved physics content erased to a boolean flag.
structure BadFramework where
  satisfiesLocality : Bool

-- Bad: source claim has no source, status, or dependency metadata.
theorem source_claim : P := by
  exact h

-- Bad: action is modeled as a scalar when the physics needs a functional.
structure BadAction where
  value : Real
```

### Domain-Lane Redesign Targets

The new `PaperLogic` layer should not rewrite all physics modules at once. It
should instead make the expected boundaries clear.

QFT:

- `Wightman`: typed operator/state/field-distribution interfaces and Wightman
  axioms. Deferred theorems like PCT, spin-statistics, Haag, and
  Reeh-Schlieder should be `SupportOrigin.technicalFramework` or
  `SupportOrigin.physicsLiterature` support with `SupportStatus.deferred`, not
  unclassified assumptions.
- `AQFT`: local algebras, isotony, covariance, locality, states,
  representations, superselection. Treat algebraic-observables paradigm as
  explicit when papers rely on it.
- `Euclidean`: Schwinger functions, OS axioms, reflection positivity,
  Euclidean invariance, reconstruction bridge. OS reconstruction is a bridge,
  not just an assumption.
- `PathIntegral`: field configurations, actions as functionals, measures or
  measure-like formal objects, regularization, anomalies, semiclassics.
  Lorentzian actions may be complex-valued; Euclidean real restrictions must be
  local to Euclidean contexts.
- `RG`: scales, cutoffs, flow, fixed points, universality, relevant/marginal/
  irrelevant directions, scheme dependence. Naturalness must be a paradigm
  support when used evidentially.
- `CFT`: conformal kinematics, Virasoro, OPEs, bootstrap, modular invariance,
  defects, boundary CFT. Crossing and modularity assumptions should be
  framework supports or literature results with source links.
- `BV/BRST`: gauge fixing, master equation, BRST cohomology, gauge
  independence. Algebraic identities should be mathematical support; physical
  gauge-equivalence claims should be framework supports.
- `TQFT`: bordisms, categories, modular tensor categories, condensation,
  quantum groups. Category-theoretic existence facts should be level-1 support;
  topological phase interpretations should be level-2/3 claims.

General Relativity:

- Separate differential-geometric mathematical support from Einstein-equation
  physics.
- Mark energy conditions as framework or source premises, not background math.
- Semiclassical gravity should be a separate framework context.
- Black-hole information papers should explicitly cite quantum-information
  and semiclassical-gravity frameworks plus measurement/locality paradigms.

Quantum and Quantum Information:

- Keep states, operators, observables, measurements, channels, entropy, and
  entanglement semantically distinct.
- Treat normalized vectors as representatives of pure-state rays unless a paper
  explicitly works in a fixed phase convention.
- Measurement claims must state whether they use projective, POVM,
  operational, or algebraic-observable paradigms.
- Entropy inequalities can be imported mathematical support or deferred
  literature results, depending on the paper claim being represented.

Representative Lean shape:

```lean
def PhaseEquivalent {H : Type _} [QuantumStateSpace H] (ψ φ : H) : Prop :=
  ∃ phase : ℂ, ‖phase‖ = 1 ∧ φ = phase • ψ

def PureState.phaseSetoid (H : Type _) [QuantumStateSpace H] :
    Setoid (PureState H)

def PureStateRay (H : Type _) [QuantumStateSpace H] : Type _ :=
  Quotient (PureState.phaseSetoid H)

structure MeasurementProbabilityRule
    (H : Type*) [QuantumStateSpace H] (Outcome : Type*) where
  effect : Outcome -> Observable H
  effectExpectation_nonnegative :
    ∀ state outcome, 0 ≤ expectation_value state (effect outcome)

noncomputable def MeasurementProbabilityRule.probability
    (rule : MeasurementProbabilityRule H Outcome) :
    PureState H -> Outcome -> ℝ :=
  fun state outcome => expectation_value state (rule.effect outcome)

structure MeasurementScheme (H : Type*) [QuantumStateSpace H] where
  Outcome : Type*
  observable : Observable H
  outcomeValue : Outcome -> ℂ
  recomposeEffects : (Outcome -> H) -> H
  probabilityRule : MeasurementProbabilityRule H Outcome
  observableResolvedByEffects :
    ∀ state,
      observable.apply state =
        recomposeEffects
          (fun outcome =>
            outcomeValue outcome • (probabilityRule.effect outcome).apply state)
  updateKind : MeasurementUpdateKind
  normalizationCondition : PureState H -> Prop
  postMeasurementState : PureState H -> Outcome -> Option (PureState H)
```

String Theory:

- Separate worldsheet CFT, target-spacetime physics, perturbative scattering,
  D-brane effective dynamics, dualities, and holographic dictionaries.
- Treat string-book reading notes as an index; use source material for claim
  locators.
- AdS/CFT is a bridge context with caveats, not a single framework axiom.
- Naturalness, emergence, and quantum-gravity interpretive claims must carry
  paradigm metadata.

### Paper Testbed Redesign Targets

Active `Papers/` modules should become tests of the infrastructure:

```text
Bell.lean
  Pattern: no-go/conflict schema.
  Frameworks: finite hidden-variable model, finite-dimensional quantum spin.
  Paradigms: locality, realism, measurement outcomes.
  Required metadata: conflict set, CHSH dependency, source coverage.

AMPS.lean
  Pattern: conflict schema with heavy paradigm dependence.
  Frameworks: semiclassical gravity, quantum information, black-hole EFT.
  Paradigms: equivalence principle, subsystem factorization, unitarity,
    measurement/observer assumptions.
  Required metadata: named inconsistent set and escape hatches.

WeinbergWitten.lean
  Pattern: no-go theorem plus framework-bridge and forward-limit assumptions.
  Frameworks: Lorentzian QFT, Wightman/operator distributions, stress tensor.
  Paradigms: local gauge-invariant observables where relevant.
  Required metadata: current branch, stress branch, analytic bridge, caveats.

WittenConstraints.lean
  Pattern: source-faithful paper parsing with many implicit assumptions.
  Test source: Witten, "Constraints on Supersymmetry Breaking" (1982).
  Frameworks: supersymmetric quantum mechanics, 4d N=1 SYM, compact spatial
    regulator, gauge bundles on T^3, twisted boundary/spin data.
  Required metadata: Witten index definition, trace/discrete-spectrum support,
    boson-fermion pairing, deformation invariance, semiclassical reduction,
    T^3 gauge-sector data, finite-volume-to-physical extrapolation caveats.

Coleman2D.lean
  Pattern: low-dimensional obstruction.
  Frameworks: 2D QFT, symmetry breaking, IR fluctuations.
  Required metadata: theorem statement, regularity assumptions, source status.

cTheorem.lean
  Pattern: monotonicity/irreversibility.
  Frameworks: 2D QFT, RG, CFT.
  Required metadata: RG context, positivity support, source coverage.

VafaWitten.lean
  Pattern: no-breaking/positivity argument.
  Frameworks: Euclidean QFT, gauge theory, positivity.
  Required metadata: positivity assumptions, Euclidean-to-physical bridge.

Kolmogorov.lean
  Pattern: probability framework support.
  Frameworks: probability/measure support for physics claims.
  Required metadata: whether claims are mathematical support or paper content.
```

Ignored `deprecated/` material should be mined only as design pressure:

- Glimm-Jaffe material: constructive QFT framework, external mathematics,
  Euclidean-to-Lorentzian bridge.
- Phi4_2D material: concrete bridge from constructive QFT to QFT claims.
- Charge4eTSC material: topological/condensed-matter framework vocabulary.

These archives are not normal build targets and should not drive active proof
work unless explicitly restored.

### Assumption Registry Redesign

The existing registry remains valuable, but it needs categories and status.

Implementation steps:

1. Add `SupportOrigin` and `SupportStatus`.
2. Extend registry entries in `PhysicsLogic/Assumptions.lean` to include:
   - stable ID,
   - summary,
   - support origin,
   - status,
   - optional source locator string,
   - optional framework IDs,
   - optional paradigm IDs.
3. Keep old `AssumptionId.*` definitions stable.
4. Generate or maintain `ASSUMPTIONS.md` with category/status columns.
5. Add local scans for:
   - raw string assumption IDs,
   - zero-reference assumptions,
   - assumptions marked `toReclassify`,
   - mathematical support mislabeled as physics postulates.

Representative compatibility shape:

```lean
structure AssumptionRegistryEntry where
  id : String
  description : String
  origin : PaperLogic.SupportOrigin
  status : PaperLogic.SupportStatus
  sourceHint : Option String := none
  frameworkHints : List String := []
  paradigmHints : List String := []

def AssumptionRegistryEntry.toSupportHeader
    (entry : AssumptionRegistryEntry) : PaperLogic.SupportHeader :=
  { id := { value := entry.id }
    origin := entry.origin
    status := entry.status
    source := none
    frameworks := entry.frameworkHints.map fun s => { value := s }
    paradigms := entry.paradigmHints.map fun s => { value := s }
    summary := entry.description
    notes := "" }
```

Initial reclassification rule:

- Group laws, matrix identities, positivity of standard constructions, and
  analytic existence theorems are level-1 mathematical support.
- Wightman axioms, OS axioms, RG assumptions, and CFT crossing/modularity are
  level-2 framework support.
- Measurement, observables, locality-as-factorization, naturalness, typicality,
  and explanation principles are level-3 paradigm support.

### Source-Faithfulness Workflow

Every serious source claim should pass through these states:

```text
source located
claim source-located
statement normalized
formal signature written
dependencies mapped
evidence attached
source reviewed
logic complete
```

For each source claim, record:

- exact source locator,
- direct statement or normalized statement status,
- formalized proposition,
- dependencies,
- framework context,
- paradigm context,
- support tokens,
- caveats and omitted material.

The formalizer is allowed to normalize a statement, but must say how:

- `verbatim`: direct formalization of the source wording.
- `normalized`: notation or quantifiers adjusted without changing meaning.
- `weakened`: theorem proves less than source claims.
- `strengthened`: theorem states more than source claims and needs justification.
- `interpretive`: formalizer's reading, not a direct source statement.
- `needsSourceReview`: current statement should not be trusted as final.

### Local Index Design

Start with manually maintained indexes once the metadata layer exists. Automated
local generation can come later.

Target files:

```text
docs/indexes/claims.md
docs/indexes/papers.md
docs/indexes/frameworks.md
docs/indexes/paradigms.md
docs/indexes/supports.md
docs/indexes/bridges.md
docs/indexes/conflicts.md
docs/indexes/paper-coverage.md
```

Each index should answer one family of questions:

- `claims.md`: what claims exist, where are they sourced, what is their status?
- `papers.md`: what papers are represented and at what maturity?
- `frameworks.md`: which papers and claims use each framework?
- `paradigms.md`: which claims depend on measurement, locality, naturalness,
  typicality, or explanation assumptions?
- `supports.md`: which assumptions are source premises, framework axioms,
  external math, imported math, conventions, or paradigm commitments?
- `bridges.md`: which framework translations are used, and what are their
  caveats?
- `conflicts.md`: which no-go or inconsistency sets are represented?
- `paper-coverage.md`: what source sections remain unrepresented?

### Implementation Sequence

This is an informative phase view of the canonical patch queue. The patch queue
below is the authoritative chronological order.

Phase I: Minimal Bell-capable infrastructure.

1. Add `PhysicsLogic/PaperLogic/Basic.lean`.
2. Add `Source.lean`, `Levels.lean`, and `Support.lean`.
3. Add the subset of `Framework.lean`, `Paradigm.lean`, `Claim.lean`,
   `Dependency.lean`, `Conflict.lean`, and `Coverage.lean` needed by Bell.
5. Add `PhysicsLogic/PaperLogic.lean`.
6. Import `PhysicsLogic.PaperLogic` from `PhysicsLogic/Core.lean`.
7. Build `PhysicsLogic.PaperLogic`, then `PhysicsLogic.Core`.

Phase II: First small paper test, Bell.

1. Add `Bell.Meta.paper`.
2. Add source locators for CHSH, quantum prediction, and no-go conclusion.
3. Add support headers for locality, hidden-variable realism, outcome
   definiteness, and singlet quantum prediction.
4. Add `FormalClaim` records for `chsh_inequality`,
   `quantum_chsh_equals`, and `bell_theorem`.
5. Add `FormalConflict` for the Bell inconsistent set.
6. Add `PaperCoverage`.
7. Build `PhysicsLogic.Papers.Bell` and `PhysicsLogic.Papers`.

Phase III: Catalog and registry.

1. Add minimal framework and paradigm catalog IDs.
2. Extend assumption registry entries with support origin and status.
3. Regenerate or manually update `ASSUMPTIONS.md`.
4. Add a local documented scan for uncategorized assumptions.
5. Add framework catalog entries for supersymmetric quantum mechanics,
   four-dimensional `N = 1` SYM, and flat gauge bundles on `T^3`.
6. Build `PhysicsLogic.Core`.

Phase IV: Reusable support and framework lanes.

1. Add a minimal `PhysicsLogic.MathSupport` skeleton.
2. Add `PhysicsLogic.QFT.Supersymmetry.Basic`, `Algebra`,
   `QuantumMechanics`, and `Index`.
3. Add minimal `PhysicsLogic.QFT.GaugeTheory` global-form, flat-bundle, and
   torus-boundary data.
4. Build `PhysicsLogic.Core`.

Phase V: Main hidden-assumption paper test, Witten 1982.

1. Add `PhysicsLogic.Papers.WittenConstraints` as metadata-first.
2. Add source locators by page/section after reading the scan.
3. Add support headers for trace-class, discrete spectrum, pairing,
   regulator, boundary conditions, semiclassical reduction, and
   finite-volume-to-physical interpretation.
4. Add reusable missing concepts to `QFT/Supersymmetry` or `QFT/GaugeTheory`,
   not to the paper file.
5. Add `FormalClaim` records for index definition, beta independence,
   positive-energy cancellation, nonzero-index obstruction, and the
   source-stated SYM index computation.
6. Add `PaperCoverage` and a dependency graph that makes hidden assumptions
   visible.
7. Manually review the 1982 PDF scan before promoting the file beyond
   `representationTest`; reconcile every checklist item with a source locator
   or mark it as formalizer interpretation.
8. Build `PhysicsLogic.Papers.WittenConstraints` and `PhysicsLogic.Papers`.

Phase VI: Broader paper tests.

1. `WeinbergWitten`: add source locators, QFT framework contexts, forward-limit
   bridge metadata, no-go claim records, and coverage.
2. `AMPS`: add source locators, semiclassical-gravity/quantum-information
   framework contexts, paradigm commitments, conflict metadata, and coverage.
3. `VafaWitten`: expose positivity assumptions and Euclidean-to-physical
   interpretation as support and bridge records.
4. `Coleman2D` and `cTheorem`: classify remaining placeholders as paper-specific
   theorem debt or imported mathematical support.
5. Build `PhysicsLogic.Papers`.

Phase VII: Generalize patterns.

1. Refactor repeated metadata patterns into helpers only after paper tests reveal
   real duplication.
2. Add local docs indexes.
3. Reclassify high-priority assumptions.
4. Move reusable concepts from paper files into domain modules when they become
   general framework vocabulary.
5. Build `PhysicsLogic.Core`, `PhysicsLogic.Papers`, and `PhysicsLogic`.

### Rewrite Readiness Checklist

The design is ready to implement when these questions have mechanical answers:

1. Where do I put a source-paper claim?
   - In `Papers/<Paper>.lean`, as a `FormalClaim P` plus theorem/evidence if
     available.
2. Where do I put reusable physics vocabulary?
   - In the relevant domain lane under `QFT`, `GR`, `Quantum`,
     `QuantumInformation`, `StringTheory`, etc.
3. Where do I put a framework name and standard metadata?
   - In `PaperLogic/Catalog/Frameworks.lean`.
4. Where do I put a philosophical commitment?
   - In `PaperLogic/Paradigm.lean` for the type, and the catalog or paper file
     for the specific commitment.
5. Where do I put a bridge like OS reconstruction or AdS/CFT?
   - In `PaperLogic/Bridge.lean` for the schema, a catalog/paper metadata
     record for the bridge, and a domain module for the actual typed physics
     interface.
6. How do I represent an unresolved physics statement?
   - As a `Prop` behind `PhysicsAssumption` for compatibility or
     `SupportToken` for new paper logic, with support origin and source metadata.
7. How do I represent mathematical theorem debt?
   - As `SupportOrigin.mathematicalSupport` with status notes, not as a physics
     postulate.
8. How do I know whether a paper is parsed?
   - Inspect its `PaperCoverage`, maturity, dependency graph, and omitted
     material.
9. How do I validate locally?
   - Build the narrow target, run local scans, then build the relevant aggregate
     target.

## Implementation Blueprint: Exact Redesign Layout

This section is the handoff from design to rewrite. It fixes the first-pass
import graph, declaration names, and local validation expectations tightly
enough that implementation can proceed without reopening the architecture.

### Import DAG

The core rule is one-way dependency flow:

```text
PaperLogic.Basic
  -> PaperLogic.Levels
  -> PaperLogic.Source
  -> PaperLogic.Support
  -> PaperLogic.Framework
  -> PaperLogic.Paradigm
  -> PaperLogic.Claim
  -> PaperLogic.Dependency
  -> PaperLogic.Bridge
  -> PaperLogic.Conflict
  -> PaperLogic.Coverage
  -> PaperLogic.Catalog.*
  -> Domain modules
  -> Papers/*
```

Allowed imports:

```text
PaperLogic.Basic
  imports nothing project-local

PaperLogic.Levels
  imports Basic

PaperLogic.Source
  imports Basic

PaperLogic.Support
  imports Basic, Source

PaperLogic.Framework
  imports Basic, Levels, Source, Support

PaperLogic.Paradigm
  imports Basic, Levels, Source, Support

PaperLogic.Claim
  imports Basic, Levels, Source, Support, Framework, Paradigm

PaperLogic.Dependency
  imports Claim

PaperLogic.Bridge
  imports Framework, Paradigm, Dependency

PaperLogic.Conflict
  imports Claim, Dependency

PaperLogic.Coverage
  imports Claim, Support, Framework, Paradigm, Bridge, Conflict

PaperLogic.Catalog.Frameworks
  imports Framework

PaperLogic.Catalog.Paradigms
  imports Paradigm

PaperLogic.Catalog.Misconceptions
  imports Claim, Catalog.Frameworks, Catalog.Paradigms

PaperLogic.Catalog.DefinitionAccuracy
  imports Basic, Catalog.Frameworks, Catalog.Paradigms

PhysicsLogic.PaperLogic
  imports all PaperLogic modules and catalogs
```

Forbidden imports:

- `PaperLogic/*` must not import `Papers/*`.
- `PaperLogic/*` must not import domain-heavy files unless there is a narrow
  type-level reason. The first pass should have no such reason.
- `Catalog/*` must not import paper tests.
- Domain modules must not import a specific paper file.
- Paper files may import `PaperLogic`, catalogs, and domain modules.

Aggregator shape:

```lean
import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Dependency
import PhysicsLogic.PaperLogic.Bridge
import PhysicsLogic.PaperLogic.Conflict
import PhysicsLogic.PaperLogic.Coverage
import PhysicsLogic.PaperLogic.Catalog.Frameworks
import PhysicsLogic.PaperLogic.Catalog.Paradigms
import PhysicsLogic.PaperLogic.Catalog.Misconceptions
import PhysicsLogic.PaperLogic.Catalog.DefinitionAccuracy
```

### Exact First-Pass Declaration Set

The first rewrite pass should be boring. It should establish a data model that
compiles, is source-auditable, and does not pretend to have solved any hard
physics.

Required declarations by file:

```text
Basic.lean
  PaperId
  ClaimId
  SupportId
  FrameworkId
  ParadigmId
  BridgeId
  ConflictId
  HumanName
  Maturity
  Maturity.rank
  Maturity.le
  Maturity.requiresClaimDependencies
  LibraryLane
  ModuleMaturity
  ModuleContract
  DefinitionAccuracyReview
  mkPaperId
  mkClaimId
  mkSupportId
  mkFrameworkId
  mkParadigmId
  mkBridgeId
  mkConflictId

Levels.lean
  FormalizationLevel
  LevelProfile
  LevelProfile.uses
  level_math
  level_framework
  level_paradigm

Source.lean
  CitationKey
  SourceRelation
  PaperRecord
  SourceLocator
  SourceLocator.isDirect
  sourcePage
  sourceSection

Support.lean
  SupportOrigin
  SupportStatus
  SupportHeader
  SupportToken
  SupportToken.use

Framework.lean
  FrameworkContext
  FrameworkObject
  FrameworkInstance

Paradigm.lean
  ParadigmCommitment
  ParadigmContext

Claim.lean
  ClaimRole
  ClaimStatus
  FaithfulnessStatus
  ClaimHeader
  FormalClaim
  EvidenceKind
  ClaimEvidence
  MisconceptionRecord
  paperClaim
  ClaimHeader.hasSupport
  ClaimHeader.usesFramework
  ClaimHeader.usesParadigm
  ClaimHeader.dependsOn
```

Claim-role/faithfulness first-pass policy:

- Keep the listed cases through the Bell pilot because they are needed for
  source review and paper-index queries across the planned paper set.
- After Bell, any unused case must either be justified by
  Witten/AMPS/Weinberg-Witten or moved to a string/catalog vocabulary before
  hardening.

```text

Dependency.lean
  DependencyEndpoint
  DependencyKind
  DependencyEdge
  DependencyGraph
  DependencyGraph.hasEdge
  DependencyGraph.NoDangling

Bridge.lean
  TransportedObject
  BridgeHeader
  BridgeClaim
  BridgeCaveat

Conflict.lean
  EscapeHatch
  ConflictHeader
  InconsistentFamily
  FormalConflict

Coverage.lean
  SectionCoverage
  PaperCoverage
  PaperCoverage.hasClaim
  PaperCoverage.hasSupport
  PaperCoverage.usesFramework
  PaperCoverage.usesParadigm

Catalog/Frameworks.lean
  qft_wightman
  qft_aqft
  qft_euclidean_os
  qft_path_integral
  qft_wilsonian_rg
  qft_four_d_n1_sym
  susy_quantum_mechanics
  gauge_flat_torus_bundles

Catalog/Paradigms.lean
  locality_microcausality
  locality_no_superluminal_signaling
  observables_operator
  observables_algebraic
  measurement_projective
  measurement_operational
  naturalness_wilsonian
  emergence_effective

Catalog/Misconceptions.lean
  qft_counterterms_external_terms
  gauge_symmetry_physical_action
  witten_index_zero_implies_breaking
  string_critical_dimension_slogan
  all

Catalog/DefinitionAccuracy.lean
  bareLagrangianPresentation
  supportToken
  bellFiniteLHVT
  all
```

Naming rule:

- Constructors that create typed IDs should be explicit, such as `mkPaperId`.
  Avoid a single overloaded `mkId` in the actual implementation.
- Helper names should reveal whether they create source, claim, support,
  framework, paradigm, bridge, or coverage data.

### File-By-File Implementation Cards

These cards are the exact first-pass coding target. Keep the first patch close
to these cards; generalize only after Bell exercises the schema.

#### `PhysicsLogic/PaperLogic/Basic.lean`

Imports:

```lean
import Lean
import Std
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure PaperId where value : String
deriving DecidableEq, Repr, Inhabited

structure ClaimId where
  value : String
  canonical : Option CanonicalClaimId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure SupportId where value : String
deriving DecidableEq, Repr, Inhabited

structure FrameworkId where
  value : String
  canonical : Option CanonicalFrameworkId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure ParadigmId where
  value : String
  canonical : Option CanonicalParadigmId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure BridgeId where
  value : String
  canonical : Option CanonicalBridgeId := none
  provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString
deriving DecidableEq, Repr, Inhabited

structure ConflictId where value : String
deriving DecidableEq, Repr, Inhabited

structure HumanName where
  short : String
  full : String
deriving Repr, Inhabited

def mkPaperId (s : String) : PaperId := { value := s }
def mkSupportId (s : String) : SupportId := { value := s }
def mkConflictId (s : String) : ConflictId := { value := s }

def mkCanonicalClaimId (id : CanonicalClaimId) : ClaimId :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId id

def mkAdhocClaimId (s rationale sourceTag : String) : ClaimId :=
  PhysicsLogic.Philosophy.mkAdhocClaimId s rationale sourceTag

def mkCanonicalBridgeId (id : CanonicalBridgeId) : BridgeId :=
  PhysicsLogic.Philosophy.mkCanonicalBridgeId id

def mkAdhocBridgeId (s rationale sourceTag : String) : BridgeId :=
  PhysicsLogic.Philosophy.mkAdhocBridgeId s rationale sourceTag

inductive Maturity where
  | scratch
  | exampleSketch
  | representationTest
  | sourceInventoried
  | partialFormalMap
  | frameworkComplete
  | logicComplete
  | sourceReviewed
deriving DecidableEq, Repr

def Maturity.rank : Maturity -> ℕ
  | .scratch => 0
  | .exampleSketch => 1
  | .representationTest => 2
  | .sourceInventoried => 3
  | .partialFormalMap => 4
  | .frameworkComplete => 5
  | .logicComplete => 6
  | .sourceReviewed => 7

def Maturity.le (a b : Maturity) : Prop :=
  a.rank ≤ b.rank

inductive LibraryLane where
  | metadata
  | mathSupport
  | physicalObjects
  | technicalFramework
  | bridge
  | paperTest
  | documentation
deriving DecidableEq, Repr

inductive ModuleMaturity where
  | sketch
  | interfaceCandidate
  | paperTested
  | hardened
  | sourceAudited
deriving DecidableEq, Repr

structure ModuleContract where
  moduleName : Lean.Name
  lane : LibraryLane
  maturity : ModuleMaturity
  allowedImports : List Lean.Name
  exportedConcepts : List String
  forbiddenPatterns : List String
  requiredPaperTests : List PaperId
  notes : String
deriving Repr

structure DefinitionAccuracyReview where
  targetName : Lean.Name
  lane : LibraryLane
  objectSemantics : String
  technicalFrameworks : List FrameworkId
  paradigmCommitments : List ParadigmId
  equivalenceRelations : List EquivalenceRelationKind
  conventions : List SupportId
  validityRegime : List ValidityRegimeKind
  sourceOrLiteratureSupport : List SupportId
  knownCaveats : List String
  reviewerNotes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
```

Build:

```text
lake build PhysicsLogic.PaperLogic.Basic
```

#### `PhysicsLogic/PaperLogic/Levels.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Basic
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive FormalizationLevel where
  | mathematicalRigor
  | technicalFramework
  | philosophicalParadigm
deriving DecidableEq, Repr

structure LevelProfile where
  levels : List FormalizationLevel
  primaryLevel : FormalizationLevel
  explanation : String
deriving Repr

def LevelProfile.uses (profile : LevelProfile)
    (level : FormalizationLevel) : Prop :=
  level ∈ profile.levels

def level_math : FormalizationLevel := .mathematicalRigor
def level_framework : FormalizationLevel := .technicalFramework
def level_paradigm : FormalizationLevel := .philosophicalParadigm

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Source.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Basic
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure CitationKey where value : String
deriving DecidableEq, Repr, Inhabited

inductive SourceRelation where
  | directStatement
  | paraphrase
  | normalizedFormalStatement
  | formalizerInterpretation
  | importedLiterature
  | readingNoteIndex
deriving DecidableEq, Repr

structure PaperRecord where
  id : PaperId
  citationKey : CitationKey
  title : String
  authors : List String
  year : ℕ
  venue : Option String := none
  sourcePath : Option String := none
  notePath : Option String := none
  summary : String
deriving Repr

structure SourceLocator where
  paper : PaperId
  relation : SourceRelation
  sectionName : Option String := none
  subsection : Option String := none
  theoremLabel : Option String := none
  definitionLabel : Option String := none
  equationLabel : Option String := none
  page : Option String := none
  notePath : Option String := none
  description : String
deriving Repr

def SourceLocator.isDirect (loc : SourceLocator) : Prop :=
  loc.relation = SourceRelation.directStatement

def sourcePage
    (paper : PaperId) (relation : SourceRelation)
    (page description : String) : SourceLocator :=
  { paper := paper, relation := relation, page := some page,
    description := description }

def sourceSection
    (paper : PaperId) (relation : SourceRelation)
    (sectionName description : String) : SourceLocator :=
  { paper := paper, relation := relation, sectionName := some sectionName,
    description := description }

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Support.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Source
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive SupportOrigin where
  | sourcePremise
  | technicalFramework
  | philosophicalParadigm
  | convention
  | mathematicalSupport
  | physicsLiterature
  | bridge
  | modelingChoice
deriving DecidableEq, Repr

inductive SupportStatus where
  | active
  | provisional
  | deferred
  | deprecated
  | toReclassify
deriving DecidableEq, Repr

structure SupportHeader where
  id : SupportId
  origin : SupportOrigin
  status : SupportStatus
  source : Option SourceLocator := none
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  summary : String
  notes : String := ""
deriving Repr

structure SupportToken
    (id : SupportId) (origin : SupportOrigin) (P : Prop) : Prop where
  proof : P

def SupportToken.use {id : SupportId} {origin : SupportOrigin} {P : Prop}
    (h : SupportToken id origin P) : P :=
  h.proof

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Framework.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive FrameworkObjectRole where
  | stateSpace | operator | observable | fieldConfiguration | actionFunctional
  | measure | symmetryGroup | gaugeData | boundaryCondition | regulator
  | parameter | other

inductive EquivalenceRelationKind where
  | gaugeEquivalence | diffeomorphism | reparameterization
  | unitaryEquivalence | fieldRedefinition | schemeChange | duality
  | quotientByConjugation | other

inductive InvarianceKind where
  | gauge | diffeomorphism | lorentz | poincare | euclidean | translation
  | rotation | conformal | supersymmetry | brst | globalInternal | other

inductive ValidityRegimeKind where
  | exact | perturbative | semiclassical | effective | finiteVolume
  | continuumLimit | lowEnergy | highEnergy | thermal | sourceSpecified | other

structure FrameworkObject where
  name : HumanName
  role : FrameworkObjectRole
  semantics : String
  equivalenceRelations : List EquivalenceRelationKind := []
  caveats : List String := []
deriving Repr

structure FrameworkContext where
  id : FrameworkId
  name : HumanName
  levelProfile : LevelProfile
  source : Option SourceLocator := none
  objects : List FrameworkObject := []
  invariances : List InvarianceKind := []
  conventions : List SupportId
  supports : List SupportId
  validityRegime : List ValidityRegimeKind := []
  notes : String
deriving Repr

structure FrameworkInstance (ctx : FrameworkContext) (Theory : Type u) where
  theory : Theory
  objectRealizationSupport : List SupportId
  axiomSupport : List SupportId
  invarianceSupport : List SupportId
deriving Repr

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Paradigm.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive ParadigmAxis where
  | measurement | observable | locality | realism | naturalness
  | effectiveDescription | emergence | gaugeRedundancy | typicality
  | explanation | sourceSpecified | other

structure ParadigmCommitment where
  id : ParadigmId
  name : HumanName
  axis : ParadigmAxis
  summary : String
  source : Option SourceLocator := none
  supports : List SupportId := []
  caveats : List String := []
deriving Repr

structure ParadigmContext where
  id : ParadigmId
  name : HumanName
  commitments : List SupportId
  rejectedAlternatives : List String
  interpretiveRole : String
  notes : String
deriving Repr

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Claim.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Levels
import PhysicsLogic.PaperLogic.Source
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive ClaimRole where
  | definition
  | hypothesis
  | lemma
  | mainTheorem
  | corollary
  | noGo
  | bridge
  | interpretation
  | example
  | conventionFix
deriving DecidableEq, Repr

inductive ClaimStatus where
  | sourceLocated
  | normalized
  | formalized
  | tested
  | sourceReviewed
deriving DecidableEq, Repr

inductive FaithfulnessStatus where
  | verbatim
  | normalized
  | weakened
  | strengthened
  | interpretive
  | needsSourceReview
deriving DecidableEq, Repr

structure ClaimHeader where
  id : ClaimId
  paper : PaperId
  source : SourceLocator
  role : ClaimRole
  status : ClaimStatus
  faithfulness : FaithfulnessStatus
  levels : List FormalizationLevel := []
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  supports : List SupportId := []
  dependencies : List ClaimId := []
  summary : String
  notes : String := ""
deriving Repr

structure FormalClaim (P : Prop) where
  header : ClaimHeader
  statementName : String := ""
deriving Repr

inductive EvidenceKind where
  | sourceText
  | leanStatement
  | importedTheorem
  | externalReview
deriving DecidableEq, Repr

structure ClaimEvidence where
  claim : ClaimId
  kind : EvidenceKind
  source : Option SourceLocator := none
  referenceName : Option Lean.Name := none
  summary : String
  notes : String := ""
deriving Repr

structure MisconceptionRecord where
  id : String
  correctedClaim : ClaimId
  misconception : String
  correction : String
  affectedFrameworks : List FrameworkId := []
  affectedParadigms : List ParadigmId := []
  support : List SupportId := []
  notes : String := ""
deriving Repr

def paperClaim
    (id : ClaimId) (source : SourceLocator) (role : ClaimRole)
    (status : ClaimStatus) (faithfulness : FaithfulnessStatus)
    (summary : String) (P : Prop) : FormalClaim P :=
  { header :=
      { id := id
        paper := source.paper
        source := source
        role := role
        status := status
        faithfulness := faithfulness
        summary := summary } }

def ClaimHeader.hasSupport (claim : ClaimHeader) (support : SupportId) : Prop :=
  support ∈ claim.supports

def ClaimHeader.usesFramework (claim : ClaimHeader) (framework : FrameworkId) : Prop :=
  framework ∈ claim.frameworks

def ClaimHeader.usesParadigm (claim : ClaimHeader) (paradigm : ParadigmId) : Prop :=
  paradigm ∈ claim.paradigms

def ClaimHeader.dependsOn (claim : ClaimHeader) (dependency : ClaimId) : Prop :=
  dependency ∈ claim.dependencies

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Dependency.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Claim
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

inductive DependencyEndpoint where
  | claim : ClaimId -> DependencyEndpoint
  | support : SupportId -> DependencyEndpoint
  | framework : FrameworkId -> DependencyEndpoint
  | paradigm : ParadigmId -> DependencyEndpoint
  | bridge : BridgeId -> DependencyEndpoint
deriving DecidableEq, Repr

inductive DependencyKind where
  | uses
  | assumes
  | normalizesFrom
  | importsResult
  | bridgesThrough
  | conflictsWith
deriving DecidableEq, Repr

structure DependencyEdge where
  source : DependencyEndpoint
  target : DependencyEndpoint
  kind : DependencyKind
  locator : Option SourceLocator := none
  notes : String := ""
deriving Repr

structure DependencyGraph where
  nodes : List DependencyEndpoint
  edges : List DependencyEdge
  notes : String := ""
deriving Repr

def DependencyGraph.hasEdge
    (graph : DependencyGraph) (source target : DependencyEndpoint) : Prop :=
  ∃ edge ∈ graph.edges, edge.source = source ∧ edge.target = target

def DependencyGraph.NoDangling (graph : DependencyGraph) : Prop :=
  ∀ edge ∈ graph.edges, edge.source ∈ graph.nodes ∧ edge.target ∈ graph.nodes

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Bridge.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.PaperLogic.Dependency
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure TransportedObject where
  name : HumanName
  sourceDescription : String
  targetDescription : String
  preservedStructure : List String := []
  lostStructure : List String := []
  notes : String := ""
deriving Repr

structure BridgeHeader where
  id : BridgeId
  sourceFrameworks : List FrameworkId
  targetFrameworks : List FrameworkId
  transportedClaims : List ClaimId
  supports : List SupportId
  validityConditions : List SupportId
  lossesOrCaveats : List String
  faithfulness : String
  summary : String
  notes : String := ""
deriving Repr

structure BridgeClaim (P : Prop) where
  header : BridgeHeader
  propositionSummary : String

structure BridgeCaveat where
  bridge : BridgeId
  description : String
  affectedClaims : List ClaimId := []
deriving Repr

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Conflict.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Dependency
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure EscapeHatch where
  id : String
  target : DependencyEndpoint
  description : String
  source : Option SourceLocator := none
  cost : String := ""
  notes : String := ""
deriving Repr

structure ConflictHeader where
  id : ConflictId
  paper : PaperId
  source : SourceLocator
  target : DependencyEndpoint
  assumptions : List DependencyEndpoint
  summary : String
  notes : String := ""
deriving Repr

inductive MinimalityStatus where
  | unknown
  | minimal
  | knownNonminimal
deriving DecidableEq, Repr

structure InconsistentFamily where
  members : List DependencyEndpoint
  target : DependencyEndpoint
  minimality : MinimalityStatus := MinimalityStatus.unknown
  source : Option SourceLocator := none
  notes : String := ""
deriving Repr

structure FormalConflict (P : Prop) where
  header : ConflictHeader
  inconsistent : InconsistentFamily
  escapeHatches : List EscapeHatch := []
  dependencies : DependencyGraph
  statementName : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
```

#### `PhysicsLogic/PaperLogic/Coverage.lean`

Imports:

```lean
import PhysicsLogic.PaperLogic.Claim
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.PaperLogic.Framework
import PhysicsLogic.PaperLogic.Paradigm
import PhysicsLogic.PaperLogic.Bridge
import PhysicsLogic.PaperLogic.Conflict
```

Declarations:

```lean
set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

structure SectionCoverage where
  locator : SourceLocator
  representedClaims : List ClaimId := []
  representedSupports : List SupportId := []
  omittedMaterial : List String := []
  maturity : Maturity
  notes : String := ""
deriving Repr

structure PaperCoverage where
  paper : PaperId
  maturity : Maturity
  sections : List SectionCoverage := []
  claims : List ClaimId := []
  supports : List SupportId := []
  frameworks : List FrameworkId := []
  paradigms : List ParadigmId := []
  bridges : List BridgeId := []
  conflicts : List ConflictId := []
  omittedMaterial : List String := []
  notes : String := ""
deriving Repr

def PaperCoverage.hasClaim (coverage : PaperCoverage) (claim : ClaimId) : Prop :=
  claim ∈ coverage.claims

def PaperCoverage.hasSupport
    (coverage : PaperCoverage) (support : SupportId) : Prop :=
  support ∈ coverage.supports

def PaperCoverage.usesFramework
    (coverage : PaperCoverage) (framework : FrameworkId) : Prop :=
  framework ∈ coverage.frameworks

def PaperCoverage.usesParadigm
    (coverage : PaperCoverage) (paradigm : ParadigmId) : Prop :=
  paradigm ∈ coverage.paradigms

end PhysicsLogic.PaperLogic
```

#### Catalog Files

First-pass catalogs use closed canonical IDs:

```lean
import PhysicsLogic.PaperLogic.Framework

namespace PhysicsLogic.PaperLogic.Catalog.Frameworks

open PhysicsLogic.PaperLogic

def qft_wightman : FrameworkId := mkCanonicalFrameworkId .qftWightman
def qft_aqft : FrameworkId := mkCanonicalFrameworkId .qftAQFT
def qft_euclidean_os : FrameworkId := mkCanonicalFrameworkId .qftEuclideanOS
def qft_path_integral : FrameworkId := mkCanonicalFrameworkId .qftPathIntegral
def qft_wilsonian_rg : FrameworkId := mkCanonicalFrameworkId .qftWilsonianRG
def qft_four_d_n1_sym : FrameworkId := mkCanonicalFrameworkId .qftFourDN1SYM
def susy_quantum_mechanics : FrameworkId := mkCanonicalFrameworkId .susyQuantumMechanics
def gauge_flat_torus_bundles : FrameworkId := mkCanonicalFrameworkId .gaugeFlatTorusBundles

end PhysicsLogic.PaperLogic.Catalog.Frameworks
```

```lean
import PhysicsLogic.PaperLogic.Paradigm

namespace PhysicsLogic.PaperLogic.Catalog.Paradigms

open PhysicsLogic.PaperLogic

def locality_microcausality : ParadigmId :=
  mkCanonicalParadigmId .localityMicrocausality
def locality_no_superluminal_signaling : ParadigmId :=
  mkCanonicalParadigmId .localityNoSuperluminalSignaling
def observables_operator : ParadigmId := mkCanonicalParadigmId .observablesOperator
def observables_algebraic : ParadigmId := mkCanonicalParadigmId .observablesAlgebraic
def measurement_projective : ParadigmId := mkCanonicalParadigmId .measurementProjective
def measurement_operational : ParadigmId := mkCanonicalParadigmId .measurementOperational
def naturalness_wilsonian : ParadigmId := mkCanonicalParadigmId .naturalnessWilsonian
def emergence_effective : ParadigmId := mkCanonicalParadigmId .emergenceEffective

end PhysicsLogic.PaperLogic.Catalog.Paradigms
```

### Taxonomy Discipline

The first implementation pass should avoid enum sprawl. Add an enum only when
Lean pattern matching or stable query semantics need it. Otherwise use IDs,
short strings, or catalog records until paper tests prove that a closed
vocabulary is useful.

Required closed taxonomies:

```text
FormalizationLevel
SourceRelation
SupportOrigin
SupportStatus
ClaimRole
ClaimStatus
FaithfulnessStatus
Maturity
```

These are closed from day one because they drive source review, promotion
gates, and local indexes across paper tests. Bell may only use a subset. After
the Bell pilot, revisit every unused case and either justify it from another
near-term paper test or move it to a catalog/string vocabulary.

Deferred vocabularies:

```text
object role
invariance kind
bridge faithfulness
escape hatch kind
paradigm axis
coverage status
math support status
```

Those deferred vocabularies may start as `String`, `SupportId`, `ParadigmId`,
or ordinary catalog entries. Promote them to enums only after at least two paper
tests need the same case split.

Support classification uses two orthogonal axes:

```lean
inductive SupportOrigin where
  | sourcePremise
  | technicalFramework
  | philosophicalParadigm
  | convention
  | mathematicalSupport
  | physicsLiterature
  | bridge
  | modelingChoice
deriving DecidableEq, Repr

inductive SupportStatus where
  | active
  | provisional
  | deferred
  | deprecated
  | toReclassify
deriving DecidableEq, Repr
```

Mathematical support import state should be represented by `SupportStatus` and
notes on the support header, not by a second math-support status enum in the
first pass.

### First-Pass Lean Skeleton

The first pass can keep hard statements as propositions, but it should not put
vacuous `Prop` fields directly into core data structures. Use concrete
predicates, support tokens, source locators, or support IDs. It should avoid
dependent cleverness until paper tests show a real need.

Representative support token:

```lean
namespace PhysicsLogic.PaperLogic

structure SupportToken (id : SupportId) (origin : SupportOrigin) (P : Prop) : Prop where
  proof : P

def SupportToken.use {id : SupportId} {origin : SupportOrigin} {P : Prop}
    (h : SupportToken id origin P) : P :=
  h.proof

end PhysicsLogic.PaperLogic
```

`SupportToken` gives signature-level traceability. Once a proof is projected by
`.use`, the ID no longer travels with the resulting proposition. This is an
accepted first-pass tradeoff: theorem signatures and metadata are the audit
surface. If later dependency extraction needs proof-term-level traceability,
that should be a separate design change rather than an implicit promise of this
wrapper.

Representative claim and evidence shape:

```lean
namespace PhysicsLogic.PaperLogic

structure FormalClaim (P : Prop) where
  header : ClaimHeader
  statementName : String := ""

structure ClaimEvidence where
  claim : ClaimId
  kind : EvidenceKind
  referenceName : Option Lean.Name := none
  source : Option SourceLocator := none
  summary : String
  notes : String := ""

end PhysicsLogic.PaperLogic
```

Representative dependency graph:

```lean
namespace PhysicsLogic.PaperLogic

inductive DependencyEndpoint where
  | claim : ClaimId -> DependencyEndpoint
  | support : SupportId -> DependencyEndpoint
  | framework : FrameworkId -> DependencyEndpoint
  | paradigm : ParadigmId -> DependencyEndpoint
  | bridge : BridgeId -> DependencyEndpoint
deriving DecidableEq, Repr

structure DependencyEdge where
  source : DependencyEndpoint
  target : DependencyEndpoint
  kind : DependencyKind
  locator : Option SourceLocator := none
  notes : String := ""
deriving Repr

structure DependencyGraph where
  nodes : List DependencyEndpoint
  edges : List DependencyEdge
  notes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
```

The graph need not enforce acyclicity at first. Physics arguments often have
expository loops where definitions, conventions, and source claims refer to
each other. Acyclic proof dependencies are a later extraction problem, not a
first-pass paper parsing requirement.

### Domain Module First-Pass Shape

Each reusable domain module should expose typed physical objects, predicates,
and module contracts. It should not own paper-specific source claims.

Example:

```lean
namespace PhysicsLogic.QFT.Supersymmetry

structure GradedHilbertData where
  State : Type u
  isBosonic : State -> Prop
  isFermionic : State -> Prop
  energy : State -> Prop

structure WittenIndexData where
  beta : Type u
  TraceExpression : Type v
  traceExpression : TraceExpression
  traceFormula : beta -> Prop
  betaIndependenceSupport : PaperLogic.SupportId
  spectrumSupport : PaperLogic.SupportId
  traceSupport : PaperLogic.SupportId
  pairingSupport : PaperLogic.SupportId

def moduleContract : PaperLogic.ModuleContract :=
  { moduleName := ``PhysicsLogic.QFT.Supersymmetry
    lane := PaperLogic.LibraryLane.technicalFramework
    maturity := PaperLogic.ModuleMaturity.interfaceCandidate
    allowedImports := [``PhysicsLogic.PaperLogic]
    exportedConcepts := ["WittenIndexData"]
    forbiddenPatterns := ["Bool claim fields", "paper-specific source claims"]
    requiredPaperTests :=
      [{ value := "paper.witten.constraints_susy_breaking.1982" }]
    notes := "Reusable supersymmetry interfaces; paper claims live in Papers." }

end PhysicsLogic.QFT.Supersymmetry
```

This is intentionally less ambitious than a full Hilbert-space formalization.
The first objective is faithful representation of argument structure. Imported
or assumed mathematics can later refine individual fields without changing the
paper-logic layer.

### Paper Module First-Pass Shape

Every paper test should have a metadata spine before it grows theorem bodies.

```lean
namespace PhysicsLogic.Papers.SomePaper

open PhysicsLogic.PaperLogic

namespace Meta

def paperId : PaperId := mkPaperId "paper.some_paper.year"

def paper : PaperRecord := ...

def source_main_claim : SourceLocator := ...

def support_framework_axioms : SupportHeader := ...

def claim_main_header : ClaimHeader := ...

def claim_main (ctx : SomeFrameworkContext) : FormalClaim (MainClaim ctx) :=
  { header := claim_main_header
    statementName := `main_claim }

def dependencies : DependencyGraph := ...

def coverage : PaperCoverage := ...

end Meta

end PhysicsLogic.Papers.SomePaper
```

Theorem bodies can lag behind metadata. A paper file with an honest claim graph
and explicit missing support is more useful to the library than a theorem whose
statement hides the real physics in nameless hypotheses.

### Bell Pilot Implementation Card

The Bell pilot is the first real test of the `PaperLogic` schema. It should be
small, honest, and conservative. The current Bell file proves a finite,
deterministic, CHSH-style no-go statement. That is valuable, but it is not the
full measure-theoretic Bell theorem and not literally Bell's original 1964
inequality. The metadata must say this.

Imports to add to `PhysicsLogic/Papers/Bell.lean`:

```lean
import PhysicsLogic.PaperLogic
import PhysicsLogic.PaperLogic.Catalog.Frameworks
import PhysicsLogic.PaperLogic.Catalog.Paradigms
```

Namespace policy:

- Preserve the existing `namespace Bell`.
- Add metadata under `namespace Bell.Meta`.
- Do not rename existing theorem declarations in the first pass.

Required first-pass IDs:

```text
paper.bell.1964

claim.bell.finite_chsh_inequality
claim.bell.singlet_chsh_violation
claim.bell.no_finite_deterministic_lhvt_singlet
claim.bell.quantum_lhvt_conflict

support.bell.finite_hidden_variable_space
support.bell.deterministic_outcomes
support.bell.local_outcome_functions
support.bell.probability_distribution_normalized
support.bell.singlet_pauli_correlation
support.bell.measurement_settings_coplanar_spin

framework.quantum.finite_dimensional
framework.bell.finite_deterministic_lhvt
paradigm.locality.no_superluminal_signaling
paradigm.realism.hidden_variables
paradigm.measurement.projective
```

Bell metadata skeleton:

```lean
namespace Bell

namespace Meta

open PhysicsLogic.PaperLogic

-- Implemented in PhysicsLogic/Papers/Bell.lean:
--   paperId, paper, source locators,
--   finiteHiddenVariableSupport, localitySupport, singletCorrelationSupport,
--   chshClaim, quantumChshClaim, bellNoGoClaim,
--   bellDependencyGraph, bellConflict, coverage.
--
-- The implemented code is the canonical skeleton because it has been checked
-- by `lake build PhysicsLogic.Papers.Bell`.

end Meta

end Bell
```

Bell acceptance:

- Existing theorem names remain stable.
- The file builds after adding imports and metadata.
- `Bell.Meta.coverage.maturity = Maturity.representationTest`.
- Metadata states that the current formal theorem is finite/deterministic and
  CHSH-style.
- No reusable quantum-measurement definition is introduced in `Papers/Bell.lean`.

### Assumption Registry Migration Card

The registry migration happens after `PhysicsLogic.PaperLogic.Support` builds.
`PaperLogic` itself must not import `PhysicsLogic.Assumptions`; the dependency
direction is from `Assumptions.lean` to the metadata support layer.

Import change:

```lean
import PhysicsLogic.Units
import PhysicsLogic.PaperLogic.Support
```

Registry entry shape:

```lean
namespace PhysicsLogic

structure AssumptionRegistryEntry where
  id : String
  description : String
  origin : PaperLogic.SupportOrigin
  status : PaperLogic.SupportStatus
  sourceHint : Option String := none
  frameworkHints : List String := []
  paradigmHints : List String := []
  notes : String := ""
deriving Repr

def AssumptionRegistryEntry.toSupportHeader
    (entry : AssumptionRegistryEntry) : PaperLogic.SupportHeader :=
  { id := PaperLogic.mkSupportId entry.id
    origin := entry.origin
    status := entry.status
    source := none
    frameworks := entry.frameworkHints.map PaperLogic.mkFrameworkId
    paradigms := entry.paradigmHints.map PaperLogic.mkParadigmId
    summary := entry.description
    notes := entry.notes }

end PhysicsLogic
```

Migration rules:

- Keep every existing `AssumptionId.*` string stable.
- Add origin/status metadata without changing theorem statements.
- Classify basic group laws, matrix identities, and standard analytic support
  as `SupportOrigin.mathematicalSupport`.
- Classify Wightman, OS, RG, CFT crossing/modularity, BRST/BV, and SUSY
  framework inputs as `SupportOrigin.technicalFramework`.
- Classify measurement, locality, observables, realism, naturalness, typicality,
  and explanation principles as `SupportOrigin.philosophicalParadigm`.
- Classify imported physics-paper results as `SupportOrigin.physicsLiterature`.
- Mark unresolved classification as `SupportStatus.toReclassify`, not as an
  empty note.

Initial high-priority registry rows:

```text
quantum.singlet_pauli_correlation
  origin: technicalFramework
  status: active
  frameworks: framework.quantum.finite_dimensional
  paradigms: paradigm.measurement.projective

quantum.pauli_direction_observable
  origin: technicalFramework
  status: active
  frameworks: framework.quantum.finite_dimensional
  paradigms: paradigm.measurement.projective

quantum.pure_to_density_axioms
  origin: mathematicalSupport
  status: active
  notes: pure-state density construction takes an explicit trace functional and
         `PureToDensityAssumptions`; trace-one support is not hidden behind
         witness extraction.

euclidean.os_reconstruction
  origin: bridge
  status: deferred
  frameworks: framework.qft.euclidean_os, framework.qft.wightman

sym.lorentz.group.*
  origin: mathematicalSupport
  status: active or deferred depending on local proof availability.
```

Registry acceptance:

- `lake build PhysicsLogic.Assumptions`.
- `lake build PhysicsLogic.Core`.
- A local scan finds no raw string `PhysicsAssumption "..."` call sites in new
  code.
- `ASSUMPTIONS.md` has origin/status columns before broad paper retrofitting.

### Philosophy-To-Lean Translation Table

The three levels should have direct implementation consequences.

```text
Level 1: mathematical rigor
  Lean object: imported theorem, typeclass instance, SupportOrigin.mathematicalSupport.
  Lives in: MathSupport or external imports.
  Paper role: supplies mathematics, not the distinctive physics claim.
  Anti-pattern: presenting a hard math theorem as a physics postulate.

Level 2: technical framework
  Lean object: framework context, typed physical object, framework axiom,
    SupportOrigin.technicalFramework, SupportOrigin.physicsLiterature, bridge support.
  Lives in: domain modules and PaperLogic.Framework.
  Paper role: defines the technical language in which claims are meaningful.
  Anti-pattern: using raw propositions with no framework identity.

Level 3: philosophical paradigm
  Lean object: ParadigmCommitment, ParadigmContext, support token,
    conflict escape hatch, bridge caveat.
  Lives in: PaperLogic.Paradigm, catalogs, paper metadata.
  Paper role: exposes interpretive commitments such as locality, measurement,
    observables, naturalness, emergence, explanation, and typicality.
  Anti-pattern: hiding paradigm choices in theorem names or informal comments.
```

### Object Semantics Guardrails

The rewrite should reject these representation mistakes during review:

```text
states as numbers
operators as scalar functions unless the domain really requires it
observables as bare strings
measurements as proof-irrelevant labels
actions as scalar values instead of functionals
path integrals as ordinary finite sums unless explicitly finite-dimensional
gauge transformations as optional annotations
quotient/gauge equivalence as a comment instead of a predicate or relation
boundary conditions as unnamed theorem hypotheses
regularization as an implicit convention
naturalness as an untyped aesthetic note
```

Preferred replacements:

```text
state spaces, state predicates, or algebraic state functionals
operator-like structures with domain/codomain information
observable algebras or measurement contexts
action functionals on configuration spaces
measure-like formal contexts with stated support assumptions
gauge group actions and equivalence relations
boundary/spin/twist data as explicit structures
regularization schemes as framework data
naturalness as a paradigm commitment with source and caveats
```

### Definition Accuracy Contracts

Technical correctness is not enough if the encoded object has the wrong
philosophical role, and philosophical explicitness is not enough if the
technical definition is physically wrong. Every reusable physics definition
should therefore carry an accuracy contract before it is treated as a stable
interface.

Core requirement:

- A definition must say what kind of physical object it represents.
- A definition must say which equivalence relation, quotient, gauge redundancy,
  or observer/measurement convention is being used when that matters.
- A definition must separate object data from assumptions about that object.
- A definition must distinguish technical framework commitments from
  philosophical paradigm commitments.
- A definition must expose the regime of validity: finite-dimensional,
  perturbative, semiclassical, Euclidean, Lorentzian, compactified,
  regulated, continuum, algebraic, operational, or heuristic.
- A definition must identify conventions: units, signs, metric signature,
  spin structure, boundary conditions, normalizations, orientation, grading,
  and source-specific notation.
- A definition must list known caveats instead of burying them in comments.

Representative review metadata:

```lean
namespace PhysicsLogic.PaperLogic

structure DefinitionAccuracyReview where
  targetName : Lean.Name
  lane : LibraryLane
  objectSemantics : String
  technicalFrameworks : List FrameworkId
  paradigmCommitments : List ParadigmId
  equivalenceRelations : List EquivalenceRelationKind
  conventions : List SupportId
  validityRegime : List ValidityRegimeKind
  sourceOrLiteratureSupport : List SupportId
  knownCaveats : List String
  reviewerNotes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
```

This record is metadata, not a proof obligation. Its purpose is to force the
right questions before a physics definition hardens.

Layer-specific accuracy contracts:

```text
PaperLogic
  Must define metadata schemas only. It must not smuggle in physics semantics.
  Claims, supports, bridges, and coverage records describe reasoning structure;
  domain modules define the physical objects.

MathSupport
  Must classify imported, deferred, or locally proved mathematics. It must not
  rebrand mathematical theorem debt as physics input. The Mathlib version in
  lake-manifest.json is the baseline for what counts as imported support.

Quantum
  Must keep pure states, mixed states, density operators, observables,
  measurements, channels, effects, and expectation values distinct. It must say
  whether states are vectors, rays, density matrices, positive functionals, or
  operational preparations. Measurement definitions must state whether they use
  projective, POVM, operational, or algebraic-observable paradigms.

Quantum Information
  Must distinguish mathematical entropy inequalities from physical claims about
  subsystems, observers, factorization, and recoverability. Subsystem
  factorization is a paradigm/framework commitment in black-hole settings, not
  a harmless background convention.

SpaceTime and Symmetries
  Must distinguish points, events, manifolds, metrics, causal structures,
  coordinate choices, frames, and group actions. Lorentz, Poincare, conformal,
  diffeomorphism, and Euclidean invariance should be represented by the action
  that acts on the relevant object, not by a name alone.

General Relativity
  Must treat diffeomorphism equivalence as structural, not optional. Local
  coordinate expressions, gauge choices, global causal assumptions, energy
  conditions, asymptotic conditions, and observer choices must be explicit.
  Semiclassical gravity is a separate framework from classical GR.

Classical Field Theory
  Must model fields as configurations or sections, actions as functionals, and
  Euler-Lagrange/Noether claims as framework claims with hypotheses. Gauge
  redundancy, boundary terms, variational domains, and equations of motion must
  not be compressed into scalar placeholders.

Gauge Theory
  Must distinguish Lie algebra, local group, global form, center, bundle,
  connection, holonomy, gauge transformation, gauge orbit, line operator, and
  topological sector. Ordinary commuting holonomies, almost-commuting
  holonomies, twisted bundles, spin structures, and boundary conditions are
  different objects.

QFT Wightman/AQFT
  Must distinguish Hilbert spaces, states, domains of unbounded operators,
  operator-valued distributions, local algebras, covariance, locality, spectrum
  condition, vacuum, and representations. Theorems such as Reeh-Schlieder,
  PCT, spin-statistics, Haag, and reconstruction results are support or bridge
  claims unless locally proved.

Euclidean QFT and Path Integrals
  Must distinguish Euclidean Schwinger functions, OS axioms, reflection
  positivity, Wick rotation, formal path-integral measures, regularized
  measures, and Lorentzian amplitudes. Lorentzian actions may be complex-valued;
  Euclidean positivity is a framework condition, not a universal fact. Insertion
  integrals are unnormalized until divided by the partition function with a
  nonzero-normalization witness.

Renormalization Group
  Must distinguish cutoff, scale, scheme, flow, beta function, fixed point,
  relevant/marginal/irrelevant deformation, universality class, and effective
  description. Naturalness is a paradigm commitment when used evidentially.
  Renormalization must not be represented as adding fake terms to an already
  physical Lagrangian. The regularized path integral is defined using a
  regularized measure and a bare Lagrangian; the so-called counterterms are
  terms in that bare Lagrangian, with a role relative to a chosen
  parametrization and renormalization prescription. Operator products and OPEs
  are source/framework-supported data; do not require universal dimension
  additivity of coincident products.

CFT and String Theory
  Must distinguish worldsheet CFT data, target-spacetime interpretation,
  BRST cohomology, vertex operators, modular invariance, conformal blocks,
  defects, boundary conditions, backgrounds, D-branes, and duality dictionaries.
  AdS/CFT and worldsheet-to-spacetime maps are bridges with caveats, not
  unqualified identity claims.

Supersymmetry
  Must distinguish grading, fermion parity, supercharges, Hamiltonian,
  superalgebra relations, central charges, multiplets, vacua, BPS conditions,
  Witten index, boundary conditions, and supersymmetry breaking. The Witten
  index requires trace/spectrum/pairing support and should not be defined as
  the obstruction theorem itself.

Paradigm Layer
  Must make measurement, observables, locality, realism, naturalness,
  emergence, typicality, and explanation commitments explicit. These are not
  weaker than technical definitions; they are different dependencies in the
  paper's logic.
```

Blocking accuracy failures:

- A definition identifies the wrong kind of object.
- A theorem depends on a framework or paradigm not visible in its hypotheses or
  metadata.
- A gauge, diffeomorphism, or quotient relation is only mentioned in prose.
- A source-paper convention changes the statement but is not represented.
- A support assumption is used as if it were a definition.
- A philosophical commitment is hidden inside a technical framework definition.
- A bridge is used as if it were definitional equality.
- A hard theorem from the literature is encoded as a field of a structure
  rather than as support, evidence, or a theorem statement.

### Renormalization And Counterterm Precision

The technical layer must model renormalization as a relation between bare data
and physical definitions, not as a folk story in which counterterms are
ontologically separate additions to the "real" theory.

Core position:

- The regularized path integral is defined from regularized configuration data,
  a regularized measure, and a bare Lagrangian/action functional.
- The bare Lagrangian is the Lagrangian used in the regularized definition.
- "Counterterm" is a role that some terms play relative to a chosen
  parametrization, regulator, scheme, and normalization condition. Counterterms
  are still terms.
- A physical coupling is defined by a renormalization prescription relating it
  to bare parameters and regulator dependence.
- A physical operator is defined by a prescription relating it to bare operator
  insertions, including possible mixing, normalization, subtraction, and scale
  dependence.
- The path integral computes bare insertion functionals in the regulated
  theory; physical correlators require operator and parameter renormalization
  data.

Representative technical schema:

```lean
namespace PhysicsLogic.QFT.Renormalization

open PhysicsLogic.PaperLogic

inductive RegulatorKind where
  | lattice
  | momentumCutoff
  | dimensional
  | pauliVillars
  | heatKernel
  | finiteVolume
  | sourceSpecified
  | other

structure RegulatorData (Regulator : Type u) where
  id : String
  kind : RegulatorKind
  regulator : Option Regulator := none
  scaleParameterLabel : Option String := none
  preservedInvariances : List InvarianceKind := []
  brokenInvariances : List InvarianceKind := []
  supports : List SupportId := []
  notes : String := ""

structure RegularizedPathIntegralData where
  id : String
  FieldConfiguration : Type u
  measure : RegularizedMeasureData FieldConfiguration
  bareLagrangian : BareLagrangianPresentation FieldConfiguration
  Insertion : Type x
  InsertionValue : Type y
  insertionFunctional : Insertion -> FieldConfiguration -> InsertionValue
  sourceInsertions : List Insertion := []
  supports : List SupportId := []

structure LagrangianTerm (FieldConfiguration : Type u) (ActionValue : Type v) where
  Parameter : Type w
  id : String
  termFunctional : FieldConfiguration -> ActionValue
  role : LagrangianTermRole
  parameterValue : Option Parameter := none
  expressionLabel : String
  supports : List SupportId := []

structure BareLagrangianPresentation (FieldConfiguration : Type u) where
  id : String
  ActionValue : Type v
  actionFunctional : FieldConfiguration -> ActionValue
  terms : List (LagrangianTerm FieldConfiguration ActionValue)
  countertermTermIds : List String := []
  notes : String := ""

structure RenormalizationScheme where
  id : String
  name : String
  normalizationConditions : List String := []
  subtractionConventions : List SupportId := []
  scaleParameter : Option String := none
  notes : String := ""

structure CouplingRenormalization where
  BareParameter : Type u
  PhysicalCoupling : Type v
  Regulator : Type w
  bareParameterAtRegulator : Regulator -> BareParameter
  physicalCoupling : PhysicalCoupling
  scheme : RenormalizationScheme
  regulator : RegulatorData Regulator
  definingPrescription : SupportId
  relation : Regulator -> BareParameter -> PhysicalCoupling -> Prop
  notes : String := ""

structure OperatorRenormalization where
  bareInsertion : OperatorInsertion
  PhysicalOperator : Type w
  physicalOperator : PhysicalOperator
  scheme : RenormalizationScheme
  normalizationSupport : SupportId
  mixingWith : List OperatorInsertion := []
  notes : String := ""

structure RenormalizedTheoryPresentation where
  regularizedDefinition : RegularizedPathIntegralData
  scheme : RenormalizationScheme
  couplingDefinitions : List CouplingRenormalization := []
  operatorDefinitions : List OperatorRenormalization := []
  physicalRegime : List ValidityRegimeKind := []
  continuumLimitSupport : Option SupportId := none
  notes : String := ""

end PhysicsLogic.QFT.Renormalization
```

Design rules:

- Do not define a separate "counterterm Lagrangian" as though it were an
  independent physical object. If useful, represent it as a selected sublist or
  role annotation on terms in a `BareLagrangianPresentation`.
- Do not state that the "bare Lagrangian plus counterterms" defines the theory;
  the bare Lagrangian already contains all terms used in the regularized
  definition.
- Do not identify bare couplings with physical couplings without a scheme and
  support relation.
- Do not identify bare inserted functionals with physical operators without
  operator-renormalization data.
- Do not encode renormalization as purely mathematical theorem debt. It is a
  technical framework construction with choices, conventions, and validity
  conditions.
- If a paper uses a renormalized coupling or operator, the paper claim graph
  should depend on the relevant `CouplingRenormalization` or
  `OperatorRenormalization` data.

Misconception record template:

```lean
def countertermMisconception : PhysicsLogic.PaperLogic.MisconceptionRecord :=
  { id := "misconception.qft.counterterms_external_terms"
    correctedClaim :=
      PhysicsLogic.PaperLogic.mkCanonicalClaimId
        .qftRenormalizationCountertermsAreBareLagrangianTerms
    misleadingStatement := "Counterterms are extra terms added to the true Lagrangian after divergences appear."
    correctedStatement :=
      "The regularized path integral is defined with a bare Lagrangian. Terms called counterterms are terms in that bare Lagrangian, identified by their role relative to a renormalization prescription."
    whereItAppears := ["introductory QFT textbook exposition", "informal perturbative renormalization discussions"]
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_path_integral,
                   PhysicsLogic.PaperLogic.Catalog.Frameworks.qft_wilsonian_rg]
    paradigms := []
    supports := []
    source := none
    correctionKind := "technical-framework clarification"
    caveats :=
      ["One may split a displayed formula into classical-looking terms and counterterm-labeled terms for bookkeeping.",
       "The split is scheme- and parametrization-dependent; the full bare Lagrangian is the defining input."]
    notes := "" }
```

### Misconception And Folklore Correction

PhysicsLogic should not merely mirror common language in the literature. It
should help separate precise claims from slogans, approximations, pedagogy, and
subcommunity folklore. This matters because some misconceptions are widespread
enough that a source-faithful formalization must either correct them or mark
the regime in which the slogan is valid.

Correction rule:

- Do not encode a known-misleading slogan as a definition.
- Record the slogan, its intended use, and the corrected statement separately.
- Treat the corrected statement as framework- and paradigm-sensitive.
- Attach source or literature support when the correction is not merely a local
  naming convention.
- Use neutral language. The goal is faithful physics, not scoring points
  against a subcommunity.

Representative metadata:

```lean
namespace PhysicsLogic.PaperLogic

structure MisconceptionRecord where
  id : ClaimId
  misleadingStatement : String
  correctedStatement : String
  whereItAppears : List String
  frameworks : List FrameworkId
  paradigms : List ParadigmId
  supports : List SupportId
  source : Option SourceLocator := none
  correctionKind : String
  caveats : List String
  notes : String := ""
deriving Repr

end PhysicsLogic.PaperLogic
```

`MisconceptionRecord` should be used sparingly. It is for claims that would
distort downstream formalization if left uncorrected.

Initial correction targets:

```text
Gauge symmetry
  Misleading slogan: gauge symmetry is an ordinary physical symmetry.
  Correction: gauge transformations are redundancies of description; physical
    symmetries, global symmetries, large gauge transformations, higher-form
    symmetries, and boundary/edge symmetries require separate treatment.

Gauge-variant fields
  Misleading slogan: every field in a Lagrangian is directly observable.
  Correction: observables depend on the chosen framework: gauge-invariant
    local operators, Wilson/'t Hooft lines, algebraic observables, BRST
    cohomology classes, or gauge-fixed computational objects.

Path integrals
  Misleading slogan: the path integral is an ordinary measure integral.
  Correction: in QFT it is often formal, regulated, oscillatory, Euclideanized,
    perturbative, or constructive only under additional support. Measures,
    actions, regulators, contours, and analytic continuations are distinct.

Wick rotation
  Misleading slogan: Euclidean and Lorentzian theories are automatically
    equivalent by substituting t -> -i tau.
  Correction: Wick rotation is a bridge requiring analyticity, spectrum,
    boundary, positivity, and reconstruction hypotheses. OS reconstruction is a
    structured bridge, not a definitional equality.

Euclidean positivity
  Misleading slogan: every Euclidean path integral gives a positive measure.
  Correction: theta terms, fermion determinants, chemical potentials,
    real-time contours, gauge fixing, and sign problems can invalidate naive
    positivity. Positivity is a framework assumption or theorem with caveats.

Spontaneous symmetry breaking
  Misleading slogan: SSB is visible in any finite-volume system in the same way
    as in infinite volume.
  Correction: exact finite-volume systems often preserve the symmetry; SSB is
    tied to thermodynamic/infinite-volume limits, superselection, boundary
    conditions, order of limits, or explicit source terms.

Witten index
  Misleading slogan: a zero Witten index means supersymmetry is broken.
  Correction: nonzero index obstructs spontaneous SUSY breaking under trace,
    discreteness, pairing, and regulator assumptions. Zero index is
    inconclusive without additional analysis.

Finite-volume regulators
  Misleading slogan: a compactified calculation automatically computes the
    unregulated theory.
  Correction: the relation to the target theory is a framework/bridge claim
    depending on boundary conditions, gaps, compactification scale, states
    escaping to infinity, and deformation invariance.

Naturalness
  Misleading slogan: naturalness is a theorem or a consistency condition.
  Correction: naturalness is an evidential or explanatory paradigm in most
    physics arguments. It may be formalized as a paradigm commitment, prior, or
    model-selection principle, not as a universal theorem.

Renormalization group
  Misleading slogan: RG flow is a unique physical trajectory independent of
  scheme and coordinates on theory space.
  Correction: beta functions and couplings can be scheme-dependent; fixed
  points, critical exponents, universality classes, and monotonic quantities
  require precise framework hypotheses.

Counterterms and renormalization
  Misleading slogan: counterterms are extra terms added to the true Lagrangian
    to cancel infinities.
  Correction: the regularized path integral is defined with a bare Lagrangian.
    Counterterms are terms in that bare Lagrangian, distinguished by their role
    relative to a chosen parametrization, regulator, scheme, and
    renormalization prescription. Physical couplings and physical operators are
    defined by their relations to bare couplings and bare operator insertions.

Thermalization
  Misleading slogan: thermalization, chaos, ergodicity, ETH, and typicality are
    interchangeable.
  Correction: these are distinct technical and paradigm commitments. A paper
    using one to justify another must expose the bridge assumptions.

Locality in quantum gravity
  Misleading slogan: Hilbert-space factorization and local subregions work in
    gravity exactly as in nongravitational QFT.
  Correction: constraints, dressing, gauge redundancy, edge modes, asymptotic
    observables, and holographic dictionaries complicate factorization and
    locality. This is a paradigm/framework issue in black-hole arguments.

Entanglement entropy in QFT
  Misleading slogan: continuum entanglement entropy is always a finite
    ordinary number associated to a region.
  Correction: it often needs regulators, algebraic definitions, relative
    entropy, split property assumptions, or renormalized quantities.

Anomalies
  Misleading slogan: anomalies are always mistakes to remove.
  Correction: gauge anomalies obstruct consistency, while global and 't Hooft
    anomalies are physical data and constraints. The anomaly type must be
    explicit.

S-matrix
  Misleading slogan: every QFT has an S-matrix as its primary observable.
  Correction: S-matrix language requires asymptotic states and is inappropriate
    or incomplete for many curved-spacetime, finite-volume, thermal, confining,
    or CFT settings.

Dualities
  Misleading slogan: dual theories are literally identical in all structures.
  Correction: duality claims specify a dictionary, observables, regimes,
    protected sectors, limits, and possible losses of information. They are
    bridge claims unless formal equivalence data are supplied.

String critical dimensions
  Misleading slogan: "critical dimension = 26 or 10" is a sufficient string
    theory definition.
  Correction: critical dimension statements depend on worldsheet field
    content, anomaly cancellation, ghosts, supersymmetry, background, and
    quantization framework. Do not encode them as trivial constants.
```

Implementation policy:

- A misconception can be represented as a `MisconceptionRecord`, a bridge
  caveat, a paradigm commitment, or a conflict escape hatch.
- Paper files should not be forced to litigate every misconception. Add records
  when the misconception would change the formal statement or dependency graph.
- Corrections should cite source locators, standard literature support, or
  explicit formalizer notes.
- If a slogan is valid in a restricted regime, encode the regime rather than
  rejecting the slogan outright.

### Patch Queue For The Rewrite

The implementation should follow this exact order unless a local build exposes
a dependency issue:

0. Stabilize the current working tree before code rewrite:
   commit or explicitly stage the deprecated-paper cleanup, `.gitignore`,
   `README.md`, `PhysicsLogic/Papers.lean`, and this `blueprint.md` so the
   first implementation patch is reviewable.
1. Add `PaperLogic/Basic.lean`, import it from `PaperLogic.lean`, and build the
   narrow target.
2. Add `Levels.lean` and `Source.lean`.
3. Add `Support.lean` with `SupportToken`.
4. Add `Framework.lean` and `Paradigm.lean`.
5. Add `Claim.lean`, then adjust helper names to avoid ambiguity.
6. Add `Dependency.lean`, `Bridge.lean`, `Conflict.lean`, and `Coverage.lean`.
7. Add catalog files with IDs only.
8. Add or update aggregators.
9. Extend the assumption registry with support origin and status while keeping old
   IDs stable.
10. Add one tiny `Papers/Bell` metadata spine to test the schema.
11. Add supersymmetry and gauge-theory skeleton contexts needed for
    `WittenConstraints`.
12. Add `Papers/WittenConstraints` metadata and claim graph at
    `representationTest` maturity.
13. Before promoting `WittenConstraints` past `representationTest`, manually
    review the 1982 PDF scan and reconcile the hidden-assumption checklist with
    source locators, companion-literature notes, or formalizer-interpretation
    markers.
14. Generalize only the helpers that are used by at least two paper tests.
15. Add local docs indexes after metadata names stabilize.

Each patch should answer:

- What new public names were introduced?
- Which module contract did they satisfy?
- Which local target was built?
- Which support or source debt remains explicit?

### Local Validation Matrix

Use local commands only.

```text
After PaperLogic/Basic.lean
  lake build PhysicsLogic.PaperLogic.Basic

After each PaperLogic file
  lake build PhysicsLogic.PaperLogic.<File>
  lake build PhysicsLogic.PaperLogic

After catalog files
  lake build PhysicsLogic.PaperLogic.Catalog.Frameworks
  lake build PhysicsLogic.PaperLogic.Catalog.Paradigms
  lake build PhysicsLogic.PaperLogic

After assumption registry changes
  lake build PhysicsLogic.Core
  rg -n "PhysicsAssumption \"|AssumptionId\\.anonymous|toReclassify" PhysicsLogic

After each domain skeleton
  lake build <narrow domain target>
  lake build PhysicsLogic.Core

After each paper metadata spine
  lake build PhysicsLogic.Papers.<Paper>
  lake build PhysicsLogic.Papers

Before considering the rewrite phase complete
  lake build PhysicsLogic
  rg -n "Bool.*claim|claim.*Bool|axiom|sorry|admit|True :=|by trivial" PhysicsLogic
```

Interpretation rule:

- A scan hit is not automatically a bug. It is a prompt for classification.
  For example, old paper-test `sorry`s may remain if they are cataloged and do
  not leak into reusable library modules.

### Completion Definition For Implementation Readiness

The blueprint is implementation-ready when these statements are true:

- Every new file has a declared purpose and owner layer.
- Every reusable module has a contract target.
- Every paper test has required metadata declarations.
- Assumptions have origin, status, source hint, and framework or paradigm hints
  where available.
- Source faithfulness has a workflow distinct from proof completion.
- Mathematical theorem debt is separated from physics representation debt.
- No active design step depends on hosted automation.
- Papers exercise the library; they do not define the library.

### Implementation Readiness Lock

As of 2026-04-25, the design above is ready for Lean implementation and the
first implementation slice has a fixed concrete shape:

```text
Implemented metadata spine:
  PhysicsLogic/PaperLogic/Basic.lean
  PhysicsLogic/PaperLogic/Levels.lean
  PhysicsLogic/PaperLogic/Source.lean
  PhysicsLogic/PaperLogic/Support.lean
  PhysicsLogic/PaperLogic/Framework.lean
  PhysicsLogic/PaperLogic/Paradigm.lean
  PhysicsLogic/PaperLogic/Claim.lean
  PhysicsLogic/PaperLogic/Dependency.lean
  PhysicsLogic/PaperLogic/Bridge.lean
  PhysicsLogic/PaperLogic/Conflict.lean
  PhysicsLogic/PaperLogic/Coverage.lean
  PhysicsLogic/PaperLogic/Catalog/Frameworks.lean
  PhysicsLogic/PaperLogic/Catalog/Paradigms.lean
  PhysicsLogic/PaperLogic/Catalog/Misconceptions.lean
  PhysicsLogic/PaperLogic/Catalog/DefinitionAccuracy.lean
  PhysicsLogic/PaperLogic.lean

Implemented technical-framework slice:
  PhysicsLogic/MathSupport/*
  PhysicsLogic/MathSupport.lean
  PhysicsLogic/ClassicalFieldTheory/GaugeTheory/*
  PhysicsLogic/ClassicalFieldTheory/GaugeTheory.lean
  PhysicsLogic/QFT/GaugeTheory/*
  PhysicsLogic/QFT/GaugeTheory.lean
  PhysicsLogic/QFT/Renormalization.lean
  PhysicsLogic/QFT/Supersymmetry/*
  PhysicsLogic/QFT/Supersymmetry.lean

Implemented paper pilots:
  PhysicsLogic/Papers/Bell.lean metadata namespace
  PhysicsLogic/Papers/WittenConstraints.lean metadata-first source-faithfulness test
```

Lean-specific implementation decisions:

- Use `SourceLocator.sectionName`, not `section`, because `section` is a Lean
  command keyword.
- Use `DependencyEdge.source`, `DependencyEdge.target`, and
  `DependencyEdge.locator`, not `from`, `to`, and a second `source` field.
- `PaperLogic` remains independent of `PhysicsLogic.Assumptions`; the
  dependency direction is `Assumptions -> PaperLogic.Support`.
- Paper pilots may contain incomplete source coverage only when the omission is
  represented in `PaperCoverage.omittedMaterial`.
- Reusable supersymmetry interfaces use typed state spaces, parity maps,
  supercharge/Hamiltonian actions, typed Witten-index beta parameters and
  integer index values, and typed 4d SYM field/action/vacuum data. The 4d SYM
  record points to typed Yang-Mills and global-form data; strings are
  source-facing labels only.
- Gauge-theory interfaces distinguish gauge group data, principal bundles,
  flat connections, ordinary commuting holonomies, twisted/almost-commuting
  holonomies, global forms, flux/sector labels, and Yang-Mills action
  functionals.
- MathSupport interfaces classify imported or deferred spectral, trace, torus,
  and group-theoretic mathematics. They are support records, not replacement
  foundations for Mathlib.
- Witten paper claims must be physics-shaped propositions such as
  `WittenIndexDefined`, `WittenIndexBetaIndependent`, and
  `IndexObstructsSUSYBreaking`; they must not merely assert metadata
  non-emptiness.
- Renormalization interfaces use typed field configurations, bare
  action/functionals, insertions, coupling relations, and operator insertions.
  Strings are labels for prescriptions and source matching, not substitutes for
  the formal objects.
- Misconception records live in
  `PhysicsLogic/PaperLogic/Catalog/Misconceptions.lean` and are prospective
  defaults. Auditing older modules against them is separate work.
- Definition-accuracy review records live in
  `PhysicsLogic/PaperLogic/Catalog/DefinitionAccuracy.lean`.

### No-Open-Decisions Checklist

Implementation may begin when every item below has a fixed answer. The current
answer is listed here to avoid reopening design questions during the Lean
rewrite.

```text
Where does metadata infrastructure live?
  PhysicsLogic/PaperLogic/*

Does PaperLogic import Assumptions?
  No. Assumptions imports PaperLogic.Support after the support layer exists.

What is the first paper pilot?
  Bell, because it tests claim/support/conflict/coverage without Witten-specific
  supersymmetry or gauge-theory infrastructure.

What is the first source-faithfulness stress test?
  Witten 1982, after Bell validates the metadata skeleton.

What is the SupportToken universe?
  Prop. It gives signature-level traceability, not proof-term-level
  traceability.

Do catalogs contain full framework records in the first pass?
  No. First-pass catalogs are ID-only.

Are counterterms separate objects from the bare Lagrangian?
  No. They are terms in a bare Lagrangian with a role relative to a
  renormalization prescription.

Are physical couplings bare couplings?
  No. Physical couplings are defined through renormalization prescriptions
  relating them to bare parameters, regulator data, and scheme choices.

Are physical operators bare inserted functionals?
  No. Physical operators are defined through operator-renormalization data,
  including normalization, mixing, subtraction, and scale dependence when
  applicable.

Do paper files define reusable physics concepts?
  No. They may reveal missing concepts, which then move to domain modules.

Are misconception corrections part of the technical design?
  Yes, when the misconception would otherwise change a definition, theorem
  statement, or dependency graph.

Where do misconception records live?
  PhysicsLogic/PaperLogic/Catalog/Misconceptions.lean.

Are misconception records retroactive audits?
  No. They are prospective correction records until an audit backlog item names
  an existing module.

Where do definition-accuracy review records live?
  PhysicsLogic/PaperLogic/Catalog/DefinitionAccuracy.lean.

Where does renormalization framework metadata live?
  PhysicsLogic/QFT/Renormalization.lean in the first implementation slice; split
  submodules only after paper tests force enough surface area.

Which first paper/tests motivate renormalization metadata?
  The counterterm precision requirement itself plus future perturbative-QFT
  tests; cTheorem and VafaWitten may cite the vocabulary but should not own it.

Are existing paper namespaces required to change immediately?
  No. New paper modules should use PhysicsLogic.Papers.<PaperName>; existing
  modules such as Bell may keep their public namespace until a deliberate
  compatibility refactor.

What is the fate of *_clean.lean paper orphans?
  They are not active pilots or aggregator imports. Fold useful content into
  canonical paper files or archive/remove them in a separate cleanup patch.

Is ModuleContract.forbiddenPatterns enforced?
  No. It is documentation in the first pass; local rg scans are the current
  validation mechanism.

Are theorem proofs the main maturity signal for paper parsing?
  No. Source locators, support classification, dependency graphs, and coverage
  are equally central.

Can a paper file remain incomplete?
  Yes, if omitted material and source-review gaps are explicit.
```

First implementation target:

```text
Patch 0:
  Stabilize or explicitly stage the existing cleanup and blueprint changes
  Keep deprecated-paper material outside active imports
  Build PhysicsLogic.Core, PhysicsLogic.Papers, and PhysicsLogic locally if the
    baseline is meant to be implementation-ready

Patch A:
  Add PhysicsLogic/PaperLogic/Basic.lean
  Add PhysicsLogic/PaperLogic.lean importing Basic only
  Build PhysicsLogic.PaperLogic.Basic
  Build PhysicsLogic.PaperLogic

Patch B:
  Add Levels.lean and Source.lean
  Update PhysicsLogic/PaperLogic.lean
  Build narrow targets and PhysicsLogic.PaperLogic

Patch C:
  Add Support.lean
  Build PhysicsLogic.PaperLogic.Support
  Build PhysicsLogic.PaperLogic

Patch D:
  Add Framework.lean, Paradigm.lean, Claim.lean
  Build each narrow target, then PhysicsLogic.PaperLogic

Patch E:
  Add Dependency.lean, Bridge.lean, Conflict.lean, Coverage.lean
  Build each narrow target, then PhysicsLogic.PaperLogic

Patch F:
  Add ID-only catalog files plus misconception and definition-accuracy catalogs
  Build catalog targets and PhysicsLogic.PaperLogic

Patch G:
  Import PhysicsLogic.PaperLogic from PhysicsLogic/Core.lean
  Build PhysicsLogic.Core

Patch H:
  Add Bell.Meta metadata spine
  Build PhysicsLogic.Papers.Bell and PhysicsLogic.Papers
```

Do not start Witten, MathSupport, Supersymmetry, GaugeTheory, or
Renormalization implementation until Patch H has shown that the metadata spine
is ergonomic in a real paper file.

After Patch H:

```text
Patch I:
  Add QFT/Renormalization.lean
  Add PaperLogic/Catalog/Misconceptions.lean
  Add PaperLogic/Catalog/DefinitionAccuracy.lean
  Build PhysicsLogic.QFT.Renormalization and PhysicsLogic.PaperLogic

Patch J:
  Add QFT/Supersymmetry/* metadata skeletons
  Build PhysicsLogic.QFT.Supersymmetry and PhysicsLogic.Core

Patch K:
  Add Papers/WittenConstraints.lean at representationTest maturity
  Keep manual source-review gaps explicit in PaperCoverage.omittedMaterial
  Build PhysicsLogic.Papers.WittenConstraints and PhysicsLogic.Papers

Patch L:
  Before promoting WittenConstraints past representationTest, manually review
  the 1982 PDF scan and reconcile source locators, hidden-assumption checklist,
  and companion-literature notes.
```

## Historical Motivation: Design Flaws And Gaps

The central library goal is to parse the nontrivial logical content of physics
papers. The items below motivated the implementation blueprint above. Some are
addressed by the proposed `PaperLogic` schema; others remain review targets for
existing files. Treat this as motivation and audit backlog, not as a second
implementation plan.

### 1. Assumption IDs Must Survive Elaboration

`PhysicsAssumption id P` was historically definitionally equal to `P`. That
was convenient, but Lean did not remember the ID as a real part of the
proposition. The current implementation makes `PhysicsAssumption` a
proof-carrying structure: `.proof` discharges `P`, while the id remains in the
elaborated type.

Risk:

- Legacy theorem wrappers that merely return `h_phys.proof` are compatibility
  surfaces, not substantive physics proofs.
- Mathematical assumptions must be classified as proof debt or imported
  mathematics, not irreducible physics input.
- Dependency extraction should no longer rely only on source grep.

Needed design:

- Keep the proof-carrying assumption token for compatibility APIs.
- Use richer support structures for new paper-level claims when the support
  object has substantive fields.
- Replace routine mathematical `PhysicsAssumption`s with local proofs or
  Mathlib imports as interfaces mature.

### 2. No Uniform Paper Claim Schema

Paper modules currently encode claims directly as Lean definitions/theorems,
with local naming conventions. There is no uniform representation of a paper's
logical units.

Risk:

- It is hard to query "what did this paper assume?", "what did it prove?", or
  "what is the key no-go step?" across papers.
- Interpretive notes and Lean declarations can drift.
- Similar logical patterns across papers are not comparable.
- Existing `PhysicsLogic/Papers/` examples should be read as test cases for
  library design. They usually capture selected claims, not the full
  argumentative structure of the source papers.

Needed design:

- Add a paper-claim schema with fields like:
  - source paper ID,
  - section/equation/theorem locator,
  - claim role (`definition`, `hypothesis`, `lemma`, `mainTheorem`,
    `corollary`, `interpretation`, `bridge`),
  - dependencies,
  - formal Lean proposition,
  - status (`formalized`, `assumed`, `deferred`, `informalOnly`,
    `statementNeedsRepair`).
- Use this schema first for new paper modules, then retrofit the most important
  existing paper files.

### 3. Dependency Graph Is Implicit In Imports And Terms

The repo has good module boundaries, but paper logic needs claim-level
dependency tracking. Imports tell which files are available; they do not tell
which assumptions or lemmas a particular paper conclusion actually uses.

Risk:

- A paper can look formalized while the real argument is a single
  `PhysicsAssumption` extraction.
- It is hard to audit whether a conclusion depends on a controversial physical
  premise, a convention, or a proven mathematical bridge.
- Cross-paper comparisons remain manual.

Needed design:

- Add claim dependency records for major theorems.
- Track direct dependencies on `AssumptionId.*`.
- Track logical bridge dependencies separately from source-paper assumptions.
- Add local reports that answer:
  - assumptions used by theorem,
  - theorems depending on assumption,
  - conclusions depending only on Core,
  - conclusions depending on Papers proof debt.

### 4. Framework Context Is Not First-Class Enough

Physics papers often reason inside a framework: Wightman QFT, AQFT,
semiclassical gravity, perturbative string theory, Euclidean constructive QFT,
topological QFT, and so on. Current modules encode many frameworks, but paper
claims do not always carry a uniform "framework context" object.

Risk:

- Statements can silently change meaning across frameworks.
- A no-go theorem may be stated without the exact framework boundary that makes
  it true.
- Framework conflicts or translations are not queryable.

Needed design:

- Introduce lightweight framework-context records:
  - framework name,
  - object types in play,
  - accepted axioms/assumptions,
  - allowed inference bridges,
  - known incompatibilities or missing bridges.
- Require paper-level main claims to state their framework context explicitly.

### 5. Provenance Is Too Coarse

Current assumption descriptions are human-readable but usually not tied to exact
paper locations, equations, definitions, or page-level source provenance.

Risk:

- A user cannot reliably trace a formal claim back to the paper's actual text.
- Ambiguous claims from physics prose cannot be reviewed without repeating the
  source-reading work.
- It is hard to distinguish paper content from the formalizer's interpretation.

Needed design:

- Add source locators for paper claims:
  - citation key,
  - section,
  - theorem/equation number,
  - page if available,
  - note file path,
  - optional quote/paraphrase pointer.
- Keep interpretive claims separate from direct paper claims.

### 6. Claim Strength And Status Are Underspecified

The repo distinguishes Core from Papers and has `PhysicsAssumption`, but it does
not yet consistently distinguish:

- exact theorem from heuristic physics argument,
- conjecture from theorem,
- convention from physical postulate,
- physical input from mathematical infrastructure gap,
- statement formalized faithfully from statement repaired for correctness.

Risk:

- Users may overtrust a formal-looking theorem.
- Deferred proof debt and intentional physics assumptions can look the same.
- Paper parsing becomes less useful for controversy, comparison, and review.

Needed design:

- Add a small status taxonomy for paper claims and assumptions.
- Include confidence/faithfulness markers:
  - `verbatimStatementFormalized`
  - `statementNormalized`
  - `statementStrengthened`
  - `statementWeakened`
  - `interpretiveBridge`
  - `needsSourceReview`

### 7. Bridge Claims Need Their Own Layer

The most valuable paper-parsing work often lies between frameworks: OS to
Wightman, AdS string data to CFT data, Euclidean to Lorentzian, BV to BRST,
semiclassical gravity to QFT information theory. Current bridge modules exist,
but there is no uniform bridge-claim interface.

Risk:

- Bridges can become bins of assumptions rather than audited translations.
- It is hard to know which conclusions survive if a bridge is removed.
- The library cannot easily compare papers that use different frameworks to
  argue for related conclusions.

Needed design:

- Add explicit `FrameworkBridge` records:
  - source framework,
  - target framework,
  - transported objects,
  - transported assumptions,
  - transported conclusions,
  - validity conditions,
  - known losses of information.
- Use bridge records in cross-lane modules instead of ad hoc conjunction
  packages.

### 8. Negative And Conflict Claims Are Not Systematic

Physics papers often contain no-go theorems, inconsistency arguments, anomaly
cancellations, duality checks, and "these assumptions cannot all hold" results.
The repo has examples, but there is no general interface for conflict sets.

Risk:

- The library can represent positive packages more easily than contradictions
  or obstruction arguments.
- Comparing AMPS, Bell, Weinberg-Witten, Coleman, anomaly cancellation, and
  similar arguments remains ad hoc.

Needed design:

- Add a common pattern for conflict/no-go claims:
  - assumptions set,
  - target contradiction,
  - minimal inconsistent subset if known,
  - escape hatches or rejected assumptions,
  - theorem status.
- Use it to normalize AMPS, Bell, Weinberg-Witten, Coleman, and anomaly modules.

### 9. Search And Query Are Not Design Drivers Yet

If the library is meant to parse papers effectively, users should be able to
ask structured questions. Current code is searchable by text, but not yet by
claim role, framework, source, assumption status, or dependency.

Risk:

- The repo remains a collection of formalized files rather than a usable logic
  index for physics literature.

Needed design:

- Core PaperLogic exposes first-pass query predicates:
  `ClaimHeader.hasSupport`, `ClaimHeader.usesFramework`,
  `ClaimHeader.usesParadigm`, `ClaimHeader.dependsOn`,
  `PaperCoverage.hasClaim`, `PaperCoverage.hasSupport`,
  `PaperCoverage.usesFramework`, and `PaperCoverage.usesParadigm`.
- Paper pilots should include at least one small verified query when they are
  promoted to `representationTest`; Bell currently checks that its no-go claim
  uses the Bell-locality paradigm and that its coverage uses the finite
  hidden-variable framework.
- Maintain simple generated indexes:
  - `docs/indexes/claims.md`
  - `docs/indexes/assumptions-by-framework.md`
  - `docs/indexes/no-go-theorems.md`
  - `docs/indexes/bridges.md`
  - `docs/indexes/paper-status.md`
- These can be generated locally from Lean/source scans or maintained manually
  until better tooling is worth it.

### 10. The Core/Papers Boundary Is Necessary But Not Sufficient

The Core/Papers split is useful, but paper parsing also needs layers for:

- reusable framework vocabulary,
- source-paper claims,
- interpretive bridge claims,
- proof infrastructure,
- known proof debt,
- source reading notes.

Risk:

- Paper files may mix all of these layers in one module.
- Reusable concepts may remain trapped in one paper formalization.
- The mere existence of a Lean file under `Papers/` means the paper is being
  used as a testbed; it does not mean the paper has been parsed in depth.

Needed design:

- When a paper introduces reusable framework content, move it into the relevant
  Core lane after review.
- Keep paper modules focused on source-specific logical structure.
- Keep interpretive notes near the paper, but expose formal bridge interfaces in
  shared modules when they are reusable.
- Require an explicit paper coverage map before calling a paper representation
  mature.

### 11. No Coverage Standard For "Paper Parsed"

The repo needs a definition of done for paper parsing. A paper file that proves
or assumes one main theorem is not enough if the goal is to capture nontrivial
logical content in depth.

Risk:

- Paper modules remain illustrative examples rather than reliable logical maps.
- Important hidden premises, side lemmas, definitions, and framework choices are
  omitted.
- Users cannot tell whether a paper module is a toy sketch, a partial parsing,
  or a mature representation.

Needed design:

- Add a `PaperCoverage` record or tracked markdown template with:
  - bibliographic/source metadata,
  - section-by-section claim inventory,
  - definition inventory,
  - assumption inventory,
  - framework/context inventory,
  - main theorem dependency graph,
  - omitted claims and reasons,
  - statement-faithfulness notes,
  - current maturity level.
- Use maturity levels such as:
  - `exampleSketch`
  - `claimInventory`
  - `partialFormalMap`
  - `frameworkComplete`
  - `logicComplete`
  - `sourceReviewed`
- Treat current `Papers/` files mostly as `exampleSketch`,
  `representationTest`, or `partialFormalMap` until reviewed against source.

## Local Validation Commands

Use the `Local Validation Matrix` above as the authoritative validation plan.
The commands here are a compact reference for routine local checks:

```bash
lake build PhysicsLogic.Core
lake build PhysicsLogic.Papers
lake build PhysicsLogic
```

For narrow work, prefer targeted builds first:

```bash
lake build PhysicsLogic.Symmetries.Lorentz
lake build PhysicsLogic.SpaceTime.Minkowski
lake build PhysicsLogic.QFT.Wightman
lake build PhysicsLogic.StringTheory
lake build PhysicsLogic.Papers
```

Do not run `lake build` without a target. Do not run `lake clean`.

Useful local scans:

```bash
rg -n '^\s*axiom\b' PhysicsLogic PhysicsLogic.lean
rg -n '\bsorry\b' PhysicsLogic --glob '*.lean'
rg -n 'PhysicsAssumption\s+"|PhysicsAssumption\s+`' PhysicsLogic --glob '*.lean'
rg -n '\bBool\b' PhysicsLogic --glob '*.lean'
rg -n ':\s*True|→\s*True|∃[^\n]*True' PhysicsLogic --glob '*.lean'
```

## Audit Backlog A: Refresh The Local Harness

The backlog sections below collect review work that may feed the rewrite. They
are not an alternative phase plan. When a backlog item conflicts with the
Bell-first patch queue, the patch queue wins.

Problem: local audit files under `test/` are useful but ignored and stale in
several places. Some findings have already been fixed, while others remain
real. The repo should have a local harness that reflects the current state.

Tasks:

1. Move current audit material from ignored `test/` into a tracked documentation
   location, or regenerate a tracked summary from the current checkout.
2. Mark historical audit files as historical, including date, branch, and known
   stale sections.
3. Add a tracked `docs/audits/current.md` with:
   - current file/line counts,
   - current `sorry` distribution,
   - current assumption counts,
   - current known semantic risks,
   - current local validation commands.
4. Prefer documented `rg` and `lake build` commands over restoring script
   wrappers. Reintroduce scripts only if they become clearly simpler than the
   documented commands and have an explicit owner.
5. Keep any future scripts simple and transparent. They should be conveniences,
   not a separate source of truth.

Acceptance:

- The tracked documentation no longer claims outdated counts.
- A new contributor can understand which audit findings are current.
- Local checks can be run by hand without any hosted automation.

## Audit Backlog A2: Paper-Parsing Data Model

Problem: the current repo can encode physics claims, but it does not yet provide
a systematic library-level representation of the logical content of a paper.
That is the main design gap for the project goal.

Tasks:

1. Define a lightweight paper metadata layer:
   - `PaperId`
   - `SourceLocator`
   - `ClaimRole`
   - `ClaimStatus`
   - `FaithfulnessStatus`
   - `FrameworkId`
   - `ParadigmId`
   - `SupportOrigin`
2. Define a claim record for paper parsing:
   - source locator,
   - role,
   - framework context,
   - dependencies,
   - formal proposition,
   - status,
   - notes on normalization or interpretation.
3. Define a no-go/conflict schema:
   - assumption set,
   - contradiction target,
   - minimal inconsistent subset if known,
   - escape hatches,
   - theorem status.
4. Define a framework-bridge schema:
   - source framework,
   - target framework,
   - transported data,
   - validity conditions,
   - loss/faithfulness notes.
5. Pilot the schema on a small set of representative papers:
   - `Bell`
   - `AMPS`
   - `WeinbergWitten`
   - one active RG/CFT or Euclidean-QFT paper testbed,
   - one design review pass over the archived constructive-QFT material, without
     making it a normal build target,
   - one string-theory bridge module.

Acceptance:

- At least three paper modules expose their main logical content through the
  shared claim schema.
- A local index can answer what a paper assumes, what it concludes, which
  framework it uses, and which claims are formalized versus deferred.

## Audit Backlog B: Assumption Registry Hardening

Problem: `PhysicsAssumption` is the central traceability mechanism, but the
registry currently mixes permanent physics postulates, temporary theorem debt,
literature results, convention choices, and supporting mathematical facts.

Tasks:

1. Introduce support origin/status fields:
   - origin: source premise, technical framework, philosophical paradigm,
     convention, mathematical support, physics literature, bridge, or modeling
     choice.
   - status: active, provisional, deferred, deprecated, or to reclassify.
2. Extend registry entries to include category and status.
3. Regenerate `ASSUMPTIONS.md` with status/category columns.
4. Add a local report that lists:
   - zero-reference assumptions,
   - assumptions categorized as mathematical support,
   - assumptions marked `deferred`,
   - assumptions with descriptions that mention proof obligations.
5. Keep stable IDs stable. Retire old IDs by marking them obsolete before
   removal if external references may exist.
6. Decide whether paper-level assumptions should use a non-reducible labeled
   premise wrapper so IDs remain visible in theorem signatures and dependency
   extraction.
7. Preserve ergonomic projection from labeled assumptions to the underlying
   proposition without letting IDs silently erase everywhere.

Initial reclassification targets:

- zero-reference registry entries have been removed from the active registry;
  future removals should follow the same audit path.
- `lorentzInversePreservesMetric`
- `lorentzGroupInvMulCancel`
- `poincareGroupInvMulCancel`
- `lorentzBoostPreservesMetric`
- `spatialRotationPreservesMetric`
- `conformalPreservesNull`
- `conformalPreservesCausalStructure`
- `quantumPureToDensityAxioms`

Acceptance:

- Registry consumers can tell whether an assumption is permanent physics input
  or supporting mathematical infrastructure.
- Supporting mathematical facts may be imported, locally proved, or assumed, but
  they are not presented as physics postulates.
- Paper-level assumptions can be queried by ID, source, framework, and status.

## Audit Backlog C: Separate Mathematical Infrastructure From Physics Content

Problem: some current core modules use `PhysicsAssumption` for supporting
mathematical facts. That is acceptable only if those facts are clearly marked as
mathematical infrastructure or external support, not as physical content of a
paper.

Priority targets:

1. `PhysicsLogic/Symmetries/Lorentz.lean`
   - Reclassify Lorentz inverse metric preservation as mathematical support.
   - Reclassify inverse cancellation for `lorentzGroup` as mathematical support.
   - Import these facts or mark them as external mathematical support. Local
     proofs are optional and should only be done when they are trivial and
     clarify the interface.
   - Prefer a canonical `Group LorentzTransform` instance only if it improves
     the representation of paper arguments.
2. `PhysicsLogic/Symmetries/Poincare.lean`
   - Reclassify Poincare inverse cancellation as mathematical support.
   - Keep the paper-facing interface focused on Poincare symmetry assumptions
     rather than matrix algebra obligations.
3. `PhysicsLogic/SpaceTime/Minkowski.lean`
   - Classify boost and rotation metric preservation as mathematical support.
   - Import or prove direct matrix facts only when they simplify downstream
     physics claims.
4. `PhysicsLogic/SpaceTime/Conformal.lean`
   - Clarify whether `ConformallyRelated` needs a positive conformal factor.
   - Represent null/causal preservation as a framework bridge or mathematical
     support claim with explicit conditions.
   - Narrow or correct full causal preservation if the current statement is too
     strong for faithful paper parsing.
5. `PhysicsLogic/Quantum/Operators.lean`
   - Continue the good pattern used by `unitary_preserves_norm`.
   - Separate pure-state density proof obligations from physics postulates.
   - Treat trace-class/finite-dimensional trace obligations as mathematical
     infrastructure unless the paper itself is making them part of the argument.

Acceptance:

- Basic group laws, inverse cancellation, matrix preservation facts, and
  rank-one positivity facts are not confused with physics-paper assumptions.
- These facts are either imported, locally proved, or represented as clearly
  classified mathematical support assumptions.
- The paper-facing logical structure is easier to inspect because mathematical
  scaffolding is labeled separately from physics content.

## Audit Backlog D: Definition Soundness Review

Problem: this repo’s main risk is not build failure. The risk is a definition
that builds while saying the wrong physical thing.

Review checklist for every touched module:

1. Does the type encode the right physical object?
2. Are assumptions visible as fields or `PhysicsAssumption` arguments?
3. Are all `Prop` fields concrete and non-vacuous?
4. Are there any unconstrained existential witnesses?
5. Are theorem statements parameterized by the relevant physical theory or data?
6. Are symmetry/invariance claims stated with the right transformation action?
7. Are units and dimensions represented when they matter?
8. Are action-like objects functionals, not scalar constants?
9. Are finite-dimensional claims tied to a dimension or basis hypothesis?
10. Are named physics theorems stated as theorems, not as definition fields?

High-priority review targets:

- `PhysicsLogic/Quantum/Operators.lean`
  - Completed first pass: `pureToDensity` now takes an explicit trace
    functional and a `PhysicsAssumption` over `PureToDensityAssumptions`, so
    trace-one support is visible mathematical support rather than hidden witness
    extraction.
- `PhysicsLogic/Quantum/Measurement.lean`
- `PhysicsLogic/QuantumInformation/InformationTheorems.lean`
- `PhysicsLogic/SpaceTime/Conformal.lean`
- `PhysicsLogic/SpaceTime/Hypersurfaces.lean`
- `PhysicsLogic/Symmetries/Representations.lean`
- `PhysicsLogic/QFT/BV/BatalinVilkovisky.lean`
- `PhysicsLogic/QFT/RG/EffectiveAction.lean`
- `PhysicsLogic/QFT/CFT/TwoDimensional/Virasoro.lean`
- `PhysicsLogic/QFT/Smatrix/LSZ.lean`
  - Completed first pass: `KleinGordonOperatorData` carries the operator action,
    nontriviality, and optional support explicitly.
    `KleinGordonOperatorData.Valid` is now the availability predicate on that
    explicit data, and code needing the operator projects it from supplied data.

Acceptance:

- Each reviewed module has comments or helper definitions explaining intentional
  abstractions.
- Wrong or misleading statements are either fixed or documented as known debt
  with a concrete replacement direction.

## Audit Backlog E: QFT Core Interfaces

Goal: keep QFT modules physically meaningful while avoiding fake rigor.

Tasks:

1. Wightman:
   - Keep domain handling explicit for unbounded field operators.
   - Preserve the distinction between Wightman functions, field operators, and
     state spaces.
   - Track deferred theorems like Reeh-Schlieder, PCT, spin-statistics, and
     temperedness as deferred physics theorems, not primitive axioms.
2. Euclidean and OS reconstruction:
   - Keep reflection positivity, Euclidean invariance, and growth bounds
     explicit.
   - Connect OS reconstruction assumptions to Wightman data without pretending
     the analytic continuation is proved.
3. Path integral:
   - Preserve complex-action interfaces for generic quantum amplitudes.
   - Keep Euclidean real-action restrictions local to Euclidean modules.
   - Avoid treating functional measures as ordinary finite measures unless that
     is the module’s explicit abstraction.
4. BV/BRST:
   - Distinguish algebraic identities that belong to mathematical support from
     gauge-theoretic physics assumptions.
   - Gradually bridge to Mathlib algebraic structures where it reduces local
     duplication.
5. CFT:
   - Keep Virasoro, OPE, conformal blocks, modular invariance, defects, and
     boundary CFT separated by physical role.
   - Audit null-state, highest-weight, and character definitions for accurate
     representation-theoretic content.

Acceptance:

- QFT modules remain buildable through `PhysicsLogic.QuantumFieldTheory`.
- New QFT claims clearly separate framework axioms, deferred theorems, and
  definitions.

## Audit Backlog F: StringTheory And String Book Ingestion

Goal: continue the string-book program while routing content into physics lanes
instead of chapter-shaped modules only.

Tasks:

1. Keep `docs/stringbook/reading-index.md` as the reading map.
2. Use source `.tex`, PDF, and notebooks before encoding details. Reading notes
   are an index, not a source of final authority.
3. For each unit:
   - identify definitions,
   - identify claims,
   - classify assumptions,
   - route declarations to existing physics lanes,
   - update folder documentation.
4. Continue replacing claim-like `Bool` fields with `Prop`-typed fields or
   explicit theorem statements.
5. Split package definitions that mix:
   - input conditions,
   - convention choices,
   - derived formulas,
   - literature claims.
6. Keep cross-lane bridge modules limited to dependency wiring. Avoid burying
   new physics definitions in bridge files when they belong in QFT/CFT/GR/String
   domain modules.

Acceptance:

- New string content builds through `PhysicsLogic.StringTheory`.
- Every new assumption has an `AssumptionId`, registry entry, and catalog entry.
- Folder README files stay in sync with module scope.

## Audit Backlog G: Papers Proof Debt

Goal: use named-paper modules as a testing ground for PhysicsLogic's
representation infrastructure without mistaking them for mature paper parsings.
`Papers/` should stress-test whether the core library can express real paper
logic: assumptions, frameworks, bridges, no-go structures, definitions,
interpretive moves, and dependency graphs.

Current shape:

- The heaviest former `sorry` concentration has been moved out of the Lean
  source tree to ignored local `deprecated/` archives.
- The ignored deprecated testbeds include GlimmJaffe, Phi4_2D, and Charge4eTSC.
- The files currently emphasize selected formal claims and proof experiments.
  They do not yet aim to cover the full source-paper logic.

Development priorities:

1. Use `Papers/` examples to discover missing Core infrastructure.
   - When a paper needs a reusable concept, add or repair the concept in Core.
   - Keep paper-specific source claims in `Papers/`.
   - Keep interpretive bridges explicit.
   - Decide the fate of unimported companion files such as
     `Papers/AMPS_clean.lean` and `Papers/Bell_clean.lean`: either make their
     role explicit, fold useful content into the active paper modules, or
     remove them.
2. Add paper coverage maps before expanding formal content.
   - Source sections.
   - Claim inventory.
   - Assumption inventory.
   - Framework context.
   - Dependency graph.
   - Omitted material.
   - Maturity level.
3. Normalize representative paper patterns.
   - No-go arguments: `AMPS`, `Bell`, `WeinbergWitten`, `Coleman2D`.
   - Source-faithful hidden-assumption test fixture: Witten's 1982
     `Constraints on Supersymmetry Breaking`.
   - Archived constructive existence arguments: local ignored GlimmJaffe and
     Phi4_2D files.
   - Archived topological/condensed-matter examples: local ignored Charge4eTSC
     files.
   - RG/CFT monotonicity arguments: `cTheorem`.
4. Treat `sorry` reduction as secondary to representational fidelity. Remove a
   `sorry` when it clarifies the model or validates a representation pattern,
   but do not spend major effort proving supporting mathematics that belongs in
   imported math infrastructure.

Representation priority order:

1. `Bell`: complete the no-go/conflict metadata pattern.
2. `WittenConstraints`: create the paper test map for Witten's 1982
   supersymmetry-breaking paper, with explicit T^3/twisted-boundary and
   finite-volume assumptions.
3. `WeinbergWitten`: complete the no-go plus analytic-bridge metadata pattern.
4. `AMPS`: complete the paradigm-heavy conflict metadata pattern.
5. `Coleman2D`: classify the remaining placeholder as paper-specific theorem
   debt or external mathematical support.
6. `cTheorem`: classify the remaining mean-value-theorem placeholder as
   imported mathematical support or discharge it if the proof is short.
7. `VafaWitten`: expose positivity assumptions and Euclidean-to-physical
   interpretation as support and bridge records.
8. Archived Glimm-Jaffe, Phi4_2D, and Charge4eTSC material: mine for missing
   framework/support schemas only; do not treat ignored archives as active proof
   obligations.

Acceptance:

- `lake build PhysicsLogic.Papers` continues to pass for active testbeds.
- Ignored archives are not part of normal Lean builds.
- Each paper file has a maturity label.
- Mature paper work includes a coverage map, not just Lean declarations.
- Each removed `sorry` either validates an important representation pattern or
  belongs to paper-specific logic rather than generic mathematical infrastructure.

## Audit Backlog H: Documentation Discipline

Tasks:

1. Treat `blueprint.md` as the architecture source of truth until it is moved
   under `docs/` or explicitly replaced.
2. Keep `README.md` accurate for build targets and project scope, and make it
   point to the architecture source of truth rather than duplicating the plan.
3. Keep `AGENTS.md`, `agent.md`, `.claude/CLAUDE.md`, and
   `PhysicsLogic/TODO.md` consistent with the local workflow documented here;
   remove stale references to deleted scripts or hosted automation.
4. Keep `ASSUMPTIONS.md` generated or manually synchronized with
   `PhysicsLogic/Assumptions.lean`.
5. Add a short `docs/development.md` for local workflow:
   - target builds,
   - local scans,
   - assumption workflow,
   - module addition workflow.
6. Add module-level README files only where they help future contributors choose
   the right lane.
7. Keep `PhysicsLogic/TODO.md` as a short live queue, not a long historical
   audit dump.

Acceptance:

- A developer can identify the correct target to build within two minutes.
- A developer can add a new assumption without guessing the required files.

## Legacy Phase Notes

These notes preserve older audit sequencing. They are superseded by the
Bell-first patch queue above and should not be used as the implementation order.

### Legacy Phase 0: Baseline And Harness Refresh

Deliverables:

- Current tracked audit summary.
- Local-only scan scripts or documented commands.
- Updated counts for files, lines, assumptions, and `sorry`s.
- Mark stale audit findings as stale.

Exit criteria:

- `lake build PhysicsLogic.Core` passes.
- `lake build PhysicsLogic.Papers` passes.
- Current counts are documented in a tracked file.

### Legacy Phase 1: Separate Mathematical Support From Physics Content

Deliverables:

- Lorentz composition/inverse/inverse-cancel assumptions classified as
  mathematical support or imported/proved where convenient.
- Poincare inverse-cancel assumptions classified as mathematical support or
  imported/proved where convenient.
- Boost and rotation metric preservation classified as mathematical support.
- Conformal null/causal preservation represented with explicit framework
  conditions.
- Pure-state density proof obligations separated from physics-paper postulates.

Exit criteria:

- Assumption registry no longer treats these basic mathematical support facts as
  physics-paper content.
- Core build passes.

### Legacy Phase 2: Registry Classification

Deliverables:

- Registry category/status fields.
- Updated `ASSUMPTIONS.md`.
- Local report for zero-reference and math-deferred assumptions.
- Local report for zero-reference and external/imported math-support
  assumptions.

Exit criteria:

- Every assumption has a category.
- Mathematical support assumptions are visible and not confused with paper
  physics content.

### Legacy Phase 3: Definition Soundness Pass

Deliverables:

- Review and repair the high-priority modules listed in Workstream D.
- Replace misleading structures with physically meaningful alternatives.
- Add helper interfaces or imported-support markers where representation
  pressure reveals missing infrastructure.

Exit criteria:

- No newly discovered critical wrong-definition issues remain undocumented.
- Core build passes.

### Legacy Phase 4: QFT/String Bridges

Deliverables:

- Cleaner shared interfaces between CFT, StringTheory, PathIntegral, BV, and GR.
- Updated string-book routing docs.
- Bridge modules contain dependency wiring rather than hidden new semantics.

Exit criteria:

- `PhysicsLogic.QuantumFieldTheory` and `PhysicsLogic.StringTheory` both build.
- New assumptions are categorized and documented.

### Legacy Phase 5: Papers Testbed Maturation

Deliverables:

- Add maturity labels and coverage maps for representative `Papers/` examples.
- Use paper examples to identify missing reusable Core infrastructure.
- Remove or clearly mark `Classical.choose` usages that depend on external
  existence assumptions, especially when they affect paper-claim interpretation.
- Tighten active bridge interfaces as paper-logic representation tests.
- Treat ignored archives as reference material for schema design, not normal
  proof or build targets.

Exit criteria:

- `PhysicsLogic.Papers` builds.
- `Papers/` examples are clearly labeled as testbed, partial map, or mature
  representation.
- `sorry` count decreases only when doing so improves representational fidelity
  or validates a reusable interface.

## Operating Rhythm

For each development unit:

1. Read the relevant module and its aggregator.
2. Identify whether the task is definition repair, proof repair, assumption
   classification, or documentation.
3. Make the smallest coherent change.
4. Build the narrowest target.
5. Run local scans for forbidden patterns.
6. Build the relevant aggregate target.
7. Update documentation when interfaces or assumptions change.

## Triage Rules

Fix immediately:

- New `axiom`.
- New non-Papers `sorry`.
- New `Bool` claim field.
- New raw-string assumption ID.
- Any theorem statement that is plainly false.
- Any definition that makes the main object semantically wrong.

Schedule soon:

- Mathematical support facts labeled as physics assumptions.
- Bare `Prop` fields that need concrete predicates.
- Structures bundling derived theorem content.
- Stale documentation that changes contributor behavior.

Accept temporarily, with tracking:

- Deep physics theorems deferred behind explicit `PhysicsAssumption`.
- Literature results intentionally imported at this abstraction level.
- Mathematical infrastructure assumed locally when it is not the paper's
  nontrivial physics content.
- Papers-only `sorry`s that are cataloged and do not leak into Core.

## Agents Chat Acceptance Pass: Structural Corrections

This section records the corrections required by the critical `agents_chat.md`
review. These are not cosmetic renamings; they change the admissible model
space so weak or misleading physics encodings are no longer accepted silently.

Completed in the current hardening pass:

- `PhysicsLogic.Quantum.PureStateRay` is now an actual quotient of normalized
  Hilbert-space vectors by unit complex phase. The old user-supplied
  `samePhysicalState` predicate, which admitted `fun _ => True`, has been
  removed.
- `PhysicsLogic.Quantum.MeasurementScheme` no longer treats probabilities as
  free tables independent of the observable data. A `MeasurementProbabilityRule`
  ties each outcome probability to the expectation value of an outcome effect,
  and finite schemes require effect completeness, spectral/effect resolution,
  and explicit normalization.
- `PhysicsLogic.Quantum.UnboundedObservable` now carries a dense domain,
  domain-aware linearity/symmetry, adjoint-domain graph characterization, and
  self-adjoint domain/action equality. The existing `Observable` is explicitly
  the bounded or everywhere-defined case, with a wrapper into the unbounded
  interface.
- `PhysicsLogic.QFT.Supersymmetry.Z2GradedStateSpace` is now a graded quantum
  state space with a Hilbert-space instance, parity operator, sector eigenspace
  predicates, sector intersection, and sector decomposition. It no longer
  assigns every vector a boson/fermion label.
- `SuperchargeData` now encodes oddness by anticommutation with the parity
  operator and by sector exchange on parity eigenspaces. `SupersymmetryAlgebraData`
  carries a typed closure equality rather than an unstructured `Prop`.
- `PositiveEnergyPairingData` now expresses boson/fermion cancellation through
  sector maps on positive-energy eigenspaces rather than by a total parity label.
- `Papers/WittenConstraints.lean` no longer contains a hard-coded two-state toy
  model or tautological index value. It requires a source-reviewed
  `WittenRegulatedSystemInput` containing the graded Hilbert space, algebra,
  vacuum criterion, trace formula, beta parameter, and index value.
- `CompactifiedSYMRegulator` now contains typed `RegulatorBridgeData` relating
  the compactification, preserved supercharges, effective quantum mechanics,
  and source supports. The bridge is no longer a bare proposition.
- `KleinGordonOperatorData` in the LSZ layer now exposes a box operator and the
  mass-term formula `(□ + m²)` instead of accepting any nonzero differential
  operator.
- Shared `PaperLogic` paradigm/framework catalog entries now come from closed
  canonical inductive IDs; free string IDs remain only as source-specific escape
  hatches. The Bell philosophy pilot also uses closed canonical philosophy IDs.
- `FormalClaim`, `BridgeClaim`, and `FormalConflict` now store checked
  `LeanAnchor` references instead of raw string statement names.

Tracked development debt, and not to be disguised as complete:

- `LeanAnchor` checks exist, but benchmark files still need broader
  source-by-source use of `#check_physics_anchor` as their imported
  declarations stabilize.
- General spectral-measure and POVM infrastructure is still abstract. The
  finite measurement interface is substantive; continuous outcome spaces still
  need Mathlib measure theory or an imported spectral theorem layer.
- Spectral-measure and functional-calculus infrastructure for self-adjoint
  unbounded operators is still future work, but the observable interface itself
  now contains dense-domain and adjoint-graph semantics.
- The Witten benchmark is now honest input data, but the actual `T^3` twisted
  boundary-condition calculation, heat-kernel trace-class theorem, beta
  independence proof, and finite-volume-to-physical-SYM bridge remain source
  review and formalization work.
- `PaperLogic` is a compatibility provenance/source-tracing namespace, not the
  architecture layer. New architecture code imports `PhysicsLogic.Philosophy`;
  new source/benchmark metadata may import `PhysicsLogic.PaperLogic` directly
  until PaperLogic-owned identifiers are actually moved. `PhysicsLogic.Provenance`
  is only a compatibility facade.
- The blueprint remains longer than the desired stable architecture document.
  Once implementation catches up, duplicate exploratory text should be trimmed
  into a smaller canonical spec.

## Agents Chat Acceptance Pass: Proof-First Pivot

The later `agents_chat.md` update correctly identifies a deeper problem:
negative soundness gates are not enough. A library can have no `axiom`, no new
non-paper `sorry`, and no `True` placeholders while still being mostly
assumption wrappers and metadata. PhysicsLogic must therefore use positive
rigor gates.

Implemented in the current pass:

- `AssumptionKind`, `ProofPriority`, and `AssumptionClassification` classify
  assumptions as irreducible physics premises, imported physics theorems,
  imported mathematics, mathematical debt, convention packages, or benchmark
  debt.
- Known mathematical assumptions such as Lorentz/Poincare group laws,
  metric-preservation lemmas, BV nilpotence, and quantum-information theorems
  are no longer silently treated as physics premises. They are flagged as
  mathematical debt or imported mathematics.
- `PositiveRigorGate` records a positive standard for a module: minimum proof
  content level, concrete-instance requirement, math-debt audit requirement,
  and required count of substantive theorems.
- `MathSupport.Spectral` and `MathSupport.Trace` now expose actual proposition
  fields for eigenstate coverage, finite multiplicity, low-energy finiteness,
  trace-class operators, and heat-kernel trace existence. Support IDs are now
  provenance for propositions, not replacements for propositions.
- `PaperLogic` no longer owns a parallel claim/framework/paradigm ID hierarchy:
  those IDs are Philosophy-owned and `PaperLogic` aliases them for provenance
  compatibility.
- Formal statement anchors now use proof-carrying `LeanAnchor`s, and paper
  benchmark files can use `#check_physics_anchor` for imported declarations.
- `YangMillsTheoryData` now requires curvature data, curvature-quadratic
  density, integration/evaluation of the density, and an action formula tying
  the action functional to the curvature-squared presentation.
- `Quantum.Composite` now connects its elementary tensor map to Mathlib's
  algebraic tensor product and proves the qubit elementary-tensor
  inner-product law, alongside basic tensor-product consequences
  (`tensor_zero_left`, `tensor_zero_right`, `tensor_neg_left`,
  `tensor_neg_right`). `HilbertTensorProductSpace` adds dense algebraic range
  in a complete Hilbert carrier for code that needs the completed tensor
  product. `PureStateRay` gained the quotient equality iff phase-equivalence
  theorem.

Policy change:

- A new framework module is not "hardened" merely because it has no forbidden
  patterns. It must satisfy a positive rigor gate appropriate to its scope.
- Mathematical debt may be temporarily imported or support-tracked, but it must
  be classified as mathematical debt and scheduled for proof/import.
- Physics assumptions should converge toward irreducible physical premises and
  deep imported physics theorems, not routine algebra, analysis, or linear
  algebra.

Near-term proof-first milestones:

1. Replace the remaining routine mathematical `PhysicsAssumption`s in Lorentz
   and Poincare group laws with proofs from the concrete group constructions.
2. Build a finite-dimensional quantum-information proof cluster:
   no-cloning for two nonorthogonal states, unitary norm preservation already
   done, and basic density-operator lemmas.
3. Use the Mathlib Schwartz adapter in every new Wightman or OS benchmark
   instead of reintroducing source-local test-function records.
4. Construct one genuine Wightman/free-field example with a justified
   `PointwiseBoundaryValueRepresentative` before adding more QFT theorem
   wrappers.
5. Instantiate the Witten benchmark only after the `T^3` twisted-sector input
   has source-reviewed spectral and gauge-sector data.

## Fresh Claude Audit Closure: 2026-04-25

The latest `agents_chat.md` audit narrowed the remaining issues to five
operational points. The design disposition is now:

1. The stale Core build artifact is not a design flaw. Local rebuild verifies
   `PhysicsLogic.Core`, and the root `PhysicsLogic` aggregator now imports the
   full architecture rather than one paper benchmark.
2. Paper benchmarks must not carry `sorry`. Coleman now exposes the unbounded
   massless-fluctuation input as an explicit analytic premise, and the
   c-theorem benchmark requires continuity/differentiability of the RG
   c-function path before applying the monotonicity theorem.
3. Mathematical facts that remain behind `PhysicsAssumption` are classified in
   Lean as `mathematicalDebt` or `importedMathematics`. This includes
   Bianchi/conservation, Lorentz and Poincare inverse laws, conformal lightcone
   preservation, Clifford/Fock/chirality facts, BV/BRST algebra, and finite
   quantum-operator construction obligations. They may be imported or proved
   later, but they are not physics postulates.
4. Concrete examples are now the main positive-validation program, not a reason
   to redesign the whole architecture again. Required canonical examples are:
   free Wightman/Klein-Gordon, Schwarzschild black hole, SUSY oscillator/Witten
   index, and fermionic Fock parity grading.
5. Source and benchmark files remain tests of the reusable architecture.
   `Papers/` must not own domain concepts, and `PaperLogic` remains provenance
   metadata over the Philosophy-owned stack.

## Agents Chat Resolution Pass: Mathlib And Derived-Structure Corrections

Additional Claude-agent concerns have now been addressed in the Lean sources:

- `Quantum.Composite.TensorProductSpace` now includes the elementary-tensor
  inner-product law, and the concrete qubit tensor product proves it.
  `HilbertTensorProductSpace` is the preferred completion-aware interface:
  it inherits the Mathlib algebraic tensor-product bridge and requires dense
  algebraic range in the complete Hilbert carrier.
- `Quantum.Basic.innerProduct` documents Mathlib's conjugate-linear-first,
  linear-second convention so bra-ket reasoning is not silently flipped.
- `Symmetries.Spinors.CliffordModule` is a Mathlib-backed Clifford module:
  gamma maps are induced from `CliffordAlgebra.ι`, and `gamma_square` plus
  `gamma_anticomm` are proved from Mathlib's Clifford identities.
  `CliffordCoordinatePresentation` ties finite gamma-matrix conventions back
  to that semantic module.
- `Symmetries.LieAlgebras` now has Mathlib-backed Lorentz and Poincare
  Lie-algebra model interfaces. `LorentzMatrixCoordinatePresentation` and
  `PoincareMatrixCoordinatePresentation` tie the older matrix-index records to
  semantic Lie-algebra representations.
- `SpaceTime.ConnectionTheory` now requires its Christoffel symbols to equal
  the metric-derived Levi-Civita formula using a concrete coordinate partial
  derivative. The scalar covariant derivative is also tied to that coordinate
  partial derivative.
- `Philosophy.SourceLink.SourceLinkedFormalizationStack` now forces source
  links to target the actual philosophy paradigm/framework/claim stack. This
  codifies that `PaperLogic` is source/benchmark metadata over the philosophy
  spine, not the architecture spine; `PhysicsLogic.Provenance` is retained only
  as a compatibility facade for existing imports.
- `docs/indexes/agents-chat-resolution.md` records the disposition of each
  major audit concern: resolved in Lean, retained as compatibility debt, or
  tracked maturity debt.

## Comprehensive Audit Pass: Physics-Logic Corrections

The latest audit focused on definitions that were syntactically valid but
physically too weak. Implemented corrections:

- `Units.Basic` now has a typed dimensional-analysis substrate:
  `PhysicalDimension` is an integer exponent vector and `Quantity dimension`
  is the preferred type for new unit-sensitive interfaces. Legacy `Dimful`
  aliases remain compatibility debt so the broad tree keeps building.
- Finite classical coordinate spaces are transparent abbreviations, not opaque
  wrappers, so calculus and metric instances are available to the mechanics
  interfaces that claim to use them.
- `LagrangianSystem` now requires the displayed kinetic/potential split to
  reconstruct `L`, the action to be the interval integral of `L(q,qdot,t)`,
  and coordinate/velocity partial derivatives to be Frechet derivatives in
  coordinate basis directions.
- `HamiltonianSystem` now ties `partialH_q` and `partialH_p` to Frechet
  derivatives rather than arbitrary supplied functions.
- `IntegrableSystemTheory` now uses functional independence and a genuine
  frequency-map nondegeneracy condition for KAM-style hypotheses.
- `ChaosTheory` now represents Poincare sections with section set, transverse
  predicate, first-return time, return map, and landing law; recurrence is
  almost-everywhere in a finite-measure measure-preserving region.
- `PerturbationTheory` now includes the perturbation parameter in canonical
  perturbation expansions and fixes the order-zero/first-order semantics.
- `HamiltonJacobiTheory` now ties `partialS_q` to Frechet derivatives and
  replaces the old tautological action-variable existential with a named HJ
  action-integral functional.
- `SymmetryTheory` now represents continuous symmetries as one-parameter
  families, computes infinitesimal generators by derivatives, and states
  Noether conservation for a named charge under explicit action invariance.
- `ClassicalFieldTheory.NoetherTheory` now requires a variational-symmetry
  predicate before deriving current conservation, and names time/spatial
  translation transformations directly.
- `FieldRedefinitions` now inserts the bosonic Jacobian or fermionic
  Berezinian into the transformed measure. Path-integral invariance is only
  stated under an explicit unit-Jacobian hypothesis unless another compensation
  mechanism is supplied.
- `Quantum.Measurement.MeasurementScheme` no longer leaves normalization as a
  free slogan: the probability law is effect-derived and the general outcome
  interface includes a total-probability functional with a normalization law.
- `ClassicalFieldTheory.FieldDerivatives` now separates the differentiable
  field domain from arbitrary field maps and ties partial derivatives to
  Mathlib `fderiv` on that domain.
- `ClassicalFieldTheory.PoissonStructure` now states the commutative
  observable-algebra laws and the full Poisson bracket package: bilinearity,
  antisymmetry, Jacobi, and Leibniz.
- `QFT.Wightman.ClusterDecomposition` is now distributional/smeared rather
  than pointwise; pointwise boundary values now require a
  `PointwiseBoundaryValueRepresentative` with a regularity domain and an
  explicit distributional boundary-limit law.
- `GaugeGroupData` has Mathlib-backed Lie algebra and center-embedding
  homomorphism laws. `GaugeGlobalFormData` now carries typed simply connected
  cover and typed quotient-center data, with homomorphism laws, surjectivity,
  and explicit kernel/quotient support.
- `VectorLikeGaugeTheory` now stores actual gauge actions on left/right
  fermion representations, action laws, a nondegenerate conjugate pairing, and
  gauge-invariance of the pairing.
- `PositiveRigorGate` now uses Prop-valued requirements rather than Boolean
  checklist fields.
- Chern-Simons WRT computability now names the selected algorithm rather than
  asserting an unconstrained existential; MTC SU(2)_k data now names the
  category and proves the rank law for that category.
- Haag-Ruelle/LSZ comparison now assumes equality of explicit amplitude
  functions at chosen external momenta, not existence of two equal numbers.

Design consequences:

- Human-readable labels may remain as provenance, but they must not be the only
  formal content of a physics definition.
- The library may import or assume hard mathematical theorems, but it must not
  encode the relevant physics object as an unconstrained scalar, string, or
  tautological existential.
- Compatibility debt is acceptable only when paired with a hardened target
  interface and a migration path.

Open after this pass:

- Migrate legacy `Dimful` aliases to `Quantity dimension` when touching each
  module; some formulas intentionally remain in compatibility mode.
- Promote remaining direct `Prop` source-section fields into reusable typed
  interfaces when they stop being paper/bookkeeping assumptions. The alias layer
  is gone; the remaining issue is now semantic maturity, not hidden notation.
- Prove or instantiate the explicit global-form kernel/quotient relation for
  concrete gauge groups used by benchmarks.
- Construct canonical concrete examples: free Klein-Gordon Wightman theory
  with a justified boundary-value representative, Schwarzschild black hole,
  finite fermionic Fock grading, concrete completed Hilbert tensor products,
  and a SUSY harmonic-oscillator Witten index.
- Continue eliminating unused-variable warnings and paper-level benchmark
  `sorry`s where they become relevant to reusable library infrastructure.

## Latest Definition Audit Pass

This pass focused on places where a name looked physically substantive but the
Lean interface still allowed empty or misleading content.

- `QFT.PathIntegral.Supergeometry`: `GrassmannAlgebra` now includes algebra,
  scalar, grading, anticommutation, and nilpotence laws. `BerezinIntegral`
  extracts a declared top coefficient and normalizes a chosen top monomial; it
  no longer asserts the false rule that every odd element integrates to `1`.
- `QFT.PathIntegral.Supergeometry`: thermal fermionic path-integral data now
  states anti-periodic boundary conditions on a typed history space and models
  second-class constraints by a nondegenerate Dirac-bracket condition.
- `QFT.PathIntegral.Nonperturbative`: Gaussian momentum integration is an
  equality between phase-space and Lagrangian approximants; instanton
  zero-mode handling is an explicit collective-coordinate sum; Borel/thimble
  handling uses `LefschetzSector` expansions rather than a claim tag.
- `QFT.TQFT`: manifold and bordism disjoint union now carry monoidal
  associativity/unit laws. Chern-Simons support now gives Lie groups group
  laws, finite groups `Fintype` cardinality witnesses, group cohomology
  cocycle/equivalence data, gauge actions action laws, and Chern-Simons action
  a gauge-shift law distinguishing small and large gauge transformations.
- `QFT.AQFT.LocalAlgebras`: the local net now uses Mathlib's
  `CStarAlgebra` stack for each local algebra and `StarAlgHom` for isotony
  inclusions. Multiplication/addition/scalars/star/norm and the C*-identity
  are inherited from Mathlib; AQFT-facing dot-notation wrappers remain only as
  conveniences.
- `QFT.Euclidean.OsterwalderSchrader`: a preferred `FunctionalOSAxioms` record
  now states reflection positivity and cluster decomposition for smeared
  Schwinger distributions on Schwartz test functions. The old pointwise OS
  record remains as boundary-value compatibility data.
- `QFT.RG.Basic`: RG operator-product laws and fixed-point relevance/marginality
  predicates separate physical scaling at fixed points from engineering
  dimension counting.
- `SpaceTime.Conformal`: conformal transforms now tie the new metric to
  `Ω²g`, and Penrose/asymptotic structures record image-boundary separation,
  nonempty boundary, subset laws, and future/past disjointness.
- `Symmetries.Discrete`: charge conjugation and parity now act as unitary
  Hilbert-space operators rather than arbitrary involutive functions.
- `QFT.CFT.TwoDimensional.SuperstringVertices`: PCO collision regularity and
  eta-xi decoupling now point to concrete singular-part/correlator equations.
- `StringTheory/*` and `QFT.CFT.TwoDimensional.CurrentAlgebras`: the
  `...Claim := Prop` alias layer was removed. Remaining unresolved statements
  are direct `Prop` fields and must remain source-lane assumptions until
  upgraded into typed reusable framework interfaces.

## Semantic Audit Pass: SUSY, Gauge, And Renormalization

This pass followed the "physics object, not label" standard on interfaces that
are central to the Witten-index benchmark and to the user's counterterm
philosophy.

- `Supersymmetry.Algebra`: a `SuperchargeData` is now intrinsically odd through
  anticommutation with the parity operator and sector exchange; the redundant
  parity label was removed. `SupersymmetryAlgebraData` now forces its
  anticommutator operation to be `Q1 Q2 + Q2 Q1` before stating closure.
- `Supersymmetry.MultipletPairing`: positive-energy pairing now preserves
  positive energy and is involutive on the positive-energy sector, so graded
  trace cancellation uses a structural pairing rather than an informal map.
- `Supersymmetry.Index` and `MathSupport.Trace`: Witten/graded trace formulas
  now say that the regulated trace expression evaluates to the index value.
  They are no longer arbitrary proposition fields attached to a trace label.
- `Supersymmetry.BoundaryConditions` and `Compactification`: preserved
  supercharges are complete for the declared boundary action, and a
  compactification records how the boundary-condition manifold targets the
  selected compact manifold while preserving supersymmetry.
- `GaugeTheory.YangMills`: gauge observables now prove invariance through the
  actual evaluation map on gauge-equivalent field configurations.
- `ClassicalFieldTheory.YangMills`: gauge equivalence now has reflexive,
  symmetric, transitive laws and contains the orbit generated by gauge
  transformations.
- `QFT.Renormalization`: the bare action is the sum of its listed terms.
  Counterterms are therefore literally terms in the Lagrangian presentation,
  not outside additions to a separate "real" Lagrangian. Coupling
  renormalization must hold at the selected bare parameter, and operator
  renormalization must produce the physical operator from the bare insertion
  plus mixing data.
- `QFT.GaugeTheory.Instantons` and `ThetaVacua`: instanton finite-action and
  self-duality predicates are tied to representative field configurations;
  theta angles carry equivalence laws and theta-vacuum phase weights are
  complex values invariant under the angle periodicity relation.

## Claude Audit Closure Policy

The Claude-agent report in `agents_chat.md` is treated as a historical audit
checklist.  The current disposition lives in
`docs/indexes/agents-chat-resolution.md`, with every numbered critique mapped
to one of three outcomes:

- fixed in Lean by a substantive interface change;
- addressed by an explicit architecture or repository policy;
- retained as named compatibility/maturity debt with a preferred target
  interface.

This distinction matters because several audit recommendations were not meant
to be implemented literally under the current user direction.  The blueprint is
not trimmed during this rewrite because it is serving as the comprehensive
design record requested by the user.  The working tree is not committed unless
the user asks for a commit.  Paper-level `sorry`s may remain in benchmark files
when they mark incomplete paper parsing, but reusable library infrastructure
must not rely on `sorry`, `Bool` checklists, `...Claim := Prop` aliases, or
tautological fields such as `:= True`.

## Success Criteria

The project is healthy when:

- Core builds locally without warnings that indicate soundness problems.
- Papers build locally as a clearly labeled development testbed with visible
  coverage maps and proof-debt notes.
- All assumptions are explicit, categorized, and searchable.
- The tracked docs match the current checkout.
- Physics objects are modeled with the right semantics.
- New contributors can extend the repo without rediscovering the architecture.

## Semantic Hardening Addendum: 2026-04-25

The implementation pass after the Claude audit tightened several definitions
that still allowed weak or ambiguous physics content:

- Conflict records now use `notAssessed` rather than `unknown` for unreviewed
  minimality.
- Spectral decompositions distinguish `notAssessed`, explicit `gapless`, and
  positive-threshold `gapped` continuum status.
- Conformal rescalings require a positive Weyl factor.
- G-crossed defect objects carry a fixed nontrivial group sector.
- CFT block expansions are tied to the selected four-point correlator.
- SUSY algebra supercharge counts equal the actual generator list length.
- Vector-like gauge theory compatibility is a supplied group-law-preserving
  equivalence, not a bare `Nonempty` witness.
- Wightman field/locality domains are dense and complex-linear.
- LOCC separability preservation, LOCC monotonicity, and `E_D <= E_F` are now
  structural laws rather than assumption-registry entries.

## Positive Validation Addendum: 2026-04-25

The latest Claude-agent critique correctly warned that sound abstract records
can still fossilize if no concrete instance is ever constructed. The repo now
has a non-paper `PhysicsLogic.Examples` lane whose purpose is to validate the
library architecture directly:

- `Examples.WightmanZero` instantiates `WightmanFunctionTheory` with a zero
  distribution, zero smeared operator, and a boundary-value representative
  indexed by that exact distribution. This also fixed the Wightman API:
  `PointwiseBoundaryValueRepresentative` can no longer justify pointwise
  notation for an unrelated arbitrary distribution.
- `Examples.SchwarzschildBlackHole` turns a `SchwarzschildTheory` into a
  `BlackHole` using the zero stress tensor and the supplied vacuum
  Einstein-equation proof.
- `Examples.SUSYQuantumMechanics` substantively validates a two-mode fermionic
  Fock grading. It keeps the older zero-supercharge smoke path, and now also
  includes a finite paired-spectrum SUSY-QM model with a nonzero odd
  supercharge, Hamiltonian computed from `{Q,Q}`, an unpaired bosonic zero
  mode, and Witten-index data computed from zero-mode imbalance.
- `PhysicsLogicTest.lean` now asserts these examples, the local benchmark
  theorem availability, and the separation between `PhysicsAxiomatization` and
  `MathSupportAssumption`. This is a local Lean target only; no CI is added.

Remaining validation targets are richer rather than merely structural: a free
Klein-Gordon Wightman theory, the true infinite-dimensional SUSY oscillator,
concrete completed Hilbert tensor products, and the Witten `T^3`
twisted-sector benchmark.

## Semantic Hardening Addendum: Smatrix, AQFT, And Wightman

The latest audit pass targeted definitions that still compiled while allowing
physically weak witnesses.

- `QFT.Smatrix.AsymptoticStates`: asymptotic completeness now uses an explicit
  state-distance approximation relation rather than scalar inner-product
  inequalities. Cluster decomposition is tied to the actual multi-wave-packet
  inputs by selected separated and isolated cluster amplitudes; it no longer
  chooses arbitrary amplitudes inside the conclusion.
- `QFT.Smatrix.HaagRuelle`: momentum and position smearings include support
  containment laws, asymptotic CCRs use a selected wave-packet inner product,
  and cluster properties factor selected cluster amplitudes rather than
  existential scalars.
- `QFT.Smatrix.LSZ`: pointwise Wightman and Green representatives are limits of
  smeared distributions on declared regularity loci. The self-energy derivative
  and LSZ in/out limit amplitudes are selected framework data. The LSZ theorem
  identifies a named `smatrixElement` with the reduction formula rather than
  proving that some complex number can be chosen after the fact.
- `QFT.AQFT.Representations`: GNS representations now include additive,
  scalar, unit, multiplicative, adjoint, reconstruction, and cyclicity laws.
  Modular data now includes self-adjointness of `Δ`, conjugate-linearity and
  antiunitarity of `J`; the modular automorphism flow is a family of
  `StarAlgHom`s rather than a function plus restated preservation laws.
- `QFT.AQFT.Superselection`: DHR endomorphisms are now `StarAlgHom`s, and
  Doplicher-Roberts reconstruction data records gauge-action identity and
  multiplication laws.
- `QFT.Wightman`: smeared-field adjoints now conjugate the test function,
  `(φ(f))† = φ†(conj f)`. Wightman positivity uses the conjugated first test
  argument, and cluster decomposition requires a positive large-separation
  threshold.
- `Examples.SUSYQuantumMechanics`: the Witten-index validation examples now use
  a real positive regulator structure rather than the vacuous predicate
  `fun _ => True`; the finite paired-spectrum model computes the index from
  zero-mode counts rather than a constant trace placeholder.
- `QFT.CFT.Basic`: SCT conformal factors and Poincare transformation factors
  are selected data with covariance equalities, not existential nonzero
  scalars. Two-, three-, and four-point conformal forms now use selected
  coefficients/cross-ratio maps tied to the displayed correlator. Stress-tensor
  symmetry and tracelessness act on tensor components.
- `QFT.CFT.TwoDimensional.OPE`: 2D OPE coefficients are attached to actual
  primary triples, and convergence inside the selected radius proves a
  channel-specific convergence predicate rather than asserting all insertion
  pairs are automatically inside the radius.

Local verification after this pass:

- `lake build PhysicsLogic.QFT.Smatrix.AsymptoticStates
  PhysicsLogic.QFT.Smatrix.LSZ PhysicsLogic.QFT.Smatrix.HaagRuelle
  PhysicsLogic.Examples.SUSYQuantumMechanics`
- `lake build PhysicsLogic.QFT.AQFT.Representations
  PhysicsLogic.QFT.AQFT.Superselection PhysicsLogic.QFT.AQFT`
- `lake build PhysicsLogic.QFT.Wightman PhysicsLogic.QFT.Smatrix
  PhysicsLogic.Examples.WightmanZero`
- `lake build PhysicsLogic.QFT.CFT.Basic
  PhysicsLogic.QFT.CFT.TwoDimensional.OPE
  PhysicsLogic.QFT.CFT.Bootstrap.BootstrapEquations`

## Semantic Hardening Addendum: CFT Bootstrap And RG Fixed Points

The follow-up audit of the CFT/bootstrap/RG cluster found several definitions
that were syntactically valid but physically too permissive:

- `QFT.CFT.Basic`: OPE convergence now proves a selected
  `opeConvergesInConfiguration` predicate for the displayed insertion
  configuration. Ward identities are no longer arbitrary `Prop` slots: each
  translation, dilatation, and special-conformal Ward identity is the vanishing
  of a named complex residual. Reflection positivity is now a radial-reflection
  pairing with a real norm-square and positivity law. Free-scalar saturation no
  longer asserts that every CFT contains a free scalar; it applies only under
  the selected `IsFreeScalar` predicate. Stress-tensor conservation is
  componentwise vanishing of a selected divergence operator, and state-operator
  completeness is tied to a selected reconstruction map rather than a bare
  proposition.
- `QFT.CFT.Bootstrap.CrossingSymmetry`: OPE channel constants are
  dimension-independent, and the conformal-block Casimir equation is imposed on
  the selected universal block, not on every arbitrary function of cross-ratios.
- `QFT.CFT.Bootstrap.BootstrapEquations`: bootstrap candidate data records
  spectrum-length compatibility and nonempty OPE data. Four-point block
  decomposition uses cross-ratios selected from the actual insertion points.
  Identity and stress-tensor OPE laws require explicit identity/stress-tensor
  role predicates; dimension and spin alone are not treated as sufficient.
- `QFT.RG.Basic`: RG fixed points are now explicitly weaker than conformal
  fixed points. `FixedPoint` means vanishing beta functions; `ScaleInvariantFixedPoint`
  records the induced scale-invariance predicate; `ConformalFixedPoint` records
  the stronger conformal-invariance predicate. Any scale-to-conformal upgrade
  must be supported by a theorem or assumption with the correct technical
  hypotheses.

Local verification for this addendum:

- `lake build PhysicsLogic.QFT.CFT.Basic PhysicsLogic.QFT.CFT`
- `lake build PhysicsLogic.QFT.CFT.Bootstrap.BootstrapEquations
  PhysicsLogic.QFT.CFT.Bootstrap`
- `lake build PhysicsLogic.QFT.RG`
- `lake build PhysicsLogic`
- `lake build PhysicsLogicTest`
- strict forbidden-pattern scan for `sorry`, `axiom`, `Classical.choose`,
  `fun _ => True`, `:= True`, S-matrix existential placeholder names, and
  unused-variable linter masks

## Semantic Hardening Addendum: Renormalization, KS Bordisms, Goldstone, Bridges

This audit pass addressed several definitions that were still formally
permissive in ways that could distort physics content.

- `QFT.Renormalization`: regularized measure construction no longer stores a
  free-floating `constructionStatement`. It records a regulator-indexed
  construction predicate, selected constructed regulators, proofs that those
  selected regulators satisfy the construction, and a law that construction
  implies regulator compatibility. Renormalization conditions now relate typed
  kinematic data, bare quantities, and physical quantities by a supported
  condition that holds at a selected datum. Subtraction conventions now specify
  regulated expressions, finite-part outputs, a finite-part map, and a relation
  satisfied on selected expressions.
- `QFT.RG.GellMannLow`: custom scheme conditions and finite-part conventions
  were upgraded to the same typed relation/map pattern. Scheme data therefore
  cannot be just a prose `Prop` slot.
- `QFT.PathIntegral.Symmetries`: the old `goldstone_theorem` overclaimed. It
  has been replaced by an honest orbit-degeneracy theorem for a broken
  continuous symmetry, plus `GoldstoneModeConclusion`, which explicitly records
  the extra locality, spectral, and global-symmetry hypotheses required for an
  imported or assumed gapless-mode conclusion.
- `QFT.KontsevichSegal`: bordism boundaries are no longer same-dimensional.
  `BordismBoundary` relates a `d`-dimensional bordism theory to a
  `(d-1)`-dimensional boundary theory with incoming/outgoing boundary lists.
  Gluing now requires a certified common boundary. The KS field-theory
  assignment is a map attached to actual field-theory data on a bordism, and
  composition, identity, tensor, and diffeomorphism laws are equations for that
  assignment rather than existence claims for unrelated maps.
- `StringTheory.SingularityCFTBridge`: bridge records no longer contain
  `...InputUsed : Prop` flags. They import actual string-side and QFT-side
  package data: orbifold twist/modular invariance, DSLST double-scaling versus
  gauged-WZW coset flow, cigar/Liouville mirror versus Liouville marginality,
  and conifold instanton data versus NLSM Weyl-anomaly vanishing.
- `QFT.Supersymmetry.WittenIndex`: the reusable wrapper no longer declares an
  explicit 14-universe context. It also records that the compactified regulator
  is for the exact framework theory, that the Witten-index system is the
  regulator's effective quantum mechanics, and that the support package refers
  to the exact index datum.

Remaining issues from this pass are now explicit rather than hidden:

- The broad `StringTheory` `...Used : Prop` pattern has since been migrated to
  `SourceClaim`.  Further work should now enrich individual source claims with
  precise source locators, framework/paradigm tags, and eventually more
  domain-specific typed package data where a generic source claim is still too
  coarse.
- Broad local builds still emit unused-variable warnings in older CFT and
  lattice files. These warnings are not masked; they are tracked as signs that
  several laws should be tied more tightly to their displayed kinematic data.
- The reusable high-universe files identified by the latest agent review have
  been collapsed to the four-explicit-universe library budget. The only file
  now above that threshold is `Papers/WittenConstraints.lean`, at seven
  universes, which is within the argument-map benchmark budget and should not
  be copied by reusable interfaces.
- Paper manifests now make this budget executable: each manifest records
  `declaredUniverseCount` and proves it is within the maturity-derived budget.
  WittenConstraints is explicitly a seven-universe argument-map file; Bell and
  Weinberg-Witten are zero-universe theorem-carrier files.
- Misconception records are not prose-only. Their correction payload is a
  `MisconceptionFormalization` with a nonanonymous Lean anchor or
  wrong/corrected proposition schema, and the catalog proves all listed
  corrected claims use audited claim ids.
- The finite paired-spectrum SUSY-QM audit is proof-bound: advertised
  nonzero-supercharge, computed-Hamiltonian, and computed-index capabilities
  are paired with Lean theorems exhibiting the concrete witness/computation.

Local verification for this addendum:

- `lake build PhysicsLogic.QFT.Renormalization PhysicsLogic.QFT.RG.GellMannLow
  PhysicsLogic.QFT.PathIntegral.Symmetries`
- `lake build PhysicsLogic.QFT.KontsevichSegal.Axioms`
- `lake build PhysicsLogic.StringTheory.SingularityCFTBridge`
- `lake build PhysicsLogic.QFT.Supersymmetry.WittenIndex
  PhysicsLogic.Papers.WittenConstraints`
- `lake build PhysicsLogic`
- `lake build PhysicsLogicTest`
- strict forbidden-pattern scan for `sorry`, `axiom`, `Classical.choose`,
  `fun _ => True`, `:= True`, linter masks, and the old renormalization
  placeholder field names

## Structural Readiness Addendum: Frontier Forms, Wightman-AQFT, Standard Model Slice

This pass turns several open Claude-agent criticisms from broad complaints into
Lean targets.

### Frontier Content Schema

`PhysicsLogic/PaperLogic/Frontier.lean` is the schema for frontier paper
content that is not yet a closed theorem.  It defines:

- `Conjecture P`, with nonempty proof-carrying `EvidenceRecord`s;
- `ConjecturePromotion`, tying the later theorem/proof anchor back to the
  original conjecture id;
- `ComputedExample`, whose output must satisfy a typed validity predicate;
- `NumericalBound`, whose lower and upper bounds are proved around the
  selected quantity;
- `Inequality`, `SelectionRule`, `ProposedStructure`, and
  `NewConceptRegistration`.

This is the implementation answer to the critique that `PaperFileManifest`
alone is too coarse for frontier physics. A future holography/bootstrap/SUSY
paper should not encode an unproved proposal as a theorem-shaped assumption.
It should use these forms until a derivation is supplied.

### Wightman-To-AQFT Bridge

`PhysicsLogic/QFT/Bridges/WightmanAQFT.lean` defines
`WightmanToAQFTBridge`.  It requires localized smeared Wightman fields as AQFT
local observables, isotony compatibility, vacuum two-point agreement with the
Wightman smeared functional, spacelike smeared commutation after inclusion into
a common algebra, generator membership, and AQFT covariance data.

This is not a full Borchers/GNS reconstruction theorem. It is the target
interface a construction must inhabit, and it prevents the Wightman and AQFT
lanes from remaining unrelated catalogs.

### Standard Model First Slice

`PhysicsLogic/ParticlePhysics/StandardModel.lean` adds a first typed Standard
Model slice:

- SU(3), SU(2), and U(1) gauge factors as group-backed matrix/phase
  representations with unit, multiplication, unitarity, determinant, and
  unit-norm laws;
- minimal one-generation left-Weyl multiplets and hypercharge assignments;
- `SU(3)^2 U(1)`, `SU(2)^2 U(1)`, gravitational-`U(1)`, and `U(1)^3`
  anomaly coefficients;
- Lean theorems proving anomaly cancellation for the minimal hypercharges.

This is deliberately not the full Standard Model. The next slices should add
gauge-bundle data, covariant derivatives, Higgs/Yukawa data, BRST/gauge fixing,
and the Lagrangian. The important design point is that the Standard Model now
lives in `ParticlePhysics`, not as a paper-specific benchmark.

### Manifest Backfills

`Papers/Coleman2D.lean`, `Papers/cTheorem.lean`, and `Papers/AMPS.lean` now
declare theorem-carrier `PaperFileManifest`s. Together with Bell,
Weinberg-Witten, and WittenConstraints, this reduces the manifest-asymmetry
problem to source-depth work rather than missing metadata infrastructure.

### Targeted Bare-Prop Repairs

The cited H1 examples were repaired:

- Goldstone conclusions use named support ids and data-dependent spectral
  positivity, not `technicalHypotheses : Prop`.
- SU(2) WZW data uses group structure, support ids, and central-involution
  laws, not `su2Realization : Prop`.
- Group and gauge-group property supports are proof-carrying records
  (`statement` plus `evidence`), not anonymous `property : Prop` flags.
- AMPS old-black-hole status is derived from initial and radiated entropy.

This is not the full Prop-field audit. The remaining audit must continue by
asking, field by field, whether a proposition is a real data-dependent law,
a source claim, a mathematical-support assumption, or an anonymous placeholder.

### Verification

Local builds passed:

- `lake build PhysicsLogic.PaperLogic.Frontier`
- `lake build PhysicsLogic.QFT.Bridges.WightmanAQFT`
- `lake build PhysicsLogic.ParticlePhysics.StandardModel`
- `lake build PhysicsLogic.Papers.AMPS`
- `lake build PhysicsLogic.Papers.Coleman2D`
- `lake build PhysicsLogic.Papers.cTheorem`
- `lake build PhysicsLogic.QFT.PathIntegral.Symmetries
  PhysicsLogic.QFT.CFT.TwoDimensional.Examples
  PhysicsLogic.MathSupport.Groups
  PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Bundles`
- `lake build PhysicsLogicTest`

Known residual warnings are older unused-variable warnings in CFT/lattice
interfaces. No linter masks were added.

## Structural Readiness Addendum: Source Claims, Paradigm Relations, And SM Renormalization Logic

This addendum incorporates the newest `agents_chat.md` concerns about
anonymous StringTheory claims, vocabulary-only philosophy, derivation counting,
and the Standard Model technical layer.

### StringTheory Source Claims

All exact anonymous StringTheory structure fields of the form
`fieldName : Prop` have been migrated to `SourceClaim`. This does not certify
the physics as derived; it makes the intended source/literature inputs typed
and queryable. A StringTheory file may still define substantive propositions
over data, but a naked source flag should carry support identity, statement,
evidence, origin, and optional source metadata.

Current local scan:

```text
rg -n '^\s+[A-Za-z_][A-Za-z0-9_]*\s*:\s*Prop\s*$' PhysicsLogic/StringTheory --glob '*.lean'
# 0 matches
```

### Paradigm Relations

The philosophy layer now contains theorem-bearing relations in
`PhysicsLogic/Philosophy/Relations.lean`:

- operational physical equivalence;
- gauge actions, gauge orbits, quotient physical states, and gauge-invariance
  of the quotient state;
- low-energy effective descriptions with typed observable lift and prediction
  matching;
- local operational accessibility and spacelike commutation;
- RG flows with explicit UV/IR scale ordering and c-like monotonicity;
- continuum limits with prediction-error convergence.

This is the intended top-down import spine: paper benchmarks import paradigms,
then technical frameworks, then paper-specific claims and derivations.

### Derivation Status

`FormalClaim` now carries `ClaimJustificationKind`, distinguishing substantive
derivations, imported theorems, assumption discharges, argument-map anchors,
and source-evidence-only claims. `AssumptionDischargeHandle` gives pass-through
support a non-theorem-shaped Lean object. The remaining migration is to rename
old discharge declarations to the `*_via_assumption` convention and use this
status consistently in paper/frontier files.

### Standard Model Technical Layer

`ParticlePhysics.StandardModel` now encodes the correction to the common
counterterm misconception:

- counterterms are ordinary `StandardModelBareTermKind.counterterm` terms in
  the bare Lagrangian density;
- gauge fixing and ghost terms are part of the bare gauge-fixed presentation;
- the gauge-invariant unfixed density is related to a paradigm-level
  `GaugeAction`;
- BRST data records the bare action as classical plus counterterm plus
  BRST-exact gauge-fixing/ghost contribution;
- the regularized path integral defines correlations from the bare density and
  weighted regularized integrals;
- physical couplings and physical operators are definitions relative to bare
  couplings and bare insertions, not replacements for the bare data.

The full Standard Model remains future content: explicit representation
theory, covariant derivatives, Yukawa matrices, Higgs vacuum structure, anomaly
derivations, and BRST/BV renormalization proofs still have to be supplied.

### Verification

Local validation for this addendum:

```text
lake build PhysicsLogic.Philosophy.Relations
lake build PhysicsLogic.StringTheory
lake build PhysicsLogic.ParticlePhysics.StandardModel
lake build PhysicsLogicTest
```

The remaining structural-readiness blockers are now narrower: canonical
instances, internal construction theorems, the discharge-name migration, and
physics-aware automation.

## Next-Step Development Program: Implementation Roadmap After SourceClaim And SM Hardening

This section is the current next-step plan for developing `PhysicsLogic` from
the present architecture into a derivation-ready physics-logic library. It
supersedes older scattered TODO lists where they conflict. The library is not
organized around papers; papers remain benchmark tests. The reusable library is
organized top-down:

1. Philosophy/paradigm layer.
2. Technical framework layer.
3. Domain physics structures and bridges.
4. Canonical examples and construction theorems.
5. Paper benchmarks that import the above layers.

The next development cycle should not add more metadata for its own sake. It
should make the existing philosophical and technical interfaces executable,
instantiated, and hard to misuse.

### QFT Framework Taxonomy Correction

The next implementation cycle must encode a sharper distinction between three
different uses of "QFT" and "effective":

1. **UV-complete/local QFT frameworks**. This lane includes rigorous local QFT
   frameworks and construction targets: Wightman QFT, AQFT/local nets,
   Euclidean/Osterwalder-Schrader reconstruction, Kontsevich-Segal style
   functorial field theory, constructive/lattice continuum limits, and other
   frameworks whose aim is a nonperturbative local quantum theory.
2. **Perturbative derivative-expansion EFT**. This is the sense in which the
   Standard Model, viewed as a low-energy theory with higher-dimensional
   operators, is an EFT. The organizing data are cutoff/validity scale,
   symmetries, field content, operator basis, derivative expansion, power
   counting, matching conditions, and perturbative truncation. This is not the
   same as having a nonperturbative UV definition.
3. **Nonperturbative Wilsonian effective actions**. In systems such as the
   Ising model or QCD, one can define Wilsonian effective actions by
   coarse-graining or integrating out modes from an already nonperturbatively
   defined theory. These effective actions are "effective" because they live at
   a scale or after coarse-graining; they need not be merely perturbative
   derivative-expansion EFTs.

QCD must be treated with special care. The QCD sector is asymptotically free
and is expected to have a nonperturbative continuum definition, for example via
lattice gauge theory and continuum limit. Inside the experimentally relevant
Standard Model, QCD participates in a larger low-energy theory, but QCD itself
should not be classified as "only a perturbative EFT".

Design consequence: the library needs different records for these three lanes,
with explicit bridges between them. A derivative-expansion EFT can be matched
to a UV-complete local QFT. A Wilsonian effective action can be derived from a
nonperturbative lattice/statistical/QFT definition. A local QFT framework can
have perturbative approximations, but it is not defined by the perturbation
series.

Lean target sketch:

```lean
inductive QFTDefinitionMode where
  | uvCompleteLocal
  | perturbativeDerivativeEFT
  | nonperturbativeWilsonianEffectiveAction
  | sectorUVCompleteInsideLargerEFT
deriving DecidableEq, Repr

inductive RigorousLocalQFTApproach where
  | wightman
  | aqft
  | euclideanOS
  | kontsevichSegal
  | constructiveLatticeContinuum
deriving DecidableEq, Repr

structure UVCompleteLocalQFT where
  Theory : Type*
  approach : RigorousLocalQFTApproach
  localObservables : Type*
  states : Type*
  nonperturbativeDefinition : Prop
  localityAxiom : Prop
  covarianceOrFunctoriality : Prop
  continuumLimitOrConstruction : Option Prop
  support : SupportId

structure PerturbativeDerivativeEFT where
  FieldConfiguration : Type*
  OperatorBasis : Type*
  cutoffScale : EnergyScale
  validityRegime : ValidityRegimeKind
  derivativeOrder : Nat
  coefficient : OperatorBasis -> Type*
  symmetryConstraint : OperatorBasis -> Prop
  powerCounting : OperatorBasis -> Nat
  truncation : OperatorBasis -> Prop
  matchingCondition : OperatorBasis -> Prop
  perturbativeExpansion : Prop
  support : SupportId

structure WilsonianEffectiveActionFromNonperturbativeTheory where
  MicroscopicTheory : Type*
  EffectiveField : Type*
  Scale : Type*
  coarseGrainingMap : Scale -> MicroscopicTheory -> EffectiveField
  wilsonianAction : Scale -> EffectiveField -> ActionScale
  microscopicNonperturbativeDefinition : Prop
  exactCoarseGrainingOrControlledApproximation : Prop
  support : SupportId

structure QFTFrameworkBridge where
  sourceMode : QFTDefinitionMode
  targetMode : QFTDefinitionMode
  Source : Type*
  Target : Type*
  map : Source -> Target
  regimeOfValidity : Prop
  support : SupportId
```

The actual implementation should split this across:

- `PhysicsLogic/QFT/FrameworkTaxonomy.lean`
- `PhysicsLogic/QFT/LocalQFT.lean`
- `PhysicsLogic/QFT/EFT/DerivativeExpansion.lean`
- `PhysicsLogic/QFT/RG/WilsonianEffectiveAction.lean`
- `PhysicsLogic/ParticlePhysics/StandardModel.lean`
- `PhysicsLogic/QFT/GaugeTheory/QCD.lean`

Acceptance for this taxonomy:

- The Standard Model file classifies the full low-energy Standard Model as a
  perturbative derivative-expansion EFT where appropriate.
- The QCD sector has a separate record witnessing
  `sectorUVCompleteInsideLargerEFT` or `uvCompleteLocal`, with its
  nonperturbative definition tracked through lattice/continuum-limit support.
- Wilsonian effective actions of Ising/QCD are represented by
  `WilsonianEffectiveActionFromNonperturbativeTheory`, not by the same record
  used for perturbative Standard Model EFT.
- RG flow records distinguish a nonperturbative coarse-graining flow from a
  perturbative beta-function expansion.

### Physics Concept Specification Protocol

The QFT taxonomy above is an example of the broader rule for this library:
physics concepts must be formulated with technical and philosophical precision
before they become reusable Lean interfaces. The library is not just collecting
names of concepts; it is building a typed account of what the concepts mean,
what data they require, what claims they support, and what misconceptions they
exclude.

Every major concept introduced into the reusable library should have a concept
specification. This applies to at least:

- measurement;
- observable;
- state;
- gauge redundancy;
- locality;
- phase of matter;
- universality class;
- renormalization;
- Wilsonian RG;
- perturbative EFT;
- UV-complete/local QFT;
- naturalness;
- anomaly;
- symmetry breaking;
- duality;
- thermalization;
- emergence.

Concept specification checklist:

1. **Paradigm role**: What philosophical/paradigm question does the concept
   answer? Example: measurement concerns operational access and outcome
   assignment; gauge redundancy concerns representational equivalence.
2. **Technical framework dependence**: In which frameworks is the concept
   defined? Example: AQFT observables are local algebra elements; Wightman
   fields are operator-valued distributions; path-integral insertions are bare
   functionals integrated against a regularized measure.
3. **Typed data required**: What data must be supplied before the concept is
   meaningful? Example: a phase requires observables, states or Gibbs/KMS data,
   thermodynamic/IR limit criteria, symmetry data, and an equivalence notion.
4. **Core proposition or relation**: What is the Lean `Prop` or relation that
   captures the concept? It must be over typed data, not a slogan.
5. **Scope and non-scope**: What does the concept not mean? Example:
   perturbative derivative-expansion EFT is not identical to a Wilsonian
   effective action obtained by nonperturbative coarse graining.
6. **Common misconception correction**: Which misleading textbook or community
   slogan is excluded by the type? The correction should have a Lean anchor,
   not only prose.
7. **Bridge obligations**: How does the concept translate between frameworks?
   Example: Wightman fields to AQFT local observables; bare insertions to
   physical operators; Wilsonian action to low-energy predictions.
8. **Benchmark use**: Which paper examples test the concept after it is
   defined? Papers test definitions; they do not define the reusable concept.

Recommended Lean shape:

```lean
structure PhysicsConceptSpecification where
  concept : ConceptId
  paradigmRole : List ParadigmId
  primaryFrameworks : List FrameworkId
  requiredData : Type*
  relation : requiredData -> Prop
  scopeCondition : requiredData -> Prop
  misconceptionCorrections : List ClaimId
  bridgeTargets : List BridgeId
  support : SupportId
```

This record is not meant to replace domain-specific definitions. It is a
review and indexing wrapper that forces the author to say how a definition
fits into the philosophical and technical architecture. The domain-specific
definition remains the load-bearing object.

Definition acceptance test:

- A concept is not accepted into the stable reusable library merely because a
  paper uses the word.
- A concept is accepted only when its typed data, relation, scope, and
  framework dependence are clear.
- Prose is allowed as commentary, but the load-bearing correction or definition
  must be a Lean declaration or a `SourceClaim`/assumption record with a Lean
  anchor.
- If a concept has multiple inequivalent meanings in physics communities, the
  library must split them rather than choose an ambiguous umbrella definition.

### Current Baseline For This Plan

The following are already in place and should be treated as the starting point:

- `Philosophy.Relations` contains theorem-bearing paradigm relations for
  operational equivalence, gauge quotient states, low-energy effectiveness,
  locality, RG flow, and continuum limits.
- `SourceClaim` is available for proof-carrying source/literature inputs.
- The exact anonymous StringTheory source-field pattern `field : Prop` has
  been removed from `PhysicsLogic/StringTheory/*.lean`.
- `FormalClaim.justification` distinguishes derivations, imported theorems,
  assumption discharges, argument-map anchors, and source-evidence-only claims.
- `AssumptionDischargeHandle` exists as a non-theorem-shaped pass-through
  object.
- `ParticlePhysics.StandardModel` contains anomaly checks, bare-term taxonomy,
  counterterm-as-term theorem, gauge-action hook, BRST decomposition,
  regularized path-integral data, and physical coupling/operator definitions.
- `PaperLogic.Frontier` exists for conjectures, computed examples, numerical
  bounds, selection rules, and proposed structures.
- The unified local targets `lake build PhysicsLogic` and
  `lake build PhysicsLogicTest` pass, modulo older unused-variable warnings in
  CFT/lattice files.

### Non-Negotiable Development Rules For The Next Cycle

- Do not introduce paper-organized reusable physics. A new reusable definition
  belongs in `Philosophy`, `MathSupport`, `SpaceTime`, `Symmetries`,
  `Quantum`, `ClassicalMechanics`, `ClassicalFieldTheory`,
  `GeneralRelativity`, `QFT`, `ParticlePhysics`, or `StringTheory`.
- Paper files import reusable concepts; they do not own them.
- Do not add `Bool` checklists, `True` placeholders, unconstrained `Unit`
  stand-ins, or arbitrary string ids where audited ids or support records are
  required.
- Do not encode a source/literature input as an anonymous `Prop` field. Use
  `SourceClaim`, a data-dependent proposition, `PhysicsAssumption`,
  `MathSupportAssumption`, or `PhysicsAxiomatization`, depending on the claim.
- Do not use `theorem` for pure assumption pass-throughs in new code. Use
  `def *_via_assumption` returning `AssumptionDischargeHandle` or a direct
  proposition, and set `FormalClaim.justification = .assumptionDischarge`.
- Mathematical theorem proving is not the goal of this repo. Mathematical facts
  may be imported or tracked as `MathSupportAssumption`. The goal is faithful
  representation of the logical content and structure of physics.
- When physics textbooks use misleading language, encode the corrected
  semantics. In particular, counterterms are ordinary terms in the bare
  Lagrangian/action used with a regularized measure; renormalization defines
  physical couplings and operators relative to bare data.
- Do not conflate perturbative derivative-expansion EFT with a Wilsonian
  effective action derived from a nonperturbative microscopic theory. The word
  "effective" is not by itself a definition.
- Local validation is the standard. Do not add CI requirements.

### Phase 0: Make The Current Invariants Mechanical

**Goal**: Convert the current discipline into local checks so future edits
cannot drift back into the old patterns.

Files:

- `PhysicsLogicTest.lean`
- `PhysicsLogic/PaperLogic/Claim.lean`
- `PhysicsLogic/Assumptions.lean`
- `docs/indexes/architecture-spec.md`

Implementation tasks:

1. Add a local test command or small script target documenting these scans:
   no `axiom`, no `sorry`, no `Classical.choose`, no `Bool` claim fields, no
   `:= True`, no linter masks, and no exact StringTheory `field : Prop`
   source flags.
2. Add a Lean-side smoke invariant for `FormalClaim.justification`: every new
   paper/frontier formal claim should make the justification kind explicit
   unless it intentionally uses the default `.argumentMapAnchor`.
3. Add a local count check for `AssumptionDischargeHandle` adoption. The first
   goal is not zero discharge theorems; it is making the count visible and
   preventing new unclassified discharge theorems.
4. Document the local validation command bundle in
   `docs/indexes/architecture-spec.md`.

Acceptance:

- `lake build PhysicsLogicTest` exercises the new invariants.
- The exact StringTheory source-field scan remains zero.
- New assumption-discharge declarations in touched files use
  `*_via_assumption` or explicit `ClaimJustificationKind.assumptionDischarge`.

### Phase 1: Migrate Discharge Handles Without Rewriting Physics

**Goal**: Make derivation status queryable. The theorem count should measure
derivations, not assumption re-exports.

Primary targets:

- `PhysicsLogic/StringTheory/*.lean`
- `PhysicsLogic/QFT/CFT/TwoDimensional/*.lean`
- `PhysicsLogic/QFT/PathIntegral/*.lean`
- `PhysicsLogic/QFT/BV/*.lean`
- `PhysicsLogic/QFT/AQFT/*.lean`

Migration pattern:

```lean
-- Old pattern for assumption pass-throughs.
theorem some_package
    (data : SomeData)
    (h_phys : PhysicsAssumption someId (SomePackage data)) :
    SomePackage data := by
  exact h_phys.proof

-- New pattern.
def some_package_via_assumption
    (data : SomeData)
    (h_phys : PhysicsAssumption someId (SomePackage data)) :
    AssumptionDischargeHandle supportId (SomePackage data) :=
  AssumptionDischargeHandle.fromPhysicsAssumption supportId h_phys

theorem some_package_from_discharge
    (handle : AssumptionDischargeHandle supportId (SomePackage data)) :
    SomePackage data :=
  AssumptionDischargeHandle.discharge handle
```

The last theorem is optional and should only be used when a downstream API
needs a theorem-shaped proposition. New formal claim records should classify
the handle as `.assumptionDischarge`.

Acceptance:

- New code in the migrated files has no `theorem ... := by exact h_phys.proof`
  pattern.
- Migrated declarations preserve existing package propositions.
- `lake build PhysicsLogic.StringTheory` and `lake build PhysicsLogicTest`
  pass locally.

### Phase 2: Enrich SourceClaim Into Typed Physics Packages

**Goal**: `SourceClaim` solved the anonymous-flag problem, but too many generic
source claims can still be too coarse. Promote source claims to typed package
records when the physics has stable internal structure.

Priority files:

- `PhysicsLogic/StringTheory/HeteroticStringTheory.lean`
- `PhysicsLogic/StringTheory/DBraneDynamicsTypeII.lean`
- `PhysicsLogic/StringTheory/Dualities.lean`
- `PhysicsLogic/StringTheory/OpenStringFieldTheory.lean`
- `PhysicsLogic/StringTheory/AdS3CFT2.lean`

Promotion criteria:

- A claim remains `SourceClaim` if it is a single source-premise fact with no
  reusable internal structure yet.
- A claim becomes a typed proposition if it is a law over displayed data.
- A group of claims becomes a package structure if the physics requires several
  jointly meaningful commitments, such as spin-structure sums plus PCO
  vertical integration plus modular-boundary compatibility.
- A claim becomes `MathSupportAssumption` if the missing content is a
  mathematical theorem rather than physical input.

Example target shape:

```lean
structure PCOFiberIntegrationPackage where
  supermoduliSpace : Type*
  pcoSection : supermoduliSpace -> Type*
  verticalBoundary : Type*
  amplitudeForm : supermoduliSpace -> Type*
  spuriousPoleAvoidance : SourceClaim
  verticalCorrectionCancelsSectionDependence : SourceClaim
  boundaryFactorizationCompatible :
    verticalBoundary -> Prop
  support : SupportId
```

Acceptance:

- Every touched `SourceClaim` has meaningful `id`, `origin`, and `notes`.
- Where a source locator is known from `references/`, it is added.
- Reusable concepts move out of paper/string-book chapter shapes into stable
  domain modules when they are not specifically string-theory-only.

### Phase 3: Thread Philosophy Relations Into Technical Frameworks

**Goal**: The top layer must not sit beside the technical layer. Frameworks
should explicitly instantiate paradigm relations.

Primary targets:

- `PhysicsLogic/GeneralRelativity/*`
- `PhysicsLogic/ClassicalFieldTheory/GaugeTheory/*`
- `PhysicsLogic/QFT/RG/*`
- `PhysicsLogic/QFT/AQFT/*`
- `PhysicsLogic/QFT/Wightman/*`
- `PhysicsLogic/ParticlePhysics/StandardModel.lean`

Tasks:

1. Gauge theories instantiate `Philosophy.GaugeAction` and expose
   `PhysicalState` quotients where appropriate.
2. AQFT local nets instantiate `OperationalLocality`.
3. RG framework structures instantiate `Philosophy.RGFlow` or provide a bridge
   into it.
4. Effective field theory records instantiate
   `LowEnergyEffectiveDescription`.
5. Continuum-limit records in lattice and Euclidean QFT instantiate
   `Philosophy.ContinuumLimit`.

Acceptance:

- Each major technical framework imports philosophy relations intentionally.
- `PhysicsLogicTest.lean` contains at least one smoke theorem showing the
  relation theorem applies to framework data.
- No framework redefines a parallel notion of gauge equivalence, effective
  theory, or continuum limit without a bridge to the philosophy relation.

### Phase 4: Canonical Instance Program

**Goal**: The library should have canonical examples that use real framework
interfaces. These are not paper benchmarks; they are load-bearing tests for
the architecture.

#### 4.1 Harmonic Oscillator In Classical Mechanics

Files:

- `PhysicsLogic/ClassicalMechanics/HarmonicOscillator.lean`
- `PhysicsLogic/ClassicalMechanics.lean`
- `PhysicsLogicTest.lean`

Target:

- Define the one-dimensional harmonic oscillator Lagrangian.
- Define its canonical solution.
- Prove the displayed solution satisfies the Euler-Lagrange equation, using
  existing calculus support where possible and `MathSupportAssumption` only
  for missing analytic facts.
- Build the Hamiltonian via the Legendre interface and prove it is
  `p^2 / (2*m) + m*omega^2*q^2/2`.

Acceptance:

- No `Unit` carrier.
- No `True` placeholder.
- Smoke tests assert Euler-Lagrange and Hamiltonian formulas.

#### 4.2 Minkowski Spacetime And U(1) Maxwell

Files:

- `PhysicsLogic/SpaceTime/Minkowski.lean`
- `PhysicsLogic/ClassicalFieldTheory/GaugeTheory/Maxwell.lean`
- `PhysicsLogic/ClassicalFieldTheory/GaugeTheory.lean`
- `PhysicsLogicTest.lean`

Target:

- A concrete Minkowski metric object with Lorentz-signature support.
- U(1) gauge potential, field strength, Bianchi identity, gauge action, and
  Maxwell action functional.
- Gauge-equivalent potentials map to the same paradigm-level physical state.

Acceptance:

- Maxwell gauge transformations use `Philosophy.GaugeAction`.
- The field-strength gauge-invariance statement is data-dependent, not a
  source flag.

#### 4.3 Free Klein-Gordon Wightman Theory

Files:

- `PhysicsLogic/QFT/Wightman/FreeKleinGordon.lean`
- `PhysicsLogic/QFT/Wightman.lean`
- `PhysicsLogic/QFT/Bridges/WightmanAQFT.lean`
- `PhysicsLogicTest.lean`

Target:

- Define the free scalar two-point Wightman functional on Schwartz tests.
- Use `MathSupportAssumption` for the mass-shell measure and positivity if
  Mathlib support is missing.
- Instantiate spectral condition, positivity, covariance, and locality
  interfaces at the level currently available.
- Feed the result into the Wightman-to-AQFT target bridge as a canonical
  construction target.

Acceptance:

- At least one nonzero two-point functional theorem.
- A positivity proposition over the concrete data, even if discharged through
  named mathematical support.
- Smoke tests for two-point agreement and bridge fields.

#### 4.4 Free Scalar Gaussian Path Integral

Files:

- `PhysicsLogic/QFT/PathIntegral/Gaussian.lean`
- `PhysicsLogic/QFT/PathIntegral.lean`
- `PhysicsLogic/QFT/Renormalization.lean`
- `PhysicsLogicTest.lean`

Target:

- Define regularized Gaussian measure data over a finite-dimensional regulator
  first.
- Define the bare quadratic action as an action functional.
- Prove the two-point covariance relation in the finite-dimensional model or
  record the analytic Gaussian integral as `MathSupportAssumption`.
- Bridge the finite-dimensional regularized model to the renormalization
  presentation.

Acceptance:

- The path integral uses regularized measure and bare action data.
- No informal `D phi` object without a measure interface.

#### 4.5 Free 2D Boson CFT

Files:

- `PhysicsLogic/QFT/CFT/TwoDimensional/FreeBoson.lean`
- `PhysicsLogic/QFT/CFT/TwoDimensional.lean`
- `PhysicsLogicTest.lean`

Target:

- Define the free boson CFT data at central charge `c = 1`.
- Define vertex-operator labels, momentum/winding where needed, and OPE
  coefficients as typed data.
- State modular invariance and crossing as framework propositions with
  support ids or mathematical-support assumptions where derivations are not
  yet available.

Acceptance:

- The file supplies a canonical CFT instance, not just a metadata record.
- Existing CFT unused-variable warnings should be reduced where touched by
  tying laws to the displayed operators and insertion points.

#### 4.6 Standard Model Next Slices

Files:

- `PhysicsLogic/ParticlePhysics/StandardModel.lean`
- `PhysicsLogic/QFT/EFT/DerivativeExpansion.lean`
- optional split files under `PhysicsLogic/ParticlePhysics/StandardModel/`
  if the file becomes too large.

Target slices:

1. `Representations`: SU(3), SU(2), U(1) representations for each multiplet.
2. `CovariantDerivative`: gauge potentials acting on field configurations.
3. `HiggsYukawa`: Higgs potential, Yukawa matrices, and mass terms after
   symmetry breaking as typed data.
4. `Anomalies`: anomaly coefficients generalized from one generation to three
   and tied to representation traces.
5. `BRST`: Standard Model ghost fields and BRST transformations as typed
   transformations.
6. `Renormalization`: relation between bare couplings, physical couplings, and
   operator definitions in a named scheme.
7. `EFTClassification`: the Standard Model as perturbative
   derivative-expansion EFT above the renormalizable core, with an explicit
   operator basis and truncation order.
8. `QCDSector`: QCD as a sector with its own nonperturbative
   UV-complete/asymptotically-free status, not merely a derivative EFT.

Acceptance:

- No representation is just a name string.
- The counterterm-as-term theorem remains the semantic anchor.
- Physical couplings and physical operators are definitions relative to bare
  data.
- The Standard Model EFT classification does not erase the nonperturbative QCD
  sector classification.
- Higher-dimensional operators are represented through operator basis,
  derivative order, symmetry constraints, and matching/truncation data.

#### 4.7 QCD And Wilsonian Effective Actions

Files:

- `PhysicsLogic/QFT/GaugeTheory/QCD.lean`
- `PhysicsLogic/QFT/RG/WilsonianEffectiveAction.lean`
- `PhysicsLogic/QFT/Euclidean/Lattice.lean`
- `PhysicsLogic/ParticlePhysics/StandardModel.lean`
- `PhysicsLogicTest.lean`

Target:

- Define QCD gauge-sector data separately from the full Standard Model EFT.
- Track asymptotic freedom and nonperturbative continuum-definition support.
- Represent lattice QCD as a nonperturbative regularized definition with a
  continuum-limit target.
- Represent Wilsonian effective actions derived from QCD or Ising-like
  microscopic theories as scale-dependent coarse-grained actions, not as
  perturbative derivative-expansion EFTs by default.

Acceptance:

- There is a theorem or example showing that the QCD sector classification is
  distinct from the Standard Model derivative-EFT classification.
- Wilsonian effective actions carry a microscopic-theory source and a
  coarse-graining map.
- Perturbative beta functions, Wilsonian coarse graining, and EFT matching are
  separate fields or bridges.

### Phase 5: Internal Bridge Program

**Goal**: The library should not be a set of isolated domains. Build typed
bridges that express how frameworks relate.

Priority bridges:

1. `ClassicalMechanics`: Lagrangian to Hamiltonian via Legendre transform.
2. `ClassicalFieldTheory`: Noether symmetry to conserved current.
3. `QFT`: Wightman to AQFT target bridge, then construction theorem.
4. `QFT`: regularized path integral to Schwinger/Wightman data where
   assumptions are explicit.
5. `QFT/RG`: Wilsonian RG to low-energy effective description.
6. `GeneralRelativity`: coordinate presentation to invariant spacetime object.

Bridge interface rule:

```lean
structure FrameworkBridge (Source Target : Type*) where
  source : Source
  target : Target
  map : Source -> Target
  map_eq_target : map source = target
  compatibility : Prop
  support : SupportId
```

Use a more specific structure whenever possible; the generic shape above is
only a reminder that bridges must carry data, maps, compatibility, and support.

Acceptance:

- Every bridge has a smoke theorem in `PhysicsLogicTest`.
- Bridges use paradigm relations where appropriate.
- Bridges do not erase assumptions; they expose them.

### Phase 6: Paper Benchmark Normalization

**Goal**: Papers should test the library by importing philosophy and technical
frameworks, not define the architecture.

Priority benchmarks:

1. `Papers/WittenConstraints.lean`: use as the argument-map benchmark for
   Witten's "Constraints on Supersymmetry Breaking".
2. `Papers/WeinbergWitten.lean`: continue theorem-carrier cleanup and ensure
   reusable QFT definitions stay in `QFT/Smatrix`.
3. `Papers/Bell.lean`: keep as the clean theorem-carrier reference.
4. `Papers/cTheorem.lean` and `Papers/Coleman2D.lean`: keep as real-proof
   theorem-carrier tests.

For WittenConstraints specifically:

- Begin imports from paradigm layer, then SUSY/QFT/RG/gauge technical layers,
  then paper-specific claims.
- Keep hidden assumptions explicit: finite-volume regulator, twisted boundary
  conditions on `T^3`, gauge group global form, superselection sectors, Witten
  index stability, beta independence, and regulator-to-continuum comparison.
- Do not overfit reusable definitions to this paper. If a concept is reusable,
  move it out before encoding the paper claim.

Acceptance:

- Each paper has `PaperFileManifest`, `PaperCoverage`, and claim graph.
- Every `FormalClaim` has explicit `justification`.
- Papers do not introduce reusable structures except in a clearly marked
  migration block that is removed before promotion.

### Phase 7: Misconception Catalog As Formal Correction Layer

**Goal**: The misconception catalog should be useful precisely because it
points to Lean content, not because it is prose.

Files:

- `PhysicsLogic/PaperLogic/Catalog/Misconceptions.lean`
- `PhysicsLogic/PaperLogic/Claim.lean`
- relevant framework files for each correction anchor

Tasks:

1. Every misconception record must have a `MisconceptionFormalization`.
2. False propositions should carry wrong and corrected proposition schemas
   when the proposition is stable enough.
3. Category errors should point to type-level corrections, such as states not
   being scalar numbers or action functionals not being scalar observables.
4. Incomplete slogans should point to dependency-corrected structures, such as
   "renormalization" requiring regularized measure, bare action, physical
   coupling definition, and physical operator definition.

Acceptance:

- Prose fields remain for human review, but the load-bearing correction is a
  Lean anchor.
- `PhysicsLogicTest` checks all misconception anchors are nonanonymous and all
  corrected claims are audited.

### Phase 8: Physics-Aware Local Automation

**Goal**: Add small local tools that keep the library honest.

Candidate checks:

- `#check_no_anonymous_source_props PhysicsLogic.StringTheory`
- `#check_no_new_discharge_theorems PhysicsLogic.StringTheory`
- `#check_claim_justifications`
- `#check_source_claim_supports_nonempty`
- `#check_program_record_consistency`
- `#check_paper_manifest_budget`

These should live in test/support modules rather than imposing CI. The user or
agent runs them through local `lake build PhysicsLogicTest`.

Acceptance:

- The tools fail loudly on the patterns they are intended to prevent.
- The checks are cheap enough for local use.
- They do not require network access or external services.

### Phase 9: Local Validation Matrix

Every substantive work package should end with the relevant subset of:

```text
lake build PhysicsLogic.Philosophy.Relations
lake build PhysicsLogic.StringTheory
lake build PhysicsLogic.ParticlePhysics.StandardModel
lake build PhysicsLogic.QFT.Bridges.WightmanAQFT
lake build PhysicsLogic
lake build PhysicsLogicTest
git diff --check
rg -n '^\s*axiom\b|^\s*sorry\b|\bClassical\.choose\b|fun\s+_+\s*=>\s*True|:=\s*True\b|set_option linter\.unusedVariables false' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
rg -n '\bBool\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
rg -n '^\s+[A-Za-z_][A-Za-z0-9_]*\s*:\s*Prop\s*$' PhysicsLogic/StringTheory --glob '*.lean'
```

Warnings should be fixed in touched files when straightforward. Existing broad
CFT/lattice unused-variable warnings are known residuals, not permission to add
new warning debt.

### Phase 10: Development Order

Recommended order for the next implementation sessions:

1. Add mechanical local invariant checks for source props and discharge status.
2. Migrate discharge handles in two representative files:
   `StringTheory/HeteroticStringTheory.lean` and
   `QFT/CFT/TwoDimensional/CurrentAlgebras.lean`.
3. Thread `Philosophy.GaugeAction` through one nontrivial gauge framework and
   its smoke test.
4. Implement the harmonic oscillator canonical instance.
5. Implement the Standard Model representation/covariant-derivative slice.
6. Implement finite-dimensional Gaussian path integral.
7. Start free Klein-Gordon Wightman with named MathSupport gaps.
8. Normalize WittenConstraints against the new import spine.

This order keeps the cycle honest: first prevent regression, then make one
pattern work, then scale it to canonical physics content.

### Definition Of Done For The Next Cycle

The next cycle is complete when:

- No exact anonymous StringTheory `field : Prop` source flags exist.
- New assumption pass-throughs are not theorem-shaped.
- At least three major frameworks instantiate `Philosophy.Relations`.
- At least four canonical examples build and are tested:
  harmonic oscillator, Maxwell/Minkowski, finite Gaussian path integral, and
  one nonzero Wightman/free-field construction.
- `ParticlePhysics.StandardModel` includes representation, covariant
  derivative, Higgs/Yukawa, BRST, and renormalization slices.
- WittenConstraints imports paradigms and frameworks before paper-specific
  claims and uses explicit hidden-assumption support.
- `PhysicsLogicTest` contains smoke assertions for every new canonical
  instance and bridge.
- `lake build PhysicsLogic` and `lake build PhysicsLogicTest` pass locally.

This will not make the library mathematically complete. It will make it
development-ready in the intended sense: a coherent architecture for faithfully
representing the logical content of physics papers, with mathematical facts
imported or assumed when needed and with the physics structure itself made
explicit.

## Post-Audit Implementation Delta: 2026-04-26

The latest agent-audit concerns changed the near-term implementation baseline.
The following items are now part of the current architecture rather than future
design intent:

- `Philosophy.Framework.TheoryView` and `FrameworkToTheory` are the common
  bridge from concrete technical frameworks back to the paradigm-first spine.
  `QFTFramework`, derivative EFTs, Wilsonian effective actions, and QCD sectors
  already expose theory views.
- `PaperLogic.Frontier.ConjecturePromotion` now records both the replaced
  conjecture and the proof method.  Future paper-benchmark files should use
  this for conjecture-to-claim transitions instead of replacing conjectures
  silently.
- `ParticlePhysics.StandardModel` is explicitly composite:
  electroweak/Higgs/Yukawa derivative-EFT data and QCD UV-complete-sector data
  are separate subsectors with distinct `UVCompletionStatus` values.
- Quantum-information imported theorem handles use `*_via_assumption`
  definitions for the audited SSA/no-cloning/no-deleting/no-broadcasting
  pass-throughs, with no-deleting and no-broadcasting reclassified as
  `MathSupportAssumption`.
- `BlackHoleInformation` now encodes Page-curve branch data:
  early monotone growth, late monotone decrease, Page-time equality, and
  purification after modeled evaporation.
- ClassicalMechanics, ClassicalFieldTheory, MathSupport, and Units now have
  theorem-bearing interface projections, so they are no longer empty lanes in
  the theorem-content audit.

The next development cycle should therefore start from the following sharper
state:

1. Bulk-migrate remaining assumption discharges to non-theorem-shaped handles.
2. Build substantive `FormalizationStack` consumers for AMPS, Coleman2D,
   cTheorem, Weinberg-Witten, and WittenConstraints.  Do not use generic
   placeholder stacks; each must begin with paradigm commitments, then
   technical framework, then claims and arguments.
3. Continue the `notes : String` semantic audit, replacing physics-bearing
   notes with typed supports, source locators, claims, conjectures, or
   framework fields.
4. Extend the Standard Model composite design with representation content,
   covariant derivatives, Higgs/Yukawa structure, and anomaly/BRST integration.
5. Add more canonical concrete examples under the philosophy-to-framework spine.

Local validation for this delta:

```text
lake build PhysicsLogic
lake build PhysicsLogicTest
```

## Current Audit Delta: 2026-04-26

The latest implementation pass sharpens the "papers are benchmarks, not the
architecture" rule and begins the large assumption-discharge naming migration.

New baseline commitments:

1. Main theorem-carrier paper claims should enter the canonical taxonomy once
   they are mature benchmark anchors.  AMPS, Coleman2D, and cTheorem now do
   this through `CanonicalClaimId`; ad-hoc claim ids are reserved for genuinely
   temporary or externally unclassified claims with an explicit rationale.
2. Source-review limitations must not be encoded as fake pages or prose that
   looks like a locator.  If a source is an image scan or lacks page-level
   segmentation, the limitation belongs in typed paper coverage until refined.
3. Trivial validation examples must not be promoted by smoke tests as if they
   were substantive physics instances.  The finite paired-spectrum SUSY-QM
   model is the current positive Witten-index validation; the zero-supercharge
   examples are regression fixtures only.
4. Assumption/source pass-throughs should be definitions named
   `*_via_assumption`, not theorem-shaped exports.  This pattern has now been
   applied to:
   - `StringTheory/HeteroticStringTheory.lean`;
   - `QFT/CFT/TwoDimensional/CurrentAlgebras.lean`;
   - consuming calls in `StringTheory/AdS3CFTBridge.lean`.
5. Real derivations should remain theorem-shaped.  The heterotic critical-count
   consequences and the mixed-flux compositional reconstruction theorems are
   examples of the intended distinction.

The next implementation cycle should continue from this stricter state:

1. Migrate remaining `exact h_phys.proof` theorem-shaped pass-throughs by
   domain, preserving theorem names only for real derivations.
2. Add local checks that prevent new theorem-shaped pass-throughs from entering
   high-risk benchmark/string/QFT lanes.
3. Audit non-StringTheory QFT/CFT `Prop` fields.  Keep genuine unresolved
   propositions as `Prop`; promote source-facing or literature-backed inputs to
   `SourceClaim` when provenance is part of the semantics.
4. Continue the notes audit with the same rule: commentary may stay in `notes`,
   but physics commitments, source status, assumptions, or conjectures need
   typed fields.
5. Build FormalizationStack consumers for the theorem-carrier benchmarks using
   the paradigm-first import spine.

Local validation added in this pass:

```text
lake build PhysicsLogic.StringTheory.HeteroticStringTheory \
  PhysicsLogic.QFT.CFT.TwoDimensional.CurrentAlgebras \
  PhysicsLogic.StringTheory.AdS3CFTBridge
lake build PhysicsLogicTest
```

## StringTheory And Benchmark-Stack Delta: 2026-04-26

The latest implementation pass turns two prior "next steps" into the current
baseline:

1. StringTheory no longer has theorem-shaped source/assumption pass-throughs
   detectable by the strict `exact h_phys.proof` scan.  The pass migrated 309
   additional declarations to `def *_via_assumption` and updated downstream
   StringTheory call sites.
2. AMPS, Coleman2D, and c-theorem now have non-Bell
   `FormalizationStack` consumers in `Papers/BenchmarkStacks.lean`.  These are
   source-linked stacks: PaperLogic carries citation/provenance metadata, while
   the actual formalization begins at the Philosophy layer.
3. `PhysicsLogicTest.lean` now checks that the new benchmark stacks contain
   their canonical theorem-carrier claims.

Updated development order:

1. Continue the non-StringTheory assumption-discharge migration in domain
   batches: Wightman/AQFT/LSZ, quantum information, spacetime/symmetry, then
   GR.
2. Extend `Papers/BenchmarkStacks.lean` to WittenConstraints and
   Weinberg-Witten.  WittenConstraints should receive a richer multi-claim
   stack only after reusable SUSY/QFT/gauge/RG concepts are placed outside the
   paper file.
3. Audit non-StringTheory QFT/CFT `Prop` fields.  Preserve genuine unresolved
   propositions as `Prop`; migrate source-facing or literature-backed inputs to
   `SourceClaim`.
4. Continue the notes audit with typed replacements only where the note carries
   semantics: source status, assumptions, conjectures, framework commitments,
   or derivation status.
5. Add local audit automation for the now-established rule: no new
   theorem-shaped assumption discharges in StringTheory, and no new benchmark
   theorem-carrier claim without a canonical claim id or audited rationale.

Local validation for this delta:

```text
lake build PhysicsLogic.StringTheory
lake build PhysicsLogic.Papers.BenchmarkStacks
lake build PhysicsLogicTest
```

## Repo-Wide Discharge And SourceClaim Delta: 2026-04-26

This pass updates the implementation baseline again:

1. Repo-wide theorem-shaped assumption discharges are no longer present.  The
   non-StringTheory migration converted 149 additional declarations to
   `def *_via_assumption`, and the declaration-block scan for theorem proofs
   consisting only of `h_phys.proof` is now empty.
2. Stable assumption-id strings remain stable.  The rename updates Lean
   declaration anchors and call sites, not the ontology/provenance ids used to
   identify assumptions over time.
3. The QFT/CFT mixed-flux AdS3 current-algebra lane now treats source-facing
   inputs as `SourceClaim`, matching the StringTheory lane.  Long-string
   transition flags, turning-point claims, Bohr-Sommerfeld period
   identification, RR-deformation recursion facts, mass-shift exclusions,
   finite-`k` WZW-reduction facts, and two-string-bracket vanishing are no
   longer anonymous `Prop` fields.
4. The AdS3 bridge now uses `SourceClaimAlignment` for those fields.  This
   encodes the physically correct bridge condition: same support identity and
   logically equivalent statement, without requiring irrelevant metadata fields
   to be syntactically identical.
5. The remaining bare `field : Prop` scan hits are generic formal carriers:
   `statement`, `premise`, `conclusion`, rigor gates, and abstract support
   predicates.  They are not source-facing physics flags.

Updated development order:

1. Continue the `notes : String` audit by touching sites when they are in the
   edited physics surface.  Notes that carry source status, hidden assumptions,
   conjecture status, or framework commitments must move to typed fields before
   the note remains as commentary.
2. Build deeper WittenConstraints and Weinberg-Witten `FormalizationStack`
   migrations, importing paradigm and technical layers before paper-specific
   claims.
3. Promote reusable concepts discovered in benchmark work into the library
   spine rather than leaving them paper-owned.
4. Add local audit scripts or developer commands for the now-established
   repository invariants: no theorem-shaped assumption discharges, no
   source-facing bare `Prop` flags, no semantic commitments hidden only in
   notes, and no benchmark theorem-carrier claim without canonical id or
   audited rationale.

Local validation for this delta:

```text
lake build PhysicsLogic
lake build PhysicsLogicTest
```

## Comprehensive Next-Step Development Program: Post-Discharge Baseline

This section is the current implementation blueprint after the repo-wide
assumption-discharge cleanup and the first SourceClaim alignment pass.  It
supersedes the shorter "updated development order" lists above.  The goal is
not to grow paper metadata.  The goal is to turn PhysicsLogic into a coherent
physics-logic library whose paper files are only benchmarks and stress tests.

The current baseline is:

1. There are no theorem-shaped assumption discharges left in `PhysicsLogic/`.
2. Source-facing mixed-flux AdS3 inputs in the QFT/CFT lane are represented as
   `SourceClaim`, not anonymous `Prop` flags.
3. AMPS, Coleman2D, and the c-theorem monotonicity claim have paradigm-first
   benchmark stacks.
4. `notes : String` is explicitly commentary only, but many sites still require
   per-site review.
5. WittenConstraints and Weinberg-Witten still need full paradigm-first stack
   migrations.

The next development cycle should move from discipline cleanup to load-bearing
physics architecture.

### Guiding Architecture

Every new substantive formalization should follow this import and dependency
order:

```lean
import PhysicsLogic.Philosophy
import PhysicsLogic.<TechnicalFrameworks>
import PhysicsLogic.<ReusablePhysicsObjects>
import PhysicsLogic.Papers.<BenchmarkMetadata> -- only at the benchmark edge
```

The formal shape is:

```lean
namespace PhysicsLogic

structure PhysicsArchitectureSlice where
  paradigm : Philosophy.ParadigmContext
  framework : Philosophy.TechnicalFramework
  reusableConcepts : List Philosophy.TechnicalConcept
  claims : List Philosophy.DetailedClaim
  arguments : List Philosophy.ClaimArgument
  stack : Philosophy.FormalizationStack
  sourceLinks : Option Philosophy.SourceLinkedFormalizationStack

end PhysicsLogic
```

This structure is schematic.  The implementation should use the existing
`FormalizationStack`, `SourceLinkedFormalizationStack`, `TechnicalFramework`,
`DetailedClaim`, and `ClaimArgument` types unless a real missing abstraction is
found.  Paper files must not own reusable physics definitions.  They may own
paper metadata, source locators, benchmark-specific theorem wrappers, and
source-linked stacks.

### Non-Negotiable Invariants

The next work must preserve these invariants:

1. No theorem whose proof body is only `h_phys.proof`.
2. No `Bool` fields for physics claims.
3. No source-facing bare `field : Prop` when a `SourceClaim` is appropriate.
4. No semantic commitments hidden only in `notes : String`.
5. No new reusable physics type introduced under `PhysicsLogic/Papers`.
6. No fake source locators or placeholder pages.
7. No trivial constants presented as physics definitions.
8. No paper benchmark stack that starts from the paper rather than from the
   paradigm and technical framework.
9. No CI requirement.  All gates are local commands.

Recommended local audit command set:

```bash
lake build PhysicsLogic
lake build PhysicsLogicTest
git diff --check
rg -n '^\s*(axiom|sorry)\b|\bClassical\.choose\b|fun\s+_+\s*=>\s*True|:=\s*True\b|set_option linter\.unusedVariables false' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
rg -n '\bBool\b' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
rg -n '^theorem .*via_assumption|exact h_phys\.proof' PhysicsLogic --glob '*.lean'
rg -n '"[^"]*_via_assumption[^"]*"' PhysicsLogic PhysicsLogicTest.lean --glob '*.lean'
rg -n '^\s+[A-Za-z_][A-Za-z0-9_]*\s*:\s*Prop\s*$' PhysicsLogic --glob '*.lean'
```

The third `rg` is intentionally strict and should stay empty.  The final bare
`Prop` scan may contain generic carriers such as `statement`, `premise`, and
`conclusion`; each non-generic hit must be reviewed.

### Workstream A: Local Audit Tooling

Create local-only audit helpers.  Do not introduce CI.

Target files:

- `scripts/audit_physicslogic.sh`
- `docs/indexes/audit-commands.md`
- optional Lean smoke assertions in `PhysicsLogicTest.lean`

The script should run the command set above and print classified results:

```bash
#!/usr/bin/env bash
set -euo pipefail

lake build PhysicsLogic
lake build PhysicsLogicTest

rg -n '^theorem .*via_assumption|exact h_phys\.proof' \
  PhysicsLogic --glob '*.lean' && exit 1 || true

rg -n '"[^"]*_via_assumption[^"]*"' \
  PhysicsLogic PhysicsLogicTest.lean --glob '*.lean' && exit 1 || true
```

Acceptance:

- The script passes locally.
- It is documented as a local developer command, not as CI.
- It treats known generic `statement : Prop` carriers differently from
  source-facing anonymous flags.

### Workstream B: Notes Audit Sprint

The goal is not to delete all notes.  The goal is to ensure every note is
commentary only.

Introduce a typed audit vocabulary before migrating sites:

```lean
namespace PhysicsLogic.PaperLogic

inductive NoteSemanticClass where
  | commentaryOnly
  | sourceStatus
  | hiddenAssumption
  | conjectureStatus
  | frameworkCommitment
  | validationScope
  | derivationStatus
deriving DecidableEq, Repr

structure NotesAuditRecord where
  target : Lean.Name
  classification : NoteSemanticClass
  typedReplacement : Option Lean.Name
  reviewedBy : String := ""
  reviewedOn : String := ""

end PhysicsLogic.PaperLogic
```

Do not use this as another prose catalog.  Each non-commentary classification
must name a typed replacement: `SupportId`, `SourceLocator`, `SourceClaim`,
`Conjecture`, `FrameworkId`, `ParadigmId`, `LeanAnchor`, or a specific field in
the same record.

Priority order:

1. `PhysicsLogic/Papers/*.lean`, because benchmark files are most likely to
   hide source-status and omitted-material semantics in notes.
2. `PhysicsLogic/Examples/*.lean`, because validation scope must be typed.
3. `PhysicsLogic/QFT/Renormalization.lean`,
   `PhysicsLogic/QFT/PathIntegral/Regularization.lean`, and
   `PhysicsLogic/QFT/Frameworks.lean`, because these are paradigm-sensitive.
4. `PhysicsLogic/Philosophy/*.lean` and `PhysicsLogic/PaperLogic/*.lean`, but
   only after the physics-facing notes have been handled.

Migration pattern:

```lean
structure ValidationExampleMetadata where
  scope : PaperLogic.ValidityRegimeKind
  support : PaperLogic.SupportId
  isCanonicalPhysicsInstance : Prop
  notes : String := "" -- commentary only
```

Acceptance:

- No new `notes : String := ""` field is added without a typed semantic field
  beside it.
- The count of default notes is monotone non-increasing after this sprint.
- `docs/indexes/notes-policy.md` is refreshed after the migration.

### Workstream C: WittenConstraints As The Main Argument-Map Benchmark

WittenConstraints should remain a benchmark, not the architecture.  Its job is
to stress-test whether reusable SUSY, gauge theory, compactification, index,
and regulator concepts are expressive enough.

Target reusable files before touching the paper stack:

- `PhysicsLogic/QFT/Supersymmetry/SYM4d.lean`
- `PhysicsLogic/QFT/Supersymmetry/WittenIndex.lean`
- `PhysicsLogic/QFT/Supersymmetry/Compactification.lean`
- `PhysicsLogic/QFT/Supersymmetry/BoundaryConditions.lean`
- `PhysicsLogic/QFT/GaugeTheory/GlobalForms.lean`
- `PhysicsLogic/QFT/GaugeTheory/ThetaVacua.lean`
- `PhysicsLogic/ClassicalFieldTheory/GaugeTheory/Holonomy.lean`
- `PhysicsLogic/ClassicalFieldTheory/GaugeTheory/BoundaryConditions.lean`
- `PhysicsLogic/MathSupport/Torus.lean`
- `PhysicsLogic/MathSupport/Spectral.lean`

The paper stack should then be placed in either
`PhysicsLogic/Papers/BenchmarkStacks.lean` or, if size becomes unwieldy,
`PhysicsLogic/Papers/WittenConstraintsStack.lean`.  It must be imported by
`PhysicsLogic/Papers.lean`.

Required reusable concept layer:

```lean
namespace PhysicsLogic.QFT.Supersymmetry

structure FourDimensionalN1SYMFramework where
  gaugeData : GaugeTheory.PureYangMillsData
  globalForm : GaugeTheory.GaugeGlobalFormData
  fermionParity : FermionParityData
  superchargeData : SupersymmetryAlgebraData
  thetaVacuumData : GaugeTheory.ThetaVacuumData
  support : List PaperLogic.SupportId
  support_nonempty : support <> []
  notes : String := ""

structure ThreeTorusRegulatedSYM where
  source : FourDimensionalN1SYMFramework
  torus : MathSupport.FlatThreeTorusData
  spinBoundary : SUSYBoundaryConditionData
  gaugeHolonomySectors : GaugeTheory.GaugeSectorFamily
  regulatorPreservesSupersymmetry : SourceClaim
  finiteVolumeHamiltonianHasDiscreteSpectrum : SourceClaim
  notes : String := ""

structure WittenIndexArgumentData where
  regulatedSystem : ThreeTorusRegulatedSYM
  indexData : WittenIndexData
  positiveEnergyPairing : PositiveEnergyPairingData
  indexBetaIndependent : SourceClaim
  smallTorusWeakCouplingReduction : SourceClaim
  twistedBoundaryConditionSectorComplete : SourceClaim
  zeroEnergyVacuaCount : SourceClaim
  notes : String := ""

end PhysicsLogic.QFT.Supersymmetry
```

The hidden assumptions must be explicit:

- regulator preserves the relevant supercharge;
- the regulated Hilbert space has a well-defined fermion parity trace;
- the spectrum near zero is discrete in the regulated system;
- positive-energy boson/fermion pairing applies in the regulated framework;
- index invariance under changes of beta, volume, and coupling is justified by
  typed support, not by a slogan;
- the small-torus semiclassical reduction is a framework bridge, not the same
  object as the four-dimensional continuum theory;
- twisted boundary conditions are gauge/global-form data, not a prose remark;
- counting of zero-energy sectors is separated from the general index
  obstruction statement.

Required WittenConstraints stack shape:

```lean
namespace PhysicsLogic.Papers.WittenConstraintsStack

def paradigmPremise : Philosophy.ParadigmPremise := ...

def paradigm : Philosophy.ParadigmContext := ...

def symIndexConcept : Philosophy.TechnicalConcept := ...
def t3RegulatorConcept : Philosophy.TechnicalConcept := ...
def globalFormConcept : Philosophy.TechnicalConcept := ...

def framework : Philosophy.TechnicalFramework := ...

def betaIndependenceClaim : Philosophy.DetailedClaim := ...
def regulatorBridgeClaim : Philosophy.DetailedClaim := ...
def zeroModeCountingClaim : Philosophy.DetailedClaim := ...
def susyBreakingObstructionClaim : Philosophy.DetailedClaim := ...

def argument : Philosophy.ClaimArgument := ...

def stack : Philosophy.FormalizationStack := ...

def sourceLinkedStack : Philosophy.SourceLinkedFormalizationStack := ...

end PhysicsLogic.Papers.WittenConstraintsStack
```

Acceptance:

- `stack.paradigm` is not paper-specific.
- Every detailed claim uses at least one reusable technical concept.
- Every hidden assumption is represented as `SourceClaim`,
  `MathSupportAssumption`, or a named framework field.
- The paper file does not introduce new reusable gauge, SUSY, or torus types.
- `PhysicsLogicTest.lean` checks that the stack contains all main canonical
  WittenConstraints claims.

### Workstream D: Weinberg-Witten As Theorem-Carrier Benchmark

Weinberg-Witten is the opposite benchmark shape from WittenConstraints.  It
should remain theorem-carrier first: the Lean proof content is meaningful and
should be connected to the paradigm layer without diluting it into metadata.

Target reusable files:

- `PhysicsLogic/QFT/Smatrix/WeinbergWitten.lean`
- `PhysicsLogic/QFT/Smatrix/AsymptoticStates.lean`
- `PhysicsLogic/QFT/Wightman/Axioms.lean`
- `PhysicsLogic/Symmetries/Poincare.lean`
- `PhysicsLogic/Symmetries/Lorentz.lean`

Required stack concepts:

- massless one-particle representation;
- helicity as representation data, not a scalar label with no action;
- Lorentz-covariant conserved current or stress tensor;
- forward-limit matrix element support;
- tensor/vector rotation weights;
- no-go conclusion as incompatibility between representation and operator
  covariance assumptions.

Lean shape:

```lean
namespace PhysicsLogic.Papers.WeinbergWittenStack

def noGoParadigm : Philosophy.ParadigmContext := ...

def masslessRepresentationConcept : Philosophy.TechnicalConcept := ...
def covariantStressTensorConcept : Philosophy.TechnicalConcept := ...
def forwardLimitConcept : Philosophy.TechnicalConcept := ...

def framework : Philosophy.TechnicalFramework := ...

def stressBranchClaim : Philosophy.DetailedClaim :=
  { statement := PhysicsLogic.Papers.WeinbergWitten.stressBranchTheoremStatement
    ... }

def currentBranchClaim : Philosophy.DetailedClaim := ...

def stack : Philosophy.FormalizationStack := ...

end PhysicsLogic.Papers.WeinbergWittenStack
```

Acceptance:

- The existing algebraic rotation-phase theorem remains a real theorem.
- Assumed analytic forward-limit input remains a typed assumption/source input.
- The stack distinguishes theorem-proved content from source/imported analytic
  support.
- Tests assert both theorem-carrier claims are present in the stack.

### Workstream E: Canonical Physics Instances

The library needs canonical instances that prove the architecture is useful
without relying on paper files.  These should live under `Examples/` or the
domain modules, not under `Papers/`.

Priority instances:

1. **Schwarzschild from coordinates**:
   metric -> Christoffel -> Riemann -> Ricci -> Einstein tensor, with
   assumptions only where differential-geometry infrastructure is missing.
2. **Finite SUSY quantum mechanics**:
   nonzero supercharge, explicit Hamiltonian, positive-energy pairing, Witten
   index computed from spectrum.
3. **Free Klein-Gordon/Wightman seed**:
   field distribution, two-point function, spectrum condition support,
   locality support, and bridge to AQFT where appropriate.
4. **Maxwell on Minkowski**:
   field strength, gauge redundancy, gauge-invariant observables,
   stress-energy data, and Lorentz covariance.
5. **Gaussian path integral**:
   regularized measure, action functional, source insertion, generating
   functional relation, and operator insertion interpretation.
6. **Simple RG/universality example**:
   a finite or lattice-controlled model showing the difference between
   microscopic description, Wilsonian effective action, and universality class.

Canonical instance template:

```lean
structure CanonicalPhysicsInstance where
  name : Lean.Name
  paradigm : Philosophy.ParadigmContext
  framework : Philosophy.TechnicalFramework
  construction : Type
  mainClaim : Prop
  mainClaimEvidence : mainClaim
  assumptions : List AssumptionId
  sourceClaims : List SourceClaim
  notes : String := ""
```

Acceptance:

- At least two new canonical instances land before further large catalog
  growth.
- Each instance has a smoke assertion in `PhysicsLogicTest.lean`.
- The instance imports no paper file.

### Workstream F: Technical Framework Hardening

The framework layer should encode the distinctions the user identified:

- UV-complete/local QFT frameworks;
- perturbative derivative-expansion EFT;
- Wilsonian effective action of a nonperturbatively defined system;
- asymptotically free sectors such as QCD;
- open nonperturbative existence status;
- regularized path integral with bare Lagrangian/action and operator
  insertions;
- physical coupling/operator definitions as maps from bare data plus scheme,
  not as "adding counterterms later."

Renormalization/path-integral shape:

```lean
namespace PhysicsLogic.QFT.Renormalization

structure BarePresentation where
  Regulator : Type
  FieldConfiguration : Type
  bareAction : Regulator -> PathIntegral.ComplexActionFunctional FieldConfiguration
  bareOperator : Type
  insertedFunctional : bareOperator ->
    Regulator -> PathIntegral.ComplexActionFunctional FieldConfiguration
  measure : Regulator -> PathIntegral.RegularizedMeasure FieldConfiguration
  notes : String := ""

structure RenormalizationPrescription (P : BarePresentation) where
  Scheme : Type
  physicalCoupling : P.Regulator -> Scheme -> Type
  physicalOperator : P.bareOperator -> P.Regulator -> Scheme -> Type
  correlationEquivalence : SourceClaim
  schemeChangeMap : SourceClaim
  notes : String := ""

end PhysicsLogic.QFT.Renormalization
```

This is the intended correction to the common counterterm misconception:
counterterms are terms in the bare action.  Renormalization is the relation
between bare data, regulator, scheme, physical couplings, and physical
operators.

RG/phases/universality shape:

```lean
namespace PhysicsLogic.QFT.RG

inductive MicroscopicStatus where
  | nonperturbativelyDefined
  | perturbativeDerivativeExpansion
  | asymptoticallyFreeUVComplete
  | openNonperturbativeExistence

structure TheoryPresentation where
  status : MicroscopicStatus
  theoryView : Philosophy.TheoryView
  regulatorData : Option PaperLogic.SupportId
  notes : String := ""

structure WilsonianEffectiveAction where
  microscopicTheory : TheoryPresentation
  coarseGrainingMap : SourceClaim
  cutoffScale : RenormScale
  effectiveAction : PathIntegral.ComplexActionFunctional
    microscopicTheory.theoryView.State
  validityRegime : PaperLogic.ValidityRegimeKind
  notes : String := ""

structure UniversalityClass where
  representatives : List TheoryPresentation
  sharedInfraredData : List Philosophy.ConceptId
  equivalenceRelation : PaperLogic.EquivalenceRelationKind
  rgBasinSupport : SourceClaim
  notes : String := ""

end PhysicsLogic.QFT.RG
```

Acceptance:

- Standard Model electroweak/Higgs/Yukawa sector remains typed as EFT.
- QCD remains typed as asymptotically-free UV-complete sector.
- Wilsonian effective actions for Ising/QCD-like systems are not conflated
  with perturbative EFT.
- Misconception records point to these typed declarations, not just prose.

### Workstream G: Philosophy Layer Expansion

The top layer must remain paradigm-level.  Add only relations that clarify
physics logic, not generic ontology for its own sake.

Priority paradigms:

- observables as operational/algebraic structures;
- measurement as protocol plus update rule, not just observable eigenvalues;
- gauge redundancy versus physical global symmetry;
- regularization and renormalization as framework-relative construction;
- naturalness as a heuristic/paradigmatic criterion, not a theorem forcing
  parameter values;
- emergence/universality as equivalence of infrared structures;
- no-go theorems as incompatibility packages with explicit escape hatches.

Potential Lean shape:

```lean
namespace PhysicsLogic.Philosophy

inductive ParadigmRelationKind where
  | refines
  | correctsMisconception
  | suppliesInterpretation
  | limitsScope
  | exposesHiddenAssumption
  | relatesOperationalToStructural
deriving DecidableEq, Repr

structure ParadigmRelation where
  source : ParadigmId
  target : ParadigmId
  kind : ParadigmRelationKind
  support : List PaperLogic.SupportId
  support_nonempty : support <> []
  statement : Prop
  evidence : statement
  notes : String := ""

end PhysicsLogic.Philosophy
```

Acceptance:

- Relations are used by at least WittenConstraints, Weinberg-Witten, Bell,
  AMPS, and a renormalization example.
- Misconception records are anchored to formal declarations or proposition
  pairs.
- No misconception is only human-language text without formal payload.

### Workstream H: Paper-Benchmark Hygiene

Paper files are tests.  Keep them structurally thin.

Rules:

1. A paper file may define `PaperRecord`, `PaperCoverage`, source locators,
   benchmark theorem statements, and source-linked stacks.
2. A paper file may instantiate reusable framework data for the paper.
3. A paper file must not define reusable theory concepts unless the concept is
   immediately moved to a domain module in the same patch.
4. Paper stacks should be split when they become large:
   `Papers/BenchmarkStacks.lean` for small stacks;
   `Papers/<PaperName>Stack.lean` for WittenConstraints-scale stacks.
5. Every mature benchmark claim should use `CanonicalClaimId`; ad-hoc ids need
   a rationale and a migration target.

Acceptance:

- `Papers.lean` imports every benchmark stack file.
- `PhysicsLogicTest.lean` has `HasClaim` smoke checks for each benchmark
  stack.
- WittenConstraints and Weinberg-Witten no longer appear structurally
  incomparable: they may remain different benchmark types, but both connect to
  the same paradigm-first stack interface.

### Workstream I: Test And Validation Policy

Tests should be local smoke checks for architecture and representative
derivations.  They should not become CI policy.

Add tests for:

- no benchmark stack missing its canonical claim;
- source-linked stack claim links target stack claims;
- WittenConstraints hidden assumptions have source/support ids;
- Weinberg-Witten theorem-carrier claims are connected to theorem statements;
- canonical instances expose their framework and paradigm ids;
- misconception records have formal anchors.

Example test shape:

```lean
example :
    WittenConstraintsStack.stack.HasClaim
      (mkCanonicalClaimId .wittenConstraintsIndexObstructsBreaking) := by
  simp [WittenConstraintsStack.stack]

example :
    WeinbergWittenStack.stack.HasClaim
      (mkCanonicalClaimId .weinbergWittenStressTensorNoGo) := by
  simp [WeinbergWittenStack.stack]
```

Acceptance:

- `lake build PhysicsLogicTest` passes locally.
- Tests validate stack wiring and canonical ids, not merely import success.

### Sprint Plan

Sprint 1: audit tooling and WittenConstraints prerequisites

- Add local audit script and documentation.
- Add or harden reusable SUSY/SYM/T3/global-form structures needed by
  WittenConstraints.
- Start the notes audit in `Papers/WittenConstraints.lean`.
- Acceptance: audit script passes; WittenConstraints imports no new
  paper-owned reusable physics type.

Sprint 2: WittenConstraints stack

- Add WittenConstraints paradigm/context/framework/concept/claim/argument stack.
- Attach source locators and hidden-assumption `SourceClaim`s.
- Add `PhysicsLogicTest` stack checks.
- Acceptance: WittenConstraints has a multi-claim `SourceLinkedFormalizationStack`.

Sprint 3: Weinberg-Witten stack

- Add Weinberg-Witten no-go paradigm and framework concepts.
- Connect existing theorem statements to detailed claims.
- Keep analytic support inputs typed as assumptions/source claims.
- Acceptance: stress/current branch claims appear in a source-linked stack.

Sprint 4: canonical instance 1 and notes tranche 1

- Implement one canonical instance outside `Papers/`.
- Migrate at least one cluster of notes from prose to typed fields.
- Acceptance: notes count decreases; canonical instance has a smoke test.

Sprint 5: renormalization/RG hardening

- Implement bare-presentation/renormalization-prescription structures.
- Point misconception catalog entries to these declarations.
- Add one simple regularized path-integral or RG example.
- Acceptance: counterterm/renormalization misconception is backed by typed
  structures and a source or support claim.

Sprint 6: consolidation

- Re-run all audits.
- Update `agents_chat.md`, `docs/indexes/agents-chat-resolution.md`, and this
  blueprint with actual counts and completed claims.
- Commit a local checkpoint.

### Definition Of Done

The next program is complete when:

1. Local audit script passes.
2. `lake build PhysicsLogic` passes locally.
3. `lake build PhysicsLogicTest` passes locally.
4. WittenConstraints and Weinberg-Witten both have paradigm-first stacks.
5. At least one new canonical instance exists outside `Papers/`.
6. The notes count has moved downward, with no new semantic notes added.
7. No source-facing bare `Prop` flags are introduced.
8. No paper file owns reusable physics definitions.
9. The renormalization framework represents counterterms as terms in the bare
   action and physical couplings/operators as scheme/regulator-relative maps.
10. Misconception records have formal payloads, not only human-language
    corrections.

## Sprint 1 Implementation Baseline: Local Audits And Witten Notes

This checkpoint implements the first part of Sprint 1 and converts several
previously prose-only governance rules into local, repeatable checks.

### Implemented

- Added `scripts/audit_physicslogic.sh`.
- Added `docs/indexes/audit-commands.md`.
- Added `NoteSemanticClass`, `NotesAuditRecord`, and
  `ClosedNotesAuditRecord` to `PaperLogic.Basic`.
- Added smoke tests for commentary-only and typed-replacement notes audits.
- Added notes-field drift budgets to the local audit script:
  161 default `notes : String := ""` fields and 237 total notes
  declarations/assignments under `PhysicsLogic/`.
- Refreshed `docs/indexes/notes-policy.md` to match the current total notes
  count and to make the budget non-increasing.
- Added `Papers.WittenConstraints.notesAudit`, a closed typed audit for the
  benchmark's load-bearing prose notes.

### Design Consequence

The misconception and notes question now has a Lean-level answer:
human-language notes are allowed only as commentary or as readable indexes into
typed declarations.  If a note carries source status, a hidden assumption, a
conjectural status, a framework commitment, a validation scope, or a
derivation-status claim, it must be represented by a `NotesAuditRecord` with a
typed replacement.  A `ClosedNotesAuditRecord` carries the semantic closure
proof in the object itself.

For Witten's "Constraints on Supersymmetry Breaking", the first audited notes
classify the spectral hypotheses, regulator-to-SYM bridge, source-reviewed
gauge data, global-form dependence, gauge-sector split, and compactification
debt.  The coverage note is classified as commentary because its physics
payload is already in `coverage`.

### Current Local Verification

```text
lake build PhysicsLogic.Papers.WittenConstraints PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
scripts/audit_physicslogic.sh
```

All commands pass locally.  The broad build still replays the known older
unused-variable warnings in CFT/lattice/bootstrap files.  No CI is used.

### Immediate Next Edits

1. Lower the notes-field budget only after migrating a real cluster of notes
   into typed fields.
2. Build a source-linked WittenConstraints stack using the existing
   `FormalizationStack` interface.
3. Add the matching Weinberg-Witten stack so the two benchmark files become
   structurally comparable.
4. Start one non-paper canonical instance so `PaperLogic` growth does not
   outpace physics-content growth.

## Sprint 1 Development Update: Renormalization Semantics And Benchmark Stacks

This pass continues the definition-level audit with two physics-first fixes.

### Renormalization Layer Hardening

The renormalization API now exposes theorem-facing structure for the
counterterm point:

- `QFT.Renormalization.LagrangianTermRole` has an exhaustive theorem showing
  that intrinsic bare-Lagrangian roles do not include a separate `counterterm`
  ontology.
- `QFT.PathIntegral.BareActionTermRole` has the same exhaustive theorem for
  the older path-integral regularization interface.
- `BareLagrangianPresentation.counterterm_is_term` and
  `BareActionPresentation.counterterm_is_term` make the slogan
  "counterterms are terms" reusable as Lean API.
- `RenormalizedTheoryPresentation` now requires coupling and operator
  definitions to use the presentation's scheme id, preventing a renormalized
  theory package from silently mixing unrelated scheme data.

This is deliberately not a theorem proving the analytic existence of
renormalized QFTs.  It is infrastructure for representing the construction
faithfully: the regularized path integral is defined using a measure and the
bare action; physical couplings and physical operators are then definitions
relative to bare parameters, bare insertions, regulator data, and scheme
choices.

### Witten/Weinberg Stack Alignment

`Papers/BenchmarkStacks.lean` now includes:

- `WittenConstraintsStack`, a paradigm-first stack for the Witten 1982
  index-obstruction benchmark.
- `WeinbergWittenStack`, a paradigm-first stack for the
  Weinberg-Witten stress-tensor no-go branch.

The two benchmark files are no longer structurally incomparable at the stack
level.  They still differ in maturity:

- WittenConstraints remains an argument-map benchmark with explicit support
  and bridge debt.
- Weinberg-Witten remains a theorem-carrier benchmark for the stress branch.

That difference is now represented through the same architecture rather than
through unrelated paper-local parsing styles.

### Verification

```text
lake build PhysicsLogic.QFT.Renormalization \
  PhysicsLogic.QFT.PathIntegral.Regularization \
  PhysicsLogic.Papers.BenchmarkStacks \
  PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
```

The commands pass locally.  Existing CFT/lattice warnings still replay.  No CI
is used.

## Sprint 1 Development Update: Renormalization Notes Budget Reduction

This pass starts the promised monotone migration of `notes : String` debt by
removing it from the core renormalization and path-integral regularization
interfaces rather than only documenting the policy.

### Core Structures Hardened

The following physics-facing structures no longer carry free-text `notes`
fields:

- `QFT.Renormalization.RegulatorData`
- `QFT.Renormalization.MeasureConstructionData`
- `QFT.Renormalization.RegularizedMeasureData`
- `QFT.Renormalization.LagrangianTerm`
- `QFT.Renormalization.BareLagrangianPresentation`
- `QFT.Renormalization.RegularizedPathIntegralData`
- `QFT.Renormalization.RenormalizationCondition`
- `QFT.Renormalization.SubtractionConvention`
- `QFT.Renormalization.RenormalizationScheme`
- `QFT.Renormalization.CouplingRenormalization`
- `QFT.Renormalization.OperatorInsertion`
- `QFT.Renormalization.OperatorRenormalization`
- `QFT.Renormalization.RenormalizedTheoryPresentation`
- `QFT.PathIntegral.BareActionTermData`
- `QFT.PathIntegral.BareActionPresentation`
- `QFT.PathIntegral.PhysicalParameterDefinition`
- `QFT.PathIntegral.PhysicalOperatorDefinition`
- `QFT.PathIntegral.RenormalizedPathIntegralPresentation`

This is a design decision, not just a cosmetic cleanup.  Renormalization is one
of the places where hidden prose most easily smuggles in incorrect physics:
counterterms as a separate ontology, physical couplings as untracked numbers,
or renormalized operators as unnamed replacements for bare insertions.  These
objects now force the semantics to live in explicit fields: regulator family,
limit parameter, measure construction, action terms, scheme id, condition id,
bare parameter relation, bare insertion relation, and scheme-coherence laws.

### Audit Budget Lowered

The local audit budget is now:

- 143 default `notes : String := ""` fields under `PhysicsLogic/`;
- 219 total `notes` declarations/assignments under `PhysicsLogic/`.

`PhysicsLogic/QFT/Renormalization.lean` and
`PhysicsLogic/QFT/PathIntegral/Regularization.lean` now have no `notes` field
declarations or assignments.  Future renormalization commentary should be
represented by typed source/support objects when it is semantic, or by ordinary
Lean/doc comments when it is purely explanatory.

### Verification

```text
lake build PhysicsLogic.QFT.Renormalization \
  PhysicsLogic.QFT.PathIntegral.Regularization \
  PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
```

The targeted build and fast local audit pass.  Existing CFT/lattice warnings
still replay through `PhysicsLogicTest`.  No CI is used.

## Sprint 1 Development Update: QFT Framework Notes Removal

This pass applies the same anti-placeholder standard to the framework layer
that distinguishes UV-complete/local QFTs, perturbative derivative-expansion
EFTs, nonperturbative Wilsonian descendants, and QCD-like UV-complete sectors
inside a larger EFT.

### Core Design Change

The following structures no longer carry free-text notes fields:

- `QFT.UVCompleteLocalQFT`
- `QFT.QFTFrameworkBridge`
- `QFT.QFTFramework`
- `QFT.EFT.DerivativeExpansionOperator`
- `QFT.EFT.PerturbativeDerivativeEFT`
- `QFT.EFT.UVToDerivativeEFTMatching`
- `QFT.RG.WilsonianEffectiveActionFromNonperturbativeTheory`
- `QFT.GaugeTheory.QCD.QCDColorGaugeData`
- `QFT.GaugeTheory.QCD.QCDSector`
- `QFT.GaugeTheory.QCD.QCDWilsonianEffectiveAction`
- `ParticlePhysics.StandardModel.StandardModelElectroweakSubsector`
- `ParticlePhysics.StandardModel.StandardModelQCDSubsector`
- `ParticlePhysics.StandardModel.StandardModelCompositeFramework`
- `ParticlePhysics.StandardModel.StandardModelEFTClassification`

These definitions already contain the proper semantic fields: definition mode,
UV/completion status, rigorous construction approach, local observables,
states, localization/commutativity, validity regime, support id, source
claims, matching data, QCD asymptotic-freedom data, and framework-coherence
proofs.  Keeping extra prose fields in these objects would invite the exact
failure mode the library is meant to avoid: hiding whether a theory is
UV-complete, merely perturbative, Wilsonian-effective, or a UV-complete sector
inside the word "effective."

### New Theorem-Facing Separation

`QFT.Frameworks` now exposes:

```lean
UVCompletionStatus.NonperturbativelyDefined.not_perturbativeByDefinition
QFTFramework.not_perturbativeByDefinition_of_nonperturbativeStatus
QFTFramework.not_IsPerturbative_of_nonperturbativeStatus
```

The point is stronger than saying the mode is not
`perturbativeDerivativeEFT`: a nonperturbatively defined status is not
perturbative by definition.  This protects the QCD and Wilsonian cases from
being collapsed into the Standard-Model-as-derivative-EFT classification.

### Audit Budget Lowered Again

The local audit budget is now:

- 129 default `notes : String := ""` fields under `PhysicsLogic/`;
- 201 total `notes` declarations/assignments under `PhysicsLogic/`.

### Verification

```text
lake build PhysicsLogic.QFT.Frameworks \
  PhysicsLogic.QFT.EFT.DerivativeExpansion \
  PhysicsLogic.QFT.RG.WilsonianEffectiveAction \
  PhysicsLogic.QFT.GaugeTheory.QCD \
  PhysicsLogic.ParticlePhysics.StandardModel \
  PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
scripts/audit_physicslogic.sh
```

The targeted build, fast audit, and full local audit pass locally.  Existing
CFT/lattice warnings still replay through `PhysicsLogicTest`.  No CI is used.

## Sprint 1 Development Update: Agents-Chat Execution Pass

This pass responds to the latest `agents_chat.md` guidance that general audit
has reached diminishing returns and that the repo should execute the highest
priority structural fixes.

### Closed Or Hardened In Lean

- `Berezinian` remains self-contained and `Λ⁰`-valued.  Its
  `replacementTarget` metadata now points to the local PhysicsLogic
  multiplicativity statement, not to an external repository name.
- `GradedActionFunctional G F` was added for theories with fermionic field
  variables.  Such actions evaluate to `EvenSubalgebra G`, not to `ℂ` or a
  legacy scalar.
- `GradedObservable` and `GradedPathIntegralData` were added so observable
  insertions, action weights, and integrands remain `Λ⁰`-valued until an
  explicit `BerezinianWeightProjection` maps them to a complex measure
  integrand.
- `BlackHole` now carries an `AsymptoticStructure`, an event horizon, a proof
  that the horizon is the causal no-escape horizon, and a proof that it is
  nonempty.  Positive mass plus the Einstein equations alone no longer inhabits
  the black-hole type.
- `BlackHoleThermodynamics.first_law` was split into
  `surface_gravity_temperature_sign` and a full `first_law_full :
  FirstLawIdentity surfaceGravity`, where the latter states the variational
  identity `δM = κδA/(8πG) + ΩδJ + ΦδQ`.
- `HamiltonianSystem` no longer carries Liouville's theorem as a structure
  field.  The volume-preservation statement is now theorem-level support via
  `LiouvilleVolumePreservationStatement` and `LiouvilleTheoremSupport`.
- `GoldstoneModeConclusion` now marks the gapless-mode conclusion with
  `ConclusionImportedFromLiterature`; the projection theorem consumes that
  explicit imported-conclusion token rather than pretending the conclusion
  follows from broken-symmetry data alone.
- Wightman, OS, LSZ, Haag-Ruelle, and AQFT theorem-like support wrappers were
  promoted from generic `PhysicsAssumption` to `MathSupportAssumption` where
  they represent imported mathematical or mathematical-physics theorems.
- `AssumptionEntry.classification` now classifies the corresponding Wightman,
  OS, LSZ, Haag-Ruelle, and AQFT theorem IDs as imported theorem/mathematics
  rather than default irreducible physics premises.

### Documentation And Architecture

- `docs/indexes/definition-compatibility.md` now records the graded-action and
  graded-integrand boundary.
- `docs/indexes/lane-hierarchy.md` records the intended logical ordering:
  philosophy/paradigm layer, technical framework layer, mathematical support
  layer, domain theory layer, and benchmark-paper layer.
- `PaperLogic.Catalog.Frameworks` is documented as the preferred shorthand
  namespace for paper manifests only; it is not a separate framework ontology.

### Still Open

- The broad `Dimful -> Quantity dimension` migration remains open because it
  touches many arithmetic-heavy modules.  The present pass adds the correct
  graded-action interface without destabilizing the legacy unit layer.
- Archiving `agents_chat.md` remains a documentation operation.  Because the
  file is still being used as an active coordination channel, this pass records
  the execution status here in the blueprint rather than moving the live file
  mid-conversation.
- Canonical-instance work remains open: Schwarzschild from explicit asymptotic
  data, free Klein-Gordon Wightman, U(1) Maxwell, and infinite-dimensional
  SUSY harmonic oscillator.

### Verification

```text
lake build PhysicsLogic.QFT.PathIntegral.ActionAndMeasure \
  PhysicsLogic.QFT.PathIntegral.Symmetries \
  PhysicsLogic.GeneralRelativity.BlackHoles \
  PhysicsLogic.Examples.SchwarzschildBlackHole \
  PhysicsLogic.ClassicalMechanics.Hamiltonian \
  PhysicsLogic.QFT.Wightman.Axioms \
  PhysicsLogic.QFT.Wightman.Theorems \
  PhysicsLogic.QFT.Euclidean.WickRotation \
  PhysicsLogic.QFT.AQFT.Representations \
  PhysicsLogic.QFT.AQFT.Superselection \
  PhysicsLogic.QFT.Smatrix.LSZ \
  PhysicsLogic.QFT.Smatrix.HaagRuelle \
  PhysicsLogicTest
```

The targeted build passes locally.  Existing CFT/lattice warnings still replay
through `PhysicsLogicTest`.  No CI is used.

## Sprint 1 Development Update: Proper Self-Contained Berezinian Interface

This pass addresses the high-priority audit concern that the path-integral
`Berezinian` was only a wrapper around `ℂ`.

### Design Boundary

PhysicsLogic remains self-contained.  It may consult `../StringGeometry/` or
`../OSReconstruction/` for correct mathematical shape, but it does not import
or depend on those repositories.  Assumption `replacementTarget` entries should
point at local PhysicsLogic declarations; cross-repo theorem names belong only
in prose compatibility notes or in future optional bridge packages outside the
core library.

The new `docs/indexes/definition-compatibility.md` records this policy.

### Implemented Lean Change

`PhysicsLogic.QFT.PathIntegral.Supergeometry` now defines:

- `EvenSubalgebra G` and `OddSubalgebra G`, extracting the `Λ⁰` and `Λ¹`
  homogeneous pieces of a `GrassmannAlgebra`;
- extra Grassmann grading laws for parity-preserving addition, negation, and
  parity-additive multiplication;
- `Supermatrix G m n` with even-even/even-odd/odd-even/odd-odd typed blocks;
- `BerezinianFormulaOps G`, the local algebraic interface needed for
  Schur-complement Berezinian formulas;
- `BlockDInverse ops M`, carrying the two-sided inverse of the odd-odd block;
- `Berezinian ops M hD : EvenSubalgebra G`, the proper `Λ⁰`-valued
  Berezinian;
- `BerezinianMultiplicativityStatement` and
  `berezinian_multiplicative_via_math_support`, so multiplicativity is stated
  against the correct definition while the deep proof remains imported
  mathematical support;
- `BerezinianWeightProjection`, an explicit augmentation/body map from `Λ⁰`
  to `ℂ` for legacy complex-valued field-measure interfaces.

`FieldRedefinitions` no longer stores a complex-valued Berezinian.  Fermionic
field redefinitions carry a `Λ⁰` Berezinian, and complex measure weights are
obtained only via `fermionicBerezinianWeight`.

### Verification

```text
lake build PhysicsLogic.QFT.PathIntegral.Supergeometry \
  PhysicsLogic.QFT.PathIntegral.FieldRedefinitions \
  PhysicsLogicTest
```

The targeted build passes locally.  Existing CFT/lattice warnings still replay
through `PhysicsLogicTest`.  No CI is used.

## Sprint 1 Development Update: Nonzero Integrated Wightman Validation Model

This pass starts moving the concrete-example lane beyond the degenerate
`WightmanZero` model without pretending that the full free Klein-Gordon
Wightman theory has been completed.

### Implemented Lean Object

Added `PhysicsLogic/Examples/IntegratedOneModeWightman.lean`.

The module defines:

- `profileIntegralCLM`, a Mathlib-backed continuous linear map integrating a
  Schwartz profile;
- `integratedScalarSmearedOperator`, a scalar smeared field operator
  `ψ ↦ (∫ f) • ψ` on a quantum state space;
- `integratedScalarFieldDistribution`, the associated operator-valued
  distribution;
- `rankOneTwoPointDistribution`, the continuous bilinear Wightman functional
  `W₂(f,g) = (∫ f)(∫ g)`;
- `integratedWightmanFunctionTheory`, whose two-point smeared distribution is
  nonzero whenever a provided Schwartz test has nonzero integral;
- `noPointwiseBoundaryValueRepresentative`, with empty regularity domain, so
  the example does not fake pointwise Wightman values;
- `IntegratedOneModeAudit`, a typed audit separating what this example
  validates from the canonical free-field capabilities still missing.

### Physics Scope

This is a genuine distributional Wightman-interface exercise: the primary
object is a continuous multilinear functional on Mathlib Schwartz profiles,
and the field side is an operator-valued distribution assigning a scalar
smeared operator to each test function.

It is not the free Klein-Gordon theory.  The audit records the missing
canonical physics:

- Klein-Gordon equation;
- spectrum condition;
- Poincare covariance;
- Wightman positivity;
- cluster decomposition.

This is the right intermediate object: it prevents the validation lane from
being only a zero example, while keeping the full KG benchmark honestly open.

### Smoke Tests

`PhysicsLogicTest.lean` now checks:

- the rank-one two-point formula;
- nonzero smeared two-point output from a nonzero integrated test witness;
- packaging through `modelOfWitness`;
- the typed audit entries for validated nonzero two-point structure and
  missing Klein-Gordon content.

### Verification

```text
lake build PhysicsLogic.Examples.IntegratedOneModeWightman \
  PhysicsLogic.Examples \
  PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
scripts/audit_physicslogic.sh
```

The targeted build, fast audit, and full local audit pass locally.  Existing
CFT/lattice warnings still replay through `PhysicsLogicTest`.  No CI is used.
