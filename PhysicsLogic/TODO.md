# PhysicsLogic Module TODO — Architectural Review & Roadmap

Historical working log.  Current authority lives in `AGENTS.md`,
`agents_chat.md`, `docs/indexes/architecture-spec.md`,
`docs/indexes/papers.md`, and `docs/indexes/next-stage-plan.md`.  The sections
below preserve earlier audit context and may describe APIs that have since been
retired; they are not current instructions unless confirmed by the active docs.

## Vision

PhysicsLogic builds a **paradigm-first logical architecture of theoretical
physics** in Lean's type system. The top layer records philosophical/paradigm
commitments: what counts as a physical state, observable, measurement,
equivalence, explanation, locality principle, naturalness criterion, or
physical question. Only after that should the library introduce technical
frameworks such as universality, phases of matter, RG, QFT, GR, gauge theory,
SUSY, string theory, or quantum information.

It is NOT about maximal mathematical rigor (that belongs in RigorousQFT,
StringGeometry, etc.). Papers are benchmarks and stress tests for this
architecture, not the organizing principle of the library.

Eliminating `axiom` and using `structure`/`def`/`variable` is essential because Lean axioms silently introduce assumptions invisible to the reader — the opposite of the project's goal.

---

## Update (2026-02-27)

Phase A and Phase B infrastructure work completed:

- **Build coverage fixed**: `PhysicsLogic.lean` now imports all core non-Papers aggregators (`SpaceTime`, `Symmetries`, `ClassicalMechanics`, `ClassicalFieldTheory`, `FluidMechanics`, `GeneralRelativity`, `Quantum`, `QuantumInformation`, `QuantumFieldTheory`) plus `Papers.AMPS`.
- **Hidden compile blockers fixed**: previously unvalidated modules now compile (`ClassicalFieldTheory/Scalar`, `ClassicalFieldTheory/Electromagnetic`, `ClassicalFieldTheory/Solitons`, `GeneralRelativity/Cosmology`, `GeneralRelativity/ReissnerNordstrom`).
- **QFT aggregation consistency fixed**: `QuantumFieldTheory.lean` now includes `QFT/Smatrix`; `QuantumInformation.lean` imports `Channels`.
- **Non-Papers `True` placeholders removed**: all structural `True` placeholders and vacuous `∃ ..., True` patterns removed from non-Papers modules.
- **Historical local guards**: this period briefly used local scripts and a
  temporary automation experiment. Those files are no longer part of the
  current design; use the documented `lake build` commands and
  `scripts/audit_physicslogic.sh` instead.
- **Papers aggregator added**: new `PhysicsLogic.Papers` aggregator target for
  full papers build.

Current build status:
- `lake build PhysicsLogic` passes.
- `lake build PhysicsLogic.Papers` passes.

The sections below are retained as historical audit notes from earlier phases.

## Update (2026-04-25)

Physics-first rewrite infrastructure is underway:

- Added `Philosophy` as the new paradigm-first architecture spine:
  paradigm context -> technical framework -> detailed claim -> argument or
  imported mathematical derivation.
- Added `PaperLogic` for paper/source/claim/support/dependency/bridge/conflict
  metadata. This is now understood as legacy-named source/benchmark tracing,
  not the conceptual spine of the library.
- The temporary `Provenance` compatibility facade has been retired. Current
  policy is to import `Philosophy` for architecture IDs and `PaperLogic`
  directly for source/benchmark metadata.
- Added `MathSupport` for imported or deferred spectral, trace, torus, and
  group-theoretic support.
- Added classical gauge-theory interfaces for gauge groups, bundles, flat
  connections, holonomies, and boundary conditions.
- Added `QFT/GaugeTheory` interfaces for Yang-Mills data, global forms, torus
  sector families, vector-like positivity, instanton sectors, and theta vacua.
- Extended supersymmetry with typed Witten-index and positive-energy pairing
  infrastructure.
- Updated the Witten 1982 benchmark to consume reusable gauge/SUSY library
  data instead of defining those concepts paper-locally.
- Hardened quantum state semantics with pure-state rays, explicit measurement
  schemes, and trace-functional support for pure-state density operators.
- Corrected path-integral expectation terminology: insertion integrals are
  unnormalized until divided by an explicitly nonzero partition function.
- Reworked Yang-Mills and LSZ interfaces so gauge transformations and
  Klein-Gordon operators are supplied as typed data rather than hidden
  existential witnesses.
- Replaced string stand-ins in the SUSY/Witten test lane for spin structure,
  gauge twist, trace expression, and regulator parameter with typed tags.
- Removed the last non-Papers `Classical.choose` witness discovered by the
  current guard scan.
- Hardened gauge/global-form, measurement, spectral, trace, torus, group,
  RG, LSZ, SUSY, path-integral, and renormalization records so physics-facing
  supports and treatment statuses are explicit rather than `Option ... := none`
  placeholders.
- Parameterized the Witten benchmark over source-reviewed SYM data instead of
  using `Unit` stand-ins for field configurations, spacetime, action values,
  vacua, or gauge-group data.
- Added the first Philosophy consumer in `Papers/Bell.lean` and linked it to
  PaperLogic provenance through direct canonical IDs and paper metadata.
- Strengthened misconception records from prose-only notes into categorized
  formal audit records with Lean declaration anchors and ontological-status
  shifts.
- Added missing paradigm tags for Bell measurement independence/freedom of
  choice and for Witten thermodynamic-limit, effective-description, and
  gauge-redundancy commitments.
- Continued the definition-level audit by hardening remaining weak physics
  interfaces: Wightman smearing functions now wrap Mathlib `SchwartzMap`, field
  distributions own the smearing map, and smeared operators no longer store
  their input test function; bosonic/superstring criticality is data plus
  anomaly-cancellation package rather than a hidden `Nonempty` condition;
  D-brane and superstring quantization records carry explicit criticality data;
  bootstrap global-symmetry selection rules now use representation labels and
  tensor-product compatibility; gauge global-form sector status removed the
  physics-facing `unknown` case.
- The only remaining local `Nonempty` wrappers in core modules are theorem
  boundaries for imported mathematical existence results with
  universe-polymorphic witnesses (`GNSRepresentation`,
  `DoplicherRobertsData`). Framework and benchmark code should consume the
  explicit witness structures, not the existence wrapper, whenever the witness
  carries physics content.
- `...Claim := Prop` aliases have been removed across QFT/StringTheory source
  lanes. Remaining unresolved source statements are visible as direct
  `Prop`-typed fields; those are acceptable only as explicit imported/benchmark
  claims and must be promoted to typed data/equations before they become
  reusable framework infrastructure.

Current local status:
- `lake build PhysicsLogic` passes locally as the unified root target.
- `lake build PhysicsLogic.Core` passes locally after rebuilding the stale
  `ThetaVacua` artifact.
- `lake build PhysicsLogicTest` passes as a local smoke-test target.
- Physics-facing guard scans find no executable `sorry`/`admit`, no Lean
  `axiom` declarations, no `Classical.choose`, no `True` placeholders, no
  claim-like `Bool` fields, and no `...Claim := Prop` alias layer. Remaining
  `sourceSpecified` constructors are provenance tags; remaining `Nonempty`
  mentions are either theorem-boundary existence wrappers, set-domain
  nonemptiness, or explicit nonempty-list support conditions.

Latest semantic hardening pass:
- Supergeometry now treats Grassmann variables as an algebra over `ℂ` with
  additive, multiplicative, scalar, grading, anticommutation, and nilpotence
  laws. Berezin integration now extracts a declared top coefficient and
  normalizes a chosen top monomial; it no longer incorrectly states that every
  odd element integrates to `1`.
- Fermionic thermal path-integral data now encodes anti-periodicity as
  `ψ(τ+β) = -ψ(τ)` on a typed history space, and second-class constraint
  handling as a nondegenerate Dirac-bracket condition.
- Chern-Simons/TQFT support now gives Lie groups actual group laws, gauge
  transformations an action law, finite groups a `Fintype` cardinality witness,
  group cohomology classes cocycle/equivalence data, and Chern-Simons action a
  small/large gauge-transformation shift law.
- AQFT local algebra nets now include additive/vector-space laws,
  distributivity, conjugate-linearity of adjoint, and inclusion homomorphism
  laws rather than only raw operations.
- Euclidean QFT now has a distributional/test-function OS interface for
  reflection positivity and cluster decomposition, parallel to the earlier
  pointwise boundary-value record.
- Nonperturbative path-integral packages now use equations for Gaussian
  momentum integration, explicit zero-mode collective-coordinate sums, and
  actual Lefschetz-thimble sector expansions instead of claim tags.
- TQFT bordism/manifold disjoint union now carries monoidal associativity/unit
  laws; RG relevance distinguishes engineering relevance from fixed-point
  scaling relevance.

Additional agents-chat concern pass:
- `FieldDerivatives.partialDerivative` is constrained by Mathlib `fderiv` in a
  coordinate basis direction for fields satisfying the canonical
  `AnalyticallyDifferentiableField` condition.
- Measurement probabilities are derived from effect expectations rather than
  stored as an independent table; generic measurement schemes also carry a
  total-probability functional and normalization law.
- `AntiUnitaryOp` exists and Wigner time reversal uses it.
- `UnitaryEvolution` records real-parameter unitary dynamics.
- Regularized path-integral data carries Mathlib measurable spaces, measures,
  weights, and Bochner-integral equalities.
- LSZ data distinguishes smeared Wightman/Green distributions from pointwise
  boundary-value representatives.
- Klein-Gordon data records the second-derivative d'Alembertian presentation
  and mass-term formula.
- TQFT now has a Mathlib `Functor`-backed core skeleton.
- `PoissonStructure` now includes commutative observable-algebra laws and the
  full Poisson bracket package: bilinearity, antisymmetry, Jacobi, and
  Leibniz.
- Wightman cluster decomposition is stated for smeared/distributional
  functionals rather than pointwise boundary values.
- Wightman pointwise notation now requires a
  `PointwiseBoundaryValueRepresentative` with a regularity domain and an
  explicit distributional boundary-limit law.
- `HilbertTensorProductSpace` extends the algebraic tensor-product bridge with
  a complete Hilbert carrier and dense algebraic range, so new quantum code can
  require the completed tensor-product interface rather than only bilinearity.
- `CliffordCoordinatePresentation` ties finite gamma-matrix conventions to a
  Mathlib-backed `CliffordModule`; the old gamma record is a forgetful view.
- `LorentzMatrixCoordinatePresentation` and
  `PoincareMatrixCoordinatePresentation` tie finite matrix generators to the
  semantic Mathlib-backed Lie-algebra models.
- Local Lorentz/Poincare Lie-algebra records require antisymmetry and Jacobi
  identities for their structure constants.
- Lake dependencies are pinned to manifest commits rather than moving branches.
- Zero-reference active assumptions were removed from the registry/report.
- Blanket unused-variable linter suppressions were removed; the remaining
  unused-variable findings are visible cleanup warnings.
- The fresh Claude audit items are dispositioned: root build coverage is
  unified, the old `Provenance` alias hop is retired, local Lean smoke tests
  exist, documentation precedence is explicit, the universe policy and
  concrete-instance validation program are in `docs/indexes/`, and known
  mathematics-facing assumptions are classified as mathematical support/debt.

## Update (2026-02-28)

Phase C hardening started:

- Added strict non-Papers aggregator target: `PhysicsLogic.Core`.
- Kept `PhysicsLogic.lean` as compatibility umbrella (`PhysicsLogic.Core` + `Papers.AMPS`).
- Build coverage was expanded to `PhysicsLogic.Core`, `PhysicsLogic.Papers`, and compatibility `PhysicsLogic`.
- Historical local guard scripts checked structural signature patterns
  (`: True`, `→ True`) in non-Papers modules and non-Papers `sorry`
  regressions. These scripts are no longer current repo infrastructure.
- Added the historical master assumptions file `PhysicsLogic/Assumptions.lean`
  with stable support labels and a central registry.  The old generic
  proof-token wrapper has since been retired from the active interface; current
  work uses direct hypotheses, law-bearing fields, `SourceClaimFor`, support
  ledgers, and classified replacement targets.
- Historical assumption-registry guard ensured assumption labels were defined
  and registered; current checks should be run with documented local commands
  unless scripts are deliberately restored.
- Began rollout in core modules (`GeneralRelativity`, `QuantumInformation`, `QFT/Euclidean`, `QFT/RG`) by replacing implicit theorem placeholders with explicit labeled physical assumptions.

This separates core framework stability from papers churn while preserving backwards compatibility for existing import paths.

---

## Current Status

### Full codebase audit: COMPLETE

**Phase 1 — Axiom elimination (0 axioms across entire codebase)**

All ~273 axioms eliminated across ~40 files in the QFT/ directory. Every submodule builds cleanly.

| Submodule | Axioms Eliminated | Files | Status |
|-----------|------------------|-------|--------|
| PathIntegral/ | 65 | 8 | Done |
| Euclidean/ | 7 | 4 | Done |
| AQFT/ | 29 | 4 | Done |
| RG/ | 6 | 4 | Done |
| BV/ | 8 | 2 | Done |
| Smatrix/ | 35 | 4 | Done |
| TQFT/ | 17 | 5 | Done |
| CFT/Basic.lean | 18 | 1 | Done |
| CFT/Bootstrap/ | 46 | 3 | Done |
| CFT/TwoDimensional/ | 42 | 5 | Done |

Zero axioms across the entire PhysicsLogic directory, including all non-QFT modules.

**Phase 2 — Soundness audit (all files outside Papers/)**

Comprehensive audit of every definition, structure, axiom, and theorem statement for logical soundness. Categories of issues found and fixed:

#### Wightman & Euclidean QFT (most critical fixes)
- **W1 RelativisticCovariance**: removed spurious `∃ U` (unused existential made it trivially satisfiable)
- **W3 Locality**: added `domain : Set H` for unbounded field operators
- **W4 VacuumPropertiesAxiom**: fixed `∀ U` (all unitaries) → Poincaré representation `poincareUnitary`; added vacuum uniqueness; fixed `∀ phi` → `∃ phi` for cyclicity
- **ClusterDecomposition**: replaced `∃ combined` (trivially satisfiable) with actual (n+m)-point function
- **Haag's theorem**: was literally `¬∃ U, True = False`; restructured to proper no-go theorem
- **Spin-statistics**: was vacuous (no QFT parameter); now references WightmanQFT structure
- **PCT theorem**: added complex conjugation and point reversal
- **OS reflection positivity**: generalized from 2-point to arbitrary n-point configurations
- **AnalyticWightmanFunction**: replaced bare `Prop` with forward tube definition and boundary values
- **SchwingerFunctions.QFT**: removed vacuous `euclidean_invariant : Prop` and `reflection_positive : Prop`

#### RG, BV, Path Integral
- **PolchinskiFlow**: `satisfies_equation : Prop` → `cutoff_consistent : ∀ t, (actions t).cutoff.Λ = t`
- **WetterichFlow**: `satisfies_equation : Prop` → `regulator_ir_vanish : ∀ (p : ℝ), regulator 0 p = 0`
- **LPA/LPAprime**: removed bare `flow_equation : Prop`
- **CallanSymanzikData/CSOperatorMixing**: removed bare `Prop` fields (CS equation requires functional form)
- **RegularizedMeasure**: removed bare `measure_exists : Prop`
- **BV GaugeFixingFermion**: `field_dependent : True` → actual dependence condition on fields
- **BRSTFromBV**: removed bare `linear_in_antifields : Prop` and `field_independent_structure : Prop`
- **Instanton**: removed bare `is_critical : Prop` (requires functional derivatives to state)
- **EffectiveAction**: removed `onePIFromPathIntegral` (had computational `sorry` in `eval`)

#### Kontsevich-Segal, Quantum Information, Symmetries
- **KS_StateSpace**: `complete : Prop` → actual Cauchy completeness in seminorm topology; removed `locally_convex : Prop` (automatic); removed 3 `True` fields (`tensor_assoc`, `dual_dual`, `symmetric`)
- **Entanglement**: renamed misleading `product_separable`; removed `bound_entanglement_exists` (false for 2×2 systems per Horodecki 1996); dissolved `QubitEntanglementTheory` into standalone theorem
- **Lorentz**: fixed computational `sorry` in `lorentzInverse.matrix` with actual formula `η Λᵀ η`

#### Files verified sound (no changes needed)
SpaceTime/, QFT/AQFT/, QFT/CFT/, QFT/TQFT/, QFT/Smatrix/, GeneralRelativity/, ClassicalFieldTheory/, ClassicalMechanics/, FluidMechanics/, Quantum/, Symmetries/ (except Lorentz inverse fix)

**Build status**:
`lake build PhysicsLogic` and `lake build PhysicsLogicTest` pass locally.
Remaining warnings are unused-variable warnings in older CFT/lattice surfaces;
the current Lean guard scan finds no `sorry` placeholders under
`PhysicsLogic/`.

Recent focused verification also passed:
`lake build PhysicsLogic.Units PhysicsLogic.QFT.PathIntegral PhysicsLogic.ClassicalMechanics PhysicsLogic.QFT.GaugeTheory PhysicsLogic.QFT.Supersymmetry PhysicsLogic.PaperLogic PhysicsLogic.Papers.WittenConstraints`.

---

## Remaining Issues

### Issue 1: Agents-chat structural concerns, current state
The latest hardening pass addressed the highest-risk design criticisms:

- `PureStateRay` is now a quotient by unit complex phase, not a user-supplied
  equivalence predicate.
- Measurement probabilities are now tied to outcome effects by expectation
  values; finite schemes require effect completeness, observable/effect
  resolution, and normalization.
- Unbounded observables have an explicit domain-aware interface.
- `Z2GradedStateSpace` is now a graded quantum state space with parity operator,
  sector eigenspaces, and decomposition; SUSY supercharges anticommute with
  parity and exchange sectors.
- The Witten benchmark no longer includes a two-state toy or built-in index
  value; it requires source-reviewed regulated-system input.
- The compactification regulator bridge and LSZ Klein-Gordon operator were
  strengthened from loose propositions/nonzero operators into typed structures.
- Catalog framework/paradigm IDs now use Philosophy-owned canonical
  constructors, with `PaperLogic` aliases for provenance compatibility.
- Claim/bridge/conflict/misconception anchors now use proof-carrying
  `LeanAnchor`s instead of strings or anonymous `Lean.Name` placeholders; paper
  files can use `#check_physics_anchor` when the target declaration is imported.
- Assumptions are now classified by kind and proof priority, so mathematical
  debt is no longer indistinguishable from irreducible physics input.
- `MathSupport` spectral/trace records now carry mathematical propositions
  rather than support IDs masquerading as spectral or trace-class facts.
- Yang-Mills data now includes curvature, curvature-quadratic density,
  integration/evaluation, and an action formula tying the action to the
  curvature-squared presentation.
- Audit classifiers and local Lean examples now require positive proof or
  instance evidence, not only absence of forbidden patterns.
- Tensor-product spaces now factor their elementary tensor through Mathlib's
  algebraic tensor product, require the elementary-tensor inner-product law,
  and the qubit tensor product proves both conditions.
- The quantum inner-product convention is documented explicitly.
- Spinor infrastructure now has a Mathlib-backed `CliffordModule` interface
  with gamma-square and gamma-anticommutator theorems proved from Mathlib
  `CliffordAlgebra`.
- Symmetry Lie algebras now have Mathlib-backed Lorentz/Poincare interfaces;
  old matrix records are compatibility presentations.
- `ConnectionTheory` now requires Christoffel symbols to be the
  metric-derived Levi-Civita formula and ties scalar covariant derivatives to
  coordinate partial derivatives.
- Paper benchmark metadata now targets Philosophy-owned
  paradigm/framework/claim IDs directly instead of a separate source-link stack.
- Classical mechanics interfaces now tie actions and derivatives to actual
  interval integrals/Frechet derivatives; integrability, KAM nondegeneracy,
  recurrence, perturbation theory, and Hamilton-Jacobi action variables no
  longer use tautological existential shells.
- Noether/symmetry data now uses one-parameter symmetry families, derivative
  infinitesimal generators, transformed trajectories, and named Noether
  charges under explicit action-invariance hypotheses.
- Classical field-theory Noether data now requires a variational-symmetry
  predicate for current conservation and names time/spatial translations
  instead of existential placeholders.
- Field redefinitions now insert the bosonic Jacobian or fermionic Berezinian
  into the transformed measure; unit-Jacobian path-integral invariance is
  stated only under an explicit unit-weight hypothesis.
- Gauge global forms now carry typed simply connected cover and quotient-center
  data with homomorphism laws and kernel/quotient support.
- Vector-like gauge theory now carries actual gauge actions, action laws,
  nondegenerate conjugate pairings, and pairing gauge invariance.
- `Units.Basic` now has a typed `PhysicalDimension`/`Quantity dimension`
  substrate for future dimensional soundness; legacy `Dimful` aliases remain
  compatibility debt.
- Standalone positive-rigor checklist records were retired; proof and instance
  standards now live in Lean declarations, examples, and audits.
- Chern-Simons computability and MTC SU(2)_k rank data now name the selected
  algorithm/category instead of using unconstrained existential witnesses.
- Haag-Ruelle/LSZ agreement now compares explicit amplitude functions at the
  selected momenta.
- `docs/indexes/agents-chat-resolution.md` is the status ledger for the full
  Claude-agent critique; every numbered Claude issue is now either fixed in
  Lean, answered by an explicit architecture policy, or tracked as named
  compatibility/maturity debt.

Open follow-up:

- Use `#check_physics_anchor` systematically as more paper benchmarks import
  the declarations their metadata references.
- Build real spectral-measure/POVM infrastructure for continuous measurement
  schemes.
- Import or formalize spectral theorem and functional-calculus support for the
  dense, self-adjoint unbounded-observable interface.
- Instantiate the Witten benchmark with the actual `T^3` twisted-sector
  calculation after source review.
- The old `PhysicsLogic.Provenance` alias hop is gone. Use `Philosophy` for
  architecture IDs and `PaperLogic` for current source/benchmark metadata.
- Instantiate `HilbertTensorProductSpace` and
  `PointwiseBoundaryValueRepresentative` in canonical benchmark examples so
  the hardened tensor and Wightman interfaces are exercised concretely.
- Replace routine mathematical support/debt boundaries, starting with
  Lorentz/Poincare group laws and finite-dimensional quantum-information
  theorems, by proofs or Mathlib imports.
- Migrate old `Dimful` aliases to `Quantity dimension` opportunistically so
  dimensional incompatibilities become type errors.
- Add concrete global-form instances where the quotient-center kernel relation
  is proved rather than support-tracked.
- Keep hardening Witten-index infrastructure around the actual physics logic:
  supercharge anticommutators must be operator anticommutators, positive-energy
  pairings must be bijective/involutive on the paired sector, and trace
  formulas must evaluate to the index value rather than remain free claim
  propositions.
- Preserve the renormalization convention now encoded in Lean:
  counterterms are terms in the bare Lagrangian/action presentation. Future
  extensions should relate physical couplings/operators to bare
  parameters/insertions by explicit maps or relations, not by prose labels.
- When adding gauge observables, instanton sectors, theta vacua, or compact
  SUSY boundary conditions, use the current soundness pattern: invariance and
  periodicity must be equations over the relevant evaluation maps, and
  representative predicates must be tied back to representative configurations.

### Issue 2: Paper-testbed incompleteness
`PhysicsLogic.Papers` now builds without `sorry` placeholders in Coleman2D and
cTheorem. The remaining problem is semantic coverage: paper benchmarks still
need fuller source-faithful translations of the logical content, hidden
assumptions, and argument structure.

### Issue 3: Source-depth review
Many string-theory and QFT modules now expose assumption-backed packages, but
their source coverage is uneven. The next development cycle should promote
high-value benchmark concepts from paper-local sketches into reusable framework
modules only after checking the source `.tex`, PDF, or notes.

### Issue 4: Framework integration
The new `PaperLogic`, `MathSupport`, gauge, SUSY, renormalization, measurement,
and path-integral interfaces should become the default style for new work.
Older modules that already compile should be migrated opportunistically when a
paper test needs them, not churned for cosmetic uniformity.

### Issue 5: Deep mathematical imports
Some propositions deliberately stand for imported mathematical facts or
physics-literature assumptions. If Mathlib or a specialist formalization later
contains the relevant theorem, keep the physics-facing statement stable and
replace only the support proof/source.

---

## Design Principles

**Every module should follow the Wightman pattern:**

| Aspect | Wightman (Good) | Old AQFT (Bad, now fixed) |
|--------|----------------|--------------------------|
| Lean axioms | 0 | 29+ → 0 |
| Physical assumptions | Structure fields | Hidden in global axioms |
| Spacelike separation | Minkowski computation | `True` placeholder |
| Poincaré group | Imports from Symmetries | `Unit` type |
| Reader sees assumptions? | Yes | No |

**Soundness checklist for new definitions:**
- No `True` placeholders in structure fields (use meaningful conditions or omit with comment)
- No bare `Prop` fields carrying zero information
- No trivially satisfiable `∃ x, ...` patterns (existential must be constrained)
- No `sorry` placeholders; unfinished benchmark content should be represented
  as explicit assumptions, support records, or tracked coverage gaps
- No `axiom` declarations
- No smuggled assumptions in bundled structures
- No claim-like `Bool` fields; unresolved physics content is `Prop`-typed and
  support-tracked
- No string or scalar stand-ins for states, operators, actions, fields, gauges,
  observables, or regulators
