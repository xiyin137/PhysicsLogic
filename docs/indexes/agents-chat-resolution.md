# Agents Chat Resolution Ledger

This ledger records the disposition of the Claude-agent audit that originally
lived in `agents_chat.md` and is now archived locally as
`agents_chat_archive_2026-04-26.md`. The fresh `agents_chat.md` file is the
concise active coordination line. This ledger is intentionally operational:
each critique is either hardened in Lean, answered by an explicit
compatibility/maturity boundary, or converted into a tracked development
obligation.  The point is that no Claude item should remain an implicit
problem.

## Fresh Claude Audit Disposition: 2026-04-25

| Fresh audit item | Disposition |
| --- | --- |
| Core build failed on stale `ThetaVacua.olean` artifact | Resolved by local rebuild: `lake build PhysicsLogic.Core` succeeds. This was an incremental artifact, not a source-level dependency error. |
| Four paper-file `sorry` lines in Coleman/c-theorem benchmarks | Resolved in Lean. `Coleman2D.lean` now makes the unbounded massless-fluctuation input explicit, and `cTheorem.lean` proves the monotonicity step from Mathlib's derivative monotonicity theorem with explicit continuity/differentiability hypotheses on the RG path. |
| Build graph let `Papers`/`StringTheory` pass independently of `Core` | Resolved at the root target. `PhysicsLogic.lean` now imports `Philosophy`, `MathSupport`, `Core`, `Papers`, and `StringTheory`, so `lake build PhysicsLogic` is the unified local health check. |
| Triple-indirection in Philosophy/PaperLogic/Provenance IDs | Resolved in Lean. The `PhysicsLogic.Provenance` alias facade was retired; architecture code imports `PhysicsLogic.Philosophy`, and source/benchmark metadata imports `PhysicsLogic.PaperLogic` directly. |
| Universe spaghetti | Addressed by policy and backlog. `docs/indexes/universe-policy.md` defines default universe expectations and flags files with more than four explicit universes for simplification when touched. |
| Blueprint size/drift | Addressed by adding a concise stable spec. `blueprint.md` remains the comprehensive design log requested by the user; `docs/indexes/architecture-spec.md` is the short contributor entry point. |
| QFT UV-complete versus EFT versus Wilsonian distinction was prose-only | Resolved in Lean. `PhysicsLogic.QFT.Frameworks` now exposes `UVCompletionStatus`, `QFTFramework`, nonperturbative/perturbative predicates, mode agreement, and validity-regime agreement. UV-complete local QFTs, derivative EFTs, Wilsonian effective actions, and QCD sectors now have `toQFTFramework` views and smoke tests in `PhysicsLogicTest`. |
| OS reconstruction used generic physics assumption wrapper | Resolved locally. `QFT.Euclidean.WickRotation` now keeps the reconstruction conclusion as a typed predicate rather than an assumption-discharge export. |
| AQFT axioms retained four old `net.mul` projection sites | Resolved locally. `QFT.AQFT.Axioms` now states locality using Mathlib multiplication notation on local C*-algebra carriers. |
| Notes-policy count was stale | Refreshed to the current local audit budget of 129 default `notes : String := ""` fields and 201 total notes declarations/assignments under `PhysicsLogic/` on 2026-04-26. The per-site semantic migration remains open. |
| SUSY-QM example header made zero-supercharge smoke path look primary | Resolved locally. The module header now distinguishes the retained zero-smoke example from the substantive paired-spectrum validation model. |
| No Lean test infrastructure | Resolved without CI. `PhysicsLogicTest` is a local Lean test library, with `PhysicsLogicTest.lean` checking audit-sensitive assumption classifications, the math/physics assumption-wrapper split, concrete validation examples, and benchmark theorem availability. |
| Contributor documentation drift | Addressed by precedence. `AGENTS.md` is now marked canonical; `agent.md` and `.claude/CLAUDE.md` defer to it. |
| Mathematical facts were still mixed into `PhysicsAssumption` | Addressed in Lean classification and proof-carrying math support. `MathSupportAssumption` is the distinct imported/deferred-mathematics token, and known mathematics-facing ids classify as `mathematicalDebt` or `importedMathematics`. |
| Major structures still need canonical concrete examples | Initial Lean validation examples added. `PhysicsLogic.Examples.WightmanZero` instantiates `WightmanFunctionTheory`; `Examples.SchwarzschildBlackHole` instantiates `BlackHole` from `SchwarzschildTheory`; `Examples.SUSYQuantumMechanics` instantiates `Z2GradedStateSpace`, `SUSYQuantumMechanics`, and `WittenIndexData`. Full free Klein-Gordon and source-faithful Witten `T^3` examples remain later content work. |

## Semantic Hardening Follow-Up: 2026-04-25

The latest audit pass addressed additional placeholder-shaped definitions that
were not part of the original nine-item closure list:

- `MinimalityStatus.unknown` is now `notAssessed`, separating record maturity
  from a physics claim about minimality.
- Euclidean spectral decompositions now use `ContinuumMassGapStatus` with
  positive `ContinuumMassGapData`, so `none` no longer conflates "not assessed"
  with "gapless."
- Source-specific constructors in physics-facing enums were renamed to
  `paperDefined`/`sourceSupplied` where appropriate; the metadata-only
  `ValidityRegimeKind.sourceSpecified` remains.
- `SupersymmetryAlgebraData` ties `numberOfSupercharges` to the length of the
  supplied supercharge list.
- Vector-like gauge theories now require a chosen group-law-preserving
  compatibility witness between fermion gauge carriers and the Yang-Mills gauge
  group.
- Conformal relatedness now includes positivity of the Weyl factor.
- G-crossed defect data now assigns each displayed defect a fixed nontrivial
  group sector, rather than existentially choosing a sector per braiding event.
- CFT correlator/block data now ties two-, three-, and four-point forms to
  operator-dependent coefficient functions and requires block expansions to
  evaluate the actual four-point correlator.
- Wightman smeared fields and locality domains now require dense, complex-linear
  domains in addition to nonemptiness.
- `PointwiseBoundaryValueRepresentative` is now indexed by the same Wightman
  distribution whose pointwise notation it justifies; it no longer asks for a
  limit law against an arbitrary unrelated distribution.
- LOCC preservation of separability, LOCC monotonicity, and
  `E_D <= E_F` are structural laws of `LOCCTheory`/`EntanglementTheory`, not
  assumptions in the registry.

## Positive Validation Examples Added: 2026-04-25

Claude's concrete-instance criticism is now addressed at the Lean API level by
non-paper-organized validation modules:

- `PhysicsLogic.Examples.WightmanZero`: zero Schwartz function, zero smeared
  field operator, zero field distribution, zero Wightman distribution, and a
  `WightmanFunctionTheory` whose boundary-value representative is tied to that
  distribution.
- `PhysicsLogic.Examples.SUSYQuantumMechanics`: finite two-mode fermionic Fock
  grading, the older zero-supercharge smoke path, and a finite paired-spectrum
  model with a nonzero odd supercharge, Hamiltonian computed from `{Q,Q}`, an
  unpaired bosonic zero mode, and Witten-index data computed from zero-mode
  imbalance.
- `PhysicsLogic.Examples.SchwarzschildBlackHole`: wrapper showing that a
  `SchwarzschildTheory` with positive mass supplies a `BlackHole` via the zero
  stress tensor and the theory's vacuum Einstein-equation proof.
- `PhysicsLogicTest.lean`: local tests assert these examples plus the
  assumption/source-claim support boundaries.  This remains a local
  Lean target only; no CI is introduced.

## Resolved In Lean

| Audit concern | Resolution |
| --- | --- |
| `PureStateRay` was an arbitrary user predicate | `PhysicsLogic.Quantum.PureStateRay` is now a quotient of normalized vectors by unit complex phase. |
| Measurement probabilities were free tables | `MeasurementProbabilityRule` and `FiniteMeasurementScheme` derive probabilities from outcome effects and expectation values; the general `MeasurementScheme` now also carries a total-probability functional and normalization law. |
| Unbounded observables lacked domains | `UnboundedObservable` carries a dense domain, domain-aware linearity/symmetry, adjoint-domain graph characterization, and self-adjoint domain/action equality. |
| Tensor product was only bilinear | `TensorProductSpace` now factors its elementary tensor through Mathlib's algebraic tensor product and enforces the elementary-tensor inner-product law; the preferred `HilbertTensorProductSpace` also requires dense algebraic range in a complete Hilbert carrier. |
| Inner-product convention was undocumented | `Quantum/Basic.lean` documents Mathlib's conjugate-linear-first convention. |
| Schwartz functions were placeholder predicates | Wightman test functions use Mathlib `SchwartzMap` through `MathSupport.FoundationalImports`. |
| Actions and Lagrangian densities were independent | `ActionTheory`/path-integral data now carry integral/evaluation equalities. |
| Field derivatives could be arbitrary functions | `FieldDerivatives` now uses the canonical `AnalyticallyDifferentiableField` Mathlib condition and requires agreement with `fderiv` on that condition. |
| Poisson brackets lacked Poisson-algebra laws | `PoissonStructure` now includes commutative algebra operations, evaluation laws, bilinearity, antisymmetry, Jacobi, and Leibniz. |
| Path integrals lacked measure-theoretic content | Regularized path-integral data now includes Mathlib measurable spaces/measures and integral equalities. |
| `EFETheory` quantified over arbitrary stress tensors | `EFETheory` now has a selected stress tensor tied to the variational setup. |
| Ricci tensor/scalar were independent fields | `CurvatureTheory` stores Riemann data; Ricci and Einstein tensors are computed definitions. |
| Christoffel symbols were arbitrary tensors | `ConnectionTheory` now requires equality to `leviCivitaChristoffel` derived from the metric and coordinate partials. |
| LSZ Klein-Gordon operator accepted any nonzero operator | `KleinGordonOperatorData` exposes the box operator and mass-term formula. |
| Spinors ignored Mathlib Clifford algebra | `Symmetries/Spinors.lean` adds `CliffordModule`, whose gamma identities are proved from Mathlib `CliffordAlgebra`; `CliffordCoordinatePresentation` ties finite gamma matrices back to that module. |
| Lie algebras were only ad hoc structure constants | `Symmetries/LieAlgebras.lean` adds Mathlib-backed Lorentz/Poincare Lie-algebra models plus matrix coordinate presentations that map into the semantic Lie algebras. |
| TQFT ignored Mathlib category theory | `QFT/TQFT/Axioms.lean` includes both `FunctorialTQFTCore` and the preferred `SymmetricMonoidalTQFTCore` over Mathlib symmetric monoidal categories with a strong monoidal functor. |
| Wightman objects were treated pointwise | The primary Wightman object is now a continuous multilinear functional on Mathlib Schwartz profiles; cluster decomposition is stated for smeared distributions. `PointwiseBoundaryValueRepresentative` makes point notation depend on a regularity domain and a distributional boundary-limit law. |
| PaperLogic could look like the architecture layer | `PaperLogic` now aliases Philosophy-owned claim/framework/paradigm/bridge IDs; the `Provenance` facade and separate source-link stack were retired, so paper metadata targets the Philosophy spine directly. |
| `Lean.Name` anchors were unchecked labels | Claim, bridge, conflict, and misconception anchors now use proof-carrying `LeanAnchor`s, and `#check_physics_anchor` provides environment-resolution checks where the declaration is imported. |
| Positive rigor gates used Boolean checklist fields | The unused standalone gate metadata layer was retired. Positive standards now live in Lean declarations, example witnesses, and audit classifiers rather than a checklist record. |
| Finite classical phase spaces hid coordinate instances | `ConfigurationSpace`, `PhaseSpace`, and `StateSpace` are transparent abbreviations over finite real coordinate spaces, so calculus/metric/vector-space instances are available where the interface claims to use them. |
| Lagrangian action and partial derivatives were arbitrary functions | `LagrangianSystem` now requires `L = T - V`, action as the interval integral of `L(q,qdot,t)`, and coordinate/velocity partials as Frechet derivatives in coordinate basis directions. |
| Hamiltonian partial derivatives were arbitrary functions | `HamiltonianSystem` now ties `partialH_q` and `partialH_p` to Frechet derivatives in coordinate and momentum basis directions. |
| Integrability and KAM nondegeneracy were tautological | `isIntegrable` requires functional independence of conserved quantities, and KAM/nondegeneracy uses a substantive frequency-map injectivity condition. |
| Poincare recurrence was stated pointwise | `ChaosTheory` now states recurrence as an almost-everywhere recurrent subset of a finite-measure measure-preserving region, and Poincare sections carry section set, first return time, return map, and landing laws. |
| Perturbation theory ignored the perturbation parameter in the expansion | `canonicalPerturbationTheory` now depends on `ε`, with order-zero and first-order laws tied to the unperturbed and perturbed Hamiltonians. |
| Hamilton-Jacobi action variables were tautological | `HamiltonJacobiTheory` ties `partialS_q` to Frechet derivatives and exposes an HJ action-integral functional instead of an unconstrained existential equality. |
| Noether theorem was a vacuous constant-function existential | `SymmetryTheory` now uses one-parameter symmetries, an actual infinitesimal generator, transformed trajectories, a named Noether charge, and action-invariance hypotheses. |
| Field-theory Noether theorem applied to every transformation | `ClassicalFieldTheory.NoetherTheory` now has a variational-symmetry predicate plus named time/spatial translations, so conservation requires symmetry input rather than arbitrary transformations. |
| Field redefinitions documented a Jacobian but dropped it | Bosonic field redefinitions now carry pointwise Jacobian weights, transformed measures insert those weights, fermionic redefinitions insert the Berezinian, and unit-Jacobian invariance is stated only under a unit-weight hypothesis. |
| Gauge groups/global forms were label-driven | `GaugeGroupData` has Mathlib-backed Lie algebra and center-embedding homomorphism laws; `GaugeGlobalFormData` now has typed simply connected cover, typed quotient center, homomorphism laws, surjectivity, and kernel support. |
| Gauge observables could claim invariance without using their evaluator | `GaugeObservableData` now requires equality of evaluated observable values on gauge-equivalent configurations. |
| Classical Yang-Mills gauge equivalence was underconstrained | The classical Yang-Mills shell now requires equivalence-relation laws and includes gauge-transform orbits in the equivalence relation. |
| Vector-like fermions were just left/right labels | `FermionRepresentationPair` now carries typed gauge actions, representation action laws, a nondegenerate conjugate pairing, and gauge-invariance of that pairing. |
| Unitful quantities were all undifferentiated scalars | `Units.Basic` now includes a typed `PhysicalDimension` exponent vector and `Quantity dimension` substrate for dimension-aware new interfaces. |
| TQFT computability and SU(2)_k examples used unconstrained existentials | Chern-Simons data now names the selected WRT algorithm, and MTC data names the SU(2)_k modular category with a rank law. |
| Haag-Ruelle/LSZ agreement assumed an existential equality of two numbers | The theorem now compares explicit Haag-Ruelle and LSZ amplitude functions at the selected external momenta. |
| Berezin integration treated every odd element as normalized | `BerezinIntegral` now extracts a top coefficient and normalizes a chosen top monomial; general odd elements no longer integrate to `1` by definition. |
| Grassmann algebra lacked algebraic laws | `GrassmannAlgebra` now records additive, multiplicative, scalar, grading, anticommutation, and nilpotence laws. |
| Fermionic thermal boundary conditions were claim tags | `GrassmannPathIntegralData` now states anti-periodicity on a typed history space and models second-class constraints via a nondegenerate Dirac bracket. |
| SUSY algebra anticommutators could be arbitrary operations | `SupersymmetryAlgebraData` now states that the anticommutator is `Q1 Q2 + Q2 Q1` before imposing the closure relation. |
| Positive-energy Witten-index pairing could fail to pair bijectively | `PositiveEnergyPairingData` now preserves positive energy and is involutive on positive-energy states. |
| Witten/graded trace formulas could be arbitrary propositions | `WittenIndexData` and `GradedTraceData` now relate trace expressions, trace evaluation, and index values by equality. |
| SUSY boundary preserved-supercharge lists could be incomplete | Boundary-condition data now requires completeness of the preserved-supercharge list for the boundary action, and compactification data links boundary-manifold targets to the selected compact manifold. |
| Nonperturbative path-integral packages used claim tags | Gaussian integration, collective coordinates, Witten-index deformation invariance, and thimble handling are now equations/typed sector data. |
| Counterterms could still look external to the Lagrangian | `BareLagrangianPresentation` now requires the action to be the sum of its listed terms, so counterterms are terms in the bare Lagrangian/action. |
| Coupling/operator renormalization could float away from selected data | Coupling renormalization now holds at the selected bare parameter, and operator renormalization constructs the physical operator from the bare insertion plus mixing data. |
| Instanton and theta-vacuum predicates floated away from representatives | Instanton predicates are tied to representative configurations; theta angles carry equivalence laws and phase weights are complex values invariant under periodicity. |
| Chern-Simons support used lawless groups | `LieGroupData`, `GaugeFieldData`, `FiniteGroupData`, and `GroupCohomologyClass` now carry group/action/finiteness/cocycle laws; Chern-Simons action has a gauge-shift law. |
| AQFT local algebras were raw operations | `AlgebraNet` now uses Mathlib `CStarAlgebra` instances for each local algebra and `StarAlgHom` inclusion maps; the old ring/module/star/norm law fields are derived from Mathlib rather than reaxiomatized. |
| OS axioms remained pointwise | `FunctionalOSAxioms` now states reflection positivity and cluster behavior for smeared Schwinger distributions. |
| `...Claim := Prop` aliases obscured source assumptions | The alias layer has been removed under `PhysicsLogic/`; unresolved source-lane assumptions are direct `Prop` fields and are tracked as maturity debt. |
| Mathlib was pinned to moving branches | `lakefile.toml` and `lake-manifest.json` now use concrete revisions. |
| Unused-variable linter was broadly masked | All blanket `set_option linter.unusedVariables false` lines under `PhysicsLogic/` were removed. |
| Zero-reference assumptions polluted the registry | Zero-reference active assumptions were removed; the registry currently reports zero non-registry references missing. |
| Assumption discharge still unfolded the old abbreviation | Remaining `simpa [PhysicsAssumption]` discharge sites were replaced by direct `h.proof` use. |

## Complete Claude Issue Disposition Matrix

This table maps every numbered critique in `agents_chat.md` to a concrete
status. "Addressed with debt" means the sound interface or governing policy
exists and new code must use it, while old names or deeper mathematical
formalization remain as visible migration work.

| Claude item | Status | Disposition |
| --- | --- | --- |
| 3.1 `PureStateRay` not a quotient | Resolved in Lean | `Quantum.Basic` uses a quotient by phase equivalence. |
| 3.2 `MeasurementScheme` no Born rule | Resolved in Lean | Probabilities are derived from effects; finite schemes sum to `1`; general schemes require a total-probability normalization law. |
| 3.3 `SchwartzFunction` bare propositions | Resolved in Lean | Wightman test functions wrap Mathlib `SchwartzMap`; smoothness/decay are inherited theorems. |
| 3.4 Klein-Gordon operator arbitrary | Resolved in Lean | LSZ KG data exposes the d'Alembertian formula and mass-term equation. |
| 3.5 Yang-Mills action arbitrary | Resolved in Lean | Yang-Mills action is tied to curvature-quadratic density and gauge-equivalence invariance. |
| 3.6 Action/Lagrangian unrelated | Resolved in Lean | Classical field action carries the spacetime integral law; path-integral action presentations also expose local-action laws. |
| 3.7 `FieldDerivatives.partialDerivative` arbitrary | Resolved in Lean | Partial derivatives agree with Mathlib `fderiv` for fields satisfying the canonical `AnalyticallyDifferentiableField` condition. |
| 3.8 `PoissonStructure` no axioms | Resolved in Lean | The interface now states commutative algebra laws plus Poisson bilinearity, antisymmetry, Jacobi, and Leibniz. |
| 3.9 `Z2GradedStateSpace` set-level | Resolved in Lean | SUSY grading is over a `QuantumStateSpace` with a self-adjoint involutive parity operator and sector eigenspace laws. |
| 3.10 `SuperchargeData.odd` free proposition | Resolved in Lean | Oddness is anticommutation with parity plus sector exchange, not a user-filled flag. |
| 3.11 SUSY algebra bare proposition | Resolved in Lean | Closure is an equality of state-space endomorphisms for listed supercharges, and the anticommutator operation itself is constrained to be `Q1 Q2 + Q2 Q1`. |
| 3.12 EFE quantified over arbitrary `T` | Resolved in Lean | `EFETheory` has a selected stress tensor tied to the variational setup. |
| 3.13 MathSupport name-tags | Resolved in Lean | spectral/trace support records now carry proposition-valued mathematical content, and graded trace data ties trace expressions to index values by equality. |
| 3.14 Wightman point functions wrong level | Resolved in Lean | The primary API is smeared/distributional; pointwise notation now requires `PointwiseBoundaryValueRepresentative`, including regularity-domain data and a distributional boundary-limit law tied to the theory's own Wightman distribution. |
| 4.1 bounded-only observables | Resolved in Lean | `UnboundedObservable` has dense domain data, adjoint-domain graph semantics, and self-adjoint domain/action equality; spectral theorem infrastructure remains separate support. |
| 4.2 no quantum dynamics | Resolved in Lean | `UnitaryEvolution` and `TimeEvolution` record one-parameter unitary dynamics. |
| 4.3 no antiunitaries | Resolved in Lean | `AntiUnitaryOp` and time-reversal-facing data exist. |
| 4.4 tensor product lacks universal property | Resolved in Lean | Tensor products factor through Mathlib's algebraic tensor product; `HilbertTensorProductSpace` adds complete-Hilbert carrier semantics and dense algebraic range. Concrete canonical instances remain example work. |
| 4.5 no functorial TQFT | Resolved in Lean | `SymmetricMonoidalTQFTCore` uses Mathlib categories, `MonoidalCategory`, `SymmetricCategory`, and `Functor.Monoidal`; the older `FunctorialTQFTCore` is now explicitly weaker compatibility data. |
| 4.6 no measure-theoretic path integrals | Resolved in Lean | `MeasureTheoreticFieldMeasure` uses Mathlib measures and Bochner integrals; legacy `FieldMeasure` is only the forgetful formal integration adapter. |
| 4.7 action is not integral | Resolved in Lean | Classical and path-integral action records carry integral/evaluation laws. |
| 4.8 Ricci independent of Riemann | Resolved in Lean | Ricci, scalar curvature, and Einstein tensor are computed from Riemann and the metric. |
| 5.1 Clifford reinvention | Resolved in Lean | `CliffordModule` uses Mathlib `CliffordAlgebra`; `CliffordCoordinatePresentation` is the preferred bridge for finite gamma conventions, and the old record is only its forgetful view. |
| 5.2 Lie algebra reinvention | Resolved in Lean | Mathlib-backed Lie-algebra models exist; `LorentzMatrixCoordinatePresentation` and `PoincareMatrixCoordinatePresentation` tie matrix generators to semantic Lie algebras. |
| 5.3 Schwartz reinvention | Resolved in Lean | Wightman uses Mathlib Schwartz profiles. |
| 5.4 tensor product reinvention | Resolved in Lean | Mathlib algebraic tensor product is used, and `HilbertTensorProductSpace` records the completion-aware dense-range interface needed by physics code. |
| 5.5 derivatives reinvention | Resolved in Lean | Flat field derivatives and mechanics derivatives are tied to Mathlib `fderiv`/`deriv`. |
| 5.6 Christoffel user-supplied | Addressed with example debt | `ConnectionTheory` requires equality with metric-derived `leviCivitaChristoffel`; Schwarzschild concrete derivation is tracked as an example/benchmark obligation. |
| 5.7 no CategoryTheory | Resolved in Lean | The TQFT core now imports and uses Mathlib category, symmetric monoidal category, and strong monoidal functor APIs. |
| 5.8 no MeasureTheory | Resolved in Lean | Path-integral and action interfaces import/use Mathlib measure and integral APIs. |
| 6.1 PaperLogic/Philosophy parallel namespaces | Resolved in Lean | IDs are Philosophy-owned, `PaperLogic` aliases them for existing source/benchmark code, and the old `PhysicsLogic.Provenance` alias hop has been deleted. |
| 6.2 blueprint too long/contradictory | Addressed by design policy | The user explicitly requested a comprehensive implementation blueprint. Contradiction risk is handled by precedence notes, this disposition ledger, and the index atlas rather than by truncating the working design record during the rewrite. |
| 6.3 missing `docs/indexes` | Resolved | The promised atlas exists: `claims.md`, `papers.md`, `frameworks.md`, `paradigms.md`, `supports.md`, `bridges.md`, `conflicts.md`, `paper-coverage.md`, plus this ledger. |
| 6.4 Mathlib pinned to `master` | Resolved | Lake files pin concrete revisions. |
| 6.5 core build broken | Resolved | Local focused and broad builds pass; the fresh stale-cache report was cleared by rebuilding `PhysicsLogic.Core`. |
| 6.6 linter masking | Resolved | Blanket unused-variable linter suppressions under `PhysicsLogic/` were removed. |
| 6.7 `PhysicsAssumption` admits math facts | Addressed by assumption governance | Assumptions are proof-carrying, classified, searchable, and zero-reference active assumptions were removed; remaining abbreviation-style discharge sites were replaced by direct proof extraction. `MathSupportAssumption` separates imported/deferred mathematics from physics premises, while the registry records replacement targets and priorities. |
| 6.8 decorative imports | Addressed by import governance | Key Mathlib imports now feed real structures in Schwartz, Clifford, Lie, tensor, category, measure, and derivative APIs; remaining import hygiene is cleanup, not a blocker to the physics architecture. |
| 6.9 working tree uncommitted | Addressed by user-instruction policy | No commit was made because the user has not requested one and the worktree contains broad ongoing edits. This is an operational policy item, not an unresolved library-design flaw. |
| 6.10 contributor-doc drift | Addressed by live ledgers | `TODO`, `blueprint.md`, `agents_chat.md`, and this ledger now point to the current Claude-audit disposition. Further doc consolidation is normal maintenance. |

## Policy Dispositions

Some Claude recommendations were not implemented literally because they
conflict with the user's active direction or with repository safety rules.

- The blueprint was not cut to 1500-2000 lines because the user requested a
  comprehensive rewrite-ready design document.  The mitigation is to keep
  canonical navigation in `docs/indexes/` and to treat `blueprint.md` as a
  detailed design log until the architecture stabilizes enough for a concise
  spec extraction.
- No commit was created because commits require a direct user request in this
  workspace.  The resolution artifact is therefore this tracked ledger plus
  local build/scan evidence, not a git-history boundary.
- Paper benchmarks may import analytic or mathematical support when the proof is
  outside this repository's scope, but they must expose that support as an
  explicit hypothesis or support record. Current paper benchmark files no
  longer contain `sorry` declarations.

## Compatibility Debt

These remain in the tree for existing code, but new work should prefer the
hardened interfaces above.

| Area | Status |
| --- | --- |
| Legacy `CliffordRepresentationData` | Kept as a forgetful finite-index view; new code should build `CliffordCoordinatePresentation` over a `CliffordModule`. |
| Legacy `LorentzLieAlgebra` / `PoincareLieAlgebra` | Kept as forgetful coordinate records; new code should build `LorentzMatrixCoordinatePresentation` / `PoincareMatrixCoordinatePresentation`. |
| Legacy `Dimful` aliases | Kept so the existing broad library keeps building; new code should prefer `Quantity dimension`, and old aliases should be migrated when touched. |
| `PaperLogic` import path | Kept for existing files; new source/benchmark metadata may import `PhysicsLogic.PaperLogic` directly while architecture lives in `PhysicsLogic.Philosophy`. The former `PhysicsLogic.Provenance` compatibility facade has been retired. |

## Tracked Development Debt

| Item | Why it remains tracked |
| --- | --- |
| Continuous spectral-measure/POVM infrastructure | Needs deeper Mathlib spectral-measure integration. |
| Spectral theorem and operator calculus support | `UnboundedObservable` now has dense-domain and adjoint-graph semantics; spectral measures and functional calculus should be imported or built separately. |
| Full-strength free Klein-Gordon, infinite-dimensional SUSY oscillator, Hilbert tensor-product, and Witten `T^3` instances | Initial API validation examples now exist, and SUSY-QM now has a finite nonzero paired-spectrum model; these richer canonical examples remain content work for validating analytic and source-faithful layers. |
| Witten `T^3` twisted-boundary benchmark | The benchmark is honest input data now; the source-reviewed calculation remains to be encoded. |
| Global-form quotient kernel proofs | The kernel/quotient relation is explicit Prop/support data; concrete group instances should eventually prove it. |
| Canonical concrete examples | Initial examples cover zero Wightman theory, Schwarzschild-to-`BlackHole`, finite fermionic Fock grading, finite paired-spectrum SUSY-QM, and typed Witten-index data. The next validation targets are free Klein-Gordon Wightman theory, the true infinite-dimensional SUSY oscillator, completed Hilbert tensor products, and the Witten `T^3` twisted-sector benchmark. |
| Blueprint length | The user requested a comprehensive design document; trimming is deferred until implementation stabilizes. |

## Latest Semantic Hardening Pass

The most recent code audit addressed additional weak witnesses that were not
syntax errors but could misrepresent physics:

- Smatrix cluster decomposition now uses selected amplitudes tied to the actual
  wave packets, and LSZ reduction identifies a named S-matrix element rather
  than an existential complex number.
- AQFT local algebras are now Mathlib-backed C*-algebras; isotony inclusions,
  Poincare covariance maps, DHR endomorphisms, and modular-flow maps are typed
  as unital complex star-algebra homomorphisms where appropriate.
- Wightman smeared-field adjoints now conjugate test functions, and positivity
  uses the conjugated first smearing.
- CFT transformation and OPE interfaces now avoid existential or radius
  mistakes: SCT/Poincare covariance has selected factors with equalities, and
  2D OPE convergence is a channel predicate under a distance hypothesis.
- The SUSY-QM validation example no longer uses `True` as the positive-beta
  predicate.

Focused local builds for Smatrix, AQFT, Wightman, and the affected examples
passed after these changes.

## Latest CFT/RG Follow-Up

The current pass tightened the CFT/bootstrap/RG layer where warning-heavy
interfaces pointed to genuine semantic overreach:

- CFT OPE convergence proves a selected convergence predicate for the displayed
  insertion configuration, not just an unrelated radius existence statement.
- Ward identities are residual equations, reflection positivity is a
  radial-reflection pairing plus nonnegative norm-square law, free-scalar
  saturation is conditional on an explicit free-scalar predicate, and stress
  conservation is componentwise divergence vanishing.
- Bootstrap four-point decompositions use selected cross-ratios from the actual
  insertion points; identity/stress-tensor OPE laws require identity/stress
  role predicates, not only dimension/spin checks.
- The bootstrap conformal-block Casimir equation now applies to the selected
  universal block instead of every arbitrary function.
- RG fixed points are separated from conformal fixed points: `FixedPoint`
  is beta-function-vanishing witness data, `ScaleInvariantFixedPoint` records
  induced scale-invariance evidence, and `ConformalFixedPoint` requires an
  explicit conformal-invariance certificate.

Focused local builds passed for `PhysicsLogic.QFT.CFT.Basic`,
`PhysicsLogic.QFT.CFT`, `PhysicsLogic.QFT.CFT.Bootstrap.BootstrapEquations`,
`PhysicsLogic.QFT.CFT.Bootstrap`, and `PhysicsLogic.QFT.RG`. Broad local
verification also passed with `lake build PhysicsLogic`,
`lake build PhysicsLogicTest`, and the strict forbidden-pattern scan for
`sorry`, `axiom`, `Classical.choose`, `fun _ => True`, `:= True`, S-matrix
existential placeholder names, and unused-variable linter masks.

## Latest Renormalization/KS/Bridge Pass

This pass addressed several Claude-agent concerns that were still live after
the CFT/RG follow-up:

- `QFT.Renormalization` and `QFT.RG.GellMannLow` no longer use bare
  scheme/construction `Prop` slots. Measure construction is regulator-indexed;
  renormalization conditions relate typed kinematic, bare, and physical
  quantities; finite-part conventions are maps from regulated expressions to
  finite parts with relation laws.
- `QFT.PathIntegral.Symmetries` no longer labels vacuum-orbit degeneracy as the
  full Goldstone theorem. Gapless Goldstone conclusions now require explicit
  imported/supported technical hypotheses.
- `QFT.KontsevichSegal` now has lower-dimensional incoming/outgoing boundary
  data, certified gluing, state-level tensor vectors, and functorial laws tied
  to the assigned field-theory map.
- The former `StringTheory.SingularityCFTBridge` wrapper path was later deleted;
  singularity/CFT links now belong in the string and shared 2D-CFT substrate
  modules as formulas, typed dictionaries, or theorem-bearing structures.
- `QFT.Supersymmetry.WittenIndex` removed the explicit 14-universe wrapper and
  added equality laws tying the framework theory, compactified regulator,
  effective quantum mechanics, and support index together.

Remaining tracked debt:

- The old `StringTheory` `...Used : Prop` source-package flags have been
  migrated to `SourceClaim`, a proof-carrying source/literature input with a
  support id, source locator hook, framework/paradigm hooks, and an explicit
  proposition.  The fields are now named for the imported physics package
  itself rather than for the fact that it was "used."
- Broad builds still contain unused-variable warnings in older CFT and lattice
  files. No linter masks were added; the warnings should be treated as prompts
  to connect laws more tightly to the kinematic data they display.

Verification: focused builds for the touched targets passed, followed by
`lake build PhysicsLogic`, `lake build PhysicsLogicTest`, and the strict
forbidden-pattern scan for `sorry`, `axiom`, `Classical.choose`, `fun _ => True`,
`:= True`, linter masks, and old renormalization placeholder fields.

## Agents Chat Follow-Up: 2026-04-26

The latest `agents_chat.md` concerns have been rechecked and given concrete
dispositions:

- **Provenance aliasing**: the `PhysicsLogic.Provenance` facade has been
  retired.  Architecture code imports `PhysicsLogic.Philosophy`; source and
  benchmark metadata imports `PhysicsLogic.PaperLogic` directly.  The stale
  "new code should import Provenance" guidance was removed from the stable
  docs.
- **Claim/bridge/argument/premise ID provenance**: `ClaimId`, `BridgeId`,
  `ArgumentId`, and `PremiseId` now follow the same provenance discipline as
  paradigm/concept/framework ids.  They carry canonical lookup data plus
  `TaxonomyIdProvenance`; all known open-string constructor call sites from
  the Claude report were migrated to canonical constructors, and local tests
  assert the new audited canonical lookup behavior.
- **Math/physics assumption split**: the known mathematics-facing call sites
  from the Claude list now use `MathSupportAssumption` rather than generic
  `PhysicsAssumption`, and `AssumptionEntry.classification` names replacement
  targets for those mathematical debts or imported mathematical theorems.
- **SUSY-QM validation scope**: `Examples.SUSYQuantumMechanics` now carries a
  Lean `SUSYQMExampleAudit`.  It records both the older zero-interface smoke
  path and the newer finite paired-spectrum validation model, which has a
  nonzero odd supercharge, computed anticommutator Hamiltonian, and computed
  Witten index.  The paired-spectrum audit entries are now tied to soundness
  theorems proving the nonzero supercharge witness, `{Q,Q}=H`, and the
  nonzero computed Witten index. The remaining missing capability is the true
  infinite-dimensional oscillator.
- **`notes : String` prose-as-data**: `docs/indexes/notes-policy.md` now states
  that notes are commentary only, not formal semantics.  When a note carries
  physics content, the migration rule is to add typed fields, support ids,
  anchors, paradigm/framework ids, or explicit `Prop` laws.
- **StringTheory source-package flags**: `...Used : Prop` fields under
  `PhysicsLogic/StringTheory` have been replaced by `SourceClaim` fields.  This
  preserves explicit imported/source propositions while making support metadata
  queryable and preventing anonymous source flags from passing as architecture.
  Cross-lane bridge files now use `SourceClaimAlignment` when the same source
  input appears in both string and QFT lanes, so the bridge relates support ids
  and logical content rather than raw record equality.
- **Contributor doc drift**: `agent.md` and `.claude/claude.md` are now pointer
  files deferring to `AGENTS.md` plus the docs/indexes atlas.
- **Canonical examples**: free Klein-Gordon, Schwarzschild-from-explicit-metric,
  and the infinite-dimensional SUSY oscillator remain real content work, not
  paper organization.  The finite paired-spectrum SUSY-QM example now validates
  the nonzero-supercharge/computed-index interface, but it is not a substitute
  for the canonical oscillator.
- **Paper theorem surfaces**: the generic paper-file manifest layer was retired.
  WittenConstraints, cTheorem, and WeinbergWitten expose direct
  claim headers, bridge headers where needed, theorem-name lists, support
  ledgers, and reader-reconstruction tests.  The reusable massless-particle,
  tensor-rotation, branch-setup, and forward-limit bridge interfaces formerly
  owned by `Papers.WeinbergWitten` now live in
  `QFT/Smatrix/WeinbergWitten.lean`.  `PhysicsLogicTest.lean` exercises the
  direct theorem surfaces and reconstruction ledgers.
- **Blueprint length**: the blueprint remains the comprehensive design log the
  user requested.  The stable entry point is `architecture-spec.md`; duplicate
  blueprint text should be trimmed after implementation stabilizes rather than
  during a semantic rewrite.

## Codex Follow-Up: 2026-04-26

The follow-up review of the fresh Claude report addressed the live concerns as
follows:

- **Philosophy-spine taxonomy IDs**: `ParadigmId`, `ConceptId`, `FrameworkId`,
  `ClaimId`, `BridgeId`, `ArgumentId`, and `PremiseId` now carry
  `TaxonomyIdProvenance`. Canonical constructors mark ids as canonical,
  open-string constructors mark ids as `legacyString`, and new `mkAdhoc*Id`
  constructors require a rationale/source tag to count as audited. PaperLogic
  aliases preserve this provenance instead of rebuilding ids by string value.
- **Replacement-target registry**: `AssumptionEntry.classification` now exposes
  explicit `replacementTarget := some ...` entries for the named
  math-facing debts and imported mathematics, rather than hiding them inside
  grouped conditional expressions. The scan for direct replacement targets now
  reports more than the six-entry acceptance threshold.
- **MathSupport migration check**: the specific Claude-listed math-flavored ids
  no longer have generic `PhysicsAssumption AssumptionId.*` call sites under
  `PhysicsLogic/`; they use `MathSupportAssumption` where the fact is
  mathematical support/debt.
- **Universe debt**: the reusable high-universe targets from the Claude report
  have been collapsed to the four-universe reusable-library budget:
  renormalization, classical gauge bundles/flat connections/Yang-Mills,
  QFT Yang-Mills/global forms/instantons/theta vacua/vector-like data, and
  four-dimensional `N = 1` SYM. `Papers/WittenConstraints.lean` no longer needs
  an explicit universe command after deleting its paper-local source-theory and
  regulated-system schemas; it remains a benchmark parsing file, not a pattern
  for reusable interfaces. `PhysicsLogicTest.lean` checks WittenConstraints and
  Weinberg-Witten through direct theorem-name surfaces and ledgers.
- **Misconception catalog formal payload**: misconception records still keep
  human-readable slogans for review, but every record has a
  `MisconceptionFormalization` carrying either a wrong/corrected proposition
  pair or a nonanonymous Lean anchor. The catalog now proves
  `all_correctedClaims_audited`, and `PhysicsLogicTest.lean` exercises that
  invariant.
- **Local verification**: `lake build PhysicsLogic`, `lake build
  PhysicsLogicTest`, and the strict forbidden-pattern scans passed after the
  universe-budget cleanup. The broad builds still replay the known unused
  variable warnings in older CFT/lattice files; no linter masks were added.
- **Canonical instance content**: free Klein-Gordon Wightman,
  explicit-metric Schwarzschild, and the infinite-dimensional SUSY oscillator
  remain real content work. The finite paired-spectrum SUSY-QM model is now a
  genuine positive validation of nonzero supercharge, computed Hamiltonian, and
  computed Witten index, but it is not the canonical oscillator.

## Frontier/Bridge/Standard-Model Follow-Up: 2026-04-26

The newest Claude-agent concerns in `agents_chat.md` §§19-21 have the following
additional dispositions:

- **Frontier-content forms**: `PaperLogic.Frontier` now defines typed
  `Conjecture`, `ConjecturePromotion`, `ComputedExample`, `NumericalBound`,
  `Inequality`, `SelectionRule`, `ProposedStructure`, and
  `NewConceptRegistration`. This closes the "paper content collapses into
  theorem metadata or prose" complaint at the schema level. The current
  hardened form keeps conjecture evidence proof-carrying and anchored, splits
  refutation from promotion, ties computed examples to an evaluator, derives
  selection-rule allowed/forbidden cases from one verdict, and requires
  proposed structures and new concepts to point at actual Lean definition
  anchors.
- **Wightman-AQFT bridge**: `QFT.Bridges.WightmanAQFT` now supplies a bridge
  target relating smeared Wightman fields to AQFT local C*-algebras, including
  isotony compatibility, vacuum two-point agreement, smeared spacelike
  commutation, generator membership, and AQFT covariance data.
- **Standard Model first slice**: `ParticlePhysics.StandardModel` now contains
  typed SU(3)/SU(2)/U(1) gauge-group data, one-generation left-Weyl
  hypercharges, anomaly coefficients, and checked anomaly-cancellation
  theorems. Full SM Lagrangian/gauge/BRST content remains open.
- **Paper coverage surfaces**: Coleman2D, cTheorem, and AMPS expose theorem
  carriers, claim headers, coverage ledgers, and theorem anchors directly; local
  tests assert theorem registration and reader-reconstruction status without a
  generic maturity wrapper.
- **Bare-Prop examples**: the cited examples `technicalHypotheses : Prop`,
  `su2Realization : Prop`, and generic group/gauge-property `property : Prop`
  were replaced by support ids, group laws, and proof-carrying support records.
  This is a targeted repair, not the full repo-wide Prop audit.

Verification for this follow-up used local builds only:

```text
lake build PhysicsLogic.PaperLogic.Frontier
lake build PhysicsLogic.QFT.Bridges.WightmanAQFT
lake build PhysicsLogic.ParticlePhysics.StandardModel
lake build PhysicsLogic.Papers.AMPS PhysicsLogic.Papers.Coleman2D PhysicsLogic.Papers.cTheorem
lake build PhysicsLogicTest
```

## Source-Claim/Philosophy/SM Follow-Up: 2026-04-26

The latest `agents_chat.md` concerns are now reflected in code and tests:

- **StringTheory anonymous Prop fields**: exact source-facing fields matching
  `fieldName : Prop` in `PhysicsLogic/StringTheory/*.lean` were migrated to
  `SourceClaim`. The corresponding scan now has zero matches. This makes the
  source inputs proof-carrying and support-queryable rather than anonymous
  flags.
- **Generative philosophy relations**:
  `PhysicsLogic.Philosophy.Relations` now provides theorem-bearing relations
  for operational equivalence, gauge orbits/physical-state quotients,
  low-energy effective descriptions, locality, RG flow, and continuum limits.
- **Derivation status**: `FormalClaim` now carries
  `ClaimJustificationKind`; assumption pass-throughs are kept as explicit
  `def *_via_assumption` definitions or proof-carrying support/source tokens,
  not theorem-shaped exports. The large rename of old discharge theorem names
  remains migration work.
- **Standard Model technical layer**: `ParticlePhysics.StandardModel` now has
  bare-term kinds, counterterm-as-term theorems, gauge action/quotient hooks,
  BRST decomposition, regularized path-integral data, and physical
  coupling/operator definitions.
- **Local validation**: `lake build PhysicsLogic.StringTheory`,
  `lake build PhysicsLogic.ParticlePhysics.StandardModel`, and
  `lake build PhysicsLogicTest` pass locally.

## Framework/Frontier/QI Audit Follow-Up: 2026-04-26

The §29.5 and §30 residual concerns are now reflected in code and tests:

- `Philosophy.Framework` provides `TheoryView` and `FrameworkToTheory`;
  QFT framework records, derivative EFTs, Wilsonian effective actions, and QCD
  sectors expose canonical theory views.
- `ConjecturePromotion` records the proof method and preserves the original
  conjecture's claim id directly; refutations use the separate
  `ConjectureRefutation` path carrying a proof of `¬ P`.
- `ParticlePhysics.StandardModel` is no longer only a monolithic EFT
  classification: it now has typed electroweak and QCD subsectors with distinct
  UV-completion statuses and a composite-framework theorem.
- Quantum-information imported theorem handles now use
  `*_via_assumption` definitions for SSA/no-cloning/no-deleting/no-broadcasting
  assumption discharges, and no-deleting/no-broadcasting are classified as
  mathematical support rather than generic physics assumptions.
- `BlackHoleInformation` now includes Page-curve shape data rather than only
  the Page-time entropy crossing.
- The previously zero-theorem lanes now have theorem-bearing interface content:
  ClassicalMechanics, ClassicalFieldTheory, MathSupport, and Units.

Remaining tracked debt:

- The full repo-wide assumption-discharge rename is still open.
- FormalizationStack consumers beyond Bell remain paper-benchmark migration
  work and must be substantive, not placeholder stacks.
- The `notes : String` audit remains a per-site semantic migration.

Local validation:

```text
lake build PhysicsLogic
lake build PhysicsLogicTest
```

## Canonical-Claim And Discharge-Rename Follow-Up: 2026-04-26

The latest audit pass resolved another set of concrete issues from the Claude
agent report and the repo-wide placeholder scans:

- AMPS, Coleman2D, and cTheorem theorem-carrier benchmark claims now use
  canonical `CanonicalClaimId` constructors instead of audited ad-hoc ids.
  `PhysicsLogicTest.lean` checks the canonical claim ids for the AMPS firewall
  claim, Coleman's two-dimensional no-SSB theorem, and both Zamolodchikov
  c-theorem claims.
- `Papers/WittenConstraints.lean` no longer encodes source-review debt as a
  fake `manual-review-needed` page or stale page-review note.  Remaining
  source limitations stay in typed coverage.
- `PhysicsLogicTest.lean` no longer counts the zero-supercharge/trivial
  Witten-index examples as positive validation; the paired-spectrum finite
  SUSY-QM model remains the smoke-tested validation example.
- `StringTheory/HeteroticStringTheory.lean` and
  `QFT/CFT/TwoDimensional/CurrentAlgebras.lean` migrated assumption/source
  pass-through exports to `def *_via_assumption`.  Derived results in those
  files remain theorem-shaped.
- The former `StringTheory/AdS3CFTBridge.lean` wrapper path was later deleted;
  AdS3/CFT2 links now belong in the string and shared 2D-CFT substrate modules
  as formulas, typed dictionaries, or theorem-bearing structures.

Representative local validation:

```text
lake build PhysicsLogic.StringTheory.HeteroticStringTheory \
  PhysicsLogic.QFT.CFT.TwoDimensional.CurrentAlgebras
lake build PhysicsLogicTest
```

Remaining debt:

- complete the repo-wide `exact h_phys.proof` theorem-shaped pass-through
  migration;
- continue the per-site `notes : String` semantic audit;
- migrate source-facing QFT/CFT `Prop` fields to `SourceClaim` where provenance
  becomes part of the logical interface;
- build substantive FormalizationStack consumers beyond Bell.

## StringTheory Discharge And Benchmark-Stack Follow-Up: 2026-04-26

The latest pass resolves two of the largest remaining §33 concerns at code
level:

- 309 additional StringTheory pass-through declarations were migrated from
  theorem-shaped exports to `def *_via_assumption`.
- StringTheory bridge/composition call sites were updated to consume the new
  names, and the renamed declarations now have matching
  "Assumption-discharge definition" docstrings.
- The targeted scan for `theorem .*via_assumption` and `exact h_phys.proof`
  under `PhysicsLogic/StringTheory` now has zero matches.
- The later Sprint A cleanup retired the generic benchmark-stack module.
  Paper examples now keep provenance in paper records, claim headers,
  faithfulness ledgers, and reader-reconstruction gaps rather than a reusable
  stack wrapper.
- `PhysicsLogicTest.lean` checks the surviving theorem-carrier claims and
  reader-reconstruction records directly.

Local validation:

```text
lake build PhysicsLogic.StringTheory
lake build PhysicsLogic.Papers.Bell PhysicsLogic.Papers.WittenConstraints
lake build PhysicsLogicTest
```

Remaining tracked concerns:

- non-StringTheory `h_phys.proof` theorem-shaped pass-throughs;
- per-site migration of physics-bearing `notes : String` content;
- targeted audit of non-StringTheory QFT/CFT `Prop` fields;
- deeper FormalizationStack coverage for WittenConstraints, Weinberg-Witten,
  and the remaining benchmark files.

## Repo-Wide Discharge And SourceClaim Follow-Up: 2026-04-26

The next pass closes the two most concrete remaining implementation concerns:

- 149 non-StringTheory theorem-shaped assumption discharges were migrated to
  `def *_via_assumption`, with Lean call sites and assumption-registry
  `replacementTarget` anchors updated.  Stable assumption-id string values were
  preserved.
- A declaration-block scan now reports zero theorem declarations whose proof is
  merely `h_phys.proof`.
- The mixed-flux AdS3 QFT/CFT current-algebra lane now uses `SourceClaim` for
  source-facing long-string, turning-point, Bohr-Sommerfeld, RR-deformation,
  mass-shift, WZW-reduction, and two-string-bracket inputs.
- The AdS3 string/QFT bridge now relates those source inputs using
  `SourceClaimAlignment`, so the logical bridge checks support identity and
  statement equivalence rather than raw metadata equality.
- `notes-policy.md` was refreshed with current counts and the post-audit
  interpretation of the remaining 14 anonymous `field : Prop` declarations.

Local validation:

```text
lake build PhysicsLogic
lake build PhysicsLogicTest
```

Remaining tracked concerns:

- finish the per-site audit of `notes : String` fields that may still carry
  physics semantics in prose;
- deepen WittenConstraints and Weinberg-Witten with paradigm-first claim
  headers, support ledgers, bridge data, and reader-reconstruction checks;
- continue promoting benchmark-specific scaffolds into reusable canonical
  framework instances.

## Agents Chat Archive Reset: 2026-04-26

The complete historical `agents_chat.md` audit thread was archived locally as
`agents_chat_archive_2026-04-26.md`, preserving the full 11,348-line record for
future review. A fresh `agents_chat.md` now serves as the short active
communication line for Claude/Codex coordination.

The executable follow-up plan is `docs/indexes/next-stage-plan.md`. It marks
the archive/summarization issue closed and treats the remaining work as staged
development debt rather than an open-ended audit restart.

## Stage 1 Execution Start: 2026-04-26

Claude's review of `docs/indexes/next-stage-plan.md` endorsed the plan and
requested one-shot checks for the remaining closed rows before Stage 1. Those
checks now have executable coverage:

- AQFT locality axioms are guarded by an audit-script scan against old
  `net.mul` projection sites in `QFT/AQFT/Axioms.lean`.
- Black-hole thermodynamics currently exposes the numeric first-law
  RHS/residual/solved-variation substrate in
  `GeneralRelativity.BlackHoles`. A full variational first-law theorem should
  return only with modeled stationary-black-hole hypotheses, not as a detached
  Prop label.
- Goldstone-mode conclusions remain imported/supported conclusions rather than
  consequences of the broken-symmetry record alone.
- Definition-compatibility boundaries now include a nonconstant bosonic action
  witness, a Grassmann-even two-point action witness, and
  `FermionicActionBoundaryAudit` for downstream fermionic consumers.

Stage 1 originally introduced a generic reusable audit shape, but the later
Sprint A cleanup removed it as wrapper metadata. The current pattern is local
typed audit data: the integrated one-mode Wightman and SUSY-QM examples expose
their validated and missing capabilities directly.

## Paper-Logic Derivation Follow-Up: 2026-04-26

Claude's later review identified that Weinberg-Witten is only partly derived
and WittenConstraints is still an argument map. The first code response landed
two reusable derivation hooks:

- `QFT.Supersymmetry.PairedSpectrum` proves finite paired-spectrum cancellation:
  positive-energy boson/fermion multiplicities cancel in the graded trace, so
  the trace equals the zero-mode index and is beta-independent.
- `Examples.SUSYQuantumMechanics` now derives a Witten-index data object from
  that paired-spectrum theorem for the finite paired-spectrum validation model.
- `Papers.WittenConstraints` advertises those finite paired-spectrum theorem
  carriers directly through theorem names and faithfulness ledgers, so finite
  trace formulas need not be opaque support fields or paper-local input
  wrappers.
- `QFT.Smatrix.WeinbergWitten` now proves the nonzero `T^{00}`
  momentum-normalized forward-limit entry and the corresponding selected tensor
  mode nonzero lemma.

Remaining paper-logic debt:

- derive the Weinberg-Witten current branch rather than discharging
  `wwCurrentBranchHelicityBound`;
- apply the forward-limit nonzero lemma to suitable stress-branch bridges;
- after the Stage 4 SUSY oscillator lands, specialize WittenConstraints to the
  derived oscillator/index data before attempting the SU(N)-on-`T^3` holonomy
  count.
