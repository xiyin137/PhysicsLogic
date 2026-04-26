# PhysicsLogic Comprehensive Audit and Development Plan

Date: 2026-04-26 (fresh round)
Reviewer: Claude (Opus 4.7, 1M context)
Scope: complete re-audit of the current checkout against the project's stated vision, with critique and concrete staged recommendations. Supersedes the prior cumulative report.

Vision (codified by the user): *the library is for rigorous physics logical structure; mathematical proofs are optional and may be imported by paper files; physics definitions must be proper, sound, and sophisticated.*

The item-level disposition history is in [`docs/indexes/agents-chat-resolution.md`](docs/indexes/agents-chat-resolution.md). This report records the *current* state and forward path.

---

## 1. Executive Summary

PhysicsLogic has reached architectural maturity. Soundness, properness, and unification — which were the major axes of earlier critique — are met. The library now has:

- A **unified build target** that just verified green: `lake build PhysicsLogic` completed successfully at **3485 jobs** in this audit. It imports `Philosophy + MathSupport + Core + Examples + Papers + StringTheory`.
- **Zero forbidden patterns**: 0 `axiom` declarations, 0 `sorry` lines, 0 `Bool` claim fields, 0 `: True`/`:= True` placeholders, 0 `Classical.choose` from existential assumptions, 0 `linter.unusedVariables false` masks, 0 bare `exact h_phys` tautologies. (`exact h_phys.proof` occurs ~503 times — the legitimate `SupportToken.proof` field-access pattern.)
- **Two paper-tier real Lean formalizations**: Bell ([`Papers/Bell.lean`](PhysicsLogic/Papers/Bell.lean), 1177 lines, real `calc` CHSH proof, 6 `PhysicsAssumption` sites) and Weinberg-Witten ([`Papers/WeinbergWitten.lean`](PhysicsLogic/Papers/WeinbergWitten.lean), 908 lines, 23 named theorems, real `calc` chains over `inner_smul_left`/`star_rotationPhase`/`Finset.mul_sum`, 6 assumption sites). Both at ~150-200 lines per labeled assumption — paper-tier discipline.
- **Mature assumption infrastructure**: 610 generic `PhysicsAssumption` sites + 44 `MathSupportAssumption` typed sites + 7 `PhysicsAxiomatization` typed sites + **174** `SourceClaim` proof-carrying source records (a new mechanism since the prior report). The catalog in `Assumptions.lean:933` classifies known math-flavored items into `mathematicalDebt`/`importedMathematics`/`importedPhysicsTheorem` with rationales.
- **A populated index atlas**: `docs/indexes/` now has 14 files including `architecture-spec.md` (concise stable contributor entry point), `concrete-instance-program.md` (typed example roadmap with acceptance standard), `notes-policy.md`, `universe-policy.md`, plus per-axis catalogs (paradigms, frameworks, papers, supports, conflicts, bridges, claims, paper-coverage).
- **Documentation hierarchy resolved**: `AGENTS.md` is canonical (27 lines); `agent.md` and `.claude/claude.md` are pointer files deferring to it.
- **Concrete validation lane wired into the build**: `PhysicsLogic.Examples.{WightmanZero, SchwarzschildBlackHole, SUSYQuantumMechanics}` exist; `concrete-instance-program.md` documents that the current instances are smoke tests, not canonical benchmarks, and the SUSYQM file carries a typed `SUSYQMExampleAudit` witness recording exactly which capabilities are validated vs missing.

The fresh audit listed six design issues. The Codex follow-up in section 9
addresses the replacement-target, MathSupport migration, and taxonomy-id items
directly, and reduces the SUSY universe surface. The canonical-instance work
and blueprint trimming remain larger content/maintenance tasks.

| # | Issue | Severity | Estimated effort |
|---|-------|----------|------------------|
| 1 | Canonical instance content (free KG Wightman, Schwarzschild from coordinates, infinite-dimensional SUSY oscillator) | high - proof-by-construction | weeks per instance |
| 2 | Legacy universe declarations (11 files with > 4 universes; worst at 13 in `WittenConstraints.lean`) | medium - partially reduced in SUSY boundary/compactification | remaining bulk pass |
| 3 | `replacementTarget : Option Lean.Name` registry population | addressed in follow-up - 21 direct `replacementTarget := some ...` entries | monitor as registry grows |
| 4 | Continued `MathSupportAssumption` migration at listed call sites | addressed for the Claude-listed math-flavored ids | broader migration as new ids are classified |
| 5 | Blueprint at 8008 lines, still accreting (was 7758 → 7930 → 8008) | low — maintenance ergonomics | 3-5 days trim |
| 6 | Philosophy-spine soundness gap (`mkParadigmId : String → ParadigmId` accepts arbitrary strings, `canonical = none`) | addressed in follow-up with taxonomy provenance and audited ad-hoc constructors | eventual inductive refactor optional |

The library has crossed the soundness floor. The remaining work is content (real instances) and polish (legacy collapse, schema population, blueprint trim).

---

## 2. Build State (Verified This Audit)

| Target                            | Result | Jobs |
|------------------------------------|--------|------|
| `lake build PhysicsLogic`          | **green (verified now)** | 3485 |
| `lake build PhysicsLogicTest`      | green local smoke target | 2828 |
| `lake build PhysicsLogic.Core`     | green | 3116 |
| `lake build PhysicsLogic.Papers`   | green | 2917+ |
| `lake build PhysicsLogic.StringTheory` | green | 2522+ |

Last 3 lines of the unified-build output, just observed:

```
✔ [3483/3485] Built PhysicsLogic.Core (21s)
✔ [3484/3485] Built PhysicsLogic (50s)
Build completed successfully (3485 jobs).
```

[`PhysicsLogic.lean`](PhysicsLogic.lean):

```lean
import PhysicsLogic.Philosophy
import PhysicsLogic.MathSupport
import PhysicsLogic.Core
import PhysicsLogic.Examples
import PhysicsLogic.Papers
import PhysicsLogic.StringTheory
```

`lakefile.toml` declares `defaultTargets = ["PhysicsLogic"]`. Mathlib pinned to commit `276043628cd576ace3c4f19fbdc2369568517dc5`. No GitHub Actions workflow — local validation is the gate.

### Forbidden-pattern scans (strict)

| Pattern                                         | Count |
|--------------------------------------------------|-------|
| `^axiom \w` / `^[ ]+axiom \w` declarations       | 0     |
| Bare `^[ ]*sorry[ ]*$` lines                     | 0     |
| `Bool` claim fields                              | 0     |
| `: True$` / `:= True$` placeholders              | 0     |
| `Classical.choose` from existential assumptions  | 0     |
| `linter.unusedVariables false` masks              | 0     |
| Bare `exact h_phys` (the old tautology pattern)  | 0     |

All negative gates pass.

---

## 3. Codebase Metrics

| Metric                                          | Now | Earlier baseline |
|--------------------------------------------------|-----|-------------------|
| Total `.lean` files in `PhysicsLogic/`           | 257 | 254 |
| `PhysicsAssumption` invocations                  | 610 | 644 |
| `MathSupportAssumption` typed wrappers           | **44** | 7 |
| `PhysicsAxiomatization` typed wrappers           | 7   | 7 |
| `SourceClaim` proof-carrying source records      | **174** | (new) |
| `notes : String` fields                          | 140 | 139 |
| `docs/indexes/` files                             | **14** | 9 |
| Local Lean smoke-test files                       | 1 (`PhysicsLogicTest.lean`) | 1 |
| Concrete `Examples/*.lean` files                  | 3   | 3 |
| Files declaring `> 4` universes                   | 11  | 12 |
| Worst-case universe count                         | 13 (`WittenConstraints.lean`) | 14 |
| Blueprint (`blueprint.md`) lines                  | **8008** | 7758 |
| `AGENTS.md` lines (canonical)                      | 27 | 22 |

Movement since prior baseline: assumption-typing migration 6× (7→44); `SourceClaim` is wholly new at 174 sites; index atlas grew 9→14; worst-case universes improved (14→13); blueprint continues to grow (+78 lines). Generic `PhysicsAssumption` count dropped 644→610 as items migrated to the typed wrappers.

---

## 4. What's Sound and Working

The library passes the soundness floor along all major axes the earlier rounds critiqued. Each item below has corresponding code-level evidence; spot-checks were performed during this audit.

### 4.1 Quantum and field-theory foundations

- `PureStateRay` is a real `Quotient (PureState.phaseSetoid H)` in `Quantum/Basic.lean`.
- `MeasurementScheme` derives probabilities via `MeasurementProbabilityRule`/`FiniteMeasurementScheme` with normalization laws.
- `Observable` is bounded; `UnboundedObservable` carries dense domain, domain-aware linearity/symmetry, adjoint-domain graph characterization.
- `SchwartzFunction` wraps Mathlib `SchwartzMap (Fin d → ℝ) ℂ`; smoothness and rapid decay are inherited theorems via `SchwartzMap.smooth` / `SchwartzMap.decay`.
- Wightman primary object is a continuous multilinear functional on Mathlib Schwartz profiles; pointwise-evaluation is a derived `PointwiseBoundaryValueRepresentative`.
- `SmearedFieldOperator` carries `domain`, `domain_dense`, and `linear_on_domain` constraints — unbounded operators are properly typed.
- `Z2GradedStateSpace` extends `QuantumStateSpace` with self-adjoint involutive parity and sector-eigenspace laws.
- `SuperchargeData.odd` is anticommutation with parity plus sector exchange — not a free proposition.
- AQFT `AlgebraNet` records additive/vector-space laws, distributivity, adjoint conjugate-linearity, inclusion homomorphism/functoriality. AQFT GNS / Tomita-Takesaki / Doplicher-Roberts records carry algebra and action laws.

### 4.2 Classical, GR, gauge

- `LagrangianSystem`: `L = T - V`; action as interval integral; partials as Frechet derivatives.
- `HamiltonianSystem`: `partialH_q`, `partialH_p` as Frechet derivatives.
- `isIntegrable` requires functional independence of conserved quantities; Poincaré recurrence is a.e. recurrent on finite-measure measure-preserving region.
- Hamilton-Jacobi: HJ action-integral functional, not unconstrained existential.
- Noether: real one-parameter symmetries with infinitesimal generator and named Noether charge.
- `Action ↔ lagrangianDensity` enforced via `spacetimeMeasure : MeasureTheory.Measure SpaceTimePoint` and an `action_eq_lagrangian_integral` law.
- `KleinGordonOperatorData` has the d'Alembertian formula and mass-term equation.
- `YangMillsTheoryData` action tied to curvature-quadratic density and gauge-equivalence invariance.
- **`ConnectionTheory.christoffel_eq_leviCivita`** enforced as a structure law in `SpaceTime/Connections.lean:36-37`.
- `CurvatureTheory`: Ricci tensor and Einstein tensor are *computed contractions* of Riemann.
- `EFETheory` uses a *selected stress tensor* tied to the variational setup.
- `SchwarzschildTheory` carries `connection`, `curvature`, `solves_vacuum_efe`, two Killing-vector fields with timelike/spacelike-region predicates, horizon as `KillingHorizon`, and Kretschmann-scalar singularity behavior.

### 4.3 QFT/TQFT/CFT/RG

- TQFT: `FunctorialTQFTCore`, `SymmetricMonoidalTQFTCore` over Mathlib symmetric monoidal categories with strong monoidal functor.
- Chern-Simons: typed `LieGroupData`, `GaugeFieldData`, `FiniteGroupData`, `GroupCohomologyClass` with cocycle laws; CS action with gauge-shift law.
- `Haag-Ruelle` / `LSZ`: explicit amplitude functions tied to wave packets and named S-matrix elements.
- Spinors: Mathlib-backed `CliffordModule` with proved gamma identities; `CliffordCoordinatePresentation` ties finite gamma matrices to the module.
- `GrassmannPathIntegralData` with anti-periodicity; second-class constraints via Dirac bracket.
- Nonperturbative path integrals: Gaussian integration, collective coordinates, Witten-index deformation, thimble handling as equations / typed sector data.
- CFT `QFT.CFT.Basic` Ward identities are residual equations; reflection positivity uses a selected pairing; bootstrap kinematics tied to selected cross-ratios; RG separates beta/scale/conformal fixed points.

### 4.4 Paper-tier formalizations (the headline content)

**Bell** (1177 lines, 6 `PhysicsAssumption` sites). The `chsh_inequality` theorem (line 159) is a real `calc` proof using `Finset.abs_sum_le_sum_abs`, `mul_le_mul_of_nonneg_left`, `theory.dist.normalized`. The quantum `chsh_parameter = 2√2` calculation uses Mathlib's `Real.cos_pi_sub`, `Real.cos_pi_div_four`. Bell's theorem (line 266) derives a contradiction from the LHV bound and the quantum equality.

**Weinberg-Witten** (908 lines, 6 `PhysicsAssumption` sites). The five recent commits (`Refine Weinberg-Witten interfaces`, `Tighten Weinberg-Witten rotation law`, `Derive Weinberg-Witten state rotation phases`, `Use tensor eigenmodes in Weinberg-Witten stress branch`, `Add Weinberg-Witten forward-limit bridge`) document iterative tightening: 126 → 908 lines. The algebraic rotation-phase argument is fully proved in Lean (`stress_branch_matrix_element_helicity_phase` uses `inner_smul_left`, `star_rotationPhase`, `rotationPhase_add` over real `calc` chains; `stress_branch_double_helicity_weight` derives `∃ w : TensorRotationWeight, 2 * helicity = w.toReal`). Only the analytic forward-limit normalization is recorded as typed sequence data. The architectural split is exemplary.

### 4.5 Architecture and metadata

- Mathlib pinned; no CI; local-validation only via `lake build PhysicsLogic` + `lake build PhysicsLogicTest`.
- `docs/indexes/` has 14 navigation/policy files: `README`, `agents-chat-resolution`, `architecture-spec`, `bridges`, `claims`, `concrete-instance-program`, `conflicts`, `frameworks`, `notes-policy`, `paper-coverage`, `papers`, `paradigms`, `supports`, `universe-policy`.
- `Provenance` is documented as a compatibility facade; new code imports `Philosophy` for paradigm/framework IDs and `PaperLogic` directly for source/benchmark metadata.
- `MathSupportAssumption` and `PhysicsAxiomatization` typed wrappers with `discharge` lemmas and `toPhysicsAssumption` legacy bridges.
- **`SourceClaim`** ([`Assumptions.lean:99`](PhysicsLogic/Assumptions.lean#L99)): proof-carrying source mechanism with `statement : Prop`, `evidence : statement`, `id : SupportId`, `origin`, optional `source`, framework/paradigm lists, and an `origin_source_like` proof restricting origin to `{sourcePremise, physicsLiterature, technicalFramework, mathematicalSupport}`. 174 invocations across the codebase. Replaces older anonymous `...Used : Prop` flags.
- `AssumptionEntry.classification` ([`Assumptions.lean:933`](PhysicsLogic/Assumptions.lean#L933)): runtime classification of registered AssumptionIds with priorities and rationales. ~25 specific math-flavored ids covered.
- `LeanAnchor` with `#check_physics_anchor` for declaration-resolution checks.
- `agent.md` and `.claude/claude.md` reduced to pointer files deferring to `AGENTS.md`.

---

## 5. Remaining Critiques

### 5.1 Canonical-instance content (high)

The interfaces are sound. What remains unverified is whether they admit canonical-physics instances in Lean.

- `Examples/WightmanZero.lean` (91 lines) instantiates `WightmanFunctionTheory` with the *zero* distribution. Interface admits an instance; no analytic content is exercised.
- `Examples/SchwarzschildBlackHole.lean` (45 lines) coerces a passed-in `SchwarzschildTheory` to `BlackHole`. It does not derive Christoffel from the metric or Riemann from Christoffel. The structure law `ConnectionTheory.christoffel_eq_leviCivita` is properly enforced *in the interface*, but the example does not exhibit the enforcement on canonical Schwarzschild.
- `Examples/SUSYQuantumMechanics.lean`: the two-mode `Z₂` grading is real and
  proved. The file now also contains a finite paired-spectrum SUSY-QM model:
  a nonzero odd supercharge swaps one boson/fermion pair, the Hamiltonian is
  computed from the displayed anticommutator `{Q,Q}`, an unpaired bosonic
  zero mode is annihilated by the supercharge, and the Witten index is computed
  from finite-spectrum zero-mode imbalance with the positive pair cancelled.
  The typed `SUSYQMExampleAudit` still marks the infinite-dimensional harmonic
  oscillator as missing canonical content.

`docs/indexes/concrete-instance-program.md` documents the program with a typed acceptance standard:

> *An example counts only if it builds as Lean code and uses the actual framework structures. A prose note, `Unit` carrier, unconstrained support token, or pointwise fake distribution does not count.*

This is the right standard. What remains is to do the work.

### 5.2 Legacy universe declarations (medium — active drift halted)

The 14-universe regression in `QFT/Supersymmetry/WittenIndex.lean` is closed.
The Codex follow-up also collapsed `QFT/Supersymmetry/BoundaryConditions.lean`
from five explicit universes to one and
`QFT/Supersymmetry/Compactification.lean` from seven to three. Eleven files
still declare more than four universes:

| File | Universes |
|---|---|
| `Papers/WittenConstraints.lean` | 13 |
| `QFT/Supersymmetry/SYM4d.lean` | 11 |
| `QFT/GaugeTheory/VectorLike.lean` | 8 |
| `QFT/GaugeTheory/ThetaVacua.lean` | 8 |
| `ClassicalFieldTheory/YangMills.lean` | 8 |
| `QFT/Renormalization.lean` | 7 |
| `QFT/GaugeTheory/Instantons.lean` | 7 |
| `QFT/GaugeTheory/GlobalForms.lean` | 7 |
| `ClassicalFieldTheory/GaugeTheory/FlatConnections.lean` | 7 |
| `QFT/GaugeTheory/YangMills.lean` | 6 |
| `ClassicalFieldTheory/GaugeTheory/Bundles.lean` | 6 |

Distribution observed after follow-up: 28 files declare a `universe` line; of
those, 11 declare > 4 universes. Universes accumulate mechanically from
polymorphic structure fields. `docs/indexes/universe-policy.md` documents the
policy and current target list.

### 5.3 `replacementTarget : Option Lean.Name` registry (addressed; monitor)

`AssumptionClassification` has a `replacementTarget : Option Lean.Name` field
that names the Lean theorem expected to replace the assumption once derived.
The fresh audit's direct scan saw only two `replacementTarget := some _` lines
because several targets were hidden inside grouped conditionals.

Codex follow-up flattened those branches. A direct scan now sees 21 explicit
`replacementTarget := some ...` entries, including the known math-facing debts
for Bianchi/conservation, Lorentz/Poincare cancellation, conformal causal
preservation, Clifford/spinor identities, quantum operator facts, no-cloning,
quantum-information inequalities, and BV/BRST identities.

### 5.4 Continued `MathSupportAssumption` migration (medium — mechanical)

`MathSupportAssumption` typed call sites grew from 7 to 44 in the earlier pass.
The follow-up scan for the Claude-listed math-flavored ids now finds no generic
`PhysicsAssumption AssumptionId.*` call sites under `PhysicsLogic/`. Future
classified mathematical debts should use `MathSupportAssumption` immediately,
with `toPhysicsAssumption` only as a legacy adapter when a downstream API still
expects the generic token.

### 5.5 Blueprint at 8008 lines, still accreting (low — ergonomics)

| Snapshot | Lines |
|---|---|
| v3 review | 5168 |
| v5 review | 6805 |
| 04-25 prior | 7758 |
| Mid-cycle | 7930 |
| Now | **8008** |

`architecture-spec.md` is now the concise stable contributor entry per `architecture-spec.md` itself, so the blueprint can be trimmed without losing the contributor-facing function. Sections to retire are unchanged: `Historical Architecture Sketch`, most of `Detailed Redesign Reference`, older `Workstreams A-H`, older `Phase Plan`.

### 5.6 Philosophy-spine soundness gap (low — type-level taxonomy)

Addressed in the Codex follow-up. `ParadigmId`, `ConceptId`, and `FrameworkId`
now carry `TaxonomyIdProvenance`, distinguishing canonical ids,
ad-hoc-audited ids with rationale/source tag, and legacy open-string ids.
`mkCanonical*Id` produces audited canonical ids, `mkAdhoc*Id` produces audited
non-canonical ids when the rationale/source tag are nonempty, and legacy
`mk*Id : String -> *Id` constructors explicitly mark the result as
`legacyString`.

This keeps compatibility with existing source metadata while making arbitrary
strings queryable as legacy debt instead of silent peers of the canonical
taxonomy. A future inductive refactor is still possible, but the original
soundness failure is no longer present.

---

## 6. Recommendations (Phased)

### Phase 1: Immediate (Days)

#### 1.1 Bulk universe-policy pass [3-5 days]

Apply `docs/indexes/universe-policy.md` to the eleven legacy files. Worst-first: `WittenConstraints.lean` (13 → ≤ 4), `SYM4d.lean` (11 → ≤ 4), then the 8-universe trio (`VectorLike`, `ThetaVacua`, `YangMills`), then the 7-universe set.

**Acceptance**: no `.lean` file declares more than 4 universe variables.

#### 1.2 Continue `MathSupportAssumption` migration [monitor as new ids are classified]

The specific Claude-listed call sites have been migrated: a scan for generic
`PhysicsAssumption AssumptionId.*` use of the listed math-flavored ids now
returns no hits under `PhysicsLogic/`. Future work should apply the same rule
for every newly classified `mathematicalDebt` or `importedMathematics` id: use
`MathSupportAssumption` directly, and use `toPhysicsAssumption` only as a
legacy adapter where a downstream API still expects the generic token.

- `bianchiImpliesConservation` (mathematicalDebt, high)
- `lorentzGroupInvMulCancel`, `poincareGroupInvMulCancel` (mathematicalDebt, mustProve)
- `conformalPreservesNull`, `conformalPreservesCausalStructure` (mathematicalDebt, high)
- `symSpinorCliffordAlgebraRelation`, `symSpinorEvenCliffordFockRelation`, `symSpinorChiralityEigenspaceDimensions` (mathematicalDebt, high)
- `qiNoCloning` (mathematicalDebt, mustProve)
- `qiKleinInequality`, `qiArakiLieb`, `qiStrongSubadditivity` (importedMathematics, high)
- `brstExactImpliesClosed`, `bvDifferentialNilpotent`, `bvDifferentialNZero` (mathematicalDebt, high)

**Acceptance**: newly classified math-flavored ids do not introduce generic
`PhysicsAssumption AssumptionId.*` call sites.

#### 1.3 Populate `replacementTarget` for half a dozen items [addressed]

Addressed in the Codex follow-up. `AssumptionEntry.classification` now exposes
21 direct `replacementTarget := some ...` entries for the main named
math-facing debts and imported mathematical facts. Continue adding targets as
new mathematical debts are classified.

- `qiKleinInequality` → a Mathlib mean-inequality / convexity lemma.
- `lorentzGroupInvMulCancel` → `Matrix.mul_inv_cancel` (or the project's matrix-group infrastructure).
- `symSpinorCliffordAlgebraRelation` → a `Mathlib.LinearAlgebra.CliffordAlgebra.*` lemma.

**Acceptance**: ≥ 6 `replacementTarget := some _` entries in the classification
function. Current direct count: 21.

### Phase 2: Next Sprint (Weeks)

#### 2.1 Real Schwarzschild constructor [2-3 weeks]

Replace the 45-line `Examples/SchwarzschildBlackHole.lean` wrapper with a constructor that derives `SchwarzschildTheory` from explicit coordinates:

- Schwarzschild metric tensor in `(t, r, θ, φ)` defined explicitly.
- `metric_well_formed` (symmetry, non-degeneracy) **proved** from the explicit tensor — currently a `PhysicsAssumption`. This is linear algebra on a 4×4 mostly-diagonal matrix.
- `connection : ConnectionTheory metric` constructed using `leviCivitaChristoffel`. The structure law `christoffel_eq_leviCivita` is then trivially `rfl`.
- `curvature` computed from the connection (Riemann via the Christoffel commutator).
- Ricci and Einstein tensors as contractions (definitional).
- Vacuum EFE proved for `r > 2M` from the explicit Christoffel.
- Killing vectors `∂_t` and rotation generators wired to the timelike/spacelike-region predicates and horizon location.

**Acceptance**: `SchwarzschildTheory.ofMetric : ... → SchwarzschildTheory consts M hM` exists and `Examples/SchwarzschildBlackHole.lean` uses it; `metric_well_formed` is no longer a `PhysicsAssumption` for the canonical Schwarzschild case.

#### 2.2 Free Klein-Gordon Wightman instance [1-2 weeks]

Replace or supplement `Examples/WightmanZero.lean` with `Examples/KleinGordonFreeField.lean`:

- `W₂(x, y) = ∫ d^d k/(2π)^d e^{-i k·(x-y)} / (k² + m² - iε)` defined using `Mathlib.MeasureTheory.Integral.Bochner`.
- `W_n` for `n = 4` as Wick contractions of `W₂`.
- Positivity proved against compactly-supported test functions, or imported as a single named `MathSupportAssumption` (whichever is faster — the structural commitment is more important than the proof at this stage).
- Cluster decomposition for spacelike separation.
- Poincaré covariance.

**Acceptance**: a non-zero, non-trivial `WightmanFunctionTheory` instance exists, threads through `PointwiseBoundaryValueRepresentative`, and builds in the unified target.

#### 2.3 Infinite-dimensional SUSY oscillator [1 week]

The finite paired-spectrum gap is now closed in `Examples/SUSYQuantumMechanics`.
The remaining target is the actual harmonic-oscillator model:

- `TwoModeFermionFock.lean`: keep the validated `Z2GradedStateSpace` content (the substantive part of the current 259 lines).
- `SUSYHarmonicOscillator.lean`: `Q = (a + a†)/√2 · ψ + ...` on the two-mode Fock space; `H = Q·Q† + Q†·Q`; verify `[Q, H] = 0`; **compute** `Tr (-1)^F e^{-βH}` over the actual spectrum (not as a constant function).

**Acceptance**: the infinite-dimensional oscillator builds as Lean data, its
positive-energy spectrum pairs bosons and fermions, `WittenIndexNonzero` is
computed from that spectrum, and `SUSYQMExampleAudit` no longer lists
`infiniteDimensionalOscillator` as missing for the canonical oscillator file.

#### 2.4 Blueprint trim to ≤ 3000 lines [3-5 days]

Delete: `Historical Architecture Sketch` (subsumed by Implementation Blueprint), most of `Detailed Redesign Reference` (duplicates Implementation Cards), older `Workstreams A-H` (subsumed by Patch Queue), older `Phase Plan` (subsumed by Patch A-H).

Retain: Vision; the three standards (sound/sophisticated/proper); File-by-File Implementation Cards (operational spec); No-Open-Decisions Checklist; Active Audit Backlog; Patch Queue.

**Acceptance**: `wc -l blueprint.md` ≤ 3000; internal cross-references consistent; `architecture-spec.md` remains the navigation entry point.

### Phase 3: Next Quarter (Months)

#### 3.1 Tighten Philosophy-spine ID structures [1-2 weeks]

Convert `ParadigmId` (and `ConceptId`, `FrameworkId`, `BridgeId`) from `{value : String, canonical : Option ...}` to an inductive distinguishing canonical from ad-hoc cases. Audit `mkParadigmId "..."` call sites: upgrade canonical strings to `mkCanonicalParadigmId`; flag truly ad-hoc strings for taxonomic intake.

**Acceptance**: `ParadigmId` is `inductive`; ad-hoc construction requires a `SourceLocator`; new code paths use canonical constructors.

#### 3.2 Discharge math-flavored assumptions to Lean proofs [4-8 weeks]

For items with `priority = mustProve`:

- `qiNoCloning`: ~30 lines using `Mathlib.InnerProductSpace`.
- `lorentzGroupInvMulCancel`, `poincareGroupInvMulCancel`: matrix algebra; ≤ 20 lines each.

Items with `priority = high` follow once the `replacementTarget` schema is populated and Mathlib bindings are mapped. Each is hours-to-days of focused work; a multi-week pass brings the catalog toward its honest physics-input core.

**Acceptance**: `MathSupportAssumption` count drops as items derive; `mustProve` items reach 0; remaining `Assumptions.lean` registry is genuine physics input.

#### 3.3 Expand `PhysicsLogicTest` smoke target [1-2 weeks]

The local Lean test target exists. Add:

- Bell-paper metadata assertions (`example : Bell.bell_theorem_metadata.targetClaim = ...`).
- `#check_physics_anchor` checks for misconception-corrected references.
- `native_decide` checks on assumption classifications across all ~25 classified items.
- Reachability checks for the canonical instances from §§2.1-2.3.

**Acceptance**: 20+ assertions in `PhysicsLogicTest.lean`; smoke target runs as part of local-validation routine.

#### 3.4 Maintenance discipline

- After each refactor: `lake build PhysicsLogic`; rg scans for forbidden patterns; `lake build PhysicsLogicTest`.
- New files: enforce `≤ 4 universes` (universe-policy.md) at code-review.
- Update `docs/indexes/agents-chat-resolution.md` if new audit items arise.

### Phase 4: Long-term (Quarter+)

- **Functorial AdS/CFT**: use Mathlib's `Functor` + `MonoidalCategory.Braided` to express the dictionary as an equivalence of categories.
- **KMS / thermal QFT**: `KMSState β` on a C*-algebra with the modular-flow condition; tie to Tomita-Takesaki infrastructure.
- **Higher-form symmetries / anomaly inflow**: group cohomology classes; one-higher-dimension inflow.
- **Lattice gauge theory restoration**: rebuild concrete U(1)/SU(2)/SU(3) Wilson lattice content (the `deprecated/Glimm-Jaffe` deletions show what was removed earlier — restore with concrete-example focus).

These are decade-scale community items. The current architecture supports them.

---

## 7. Acceptance Criteria Summary

### After Phase 1 (days)
- No file declares more than 4 universe variables.
- `MathSupportAssumption` call-site count ≥ 80; classified math-flavored items use it at all sites.
- ≥ 6 `replacementTarget := some _` entries in the classification function.

### After Phase 2 (weeks)
- `SchwarzschildTheory.ofMetric` exists; canonical Schwarzschild built from explicit coordinates.
- A non-trivial free Klein-Gordon `WightmanFunctionTheory` instance builds.
- A finite paired-spectrum SUSY-QM example already computes the Witten index;
  the full harmonic-oscillator benchmark remains.
- Blueprint ≤ 3000 lines.

### After Phase 3 (months)
- `ParadigmId` (and siblings) is inductive; ad-hoc ids carry source justification.
- `MathSupportAssumption` count is dropping as items derive; `mustProve` items reach 0.
- `PhysicsLogicTest.lean` carries 20+ assertions.

### After Phase 4 (quarter+)
- Functorial AdS/CFT.
- KMS / thermal QFT.
- Higher-form symmetry / anomaly inflow.
- Lattice gauge theory.

---

## 8. Bottom Line

The library has crossed the soundness threshold and the unification threshold. Sound, proper, sophisticated definitions are the norm. The unified-build target works; this audit verified `lake build PhysicsLogic` green at 3485 jobs. The forbidden-pattern gates all pass under strict scans. Two paper-tier real Lean formalizations (Bell, Weinberg-Witten) demonstrate paper discipline at ~150-200 lines per labeled assumption. The metadata machinery is mature: the assumption registry classifies known math-flavored items with rationales; the typed wrappers (`MathSupportAssumption`, `PhysicsAxiomatization`, `SourceClaim`) provide proof-carrying call-site discipline; the index atlas has 14 navigation/policy files including a typed concrete-instance program.

The remaining work is content and polish.

- **Phase 1** (days): legacy universe collapse, continued mechanical migration of math-flavored call sites, six `replacementTarget` populations.
- **Phase 2** (weeks): the high-impact canonical-instance work — Schwarzschild from coordinates, free Klein-Gordon Wightman, and the true infinite-dimensional SUSY oscillator — plus the blueprint trim. This is the single biggest forward-leverage block; the `concrete-instance-program.md` typed acceptance standard already documents the criteria.
- **Phase 3** (months): Philosophy-spine type tightening, math-flavored assumption discharge, smoke-target expansion.
- **Phase 4** (quarter+): community-scale long-term content.

None of the remaining items requires a structural rethink. The architecture is sound; the finishing items are concrete and bounded. The corrected vision — *rigorous physics logical structure with proper, sound, sophisticated definitions; mathematical proofs optional and at paper-file discretion* — is substantively realized along all of its main axes.

The arc of the cycle: from "a sophisticated meta-catalog over a thin physics scaffold" → through "a paradigm-aware metadata system over a now-sound physics scaffold" → to "a sound, unified, paper-tier-validated physics logical architecture with a typed canonical-instance program awaiting content." The remaining work moves the project from "sound, unified, and partially validated" to "sound, unified, and canonically validated by construction."

---

## 9. Codex Follow-Up Disposition (2026-04-26)

This follow-up addressed the live concerns from the fresh audit without
introducing CI.

### 9.1 Philosophy-Spine ID Soundness

`PhysicsLogic.Philosophy.Basic` now distinguishes canonical, ad-hoc audited,
and legacy open-string taxonomy ids through `TaxonomyIdProvenance`.
`ParadigmId`, `ConceptId`, and `FrameworkId` carry this provenance directly:

- `mkCanonical*Id` marks the result canonical.
- `mkAdhoc*Id` marks the result ad-hoc audited and requires a rationale/source
  tag to satisfy `IsAudited`.
- legacy `mk*Id : String -> *Id` constructors remain for compatibility but now
  mark the result as `legacyString`.

`PhysicsLogic.Philosophy.SourceLink` now preserves taxonomy provenance when
converting to/from `PaperLogic` aliases. This does not delete the compatibility
constructors, but arbitrary strings are no longer silent peers of canonical
taxonomy ids.

### 9.2 Replacement-Target Registry

`AssumptionEntry.classification` was flattened so each named mathematical debt
or imported-mathematics item has an explicit `replacementTarget := some ...`
entry. A direct scan now sees explicit targets for Bianchi/conservation,
Lorentz/Poincare group cancellation, Lorentz metric preservation, conformal
causal preservation, Clifford/spinor items, quantum operator facts,
no-cloning, quantum-information inequalities, and BV/BRST identities.

### 9.3 MathSupport Call-Site Migration

The specific Claude-listed math-flavored ids no longer reproduce as generic
`PhysicsAssumption AssumptionId.*` call sites under `PhysicsLogic/`. They are
typed as `MathSupportAssumption` where the content is mathematical support or
mathematical debt.

### 9.4 Universe Policy Progress

`QFT/Supersymmetry/BoundaryConditions.lean` was collapsed from five explicit
universes to one, and `QFT/Supersymmetry/Compactification.lean` from seven to
three. The current high-universe backlog is the exact eleven-file list in
`docs/indexes/universe-policy.md`.

### 9.5 Remaining Content Work

The three canonical-instance concerns remain substantive validation work rather
than syntax/design cleanup:

- free Klein-Gordon/Wightman construction,
- Schwarzschild from explicit metric/connection/curvature,
- true infinite-dimensional SUSY oscillator with computed Witten index.

The finite paired-spectrum SUSY-QM example is now a positive validation of the
supercharge/Hamiltonian/index interface, not merely a zero smoke test. It is
still not the canonical harmonic oscillator.

---

## 10. Further Scrutiny (post-§9 verification, 2026-04-26)

A verification pass on the §9 follow-up confirms most claims and surfaces three refinements.

### 10.1 §9 dispositions verified against the checkout

- §9.2 `replacementTarget := some` count: confirmed at **21** entries (was 2 before this round).
- §9.3 generic `PhysicsAssumption AssumptionId.{bianchiImpliesConservation, qiNoCloning, qiKleinInequality, conformalPreservesNull, conformalPreservesCausalStructure, lorentzGroupInvMulCancel, poincareGroupInvMulCancel, symSpinorCliffordAlgebraRelation, bvDifferentialNilpotent, brstExactImpliesClosed}` call-site count: **0**. The migration is complete for the listed math-flavored ids. `MathSupportAssumption` typed call sites span `Bell.lean`, `BatalinVilkovisky.lean`, `BRST.lean`, `EinsteinEquations.lean`, `InformationTheorems.lean`, `Entropy.lean`.
- §9.4 universe collapse: `BoundaryConditions.lean` at 1 universe (was 5); `Compactification.lean` at 3 (was 7). Updated distribution: **9 files** declare > 4 universes (was 11). Worst case unchanged at 13 (`WittenConstraints.lean`).

### 10.2 §9.1 Philosophy fix is *stronger* than the wording suggests

The §9.1 prose says the legacy `mk*Id : String -> *Id` constructors "remain for compatibility." The actual checkout shows they are not used in compatibility mode — they have **zero** call sites:

| Open-string constructor | Call sites |
|---|---|
| `mkParadigmId "..."` | 0 |
| `mkConceptId "..."` | 0 |
| `mkFrameworkId "..."` | 0 |
| `mkCanonicalParadigmId` and siblings | 79 (combined) |

So the soundness loophole the prior §5.6 critique flagged ("any string can be a paradigm") is closed in practice for the three taxonomy ids: the legacy constructor exists but is never invoked. Every paradigm/concept/framework id in the codebase is explicitly canonical.

The audited predicate `IsAudited` is properly strict:

```lean
def IsAudited (p : TaxonomyIdProvenance) : Prop :=
  p.status = TaxonomyIdStatus.canonical ∨
    (p.status = TaxonomyIdStatus.adhocAudited ∧
      p.rationale ≠ "" ∧ p.sourceTag ≠ "")

theorem mkAdhocParadigmId_isAudited (s rationale sourceTag : String)
    (hRationale : rationale ≠ "") (hSourceTag : sourceTag ≠ "") :
    (mkAdhocParadigmId s rationale sourceTag).IsAudited := ...
```

The `_isAudited` theorem requires non-empty rationale and sourceTag inputs — `mkAdhocParadigmId "x" "" ""` produces a result with provenance status `adhocAudited` but the proposition `IsAudited` does *not* hold. The audit predicate is faithful. `mkParadigmId_isLegacyString` is `rfl`. Provenance metadata cannot lie.

`PaperLogic/Basic.lean` consumes `.IsAudited` / `.IsLegacyString`, so the predicates are not dead — they affect downstream behavior.

### 10.3 New finding: provenance asymmetry for non-taxonomy IDs

The §9.1 fix applies only to `ParadigmId`, `ConceptId`, `FrameworkId`. The remaining four ID structures are still flat `{value : String}`:

```lean
structure BridgeId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure ClaimId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure ArgumentId where
  value : String
deriving DecidableEq, Repr, Inhabited

structure PremiseId where
  value : String
deriving DecidableEq, Repr, Inhabited
```

Call-site counts of the open-string constructors:

| Constructor | Open-string call sites |
|---|---|
| `mkBridgeId "..."` | 1 |
| `mkClaimId "..."` | **28** |
| `mkArgumentId "..."` | 3 |
| `mkPremiseId "..."` | (not surveyed) |

**`ClaimId` is the most consequential of the four**: claims index actual physics-logic statements being made — for example, `mkClaimId "claim.bell.chsh_inequality.finite_lhvt"`. They are not metadata-only; they are the *names of the statements* the library asserts. The 28 open-string `ClaimId` constructions therefore matter more than the 0 open-string `ParadigmId` constructions.

The §9.1 fix should be extended to the remaining four ID types, with the highest priority on `ClaimId`. Concretely:

- Add `provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString` to `ClaimId` (and `BridgeId`, `ArgumentId`, `PremiseId`).
- Introduce `CanonicalClaimId` — an enumeration of the canonical claims (Bell theorem, CHSH inequality, Coleman 2D, c-theorem, Weinberg-Witten current/stress branches, ...).
- Add `mkCanonicalClaimId` and `mkAdhocClaimId (s rationale sourceTag : String)` constructors.
- Audit the existing 28 `mkClaimId "..."` call sites and either upgrade them to canonical or convert to `mkAdhocClaimId` with a rationale/source tag.

This is a 1-2 week refactor: the structural change is small but its call sites span the codebase.

### 10.4 New finding: `BridgeId`, `ClaimId`, `ArgumentId`, `PremiseId` lack `Repr` for canonical lookup

A subtler concern: even after extending provenance, the four id types currently derive only `DecidableEq, Repr, Inhabited`. They have no `canonical : Option CanonicalClaimId` field analogous to `ParadigmId.canonical`. Adding the field is straightforward; adding the matching enumeration of `CanonicalClaimId` requires a content review (which claims are canonical?). The `concrete-instance-program.md` and `papers.md` indexes already list candidate claims; they would seed the enum.

### 10.5 Refinement of §5.6 / Phase 3.1

The earlier §5.6 critique recommended converting `ParadigmId` to an inductive distinguishing canonical from ad-hoc. The current `TaxonomyIdProvenance` solution achieves the same constraint via the `provenance` field plus the `IsAudited` predicate, *and is already universally used in practice* for paradigm/concept/framework. This is the lighter-weight fix and it works.

The Phase 3.1 work is therefore reduced from "convert taxonomy ids to inductive types" to "extend the provenance pattern to `ClaimId` (and siblings)." Since `ClaimId` carries the most physics weight and has the largest open-string footprint, this is now the more useful place to invest.

### 10.6 Net effect on priority order

Updated priority list after §9 verification:

| # | Issue | Severity | Effort |
|---|-------|----------|--------|
| 1 | Canonical instance content | high | weeks per instance |
| 2 | Legacy universe declarations (9 files at > 4) | medium | ~1 week bulk pass |
| 3 | Extend `TaxonomyIdProvenance` pattern to `ClaimId` / `BridgeId` / `ArgumentId` / `PremiseId` | addressed in follow-up — canonical enums added and open-string call sites migrated | monitor new ids |
| 4 | Continued `MathSupportAssumption` migration (beyond the 10 listed math-flavored ids) | low — bulk closed for the named ids | ongoing as new ids classify |
| 5 | Blueprint at 8008 lines, still accreting | low | 3-5 days trim |
| 6 | Populate more `replacementTarget := some _` entries (currently 21) | low | days, ongoing |

Item 3 was new in the §10 audit and has now been addressed by the Codex
follow-up below. Items 4 and 6 are downgraded because the §9 follow-up
substantially closed them for the named items. Items 1, 2, 5 are unchanged.

### 10.7 Bottom line update

The §9 follow-up is largely faithful to its claims and in two cases stronger
than the wording (`mkParadigmId` open-string usage is 0, not just "remains as
legacy"; the `IsAudited` predicate is properly strict). The §10 provenance
asymmetry has now been closed for the currently known `ClaimId`, `BridgeId`,
`ArgumentId`, and `PremiseId` surfaces.

The remaining critique now centers on:

- **Canonical instances**: unchanged; this is the substantive content frontier.
- **Legacy universe collapse**: 2 of 11 files done; 9 remain.
- **Blueprint trim**: still pending.

The architectural arc continues to converge. The library is sound, unified,
paper-tier-validated for two no-go theorems, and now has a typed and
practically-enforced taxonomy-id discipline across paradigm, concept,
framework, claim, bridge, argument, and premise ids.

### 10.8 Codex follow-up to §10.3-§10.4

The provenance asymmetry flagged in §10.3-§10.4 has been addressed in Lean:

- `BridgeId`, `ClaimId`, `ArgumentId`, and `PremiseId` now carry
  `canonical : Option ...` and `provenance : TaxonomyIdProvenance`, matching
  the paradigm/concept/framework pattern.
- Canonical enums were added for the currently known ids:
  one Witten bridge, 28 claims, three Bell-stack arguments, and five Bell
  premises.
- Legacy constructors remain, but are explicit `legacyString` constructors;
  canonical and ad-hoc audited constructors now exist for all four id families.
- `SourceLink` now preserves claim/bridge provenance by identity rather than
  reconstructing through open strings.
- All known `mkClaimId "..."`, `mkBridgeId "..."`, `mkArgumentId "..."`, and
  `mkPremiseId "..."` call sites under `PhysicsLogic/` were migrated to
  canonical constructors. A scan for those open-string constructor patterns now
  returns zero hits.
- `PhysicsLogicTest.lean` includes smoke assertions that canonical claim,
  bridge, argument, and premise ids are audited and have canonical lookup data.

---

## 11. Paper-Parsing Frameworks: WeinbergWitten vs WittenConstraints

The codebase contains two complete paper formalizations that take **opposite approaches** to the same task. Neither is wrong, but neither subsumes the other, and the codebase doesn't yet have a typed framework spanning both. This section compares them in detail and recommends a unifying paper-maturity-ladder framework.

### 11.1 Side-by-side characterization

| | [`WeinbergWitten.lean`](PhysicsLogic/Papers/WeinbergWitten.lean) | [`WittenConstraints.lean`](PhysicsLogic/Papers/WittenConstraints.lean) |
|---|---|---|
| Lines | 908 | 788 |
| Universes declared | 0 (parametric, single) | **13** (`u v w x y z a b c d e f g`) |
| Source-locator records | 0 | 4 (scan note, definition, compactification, obstruction) |
| Support headers | 0 | 8 (definition, β-independence, pairing, boundary, regulator, bridge-to-SYM, nonzero-index, obstruction) |
| Claim/bridge wrappers | 0 | 3 claims + 1 bridge with typed `FormalClaim` / `BridgeClaim` |
| `PaperCoverage` record | absent | present, marked `Maturity.representationTest` |
| Real Lean theorems | **23** (culminating in `no_local_stress_tensor_for_spin_gt_one`, `spin_two_no_local_stress_tensor`) | 0 — file explicitly says "does not prove the spectral or gauge-theoretic mathematics" |
| Reusable physics types defined in the paper file | ~7 (`MasslessOneParticleState`, `StressBranchSetup`, `StressForwardLimitBridge`, `TensorRotationMode`/`Eigenmode`, `StateRotationAction`, ...) | 0 — pulls from `QFT.Supersymmetry`, `QFT.GaugeTheory`, `ClassicalFieldTheory.GaugeTheory` |
| Parameterized over concrete content | no (proof works for any one-particle-state Hilbert space) | yes (`SYMSourceTheoryInput`, `WittenRegulatedSystemInput` are open over carriers, gauge groups, spectra, etc.) |
| `#check_physics_anchor` validations | 0 | 4 |

WeinbergWitten is a **Theorem-Carrier**: its job is to deliver real Lean theorems instantiating reusable interfaces. WittenConstraints is an **Argument-Map**: its job is to expose the structural skeleton of the paper's argument as typed data and explicitly record what is *not yet* formalized.

### 11.2 Pros and cons

#### WeinbergWitten (Theorem-Carrier)

**Pros**

- **Real proof.** [`spin_two_no_local_stress_tensor`](PhysicsLogic/Papers/WeinbergWitten.lean#L901) is a closed Lean term. The architectural split — algebraic rotation phases proved, analytic forward-limit normalization recorded as `StressForwardLimitBridge` ([line 570+](PhysicsLogic/Papers/WeinbergWitten.lean#L570)) typed sequence data — is exemplary.
- **Single universe**, no spaghetti. The theorem is parametric in `H : Type _` and reuses one universe.
- **Concrete validation evidence.** When the framework accommodates a real no-go theorem, the framework works.
- **Paper-tier proof discipline**: ~150 lines per `PhysicsAssumption` (6 sites in 908 lines).

**Cons**

- **No paper-source mapping.** No `paperId`, no `SourceLocator`, no `PaperCoverage`. The audit trail to Weinberg & Witten 1980 is invisible from Lean. A query "what does PhysicsLogic say about Weinberg & Witten 1980?" returns nothing structured.
- **Hidden supports are scattered**, not collected. The 6 `PhysicsAssumption` sites are not aggregated into typed `SupportHeader` records, so the dependency graph cannot be read off the file.
- **~7 reusable physics types live in the paper file.** Anyone needing a `MasslessOneParticleState` would have to import `Papers.WeinbergWitten` — wrong direction; paper files should not own reusable physics types.
- **Frameworks and paradigms uncatalogued.** The Philosophy spine (Wightman, Smatrix, locality-microcausality) has no entry point into this proof.

#### WittenConstraints (Argument-Map)

**Pros**

- **Faithful to the paper's *argument structure*.** The `dependencyGraph` ([line 702](PhysicsLogic/Papers/WittenConstraints.lean#L702)) types: `obstructionClaim` *uses* `betaIndependenceClaim` *assumes* `positiveEnergyPairingSupport` *bridgesThrough* `regulatorBridgeClaim` *assumes* `regulatorToSYMSupport`. Witten's hidden bridges become typed.
- **Source review is built-in.** Each `SourceLocator` carries a `SourceRelation`; `Maturity.representationTest` and `FaithfulnessStatus.needsSourceReview` make unfinished state explicit and queryable.
- **Reusable physics types are imported, not redefined.** The paper file does no physics ontology work.
- **Benchmark-input pattern.** `(input : SYMSourceTheoryInput) (regulated : WittenRegulatedSystemInput)` parameterizes over every choice the paper does not commit to. A future concrete instance specializes the paper's claims without modifying this file.
- **`#check_physics_anchor`** validates that statement anchors point to real declarations in `PhysicsLogic.QFT.Supersymmetry`.
- **Honest scope.** `coverage : PaperCoverage` records what is omitted: T^3 twisted-sector classification, gauge-group global-form distinctions, finite-volume limit assumptions, comparison with Witten 2000 TeX. The honesty about scope is the file's most valuable feature.

**Cons**

- **No proof.** The "claim" `IndexObstructsSUSYBreaking` is asserted via `statementAnchor : ⟨\`Name, by decide⟩` — a syntactic check that the declaration *exists*, not that it is *true*.
- **13-universe declaration.** The accretion comes mechanically from `SYMSourceTheoryInput.{u, v, w, x, y, z, a, b, c, d}` (10 universes for `Carrier`, `LieAlgebra`, `GlobalForm`, `Center`, `FieldConfiguration`, `Curvature`, `ActionDensity`, `ActionValue`, `Spacetime`, `Vacuum`, `SimplyConnectedCover`, `QuotientCenter`) plus `WittenRegulatedSystemInput.{c, d, e, f, g}` for `stateSpace`, `algebra`, `Beta`, `TraceExpression`, `RegulatorParameter`. This is the structural cost of full input-parameterization without committing to concrete content.
- **Data plumbing dominates.** ~33 of 40 declarations are constructors threading input fields into reusable-framework instances. Editing the input shape touches every constructor.
- **Maturity is not enforced.** The `coverage.maturity = .representationTest` lives only in the coverage record; nothing in Lean's type system constrains the rest of the file to match.

### 11.3 Why the two files sit at opposite extremes

The Weinberg-Witten theorem **reduces to a finite-dimensional algebraic argument** (rotation phases pick up `e^{2ihθ}`; tensor-mode weights are `0, ±1, ±2`) plus a single analytic input (forward-limit normalization). It is *amenable to a content-first treatment* given the project's current Wightman/Smatrix infrastructure.

The Witten 1982 argument **depends on 4d N=1 SYM dynamics, T^3 compactification, finite-volume limits, twisted gauge sectors** — physics content far beyond what `Mathlib + PhysicsLogic` currently express. Content-first is unavailable; metadata-first is the only honest move *for now*.

So: the two extremes are not arbitrary preferences. They are forced by the level of mathematical infrastructure available for the underlying physics. **The codebase needs both, and needs a typed path between them.**

### 11.4 The hidden maturity ladder

The two files implicitly occupy levels 2 and 5 of an unstated ladder:

| Level | Description | Example in repo |
|---|---|---|
| 1 | **Stub** — paper id + summary only | (none) |
| 2 | **Argument map** — typed claim/bridge/support graph + coverage record | WittenConstraints |
| 3 | **Interface threaded** — claims wired to reusable-interface predicates via `FormalClaim`; benchmark-input structures parametrize over content | (partial: WittenConstraints does this for some claims) |
| 4 | **Partially proved** — some claims are real Lean theorems given the input structures; others remain support-asserted | (none) |
| 5 | **Theorem carrier** — direct Lean theorems; reusable interfaces fully instantiated; physics types imported, not defined | WeinbergWitten (modulo paper-id and coverage absence) |

Both exemplars are also incomplete relative to the ladder:

- WeinbergWitten is at level 5 *content* but level 0 *metadata*: no paper id, no coverage, no dependency graph, ~7 misplaced reusable definitions.
- WittenConstraints is at level 3 *metadata* but level 2 *content*: no real proofs; the universe spaghetti is the cost of parameterizing without committing.

### 11.5 Recommended framework: typed paper-maturity ladder + structural rules

A next-step framework should make the two extremes converge by typing the ladder explicitly and standardizing what every paper file owes regardless of maturity.

#### Component A: `PaperLogic/PaperFile.lean`

```lean
inductive PaperMaturity
  | stub
  | argumentMap          -- typed claim/bridge/support graph
  | interfaceThreaded    -- claims wired to interface predicates
  | partiallyProved      -- some claims proved against input structures
  | theoremCarrier       -- direct Lean theorems
deriving DecidableEq, Repr

structure PaperFileManifest where
  paper       : PaperRecord
  maturity    : PaperMaturity
  coverage    : PaperCoverage
  claims      : List ManifestClaim
  bridges     : List BridgeHeader
  graph       : DependencyGraph
  reusableTypeDebt : List Lean.Name := []
  /-- For levels ≥ theoremCarrier, the proven Lean theorems backing the claims. -/
  theorems    : List Lean.Name := []
  /-- Sanity invariant: at theoremCarrier maturity, claim anchors match `theorems`. -/
  theoremCarrier_claim_anchors_listed :
    maturity = PaperMaturity.theoremCarrier →
      claims.map (fun c => c.statementAnchor) = theorems.map some
```

This makes the maturity level a queryable Lean fact and ties higher levels to concrete proof obligations.

#### Component B: structural rules

1. **Paper files do not own reusable physics types.** Migrate the ~7 in WeinbergWitten (`MasslessOneParticleState`, `MomentumHelicityEigenstateData`, `StressBranchSetup`, `StressForwardLimitBridge`, `TensorRotationMode`/`Eigenmode`, `StateRotationAction`) to `QFT/Smatrix/OneParticleStates.lean` and `QFT/Smatrix/StressTensorRotation.lean`. The paper file then imports them and only adds the *Weinberg-Witten-specific* setups (the spin-bound theorems, the no-go conclusions).
2. **Every paper file declares `paperId`, `paper : PaperRecord`, `coverage : PaperCoverage`** — regardless of maturity. WeinbergWitten and WittenConstraints now do this; the rule should become the creation template for future papers.
3. **Theorems are attached via `FormalClaim` wrappers.** WittenConstraints already has `obstructionClaim` and friends carrying `statementAnchor`s. WeinbergWitten should produce the same wrappers around `spin_two_no_local_stress_tensor` etc., so the Philosophy/PaperLogic graph can reach the proof.
4. **Universe budget is bounded by maturity.** Argument-map files have a known cost (one universe per parameterized type slot). A documented exception list in `docs/indexes/universe-policy.md` governs which paper files are allowed > 4 universes and explains why. The remainder of the codebase remains under the 4-universe rule.

#### Component C: typed promotion path between levels

For files at level 2 (argument map), introduce a *promotion path* to levels 3-5:

```lean
-- Eventual concrete instantiation (e.g., SU(2) on T^3)
def wittenSU2T3Instance : SYMSourceTheoryInput := ...
def wittenSU2T3Regulated : WittenRegulatedSystemInput := ...

-- The metadata claim becomes a real proof obligation
theorem witten_obstruction_for_su2_t3 :
    IndexObstructsSUSYBreaking
      (WittenConstraints.obstructionData wittenSU2T3Instance wittenSU2T3Regulated) := ...

-- Promote the FormalClaim
def wittenObstructionClaim_proven :
    FormalClaim (IndexObstructsSUSYBreaking ...) :=
  { header := WittenConstraints.obstructionHeader.withMaturity .partiallyProved
    statementAnchor := ⟨`witten_obstruction_for_su2_t3, by decide⟩ }
```

The `withMaturity` adjustment makes the level transition typed. Each level-3-or-above paper file gains its own theorems while reusing the level-2 file's claim graph.

### 11.6 Concrete next steps (in order)

1. **WeinbergWitten metadata backfill** [1-2 days]
   - Add `paperId`, `paper : PaperRecord` for Weinberg & Witten 1980.
   - Add `coverage : PaperCoverage` with `Maturity.theoremCarrier`.
   - Wrap the existing 23 theorems with `FormalClaim`s carrying the right `statementAnchor`s, frameworks, paradigms, supports.
   - Add a `dependencyGraph` that mirrors the proof structure (current branch → stress branch → forward-limit bridge).
   - Adds ~150 lines.

2. **Migrate WeinbergWitten reusable types out** [3-5 days]
   - Move `MasslessOneParticleState`, `MomentumHelicityEigenstateData`, `StressBranchSetup`, `StressForwardLimitBridge`, `TensorRotationMode`/`Eigenmode`, `StateRotationAction` to `QFT/Smatrix/`.
   - Paper file shrinks from 908 to ~500 lines and contains only WW-specific theorems and metadata.
   - Other paper files can now use these types (e.g., a future Coleman-Mandula formalization).

3. **Introduce `PaperMaturity` and `PaperFileManifest`** [2-3 days]
   - Done: defined in `PaperLogic/PaperFile.lean`.
   - Done: theorem-carrier claim anchors are required to match manifest theorem names.
   - Done for exemplars: `PhysicsLogicTest.lean` exercises both manifests.

4. **Universe-budget exception list** [half day]
   - Document in `docs/indexes/universe-policy.md` that level-2 argument-map files may exceed 4 universes when parameterizing input structures.
   - Require justification (in the file's docstring) for any level ≥ 3 file exceeding 4 universes.
   - WittenConstraints stays at 13 with documented justification ("paper input is parameterized over carrier, Lie algebra, global form, ..."); other 7-8-universe files in the lane (`SYM4d.lean`, `Compactification.lean`, etc.) get scrutinized for whether they are really argument-map files or should be collapsed.

5. **Promote one level-2 claim to level 4** [2-4 weeks]
   - Pick a tractable case: a finite-dimensional `WittenRegulatedSystemInput` instantiation where `WittenIndexBetaIndependent` is provable from the explicit pairing data, even if the regulator-bridge claim remains support-asserted.
   - This validates the promotion path before attempting SU(2)/T^3.
   - The existing `Examples.SUSYQuantumMechanics` finite paired-spectrum example (acknowledged in §9.5) is a candidate seed.

### 11.7 Acceptance criteria for §11 work

After steps 1-3:
- WeinbergWitten declares a `PaperFileManifest` with `maturity = .theoremCarrier` and the theorem-carrier anchor invariant typechecks.
- WittenConstraints declares a `PaperFileManifest` with `maturity = .argumentMap`.
- ~7 reusable physics types now live under `QFT/Smatrix/`; nothing in `Papers/` is imported by non-paper code.

After step 4:
- `docs/indexes/universe-policy.md` lists per-file exceptions with rationales.
- New paper files at level ≥ 3 cannot silently exceed 4 universes.

After step 5:
- One claim has been promoted from level 2 to level 4 with the typed promotion pattern.
- The promotion path is exercised by the test target.

### 11.8 Codex follow-up to §11

The paper-maturity framework is now represented in Lean:

- Added `PhysicsLogic.PaperLogic.PaperFile` with `PaperMaturity`,
  `ManifestClaim`, and `PaperFileManifest`.
- `WittenConstraints` declares a manifest with
  `maturity = .argumentMap`, its claim headers, bridge header, and dependency
  graph. Its docstring and `universe-policy.md` document why its high-universe
  surface is an argument-map exception rather than a reusable-library pattern.
- `WeinbergWitten` now has `paperId`, `paper : PaperRecord`, source locators,
  support headers, canonical claim headers, dependency graph, coverage, and a
  manifest with `maturity = .theoremCarrier`.
- The Weinberg-Witten helper-type migration is not hidden: the manifest records
  the seven known reusable-type debts in `reusableTypeDebt`.
- `PhysicsLogicTest.lean` checks both exemplar manifests by name.

Remaining §11 content work: physically move the Weinberg-Witten helper types
out of the paper file into reusable `QFT/Smatrix` modules.

### 11.9 Why this matters

The library has reached architectural maturity but currently treats paper formalization as ad-hoc — each paper picks an extreme of the spectrum and lives there. Standardizing the maturity ladder:

- **Aligns expectations.** A reader/reviewer/future-contributor can read `manifest.maturity` and know what to expect.
- **Supports incremental work.** A paper can be added at level 1 (stub), promoted to level 2 when claims are mapped, level 3 when interface-threaded, level 4 when partially proved, level 5 when complete. Each promotion reuses prior work rather than starting over.
- **Keeps the universe budget honest.** Argument-map parameterization costs universes; the budget is documented as a maturity-level cost rather than as universe spaghetti to be cleaned up.
- **Distinguishes the two soundness arguments.** Theorem-carrier papers prove their claims directly; argument-map papers prove only well-formedness of the claim graph. Mixing the two mode silently is bad; making the level explicit prevents mistaking one for the other.
- **Provides a structural answer to "what's the next paper?"** Rather than re-litigating the format each time, a new paper file picks a level, declares the manifest, and follows the structural rules.

The two existing exemplars are good in their respective extremes. The framework above gives them a shared scaffold, paths between levels, and forced metadata uniformity — without removing what each file currently does well.

---

## 12. Comprehensive Criticism: Soundness vs. Content

This section is a direct critique of the working-tree state — not the metadata or build status, but the genuine question of whether the architectural transformation is paying off in physics content. The standards are the user's stated vision: *rigorous physics logical structure with proper, sound, sophisticated definitions*.

### 12.1 What the new version does unambiguously better

These wins are real, substantive, and would not be reproducible by superficial cleanup of the old version. They reflect actual design work.

**Foundational definitions are genuinely sounder.** The early audit cycles identified specific defects in the origin version that the working tree has paid down:

- `PureStateRay` was a fake set quotient on origin; the working tree has a real `Quotient (PureState.phaseSetoid H)`.
- `Action` and `Lagrangian` were decoupled on origin; the working tree enforces `action_eq_lagrangian_integral` against a Bochner integral over a Mathlib `Measure SpaceTimePoint`.
- `ConnectionTheory.christoffel = leviCivitaChristoffel` is now a structure law in `SpaceTime/Connections.lean:36-37`; on origin this coherence wasn't enforced, so a connection could disagree with its metric.
- `CurvatureTheory.{ricci, einstein}` are computed contractions of Riemann; on origin they were independent fields, allowing values that contradicted `riemannTensor`.
- `SchwartzFunction` wraps Mathlib's `SchwartzMap`; on origin it was a placeholder structure with no analytic content.
- `Z2GradedStateSpace` uses a self-adjoint involutive parity operator with sector-eigenspace laws; origin used set-level stand-ins.
- `SuperchargeData.odd` is anticommutation with parity plus sector exchange; origin had a bare proposition.

**Forbidden patterns gone.** 0 axioms, 0 sorries, 0 `Bool` claim fields, 0 `True` placeholders, 0 `linter.unusedVariables false` masks, 0 bare `exact h_phys`. Origin had accumulated all of these and the early audits explicitly tracked them. The strict scans now pass.

**Mathlib integration is real.** `CliffordAlgebra`, `LieAlgebra.Basic`, `CategoryTheory.MonoidalCategory.Braided`, `MeasureTheory.Integral.Bochner`, `SchwartzMap`, `fderiv` are imported and consumed in the right places. Origin mostly rolled its own stand-ins, which is *what created* the soundness debt above.

**Architectural typing is paying off.** `SourceClaim` (174 sites), `MathSupportAssumption` (44 sites), `PhysicsAxiomatization` (7 sites), `TaxonomyIdProvenance` with `IsAudited` requiring non-empty rationale and sourceTag — these are real type-level guarantees, not just metadata. The classification function in `Assumptions.lean:933` covers ~25 specific math-flavored ids with rationales and proof priorities. The 21 populated `replacementTarget := some _` entries name the Lean theorems each math debt should resolve to. None of this existed before.

**Build is unified.** `lake build PhysicsLogic` covers everything in 3485 jobs from a single target. Origin's `PhysicsLogic.lean` was just `Core + Papers.AMPS`, so a regression in Core could pass that build silently. The unified target plus the local `PhysicsLogicTest` smoke target close that gap structurally.

These wins are not bookkeeping. They translate to "if you write new physics content, the type system catches a class of errors origin would have missed." That's the right kind of progress for a foundational library.

### 12.2 What is genuinely the same on both versions

**Paper-tier proof discipline.** Bell's `chsh_inequality` calc proof, the quantum CHSH = 2√2 calculation, Bell's theorem itself — all real Lean proofs in both versions. The 5-commit Weinberg-Witten cycle (`Refine WW interfaces` → `Add WW forward-limit bridge`) landed on origin; both versions have the 908-line WW file with 23 theorems and the typed `StressForwardLimitBridge`. Coleman2D, cTheorem, AMPS — same on both. The new architecture did *not* add a new theorem-carrier paper formalization. It built scaffolding to make the next ones easier and more disciplined.

This means: if you measure the project by "how many real Lean physics theorems are proved here?", the working tree shows roughly the same answer as origin. That's not a failure — the cycle's stated goal was foundation work — but it is the relevant baseline for the next assessment.

### 12.3 What the new version has acquired as new problems

These are honest concerns. They are not present on origin only because the corresponding infrastructure didn't exist; the new architecture is the cause of each.

**Universe spaghetti is a new problem from new structures.** Eleven files declare more than four universes; the worst is `WittenConstraints.lean` at 13. Origin didn't have this because the SUSY/SYM/Witten-index/argument-map layers didn't exist. The mechanical accretion comes from polymorphic structure fields like `SYMSourceTheoryInput.{u, v, w, x, y, z, a, b, c, d}` carrying ten universes for `Carrier`, `LieAlgebra`, `GlobalForm`, `Center`, `FieldConfiguration`, etc. The `docs/indexes/universe-policy.md` documents the policy, but the legacy collapse has only halved the worst case so far.

This is a real cost of the new infrastructure that has only been partially paid. Origin "cleanly" had no universe spaghetti only because it skipped the parameterization the new version uses.

**Validation lane is only partially contentful.** `Examples/WightmanZero.lean`
is still the zero theory, and `Examples/SchwarzschildBlackHole.lean` still
coerces a passed-in `SchwarzschildTheory`. `Examples/SUSYQuantumMechanics.lean`
now goes beyond the older zero-supercharge smoke path: it includes a finite
paired-spectrum model with a nonzero odd supercharge, Hamiltonian computed from
`{Q,Q}`, an unpaired bosonic zero mode, and Witten-index data computed from the
zero-mode imbalance plus canceling positive-energy pairs. The criticism is
therefore narrowed but not gone: the canonical free KG, explicit Schwarzschild,
and true infinite-dimensional SUSY oscillator remain content work. Origin's
deleted `Papers/Phi4_2D.lean` (1530 lines, 26 theorems, 6 sorries) was, despite
its proof debt, an actual constructive attempt. Its rebuild on the new sound
foundations has not started.

The honesty about toys is good engineering. It is also acknowledgment that the central canonical-instance promise of the new architecture is still a promise.

**Metadata-to-physics ratio has shifted heavily toward metadata.** 174 `SourceClaim` records, 14-doc index atlas, 21 `replacementTarget` entries, 25 classified AssumptionIds with rationales, 8008-line blueprint, 27-line canonical `AGENTS.md`, `Philosophy/Basic.lean` enumerating 25 paradigms / 7 concepts / 30 frameworks / 4 formalization layers / 6 semantic statuses / 8 ontological statuses, `TaxonomyIdProvenance` with three statuses and proof predicates, `concrete-instance-program.md` typed acceptance standards, `notes-policy.md`, `universe-policy.md`. Substantial machinery.

Beyond the carry-over papers (Bell, WW, Coleman2D, cTheorem), the *new* content of the cycle is: WittenConstraints argument-map (788 lines, 0 proofs), the CFT/RG/AQFT/TQFT semantic-typing pass (interfaces and laws, no new theorems), and three toy examples. Per-line physics density is lower than on origin even before the GlimmJaffe cuts.

This is not necessarily wrong. Foundation cycles produce metadata; that's their job. But it is the relevant ratio for asking *is the architectural sophistication on track to redeem itself in physics content?*, and right now that question's honest answer is: not yet visible.

**`WittenConstraints` is a new paradigm but still an argument map.** The argument-map style is a sound design choice given that 4d N=1 SYM dynamics, T^3 compactification, and twisted gauge sectors are beyond current Mathlib + PhysicsLogic. The file now declares a `PaperFileManifest` with `maturity = .argumentMap`, so the maturity disclosure is a Lean fact rather than prose. A reader still finds metadata machinery without the physics machinery the metadata is meant to track; the manifest makes that status load-bearing, but it does not replace the future content work.

The §11 ladder framework is now implemented through `PaperMaturity` and
`PaperFileManifest`, with theorem-carrier anchors matched to theorem names.

**The open-string `ClaimId` asymmetry has been closed for known sites.** The
§9 Codex follow-up tightened `ParadigmId`/`ConceptId`/`FrameworkId` with
`TaxonomyIdProvenance`; the later follow-up extends the same pattern to
`ClaimId`, `BridgeId`, `ArgumentId`, and `PremiseId`. The scan for known
open-string constructor call sites now returns zero hits.

### 12.4 The deeper criticism: architecture as its own goal

The risk pattern across the items in §12.3: *each cycle adds another well-typed layer; each layer is sound and locally useful; the next layer's job is to enforce the previous one's discipline; physics content does not enter the loop except by carryover from before the architecture began*.

Symptoms in the current state:

- The blueprint grew 5168 → 6805 → 7264 → 7758 → 7930 → 8008 lines across recent cycles despite repeated trim recommendations. Trimming is documented as outstanding work; the document keeps growing.
- `notes : String` fields appear at 140 sites; `notes-policy.md` documents that these should be commentary only and physics semantics should move to typed fields. The policy is in place; the migration isn't.
- The classification registry has rationales for ~25 ids; only 21 have populated `replacementTarget`. The remainder defaults to `none`. The infrastructure outpaces its content.
- The `concrete-instance-program.md` document has more lines than the substantive content of all three example files combined. The roadmap is more developed than the road.
- Three sequential cycles of audit have moved the `MathSupportAssumption` count 7 → 44 (mechanical migration) and added typed wrappers, but the headline "make the canonical instances real" recommendation has not progressed beyond honest disclosure that the instances are toys.

This is not a unique pathology to this project. Foundation-style refactors that don't periodically validate themselves against substantial new content tend to grow architecture indefinitely. The audit cycles I've been running keep finding new `provenance` fields to add, new typed wrappers, new classification axes — and each is correct in isolation. None of them, taken alone, are bookkeeping. Taken in aggregate, they are a project that prefers fixing layer N+1 to building content with layer N.

### 12.5 The single thing that would change this assessment

Three items would convert the architectural promise into substantive content. Each is bounded, scoped, and uses the new soundness in a way origin could not have:

1. **`SchwarzschildTheory.ofMetric` built from explicit `(t, r, θ, φ)` coordinates.** Define the metric tensor; *prove* `metric_well_formed` (linear algebra on a 4×4 matrix); construct `connection : ConnectionTheory metric` via `leviCivitaChristoffel` so `christoffel_eq_leviCivita` is `rfl`; compute Riemann from Christoffel; verify vacuum EFE for `r > 2M`. This *uses* `christoffel_eq_leviCivita`, `Ricci/Einstein as contractions`, and the measure-coupled action in a way the origin's looser definitions would not have permitted.

2. **A real free-Klein-Gordon `WightmanFunctionTheory` instance.** `W₂(x, y) = ∫ d^d k/(2π)^d e^{-i k·(x-y)} / (k² + m² - iε)` defined via Bochner integral; `W₄` as Wick contractions; positivity proved or imported as a single named `MathSupportAssumption`; cluster decomposition for spacelike separation. This *uses* the new `SchwartzMap` wrapping and the `PointwiseBoundaryValueRepresentative` derivation pattern.

3. **A non-vacuous SUSY harmonic oscillator.** `Q = (a + a†)/√2 · ψ + ...` on the two-mode Fock space; `H = Q·Q† + Q†·Q`; verify `[Q, H] = 0`; *compute* `Tr (-1)^F e^{-βH}` over the actual spectrum (not as a constant function). This *uses* `Z2GradedStateSpace`, `SuperchargeData.odd`, `WittenIndexFramework` non-trivially.

Any one of the three, completed, would demonstrate that the new soundness is *load-bearing* — that the typed laws actually constrain what can be built, and that the new framework admits canonical physics constructions origin's looser definitions would have allowed but not enforced. Until at least one lands, the audit's bottom-line judgment has to be:

> The new version is **genuinely sounder in foundations** and **genuinely better-disciplined in metadata**, but **roughly the same in raw physics theorem content**. The architecture is a real win waiting for content; the content has not yet arrived.

### 12.6 The criticism concretely

To put the criticism in one paragraph:

The architectural transformation between origin and the working tree is a real win on definitional soundness, type-level discipline, and structural coherence — measurable improvements that origin's "less-architected" state could not have matched. But the cycle has produced little new theorem content beyond what carried over, has acquired new structural costs (universe spaghetti, toy validation lane, metadata-faster-than-physics) that origin avoided because the relevant layers didn't exist, and shows the recurring pattern of preferring layer-N+1 fixes to layer-N content. The honest reading of the working tree is "sound foundations awaiting a payoff that hasn't started." The most useful next move is not another audit cycle or another typed wrapper, but a single completed canonical-instance — Schwarzschild from coordinates, free Klein-Gordon Wightman, or non-vacuous SUSY oscillator — that makes the new soundness load-bearing for actual physics. Without that, each new audit will keep finding more well-shaped layers to add without changing the answer to "is there genuinely more rigorous physics here?"

---

## 13. Comprehensive Recommendation: Next-Stage Structural Design and Implementation

This section is the forward-looking counterpart to §12. It recommends a structural-design correction and an implementation plan that converts the architectural transformation into substantive physics content, with governance rules that prevent the metadata-faster-than-physics pattern from recurring.

### 13.1 Strategic principle: content-driven architecture

The single rule that fixes the recurring pattern: **no new typed layer enters the codebase without a concrete instance that proves it is load-bearing**. Practical consequences:

- A new structure or typed wrapper is introduced together with at least one canonical instance that constructs an inhabitant from explicit physics data (not from another `PhysicsAssumption` or another wrapper instance).
- A new policy document (`*-policy.md`) is introduced together with at least one concrete file affected by the policy *during the same cycle*. Policies do not land before their first application.
- A new classification axis (e.g., `replacementTarget`) is introduced together with the population of at least three of its slots. Empty schemas do not land.
- An audit recommendation that introduces work for a *future* cycle is logged in `concrete-instance-program.md` or `agents-chat-resolution.md` rather than enacted as a new typed layer immediately.

This is the structural-design correction. It does not roll back any existing infrastructure. It changes what counts as "done" for a future cycle.

### 13.2 Five structural design fixes

Each item below is bounded, scoped, and has a falsifiable acceptance criterion. They are presented as design rules first and implementation second so the rule survives the implementation.

#### A. Make `PaperFileManifest` the canonical paper-file shape

Current state after the follow-up: `PaperLogic.PaperFile` provides the shared
scaffold. WeinbergWitten declares theorem-carrier maturity with metadata;
WittenConstraints declares argument-map maturity.

Design rule:

```lean
-- PaperLogic/PaperFile.lean
inductive PaperMaturity
  | stub | argumentMap | interfaceThreaded | partiallyProved | theoremCarrier
deriving DecidableEq, Repr

structure PaperFileManifest where
  paper       : PaperRecord
  maturity    : PaperMaturity
  coverage    : PaperCoverage
  claims      : List ManifestClaim
  bridges     : List BridgeHeader
  graph       : DependencyGraph
  reusableTypeDebt : List Lean.Name := []
  theorems    : List Lean.Name := []
  theoremCarrier_claim_anchors_listed :
    maturity = PaperMaturity.theoremCarrier →
      claims.map (fun c => c.statementAnchor) = theorems.map some
```

Implementation rule: every file under `Papers/` declares a manifest. Migration path: backfill WeinbergWitten (1-2 days) and WittenConstraints (half day) first; then this becomes the file-creation template. The theorem-carrier anchor invariant means level-5 maturity is a typechecking obligation, not just a coverage-record string.

**Acceptance**: `Papers/` files declare `PaperFileManifest`; `PhysicsLogicTest.lean` exercises both exemplars' manifests by name; new paper files cannot land without a manifest.

#### B. Separate domain libraries from paper files cleanly

Current state: `Papers/WeinbergWitten.lean` defines ~7 reusable physics types (`MasslessOneParticleState`, `MomentumHelicityEigenstateData`, `StressBranchSetup`, `StressForwardLimitBridge`, `TensorRotationMode`, `TensorRotationEigenmode`, `StateRotationAction`) that should live in `QFT/Smatrix/` so other paper files can use them.

Design rule: **paper files import; never define reusable physics types**. A paper file owns only the *paper-specific* setup (e.g., the spin-bound theorem chain), the manifest, and the claim wrappers.

Implementation: migrate the seven WW types to `QFT/Smatrix/OneParticleStates.lean` and `QFT/Smatrix/StressTensorRotation.lean`. WW shrinks from 908 lines to ~500. Other future papers (Coleman-Mandula, Mandelstam, Kinoshita-Lee-Nauenberg) can reuse the migrated types without importing `Papers.WeinbergWitten`.

**Acceptance**: no non-paper file imports anything from `PhysicsLogic.Papers.*`; a `PhysicsLogicTest.lean` assertion can grep-check this rule.

#### C. Bound universe parameterization by maturity

Current state: 11 files declare > 4 universes. Worst case is `WittenConstraints.lean` at 13. The cause is honest argument-map parameterization (`SYMSourceTheoryInput.{u, v, w, x, y, z, a, b, c, d}`). The cost is opaque universe inference and recurring build issues.

Design rule:

| Maturity | Universe budget | Rationale |
|---|---|---|
| stub, argumentMap | ≤ 8 universes, with an exception list entry | argument-map files genuinely parameterize over many slots |
| interfaceThreaded, partiallyProved | ≤ 4 universes | claims point at concrete interfaces; at most a few universe slots remain free |
| theoremCarrier | ≤ 2 universes | theorems are typically over `H : Type _` plus at most one auxiliary |

Implementation:

- Add `universeBudget : ℕ` to `PaperFileManifest` (or derive from `maturity`).
- Add a Lean-level check: each manifest's source file's `universe` declaration count is ≤ the manifest's budget. (This can be a `#guard` macro or a `PhysicsLogicTest.lean` assertion using `Lean.Name` reflection.)
- For the existing 11 outliers, either (i) collapse to ≤ 4 universes via specialization to `Type 0`, or (ii) declare them as level-2 manifests with an exception entry in `docs/indexes/universe-policy.md`.

**Acceptance**: the 9 currently-non-paper files at > 4 universes either drop or get level-2 manifests; paper files at level ≥ 3 obey the ≤ 4 budget.

#### D. Extend `TaxonomyIdProvenance` to `ClaimId`, `BridgeId`, `ArgumentId`, `PremiseId`

Current state after the follow-up: the known open-string `mkClaimId "..."`,
`mkBridgeId "..."`, `mkArgumentId "..."`, and `mkPremiseId "..."` call sites
have been migrated. `ClaimId` remains the highest-leverage metadata id type
because it indexes the *names of the statements* the library asserts, so new
ids should continue through the canonical/ad-hoc audited path.

Design rule: every id type that is consumed across modules carries `provenance : TaxonomyIdProvenance` and offers `mkCanonical*Id` / `mkAdhoc*Id` / legacy-stamping `mk*Id` constructors. `IsAudited` is the load-bearing predicate downstream consumers may require.

Implementation:

- Done for the known surface: `CanonicalClaimId`, `CanonicalBridgeId`,
  `CanonicalArgumentId`, and `CanonicalPremiseId` now cover the existing
  paper/misconception/benchmark ids.
- Done: `ClaimId`/`BridgeId`/`ArgumentId`/`PremiseId` carry
  `provenance : TaxonomyIdProvenance := TaxonomyIdProvenance.legacyString`.
- Done: canonical/ad-hoc constructors and `_isAudited` theorems match the
  `Paradigm`/`Concept`/`Framework` pattern.
- Done for existing call sites: the scan for open-string claim/bridge/argument/
  premise constructors under `PhysicsLogic/` returns zero hits.

**Acceptance**: zero open-string `mkClaimId "..."` calls remain; `CanonicalClaimId` enum has at least the claims of all level-≥-3 paper manifests.

#### E. Cap and prune the metadata catalog

Current state: 174 `SourceClaim` records; 14-doc atlas; 8008-line blueprint; 25 classified AssumptionIds; ~899 `AssumptionId.*` defs in `Assumptions.lean` (the catalog is sparse — most ids are listed but not classified). The metadata grows monotonically.

Design rule: **the metadata catalog has a budget. Items that aren't consumed get retired.**

Concrete budgets:

- `AssumptionId.*` defs: cap at 200. Currently ~899. Most are unique to a single call site; many are stale. Retire ids whose call-site count is 0.
- `notes : String` fields: cap at 50 sites. Currently 140. The `notes-policy.md` policy says these are commentary-only; many sites encode physics intent that should be typed references. Audit and migrate.
- `docs/indexes/`: cap at 12 files. Currently 14. Consolidate `paradigms.md`, `frameworks.md`, `claims.md` if they duplicate the inductive enums in `Philosophy/Basic.lean` and the `CanonicalClaimId` enum from item D.
- Blueprint: hard cap at 3000 lines. Currently 8008. Trim per the §6 plan; refuse to land additions that push it past 3000 in a single PR.

Implementation: a one-time pruning pass in a single PR. Then the cap is documented in `architecture-spec.md` and enforced at code review.

**Acceptance**: counts at or below the budgets above; the budgets become the contract for future cycles.

### 13.3 Implementation plan (next 8-12 weeks)

The plan below is organized to *interleave content with structure* — each implementation block produces both a structural improvement and at least one piece of substantive physics content. This is the rule from §13.1 made operational.

#### Block 1 (weeks 1-3): Schwarzschild canonical instance + manifest framework

- Implement `PaperFileManifest` per §13.2.A.
- Backfill WeinbergWitten manifest (level 5) and WittenConstraints manifest (level 2).
- Build `SchwarzschildTheory.ofMetric` per §6.2.1: explicit `(t, r, θ, φ)` metric tensor; *prove* `metric_well_formed` from the explicit 4×4 matrix; construct `connection : ConnectionTheory metric` so `christoffel_eq_leviCivita` is `rfl`; compute Riemann from Christoffel; verify vacuum EFE for `r > 2M`.
- Replace `Examples/SchwarzschildBlackHole.lean` (45 lines, wrapper) with the constructor (~300-500 lines, real geometric chain).
- Migrate the seven WW reusable types to `QFT/Smatrix/` per §13.2.B.

This block delivers: one paper-tier manifest framework, one canonical instance using metric/Christoffel/Riemann/Einstein coherence non-trivially, and one cleanup (WW shrinks). The Schwarzschild constructor is the load-bearing test that the new soundness paid off.

**Acceptance**: `lake build PhysicsLogic` green; `Examples/SchwarzschildBlackHole.lean` derives the geometric chain from explicit coordinates; `metric_well_formed` is no longer a `PhysicsAssumption` for the canonical case; `PaperFileManifest` declared by both exemplars; `PhysicsLogicTest` exercises both manifests.

#### Block 2 (weeks 4-6): Free Klein-Gordon Wightman + universe-budget enforcement

- Build `Examples/KleinGordonFreeField.lean` per §6.2.2: `W₂(x, y) = ∫ d^d k/(2π)^d e^{-i k·(x-y)} / (k² + m² - iε)` via Bochner integral; `W₄` as Wick contractions; positivity proved or imported as a single named `MathSupportAssumption`; cluster decomposition for spacelike separation; Poincaré covariance.
- Replace `Examples/WightmanZero.lean` with this real instance (or keep both — the zero is a degenerate-case test).
- Implement universe-budget check per §13.2.C: add a Lean-level assertion against each manifest's source file. Apply to existing files; collapse the four 7-universe gauge-theory files to ≤ 4.

This block delivers: one canonical Wightman instance using `SchwartzMap`/`Bochner` non-trivially, one structural enforcement of universe budgets, and per-file collapse of legacy files.

**Acceptance**: a non-trivial `WightmanFunctionTheory` instance builds; universe-budget assertion in `PhysicsLogicTest` passes for all paper files; the 7-universe gauge-theory files collapse to ≤ 4.

#### Block 3 (weeks 7-9): Non-vacuous SUSY harmonic oscillator

- Split `Examples/SUSYQuantumMechanics.lean` per §6.2.3: keep `TwoModeFermionFock.lean` (the validated `Z2GradedStateSpace` content); add `SUSYHarmonicOscillator.lean` with a *real* supercharge `Q = (a + a†)/√2 · ψ + ...`, computed `H = Q·Q† + Q†·Q`, verified `[Q, H] = 0`, and *computed* `Tr (-1)^F e^{-βH}` over the actual spectrum.

This block delivers: one canonical SUSY instance using `Z2GradedStateSpace`/`SuperchargeData.odd`/`WittenIndexFramework` non-trivially.

**Acceptance**: `WittenIndexNonzero` is computed from a real Hamiltonian spectrum, not assumed; zero open-string `mkClaimId` calls; `CanonicalClaimId` covers all level-≥-3 paper claims.

#### Block 4 (weeks 10-12): Catalog prune + blueprint trim + level-4 promotion exemplar

- One-time pruning pass per §13.2.E: retire stale `AssumptionId` defs (target: cap at 200); migrate `notes : String` physics-intent sites to typed fields (target: cap at 50); consolidate `docs/indexes/` (target: ≤ 12 files); trim blueprint to ≤ 3000 lines.
- Promote one WittenConstraints claim from level 2 to level 4 per §11.6: pick the `WittenIndexBetaIndependent` claim with a finite-spectrum input, prove it from explicit pairing data, attach the typed `FormalClaim` via `withMaturity .partiallyProved`. This exercises the promotion path before tackling SU(2)/T^3.

This block delivers: structural cleanup on the metadata side, plus one concrete promotion exemplar showing how level-2 argument-map claims become level-4 partially-proved claims without rewriting the claim graph.

**Acceptance**: catalog/blueprint/atlas at or under their budgets; one WittenConstraints claim sits at `partiallyProved` with a real Lean theorem behind it.

### 13.4 Governance rules to prevent recurrence

The §12.4 critique observed a pattern: each cycle adds another typed layer; the next layer's job is to enforce the previous one's discipline; physics content does not enter the loop. The rules below prevent the pattern.

1. **Quantitative budgets.** Every catalog axis with growth potential gets a numerical cap, not just a policy. `AssumptionId.*` ≤ 200; `notes : String` ≤ 50; `docs/indexes/` ≤ 12; blueprint ≤ 3000 lines; `> 4` universe files ≤ 0 outside the explicit exception list. The caps are documented in `architecture-spec.md` and refused at code review.
2. **Each cycle must produce at least one concrete physics instance.** A cycle that is purely architectural (typed wrappers, classification, metadata) without one new canonical instance, theorem, or proven claim is closed without the architectural changes landing. This is the §13.1 principle made enforceable.
3. **No dead schemas.** A new field defaulting to `none` (like `replacementTarget`) requires at least three populated entries in the same PR. Empty fields land only with their first three values.
4. **Audit cycles produce work logs, not new typed layers.** Audit findings go into `agents-chat-resolution.md`; substantive disposition (typed wrappers, registry changes) requires a separate implementation cycle that follows rule 2. Audit and implementation should be separate PRs.
5. **Paper formalization paradigm is fixed by `PaperMaturity`.** A paper file must declare its maturity at file creation; promotions use `withMaturity` annotations; demotions are not allowed without explicit review. The paradigm is no longer ad-hoc.

### 13.5 What to deprioritize or stop

Some items in active circulation are net-negative until §13.1's content rule is met. These should be paused, not abandoned.

1. **Further audit cycles on the same axes.** Three rounds of finding "X is still not migrated" / "Y is still parameterized" / "Z still has open strings" have moved each metric, but the bottom-line answer to "is there genuinely more physics here?" has not changed. A fourth round on the same axes is unlikely to change the answer.
2. **New typed wrappers without consumers.** No new `MathSupportAssumption`-style mechanism, no new `TaxonomyIdProvenance`-style soundness fix, no new `PaperLogic` records, until at least one of the §13.3 Block 1-3 instances has landed. The existing infrastructure is sufficient — what it needs is content.
3. **Blueprint accretion.** Hard-stop on adding new blueprint sections. Trim-only mode until the file reaches ≤ 3000 lines.
4. **`notes : String` additions.** Hard-stop on adding new `notes : String` fields anywhere in the codebase. Existing 140 sites become the migration target, not the floor.
5. **Argument-map paper files at level 2.** The WittenConstraints exemplar is sufficient. New paper formalizations should target level 3 or higher unless the underlying physics infrastructure genuinely doesn't exist (the original justification for argument-map mode).

### 13.6 Quantitative targets for the next cycle

Set these targets at cycle start so progress is unambiguous at cycle end.

| Axis | Now | Target after Block 1 | Target after Block 4 |
|---|---|---|---|
| Canonical-instance modules with real construction | 0 canonical / 1 finite SUSY validation | 1 (Schwarzschild) | 3 (KG, SUSY oscillator added) |
| Files with > 4 universes | 9 | 9 | ≤ exception list |
| Open-string `mkClaimId "..."` sites | 0 | 0 | 0 |
| `AssumptionId.*` defs | ~899 | ~899 | ≤ 200 |
| `notes : String` field sites | 140 | 140 | ≤ 50 |
| `docs/indexes/` files | 14 | 14 | ≤ 12 |
| Blueprint lines | 8008 | 8008 | ≤ 3000 |
| `PaperFileManifest`-using paper files | 2 (WW, WC) | 2 (WW, WC) | all `Papers/*.lean` |
| Paper at maturity ≥ partiallyProved | 0 | 0 | 1 (WC level-4 promotion) |

### 13.7 Why this design correction works

The §12 criticism diagnosed two coupled problems: (a) physics content stalled while metadata grew; (b) each cycle's audit work fed into more architecture rather than more physics. The recommendation above corrects both by binding architecture to content (§13.1) and capping the catalog (§13.2.E + §13.4).

The interleaved implementation plan (§13.3) ensures every cycle produces at least one canonical instance, so the soundness machinery becomes load-bearing as the cycle progresses rather than waiting for "Phase 2 someday." The governance rules (§13.4) make the content-architecture binding enforceable rather than aspirational. The quantitative targets (§13.6) make cycle-end progress unambiguous.

The key conceptual move: **stop treating "the architecture is sound" and "the architecture is useful" as the same claim**. The current cycle has paid off the first; the next cycle needs to pay off the second. A single completed Schwarzschild constructor proves more about whether the new soundness is real than another round of typed wrappers ever can.

### 13.8 Closing

The library has spent the last several cycles building the right *foundations*. The next cycle should be the one that builds the first *building*. Schwarzschild from coordinates is the right first building because it exercises the deepest part of the new architecture (metric → connection → curvature → Einstein) with the least mathematical-infrastructure overhead. Once it lands, the architectural transformation will be visibly load-bearing, and the next decision (KG Wightman? SUSY oscillator? WittenConstraints level-4 promotion?) becomes a content decision rather than an architectural one.

If a future audit asks "where did the new architecture pay off?", the right answer should be a list of canonical instances rather than a list of typed wrappers. This recommendation is the route from one to the other.

### 13.9 Codex follow-up to §§12-13

The structural concerns that were tractable in this pass are now addressed:

- Open-string `mkClaimId "..."` sites are now zero under `PhysicsLogic/`.
- `PaperFileManifest` use moved from 0 to 2: Weinberg-Witten and
  WittenConstraints both declare manifests, and `PhysicsLogicTest.lean`
  exercises both.
- The finite paired-spectrum SUSY-QM example is a real positive validation of
  the supercharge/Hamiltonian/Witten-index interface. It is still intentionally
  not counted as the canonical infinite-dimensional oscillator.
- The blueprint and stable docs now describe canonical/ad-hoc/legacy id
  discipline for claim/bridge/argument/premise ids, not only
  paradigm/framework/concept ids.

The central §§12-13 criticism remains a content frontier, not a syntax defect:
the next major block should be a canonical construction, with explicit-metric
Schwarzschild still the best first target. No new CI was introduced.
