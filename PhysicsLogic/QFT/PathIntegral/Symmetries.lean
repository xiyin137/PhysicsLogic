-- ModularPhysics/Core/QFT/PathIntegral/Symmetries.lean
-- Symmetries of the path integral
--
-- A symmetry is a field transformation that leaves the physics invariant.
-- Key concepts:
-- - Global symmetry: S[σ·φ] = S[φ] AND Dσ·φ = Dφ → path integral invariant
-- - Noether's theorem: continuous global symmetry → conserved current
-- - Gauge symmetry: local version requiring connection (gauge field)
-- - Spontaneous symmetry breaking: action invariant, vacuum not
-- - Anomalies: classical symmetry broken by quantum effects (measure)
import PhysicsLogic.QFT.PathIntegral.PathIntegrals
import PhysicsLogic.PaperLogic.Support
import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace PhysicsLogic.QFT.PathIntegral

open PhysicsLogic.PaperLogic


/- ============= SYMMETRY TRANSFORMATIONS ============= -/

/-- Symmetry transformation on field space: a map φ → σ(φ). -/
structure SymmetryTransform (F : Type*) where
  /-- The transformation φ → σ(φ) -/
  transform : F → F

/-- Symmetry group structure: symmetries compose, have identities and inverses. -/
structure SymmetryGroup (F : Type*) where
  /-- Composition of symmetry transformations -/
  compose : SymmetryTransform F → SymmetryTransform F → SymmetryTransform F
  /-- Identity transformation -/
  identity : SymmetryTransform F
  /-- Inverse of a transformation -/
  inverse : SymmetryTransform F → SymmetryTransform F
  /-- Identity acts trivially -/
  identity_transform : ∀ (φ : F), identity.transform φ = φ
  /-- Composition is associative as an action on field configurations. -/
  assoc : ∀ (σ τ υ : SymmetryTransform F) (φ : F),
    (compose (compose σ τ) υ).transform φ =
      (compose σ (compose τ υ)).transform φ
  /-- Identity is also a left identity for composition. -/
  left_identity : ∀ (σ : SymmetryTransform F) (φ : F),
    (compose identity σ).transform φ = σ.transform φ
  /-- Identity is a right identity for composition. -/
  right_identity : ∀ (σ : SymmetryTransform F) (φ : F),
    (compose σ identity).transform φ = σ.transform φ
  /-- Inverse is left inverse -/
  left_inv : ∀ (σ : SymmetryTransform F) (φ : F),
    (compose (inverse σ) σ).transform φ = identity.transform φ
  /-- Inverse is right inverse. -/
  right_inv : ∀ (σ : SymmetryTransform F) (φ : F),
    (compose σ (inverse σ)).transform φ = identity.transform φ

/-- Witness that the action is invariant under a symmetry: `S[σ(φ)] = S[φ]` for all fields. -/
structure ActionInvariant {F : Type*} (S : ActionFunctional F) (σ : SymmetryTransform F) where
  action_eq : ∀ φ, S.eval (σ.transform φ) = S.eval φ

/-- Measure is invariant under symmetry: ∫ Dφ f(σ(φ)) = ∫ Dφ f(φ).
    When this fails (measure NOT invariant), we have a quantum anomaly. -/
structure MeasureInvariant {F : Type*} (μ : FieldMeasure F) (σ : SymmetryTransform F) where
  measure_eq : ∀ (f : F → ℂ), μ.integrate (f ∘ σ.transform) = μ.integrate f

/-- Full symmetry: both action and measure are invariant.
    Only full symmetries are true quantum symmetries. -/
structure InvariantSymmetry {F : Type*}
    (S : ActionFunctional F) (μ : FieldMeasure F) where
  /-- The underlying symmetry transformation -/
  toSymmetryTransform : SymmetryTransform F
  /-- Action is invariant -/
  action_invariant : ActionInvariant S toSymmetryTransform
  /-- Measure is invariant (if this fails, we have an anomaly) -/
  measure_invariant : MeasureInvariant μ toSymmetryTransform

/-- Under an action symmetry, the Feynman weight is pointwise invariant. -/
theorem symmetry_preserves_weight {F : Type*}
    (pid : PathIntegralData F)
    (σ : InvariantSymmetry pid.action pid.measure)
    (ℏ : ActionScale) :
    ∀ φ,
      Complex.exp
          (Complex.I *
            (((pid.action.eval (σ.toSymmetryTransform.transform φ)).value / ℏ.value : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((pid.action.eval φ).value / ℏ.value : ℝ) : ℂ)) := by
  intro φ
  simp [σ.action_invariant.action_eq φ]

/-- Path integral is invariant under a full symmetry -/
theorem path_integral_symmetry {F : Type*}
    (pid : PathIntegralData F)
    (σ : InvariantSymmetry pid.action pid.measure)
    (ℏ : ActionScale) :
    pid.measure.integrate
      (fun φ =>
        Complex.exp
          (Complex.I *
            (((pid.action.eval (σ.toSymmetryTransform.transform φ)).value / ℏ.value : ℝ) : ℂ))) =
    pathIntegral pid ℏ := by
  have h_measure :
      pid.measure.integrate
        ((fun φ => Complex.exp (Complex.I * (((pid.action.eval φ).value / ℏ.value : ℝ) : ℂ))) ∘
          σ.toSymmetryTransform.transform) =
      pid.measure.integrate
        (fun φ => Complex.exp (Complex.I * (((pid.action.eval φ).value / ℏ.value : ℝ) : ℂ))) :=
    σ.measure_invariant.measure_eq
      (fun φ => Complex.exp (Complex.I * (((pid.action.eval φ).value / ℏ.value : ℝ) : ℂ)))
  simpa [Function.comp, pathIntegral] using h_measure

/-- Observable transforms under symmetry by pullback:
    O'(φ) = O(σ(φ)) -/
def observable_transform {F : Type*} (O : F → ℂ) (σ : SymmetryTransform F) : F → ℂ :=
  O ∘ σ.transform

/- ============= NOETHER'S THEOREM ============= -/

/-- Canonical path-integral on-shell predicate: the first variation of the
    selected action vanishes at `φ` for every one-parameter variation through
    `φ`.  Model-specific differential equations should be derived from this
    predicate rather than stored as an arbitrary `F → Prop`. -/
structure StationaryPathAction {F : Type*} (S : ActionFunctional F) (φ : F) : Prop where
  /-- Every one-parameter variation through `φ` has zero first action variation. -/
  first_variation_zero : ∀ variation : ℝ → F,
    variation 0 = φ →
      deriv (fun ε => (S.eval (variation ε)).value) 0 = 0

/-- Continuous symmetry: a one-parameter family of transformations σ(t).
    The parameter t ∈ ℝ parameterizes the symmetry group element.
    Examples: rotation by angle θ, translation by distance a, phase rotation by α. -/
structure ContinuousSymmetry (F : Type*) (S : ActionFunctional F) where
  /-- One-parameter family of transformations -/
  family : ℝ → SymmetryTransform F
  /-- t = 0 is the identity -/
  identity_at_zero : ∀ φ, (family 0).transform φ = φ
  /-- Each element preserves the action -/
  action_invariant : ∀ t, ActionInvariant S (family t)

/-- Noether-current data for a fixed action and continuous symmetry.
    If `S[σ_t(φ)] = S[φ]` for all `t`, Noether's theorem gives a current `J^μ`
    conserved on shell (`∂_μ J^μ = 0` when equations of motion are satisfied).

    Examples:
    - Time translation → energy conservation
    - Space translation → momentum conservation
    - Rotation → angular momentum conservation
    - U(1) phase rotation → charge conservation -/
structure NoetherCurrentData (F : Type*) (M : Type*) (d : ℕ)
    (S : ActionFunctional F) where
  /-- The continuous symmetry of `S`. -/
  symmetry : ContinuousSymmetry F S
  /-- The Noether current `J^μ(x)` for a field configuration. -/
  current : F → M → (Fin d → ℝ)
  /-- Divergence operator `∂_μ J^μ`. -/
  divergence : (M → (Fin d → ℝ)) → (M → ℝ)
  /-- Current conservation at stationary points of the selected action. -/
  conservation_at_stationary_action : ∀ (φ : F) (x : M),
    StationaryPathAction S φ → divergence (current φ) x = 0

/- ============= GAUGE SYMMETRY ============= -/

/-- Internal symmetry: acts on field values, not spacetime coordinates.
    φ(x) → R(g) · φ(x) where g is a group element and R is a representation. -/
structure InternalSymmetry (V : Type*) (G : Type*) [Group G] where
  /-- Group action on the field value space -/
  action : G → V → V
  identity_action : ∀ v, action 1 v = v
  compatible_mul : ∀ g h v, action (g * h) v = action g (action h v)

/-- Gauge symmetry: local version of internal symmetry.
    The group element g(x) can vary from point to point.
    This requires a connection (gauge field) A_μ to define derivatives.

    φ(x) → g(x) · φ(x)    (matter field transforms)
    A_μ → g A_μ g⁻¹ + g ∂_μ g⁻¹    (gauge field transforms) -/
structure GaugeSymmetryData (M V G : Type*) [Group G] where
  /-- Internal symmetry data -/
  internal : InternalSymmetry V G
  /-- Local gauge transformations: spacetime-dependent group elements -/
  local_transform : (M → G) → FieldConfig M V → FieldConfig M V
  local_identity :
    ∀ φ, local_transform (fun _ => 1) φ = φ
  local_compatible_mul :
    ∀ g h φ,
      local_transform (fun x => g x * h x) φ =
        local_transform g (local_transform h φ)

/-- Spontaneous symmetry breaking: the action is invariant but the vacuum
    state is not invariant. Goldstone conclusions require additional analytic
    and spectral hypotheses; they are represented separately below rather than
    silently inferred from this field-theoretic slogan. -/
structure SpontaneouslyBrokenSymmetry (F : Type*)
    (S : ActionFunctional F) where
  /-- The symmetry transformation -/
  toSymmetryTransform : SymmetryTransform F
  /-- Action is invariant under the symmetry -/
  action_invariant : ActionInvariant S toSymmetryTransform
  /-- There exists a vacuum that breaks the symmetry -/
  vacuum_not_invariant : ∃ φ_vac : F, toSymmetryTransform.transform φ_vac ≠ φ_vac

/-- A broken continuous symmetry produces a nontrivial action-degenerate point
    on the vacuum orbit. This is the path-integral symmetry statement available
    from the data above; it is not the full Goldstone theorem. -/
theorem broken_continuous_symmetry_orbit_degeneracy {F : Type*}
    (S : ActionFunctional F)
    (sbs : SpontaneouslyBrokenSymmetry F S)
    (cs : ContinuousSymmetry F S)
    (h_family_breaks : ∃ t : ℝ, t ≠ 0 ∧
      (cs.family t).transform = sbs.toSymmetryTransform.transform) :
    -- The symmetry-rotated vacuum has the same action.
    ∃ (φ_vac : F), sbs.toSymmetryTransform.transform φ_vac ≠ φ_vac ∧
      S.eval (sbs.toSymmetryTransform.transform φ_vac) = S.eval φ_vac := by
  obtain ⟨t, _h_t_nonzero, h_family_eq⟩ := h_family_breaks
  obtain ⟨φ_vac, h_neq⟩ := sbs.vacuum_not_invariant
  have h_action := (cs.action_invariant t).action_eq φ_vac
  exact ⟨φ_vac, h_neq, by simpa [h_family_eq] using h_action⟩

/-- Supported Goldstone-mode conclusion data.

    The full Goldstone theorem is not derived merely from the definition of a
    broken symmetry. It requires locality/current hypotheses, spectral
    positivity or Hilbert-space input, and a distinction between genuine global
    symmetry and gauge redundancy. This structure records those extra
    hypotheses explicitly and packages the imported or assumed conclusion. -/
structure GoldstoneModeConclusion (F Mode : Type*) (S : ActionFunctional F) where
  continuousSymmetry : ContinuousSymmetry F S
  brokenSymmetry : SpontaneouslyBrokenSymmetry F S
  brokenGeneratorInFamily : ∃ t : ℝ, t ≠ 0 ∧
    (continuousSymmetry.family t).transform =
      brokenSymmetry.toSymmetryTransform.transform
  energyGap : Mode -> ℝ
  /-- Typed carrier for modes produced by the broken Noether current. -/
  CurrentGeneratedMode : Type*
  /-- Forgetful map from current-generated witnesses to ambient modes. -/
  modeOfCurrentGeneratedMode : CurrentGeneratedMode -> Mode
  /-- Support for the current-generation identification of each witness. -/
  currentGenerationSupport : CurrentGeneratedMode -> SupportId
  /-- Local current/operator hypothesis used by the imported Goldstone result. -/
  currentLocalitySupport : SupportId
  /-- Spectral positivity/Hilbert-space hypothesis used by the imported
      Goldstone result. -/
  spectralPositivitySupport : SupportId
  /-- Support that the broken transformation is a genuine global symmetry, not
      gauge redundancy. -/
  globalSymmetryNotGaugeSupport : SupportId
  /-- Spectral positivity is data-dependent: every candidate mode has
      non-negative energy gap in the selected representation. -/
  spectral_positivity : ∀ candidate : Mode, energyGap candidate ≥ 0
  /-- Bibliographic or benchmark support for the imported Goldstone theorem. -/
  conclusionSupport : SupportId
  /-- Supported Goldstone conclusion: a current-generated gapless witness exists. -/
  gapless_currentGeneratedMode_exists :
    ∃ witness : CurrentGeneratedMode, energyGap (modeOfCurrentGeneratedMode witness) = 0

namespace GoldstoneModeConclusion

/-- Data witnessing that a mode is generated by the broken current. -/
structure CurrentGeneratedModeWitness {F Mode : Type*} {S : ActionFunctional F}
    (data : GoldstoneModeConclusion F Mode S) (mode : Mode) where
  /-- The explicit current-generated witness whose ambient mode is `mode`. -/
  witness : data.CurrentGeneratedMode
  /-- The witness maps to the selected ambient mode. -/
  mode_eq : data.modeOfCurrentGeneratedMode witness = mode

/-- Derived predicate view: a mode is generated by the broken current when it
is the image of an explicit current-generated witness. -/
abbrev generatedByBrokenCurrent {F Mode : Type*} {S : ActionFunctional F}
    (data : GoldstoneModeConclusion F Mode S) (mode : Mode) :=
  Nonempty (CurrentGeneratedModeWitness data mode)

/-- Paper-facing Goldstone conclusion in ambient-mode form. -/
theorem gapless_mode_exists {F Mode : Type*} {S : ActionFunctional F}
    (data : GoldstoneModeConclusion F Mode S) :
    ∃ mode : Mode, data.generatedByBrokenCurrent mode ∧ data.energyGap mode = 0 := by
  obtain ⟨witness, h_gapless⟩ := data.gapless_currentGeneratedMode_exists
  exact ⟨data.modeOfCurrentGeneratedMode witness, ⟨⟨witness, rfl⟩⟩, h_gapless⟩

end GoldstoneModeConclusion

/- ============= ANOMALIES ============= -/

/-- Quantum anomaly: a classical symmetry that is broken by quantum effects.
    Specifically: the action is invariant but the measure is NOT.

    S[σ(φ)] = S[φ]  but  Dσ(φ) ≠ Dφ

    Examples:
    - Chiral anomaly: axial U(1) symmetry broken by fermion measure
    - Conformal anomaly: scale invariance broken by UV regularization
    - Gravitational anomaly: diffeomorphism invariance in certain dimensions

    Anomalies have deep physical consequences:
    - π⁰ → γγ decay rate (chiral anomaly)
    - Consistency constraints on gauge theories (anomaly cancellation)
    - 't Hooft anomaly matching conditions -/
structure QuantumAnomaly (F : Type*) where
  /-- The classically symmetric action -/
  action : ActionFunctional F
  /-- The measure -/
  measure : FieldMeasure F
  /-- The classical symmetry transformation -/
  symmetry : SymmetryTransform F
  /-- Action IS invariant (classical symmetry) -/
  action_invariant : ActionInvariant action symmetry
  /-- Observable that detects failure of measure invariance. -/
  anomalousObservable : F → ℂ
  /-- The path-integral measure changes on the anomalous observable. -/
  measure_anomaly :
    measure.integrate (anomalousObservable ∘ symmetry.transform) ≠
      measure.integrate anomalousObservable

end PhysicsLogic.QFT.PathIntegral
