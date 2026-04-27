import PhysicsLogic.Examples.CanonicalInstanceAudit
import PhysicsLogic.QFT.Wightman.WightmanFunctions
import Mathlib.Tactic

/-!
# Integrated One-Mode Wightman Example

This is a non-paper validation example for the distributional Wightman API. It
builds a nonzero smeared two-point functional from Mathlib Schwartz-space
integrals and scalar smeared field operators.

It is deliberately not advertised as the free Klein-Gordon Wightman theory.
The typed audit at the end records the canonical Wightman/Klein-Gordon
capabilities that are still absent.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.IntegratedOneModeWightman

open PhysicsLogic.Quantum
open PhysicsLogic.QFT.Wightman
open PhysicsLogic.PaperLogic
open MeasureTheory
open scoped SchwartzMap

universe u

/-- Zero Schwartz test function, used only for the empty pointwise regularity
representative. -/
noncomputable def zeroSchwartzFunction (d : ℕ) : SchwartzFunction d where
  profile := 0
  support := ∅
  support_contains_nonzero := by
    intro x hx
    simp at hx

/-- Integration of the Mathlib Schwartz profile over the spacetime carrier. -/
noncomputable def profileIntegralCLM (d : ℕ) :
    SchwartzMap (Fin d → ℝ) ℂ →L[ℝ] ℂ :=
  SchwartzMap.integralCLM ℝ (volume : Measure (Fin d → ℝ))

/-- Integral of a physics-facing Schwartz test function. -/
noncomputable def profileIntegral {d : ℕ} (f : SchwartzFunction d) : ℂ :=
  profileIntegralCLM d f.profile

/-- Smeared field operator acting by the scalar integral of the smearing
profile. This is a genuine operator-valued distribution model, albeit a very
small one: each smearing gives a scalar operator on the Hilbert space. -/
noncomputable def integratedScalarSmearedOperator
    (H : Type u) [QuantumStateSpace H] {d : ℕ} (f : SchwartzFunction d) :
    SmearedFieldOperator H d where
  domain := Set.univ
  domain_nonempty := ⟨0, by simp⟩
  domain_dense := by simp
  domain_smul_add := by simp
  apply := fun ψ => profileIntegral f • ψ
  preserves_domain := by simp
  linear_on_domain := by
    intro a ψ χ _hψ _hχ
    simp [smul_add, smul_smul, mul_comm]
  linear := by
    intro a ψ χ
    simp [smul_add, smul_smul, mul_comm]

/-- Operator-valued distribution assigning the scalar integrated operator to
each Schwartz smearing. -/
noncomputable def integratedScalarFieldDistribution
    (H : Type u) [QuantumStateSpace H] (d : ℕ) : FieldDistribution H d where
  toSmeared := fun f => integratedScalarSmearedOperator H f

/-- Rank-one smeared two-point Wightman distribution:
`W₂(f,g) = (∫ f) (∫ g)`. -/
noncomputable def rankOneTwoPointDistribution (d : ℕ) :
    ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => SchwartzMap (Fin d → ℝ) ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℂ).compContinuousLinearMap
    (fun _ => profileIntegralCLM d)

/-- Wightman distributions for the integrated one-mode example. Only the
two-point distribution is populated; other arities are zero. -/
noncomputable def integratedWightmanDistribution
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    FieldDistribution H d → (n : ℕ) →
      ContinuousMultilinearMap ℝ
        (fun _ : Fin n => SchwartzMap (Fin d → ℝ) ℂ) ℂ :=
  fun _ n =>
    match n with
    | 2 => rankOneTwoPointDistribution d
    | _ => 0

/-- Pointwise boundary-value notation is intentionally unavailable for this
example. The primary object is the smeared distribution. -/
noncomputable def noPointwiseBoundaryValueRepresentative
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    PointwiseBoundaryValueRepresentative H d
      (integratedWightmanDistribution H d) where
  value := fun _ _ _ => 0
  regularityDomain := fun _ => ∅
  approximationTests := fun _ _ _ _ _ => zeroSchwartzFunction d
  distributional_boundary_limit := by
    intro phi n points hregular
    simp at hregular

/-- Wightman-function theory for the integrated one-mode example. -/
noncomputable def integratedWightmanFunctionTheory
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    WightmanFunctionTheory H d where
  wightmanDistribution := integratedWightmanDistribution H d
  feynmanTwoPointFunctional := fun _ f g => profileIntegral f * profileIntegral g
  pointwiseBoundaryValueRep := noPointwiseBoundaryValueRepresentative H d

theorem rankOneTwoPointDistribution_apply_pair
    (d : ℕ) (f g : SchwartzMap (Fin d → ℝ) ℂ) :
    rankOneTwoPointDistribution d (fun i : Fin 2 => if i = 0 then f else g) =
      profileIntegralCLM d f * profileIntegralCLM d g := by
  change (∏ i : Fin 2,
      profileIntegralCLM d ((fun i : Fin 2 => if i = 0 then f else g) i)) = _
  simp [Fin.prod_univ_two]

theorem integrated_smearedTwoPoint_eq
    (H : Type u) [QuantumStateSpace H] (d : ℕ)
    (phi : FieldDistribution H d) (f g : SchwartzFunction d) :
    (integratedWightmanFunctionTheory H d).smearedTwoPointWightman phi f g =
      profileIntegral f * profileIntegral g := by
  change rankOneTwoPointDistribution d
      (fun i : Fin 2 => if i = 0 then f.profile else g.profile) =
    profileIntegral f * profileIntegral g
  exact rankOneTwoPointDistribution_apply_pair d f.profile g.profile

theorem integrated_no_pointwise_regular
    (H : Type u) [QuantumStateSpace H] (d n : ℕ)
    (points : Fin n → (Fin d → ℝ)) :
    ¬ (integratedWightmanFunctionTheory H d).pointwiseRegular n points := by
  simp [WightmanFunctionTheory.pointwiseRegular,
    integratedWightmanFunctionTheory, noPointwiseBoundaryValueRepresentative]

/-- A concrete nonzero test input for the rank-one distribution is represented
by a Schwartz function with nonzero integral. The existence of such a test can
come from Mathlib or from a later explicit bump/Gaussian construction. -/
structure NonzeroIntegratedTest (d : ℕ) where
  test : SchwartzFunction d
  integral_ne_zero : profileIntegral test ≠ 0

theorem rankOneTwoPoint_nonzero_of_test
    {d : ℕ} (witness : NonzeroIntegratedTest d) :
    rankOneTwoPointDistribution d (fun _ : Fin 2 => witness.test.profile) ≠ 0 := by
  rw [show rankOneTwoPointDistribution d (fun _ : Fin 2 => witness.test.profile) =
      profileIntegralCLM d witness.test.profile *
        profileIntegralCLM d witness.test.profile by
    change (∏ i : Fin 2,
        profileIntegralCLM d ((fun _ : Fin 2 => witness.test.profile) i)) = _
    simp [pow_two]]
  exact mul_ne_zero witness.integral_ne_zero witness.integral_ne_zero

theorem integrated_smearedTwoPoint_nonzero_of_test
    (H : Type u) [QuantumStateSpace H] {d : ℕ}
    (witness : NonzeroIntegratedTest d) :
    (integratedWightmanFunctionTheory H d).smearedTwoPointWightman
      (integratedScalarFieldDistribution H d) witness.test witness.test ≠ 0 := by
  rw [integrated_smearedTwoPoint_eq]
  exact mul_ne_zero witness.integral_ne_zero witness.integral_ne_zero

/-- Capabilities actually validated by this small example. -/
inductive IntegratedOneModeValidatedCapability where
  | scalarSmearedFieldOperators
  | nonzeroDistributionalTwoPoint
  | noPointwiseBoundaryClaim
  | mathlibSchwartzIntegral
deriving DecidableEq, Repr

/-- Canonical free-field capabilities that this example does not yet provide. -/
inductive IntegratedOneModeMissingCanonicalCapability where
  | kleinGordonEquation
  | spectralCondition
  | poincareCovariance
  | wightmanPositivity
  | clusterDecomposition
deriving DecidableEq, Repr

/-- Typed audit for the example scope, avoiding prose-only status claims. -/
structure IntegratedOneModeAudit where
  validated : List IntegratedOneModeValidatedCapability
  missingCanonical : List IntegratedOneModeMissingCanonicalCapability
  validatesNonzeroTwoPoint :
    IntegratedOneModeValidatedCapability.nonzeroDistributionalTwoPoint ∈ validated
  recordsMissingKleinGordon :
    IntegratedOneModeMissingCanonicalCapability.kleinGordonEquation ∈ missingCanonical

def integratedOneModeAudit : IntegratedOneModeAudit where
  validated :=
    [ .scalarSmearedFieldOperators,
      .nonzeroDistributionalTwoPoint,
      .noPointwiseBoundaryClaim,
      .mathlibSchwartzIntegral ]
  missingCanonical :=
    [ .kleinGordonEquation,
      .spectralCondition,
      .poincareCovariance,
      .wightmanPositivity,
      .clusterDecomposition ]
  validatesNonzeroTwoPoint := by simp
  recordsMissingKleinGordon := by simp

/-- Generic canonical-instance audit for the integrated one-mode example.
This is the reusable Stage-1 audit shape that later Schwarzschild,
Klein-Gordon, and Maxwell examples should follow. -/
def integratedOneModeCanonicalAudit :
    CanonicalInstanceAudit
      IntegratedOneModeValidatedCapability
      IntegratedOneModeMissingCanonicalCapability where
  exampleId := "examples.integrated_one_mode_wightman.scope_audit"
  maturity := InstanceValidationMaturity.partialValidation
  validatedCapabilities := integratedOneModeAudit.validated
  missingCanonicalCapabilities := integratedOneModeAudit.missingCanonical
  validated_nonempty := by
    simp [integratedOneModeAudit]
  noncanonical_has_missing := by
    intro _h
    simp [integratedOneModeAudit]
  canonical_has_no_missing := by
    intro h
    cases h
  support := mkSupportId "examples.integrated_one_mode_wightman.scope_audit"

theorem integratedOneModeCanonicalAudit_validates_nonzero_two_point :
    integratedOneModeCanonicalAudit.Validates
      IntegratedOneModeValidatedCapability.nonzeroDistributionalTwoPoint :=
  integratedOneModeAudit.validatesNonzeroTwoPoint

theorem integratedOneModeCanonicalAudit_missing_klein_gordon :
    integratedOneModeCanonicalAudit.MissingCanonical
      IntegratedOneModeMissingCanonicalCapability.kleinGordonEquation :=
  integratedOneModeAudit.recordsMissingKleinGordon

/-- Packaged integrated one-mode Wightman model from a nonzero integrated test.
This is the reusable example object imported by smoke tests. -/
structure IntegratedOneModeWightmanModel
    (H : Type u) [QuantumStateSpace H] (d : ℕ) where
  witness : NonzeroIntegratedTest d
  field : FieldDistribution H d
  theory : WightmanFunctionTheory H d
  field_eq_integrated : field = integratedScalarFieldDistribution H d
  theory_eq_integrated : theory = integratedWightmanFunctionTheory H d
  twoPoint_nonzero : theory.smearedTwoPointWightman field witness.test witness.test ≠ 0
  no_pointwise_regular : ∀ n points, ¬ theory.pointwiseRegular n points

noncomputable def modelOfWitness
    (H : Type u) [QuantumStateSpace H] {d : ℕ}
    (witness : NonzeroIntegratedTest d) :
    IntegratedOneModeWightmanModel H d where
  witness := witness
  field := integratedScalarFieldDistribution H d
  theory := integratedWightmanFunctionTheory H d
  field_eq_integrated := rfl
  theory_eq_integrated := rfl
  twoPoint_nonzero := integrated_smearedTwoPoint_nonzero_of_test H witness
  no_pointwise_regular := by
    intro n points
    exact integrated_no_pointwise_regular H d n points

end PhysicsLogic.Examples.IntegratedOneModeWightman
