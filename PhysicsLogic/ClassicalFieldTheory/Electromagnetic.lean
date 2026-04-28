import PhysicsLogic.ClassicalFieldTheory.EulerLagrange
import Mathlib.Tactic

namespace PhysicsLogic.ClassicalFieldTheory

open SpaceTime

/-- Electromagnetic 4-potential A_μ -/
abbrev EMPotential := VectorField

/-- Gauge transformation: A_μ → A_μ + ∂_μ λ -/
noncomputable def gaugeTransform (fd : FieldDerivatives ℝ)
    (A : EMPotential) (lambda : ScalarField) : EMPotential :=
  fun x μ => A x μ + fd.partialDerivative lambda μ x

/-- An affine electromagnetic potential `A_μ(x) = a_μ + A_{μρ}x^ρ`.

This finite coordinate model is the first concrete Maxwell substrate used by
the examples.  It is intentionally small but not vacuous: the field strength is
computed from the linear coefficients. -/
structure AffineEMPotential where
  constant : Fin 4 -> ℝ
  linear : Fin 4 -> Fin 4 -> ℝ

namespace AffineEMPotential

/-- Evaluate an affine potential as an ordinary spacetime-indexed potential. -/
noncomputable def toEMPotential (A : AffineEMPotential) : EMPotential :=
  fun x μ => A.constant μ + ∑ ρ : Fin 4, A.linear μ ρ * x ρ

/-- Coordinate derivative of an affine potential component. -/
def partialDerivative (A : AffineEMPotential) (ρ μ : Fin 4) : ℝ :=
  A.linear μ ρ

/-- Field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` for affine potentials. -/
def fieldStrength (A : AffineEMPotential) (μ ν : Fin 4) : ℝ :=
  partialDerivative A μ ν - partialDerivative A ν μ

theorem fieldStrength_self (A : AffineEMPotential) (μ : Fin 4) :
    fieldStrength A μ μ = 0 := by
  simp [fieldStrength, partialDerivative]

/-- A quadratic gauge parameter through its gradient:
`∂_μ λ = b_μ + H_{μρ}x^ρ`, with symmetric Hessian. -/
structure QuadraticGaugeParameter where
  gradientConstant : Fin 4 -> ℝ
  hessian : Fin 4 -> Fin 4 -> ℝ
  hessian_symm : ∀ μ ν, hessian μ ν = hessian ν μ

/-- Affine gauge transformation `A ↦ A + dλ`. -/
def gaugeTransform (A : AffineEMPotential)
    (lambda : QuadraticGaugeParameter) : AffineEMPotential where
  constant := fun μ => A.constant μ + lambda.gradientConstant μ
  linear := fun μ ρ => A.linear μ ρ + lambda.hessian μ ρ

theorem fieldStrength_gaugeTransform
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter)
    (μ ν : Fin 4) :
    fieldStrength (gaugeTransform A lambda) μ ν = fieldStrength A μ ν := by
  change A.linear ν μ + lambda.hessian ν μ -
      (A.linear μ ν + lambda.hessian μ ν) = A.linear ν μ - A.linear μ ν
  rw [lambda.hessian_symm ν μ]
  exact add_sub_add_right_eq_sub (A.linear ν μ) (A.linear μ ν) (lambda.hessian μ ν)

/-- Since affine field strengths are constant, their coordinate derivatives
vanish. -/
def fieldStrengthDerivative (_A : AffineEMPotential)
    (_ρ _μ _ν : Fin 4) : ℝ :=
  0

/-- Inhomogeneous source-free Maxwell equation `∂_μ F_{μν}=0` for affine
potentials with constant field strength. -/
def sourceFreeMaxwell (A : AffineEMPotential) : Prop :=
  ∀ ν : Fin 4, ∑ μ : Fin 4, fieldStrengthDerivative A μ μ ν = 0

theorem sourceFreeMaxwell_of_affine (A : AffineEMPotential) :
    sourceFreeMaxwell A := by
  intro ν
  simp [fieldStrengthDerivative]

/-- Homogeneous Maxwell/Bianchi identity for constant affine field strength. -/
def bianchiIdentity (A : AffineEMPotential) : Prop :=
  ∀ μ ν ρ : Fin 4,
    fieldStrengthDerivative A μ ν ρ +
      fieldStrengthDerivative A ν ρ μ +
        fieldStrengthDerivative A ρ μ ν = 0

theorem bianchiIdentity_of_affine (A : AffineEMPotential) :
    bianchiIdentity A := by
  intro μ ν ρ
  simp [fieldStrengthDerivative]

/-- Diagonal Minkowski metric signs in the coordinate convention
`η = diag(-1, 1, 1, 1)`. -/
def minkowskiMetricSign (μ : Fin 4) : ℝ :=
  if μ = (⟨0, by decide⟩ : Fin 4) then -1 else 1

/-- Diagonal Minkowski metric `η_{μν}` in the coordinate convention
`η = diag(-1, 1, 1, 1)`. -/
def minkowskiMetric (μ ν : Fin 4) : ℝ :=
  if μ = ν then minkowskiMetricSign μ else 0

/-- Raise both indices of an affine field strength using the diagonal
Minkowski metric. -/
def raisedFieldStrength (A : AffineEMPotential) (μ ν : Fin 4) : ℝ :=
  minkowskiMetricSign μ * minkowskiMetricSign ν * fieldStrength A μ ν

/-- Raise only the second index of an affine field strength:
`F_μ{}^ν = η^{νρ}F_{μρ}`. -/
def raiseSecondFieldStrength (A : AffineEMPotential) (μ ν : Fin 4) : ℝ :=
  minkowskiMetricSign ν * fieldStrength A μ ν

/-- Lorentz contraction `F_{μν}F^{μν}` for affine field strengths. -/
def fieldStrengthContraction (A : AffineEMPotential) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    fieldStrength A μ ν * raisedFieldStrength A μ ν

/-- Maxwell Lagrangian density `-(1/4) F_{μν}F^{μν}` for affine fields. -/
noncomputable def maxwellLagrangianDensity (A : AffineEMPotential) : ℝ :=
  -(1 / 4 : ℝ) * fieldStrengthContraction A

/-- Lower-index Maxwell stress-energy tensor
`T_{μν} = F_{μα}F_ν{}^α - (1/4)η_{μν}F_{αβ}F^{αβ}` for affine fields. -/
noncomputable def stressEnergyTensor (A : AffineEMPotential)
    (μ ν : Fin 4) : ℝ :=
  (∑ α : Fin 4, fieldStrength A μ α * raiseSecondFieldStrength A ν α) -
    (1 / 4 : ℝ) * minkowskiMetric μ ν * fieldStrengthContraction A

/-- Electromagnetic energy density `T_{00}` for affine fields. -/
noncomputable def energyDensity (A : AffineEMPotential) : ℝ :=
  stressEnergyTensor A (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 4)

/-- Minkowski trace `η^{μν}T_{μν}` of the affine Maxwell stress-energy tensor. -/
noncomputable def stressEnergyTrace (A : AffineEMPotential) : ℝ :=
  ∑ μ : Fin 4, minkowskiMetricSign μ * stressEnergyTensor A μ μ

theorem stressEnergyTensor_symm
    (A : AffineEMPotential) (μ ν : Fin 4) :
    stressEnergyTensor A μ ν = stressEnergyTensor A ν μ := by
  fin_cases μ <;> fin_cases ν <;>
    simp [stressEnergyTensor, raiseSecondFieldStrength,
      fieldStrengthContraction, raisedFieldStrength, fieldStrength,
      partialDerivative, minkowskiMetric, minkowskiMetricSign,
      Fin.sum_univ_four] <;>
    ring

/-- The affine Maxwell stress-energy tensor is traceless. -/
theorem stressEnergyTrace_zero (A : AffineEMPotential) :
    stressEnergyTrace A = 0 := by
  have hKinetic :
      (∑ μ : Fin 4, minkowskiMetricSign μ *
          ∑ α : Fin 4, fieldStrength A μ α * raiseSecondFieldStrength A μ α)
        = fieldStrengthContraction A := by
    rw [fieldStrengthContraction]
    refine Finset.sum_congr rfl ?_
    intro μ hμ
    simp [raisedFieldStrength, raiseSecondFieldStrength, Finset.mul_sum,
      mul_left_comm, mul_comm]
  have hMetricTrace :
      (∑ μ : Fin 4, minkowskiMetricSign μ * minkowskiMetric μ μ) = (4 : ℝ) := by
    have hMetricDiagonalUnit :
        ∀ μ : Fin 4, minkowskiMetricSign μ * minkowskiMetric μ μ = (1 : ℝ) := by
      intro μ
      fin_cases μ <;> simp [minkowskiMetric, minkowskiMetricSign]
    calc
      (∑ μ : Fin 4, minkowskiMetricSign μ * minkowskiMetric μ μ) =
          ∑ _μ : Fin 4, (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro μ hμ
        exact hMetricDiagonalUnit μ
      _ = 4 := by
        norm_num [Fin.sum_univ_four]
  have hTraceExpansion :
      stressEnergyTrace A =
        (∑ μ : Fin 4, minkowskiMetricSign μ *
          (∑ α : Fin 4, fieldStrength A μ α * raiseSecondFieldStrength A μ α)) -
        (1 / 4 : ℝ) * fieldStrengthContraction A *
          (∑ μ : Fin 4, minkowskiMetricSign μ * minkowskiMetric μ μ) := by
    unfold stressEnergyTrace stressEnergyTensor
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  calc
    stressEnergyTrace A = fieldStrengthContraction A -
        (1 / 4 : ℝ) * fieldStrengthContraction A * 4 := by
      rw [hTraceExpansion, hKinetic, hMetricTrace]
    _ = 0 := by
      ring

theorem raisedFieldStrength_gaugeTransform
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter)
    (μ ν : Fin 4) :
    raisedFieldStrength (gaugeTransform A lambda) μ ν =
      raisedFieldStrength A μ ν := by
  simp [raisedFieldStrength, fieldStrength_gaugeTransform]

theorem raiseSecondFieldStrength_gaugeTransform
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter)
    (μ ν : Fin 4) :
    raiseSecondFieldStrength (gaugeTransform A lambda) μ ν =
      raiseSecondFieldStrength A μ ν := by
  simp [raiseSecondFieldStrength, fieldStrength_gaugeTransform]

theorem fieldStrengthContraction_gaugeTransform
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter) :
    fieldStrengthContraction (gaugeTransform A lambda) =
      fieldStrengthContraction A := by
  simp [fieldStrengthContraction, fieldStrength_gaugeTransform,
    raisedFieldStrength_gaugeTransform]

theorem maxwellLagrangianDensity_gaugeTransform
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter) :
    maxwellLagrangianDensity (gaugeTransform A lambda) =
      maxwellLagrangianDensity A := by
  rw [maxwellLagrangianDensity, fieldStrengthContraction_gaugeTransform,
    maxwellLagrangianDensity]

theorem stressEnergyTensor_gaugeTransform
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter)
    (μ ν : Fin 4) :
    stressEnergyTensor (gaugeTransform A lambda) μ ν =
      stressEnergyTensor A μ ν := by
  simp [stressEnergyTensor, fieldStrength_gaugeTransform,
    raiseSecondFieldStrength_gaugeTransform, fieldStrengthContraction_gaugeTransform]

theorem energyDensity_gaugeTransform
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter) :
    energyDensity (gaugeTransform A lambda) = energyDensity A := by
  simp [energyDensity, stressEnergyTensor_gaugeTransform]

/-- Gauge-invariant real-valued quantities on affine electromagnetic
potentials.  Concrete observables below supply the value function and prove
invariance under affine U(1) gauge transformations. -/
structure AffineGaugeInvariantQuantity where
  value : AffineEMPotential -> ℝ
  gaugeInvariant :
    ∀ A lambda, value (gaugeTransform A lambda) = value A

namespace AffineGaugeInvariantQuantity

theorem value_gaugeTransform
    (quantity : AffineGaugeInvariantQuantity)
    (A : AffineEMPotential) (lambda : QuadraticGaugeParameter) :
    quantity.value (gaugeTransform A lambda) = quantity.value A :=
  quantity.gaugeInvariant A lambda

end AffineGaugeInvariantQuantity

/-- Field-strength component observable `F_{μν}` as an affine gauge-invariant
quantity. -/
def fieldStrengthComponentQuantity (μ ν : Fin 4) :
    AffineGaugeInvariantQuantity where
  value := fun A => fieldStrength A μ ν
  gaugeInvariant := fun A lambda => fieldStrength_gaugeTransform A lambda μ ν

/-- Lorentz contraction `F_{μν}F^{μν}` as an affine gauge-invariant quantity. -/
def fieldStrengthContractionQuantity :
    AffineGaugeInvariantQuantity where
  value := fieldStrengthContraction
  gaugeInvariant := fieldStrengthContraction_gaugeTransform

/-- Maxwell Lagrangian density as an affine gauge-invariant quantity. -/
noncomputable def maxwellLagrangianDensityQuantity :
    AffineGaugeInvariantQuantity where
  value := maxwellLagrangianDensity
  gaugeInvariant := maxwellLagrangianDensity_gaugeTransform

/-- Electromagnetic energy density `T_{00}` as an affine gauge-invariant
quantity. -/
noncomputable def energyDensityQuantity :
    AffineGaugeInvariantQuantity where
  value := energyDensity
  gaugeInvariant := energyDensity_gaugeTransform

/-- A finite affine U(1) Maxwell model is specified by an affine gauge
potential.  Its source-free equation, Bianchi identity, and gauge invariance
are derived from that coefficient data rather than stored as assumptions. -/
structure AffineMaxwellTheory where
  potential : AffineEMPotential

namespace AffineMaxwellTheory

/-- Validity predicate for the affine Maxwell framework view. -/
def Valid (model : AffineMaxwellTheory) : Prop :=
  sourceFreeMaxwell model.potential ∧
    bianchiIdentity model.potential ∧
      ∀ lambda μ ν,
        fieldStrength (gaugeTransform model.potential lambda) μ ν =
          fieldStrength model.potential μ ν

/-- Every affine Maxwell model satisfies the finite source-free Maxwell
equation, the homogeneous Bianchi identity, and U(1) gauge invariance. -/
theorem valid (model : AffineMaxwellTheory) : Valid model := by
  refine ⟨sourceFreeMaxwell_of_affine model.potential,
    bianchiIdentity_of_affine model.potential, ?_⟩
  intro lambda μ ν
  exact fieldStrength_gaugeTransform model.potential lambda μ ν

end AffineMaxwellTheory

end AffineEMPotential

/-- Structure for electromagnetic field theory -/
structure ElectromagneticTheory (fd : FieldDerivatives ℝ) where
  /-- Field strength tensor F_μν = ∂_μ A_ν - ∂_ν A_μ -/
  fieldStrengthTensor : EMPotential → SpaceTimePoint → Fin 4 → Fin 4 → ℝ
  /-- Electric field E^i = -F^{0i} -/
  electricField : EMPotential → Fin 3 → ScalarField
  /-- Magnetic field B^i = (1/2)ε^{ijk}F_{jk} -/
  magneticField : EMPotential → Fin 3 → ScalarField
  /-- Maxwell Lagrangian: L = -(1/4)F_μν F^μν -/
  maxwellLagrangian : EMPotential → ScalarField
  /-- Electromagnetic energy density: u = (1/2)(E² + B²) -/
  emEnergyDensity : (Fin 3 → ScalarField) → (Fin 3 → ScalarField) → SpaceTimePoint → ℝ
  /-- Poynting vector: S = E × B -/
  poyntingVector : (Fin 3 → ScalarField) → (Fin 3 → ScalarField) → Fin 3 → ScalarField
  /-- Bianchi identity (homogeneous Maxwell): ∂_[μ F_νρ] = 0 -/
  bianchiIdentity : ∀ (A : EMPotential) (x : SpaceTimePoint) (μ ν ρ : Fin 4),
    fd.partialDerivative (fun y => fieldStrengthTensor A y ν ρ) μ x +
    fd.partialDerivative (fun y => fieldStrengthTensor A y ρ μ) ν x +
    fd.partialDerivative (fun y => fieldStrengthTensor A y μ ν) ρ x = 0
  /-- Gauge invariance: F_μν unchanged under gauge transformation -/
  gauge_invariance : ∀ (A : EMPotential) (lambda : ScalarField) (x : SpaceTimePoint) (μ ν : Fin 4),
    fieldStrengthTensor (gaugeTransform fd A lambda) x μ ν = fieldStrengthTensor A x μ ν

/-- Maxwell equations (inhomogeneous): ∂_μ F^μν = J^ν -/
def maxwellEquations (fd : FieldDerivatives ℝ) (em : ElectromagneticTheory fd)
    (A : EMPotential) (J : VectorField) : Prop :=
  ∀ x ν, ∑ μ, fd.partialDerivative (fun y => em.fieldStrengthTensor A y μ ν) μ x = J x ν

/-- Lorenz gauge condition: ∂_μ A^μ = 0 -/
def lorenzGauge (fd : FieldDerivatives ℝ) (A : EMPotential) : Prop :=
  ∀ x, ∑ μ, fd.partialDerivative (fun y => A y μ) μ x = 0

/-- Coulomb gauge: ∇·A = 0 -/
def coulombGauge (fd : FieldDerivatives ℝ) (A : EMPotential) : Prop :=
  ∀ x, ∑ i : Fin 3, fd.partialDerivative (fun y => A y i.succ) i.succ x = 0

end PhysicsLogic.ClassicalFieldTheory
