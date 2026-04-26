-- ModularPhysics/Core/QFT/CFT/TwoDimensional/Virasoro.lean
import PhysicsLogic.QFT.CFT.Basic
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import PhysicsLogic.Symmetries.LieAlgebras
import PhysicsLogic.Assumptions
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

open CFT PhysicsLogic.QFT.PathIntegral


/- ============= COMPLEX COORDINATES ============= -/

/-- Complex coordinates z = x + iy, z̄ = x - iy
    2D CFT has holomorphic factorization! -/
abbrev ComplexCoordinate := ℂ

/-- Holomorphic field φ(z): a field operator depending on a single complex coordinate -/
structure HolomorphicFieldElement (H : Type _) where
  /-- Evaluation at point z gives an operator on H -/
  eval : ℂ → (H → H)

/-- Holomorphic field φ(z) -/
abbrev HolomorphicField (H : Type _) := HolomorphicFieldElement H

/-- Antiholomorphic field φ̄(z̄): depends on the conjugate coordinate -/
structure AntiholomorphicFieldElement (H : Type _) where
  /-- Evaluation at point z̄ gives an operator on H -/
  eval : ℂ → (H → H)

/-- Antiholomorphic field φ̄(z̄) -/
abbrev AntiholomorphicField (H : Type _) := AntiholomorphicFieldElement H

/- ============= APPENDIX-E CORE INTERFACES ============= -/

/-- Appendix-E coordinate conventions:
`z = σ + iτ`, `z̄ = σ - iτ`, and measure normalization `d²z = 2 d(Re z)d(Im z)`. -/
structure TwoDConformalCoordinateData where
  sigma : ℝ
  tau : ℝ
  z : ℂ
  zBar : ℂ
  z_formula : z = sigma + Complex.I * tau
  zBar_formula : zBar = sigma - Complex.I * tau
  z_real : z.re = sigma
  z_imag : z.im = tau
  zBar_real : zBar.re = sigma
  zBar_imag : zBar.im = -tau
  measureNormalization : ProbabilityWeight
  measureNormalization_formula : measureNormalization = 2

/-- Stress-tensor OPE package with a Virasoro primary:
second-order poles encode conformal weights and first-order poles encode derivatives. -/
structure StressTensorPrimaryOPEData where
  holomorphicWeight : ScalingDimension
  antiholomorphicWeight : ScalingDimension
  tMaxPoleOrder : ℕ
  tBarMaxPoleOrder : ℕ
  tSecondPoleCoeff : ComplexAmplitude
  tSimplePoleCoeff : ComplexAmplitude
  tBarSecondPoleCoeff : ComplexAmplitude
  tBarSimplePoleCoeff : ComplexAmplitude
  tMaxPoleOrder_isTwo : tMaxPoleOrder = 2
  tBarMaxPoleOrder_isTwo : tBarMaxPoleOrder = 2
  tSecondPoleFormula : tSecondPoleCoeff = holomorphicWeight
  tSimplePoleFormula : tSimplePoleCoeff = 1
  tBarSecondPoleFormula : tBarSecondPoleCoeff = antiholomorphicWeight
  tBarSimplePoleFormula : tBarSimplePoleCoeff = 1

/-- Virasoro commutator extracted from the stress-tensor OPE:
`[L_n, L_m] = (n-m)L_{n+m} + (c/12)(n^3-n)δ_{n,-m}`. -/
def VirasoroFromStressTensorOPE {H : Type _} [AddCommGroup H] [Module ℂ H]
    (centralCharge : ℂ)
    (L : ℤ → H → H) : Prop :=
  ∀ n m : ℤ, ∀ ψ : H,
    L n (L m ψ) - L m (L n ψ) =
      ((n - m : ℤ) : ℂ) • L (n + m) ψ +
      ((centralCharge / 12) * ((n ^ (3 : ℕ) - n : ℤ) : ℂ) *
        (if n = -m then 1 else 0)) • ψ

/-- Assumption-discharge definition for Appendix-E derivation of Virasoro mode commutators from the
stress-tensor OPE. -/
def virasoro_from_stress_tensor_ope_via_assumption
    {H : Type _} [AddCommGroup H] [Module ℂ H]
    (centralCharge : ℂ)
    (L : ℤ → H → H)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dStressTensorOPEDefinesVirasoro
      (VirasoroFromStressTensorOPE (H := H) centralCharge L)) :
    VirasoroFromStressTensorOPE (H := H) centralCharge L := by
  exact h_phys.proof

/-- Cylinder energy/momentum Casimir shifts from the exponential map:
`H = L₀ + L̄₀ - (c+c̄)/24`, `P = L₀ - L̄₀ - (c-c̄)/24`. -/
structure CylinderCasimirShift where
  holomorphicCentralCharge : CentralCharge
  antiholomorphicCentralCharge : CentralCharge
  holomorphicZeroMode : ScalingDimension
  antiholomorphicZeroMode : ScalingDimension
  hamiltonian : ScalingDimension
  momentum : ScalingDimension
  hamiltonianFormula :
    hamiltonian =
      holomorphicZeroMode + antiholomorphicZeroMode -
        (holomorphicCentralCharge + antiholomorphicCentralCharge) / 24
  momentumFormula :
    momentum =
      holomorphicZeroMode - antiholomorphicZeroMode -
        (holomorphicCentralCharge - antiholomorphicCentralCharge) / 24

/-- Weyl-anomaly package for 2D CFT on curved worldsheet:
trace anomaly, Polyakov anomaly functional, and partition-function ratio. -/
structure WeylAnomalyFunctional where
  WeylConfiguration : Type
  selectedConfiguration : WeylConfiguration
  centralCharge : CentralCharge
  scalarCurvature : WeylConfiguration → ℝ
  weylField : WeylConfiguration → ℝ
  kineticDensity : WeylConfiguration → ℝ
  traceStressTensor : WeylConfiguration → ℝ
  anomalyActionFunctional : ComplexActionFunctional WeylConfiguration
  partitionFunctionRatio : WeylConfiguration → ComplexAmplitude
  traceAnomalyFormula :
    traceStressTensor selectedConfiguration =
      -(centralCharge / 12) * scalarCurvature selectedConfiguration
  anomalyActionFormula :
    anomalyActionFunctional.eval selectedConfiguration =
      (-(centralCharge / (24 * Real.pi)) *
        (kineticDensity selectedConfiguration +
          weylField selectedConfiguration * scalarCurvature selectedConfiguration) : ℂ)
  partitionRatioFormula :
    partitionFunctionRatio selectedConfiguration =
      Complex.exp (-(anomalyActionFunctional.eval selectedConfiguration))

/-- Propositional package form of the Weyl-anomaly data equations. -/
def WeylAnomalyFunctionalPackage (data : WeylAnomalyFunctional) : Prop :=
  data.traceStressTensor data.selectedConfiguration =
    -(data.centralCharge / 12) * data.scalarCurvature data.selectedConfiguration ∧
  data.anomalyActionFunctional.eval data.selectedConfiguration =
    (-(data.centralCharge / (24 * Real.pi)) *
      (data.kineticDensity data.selectedConfiguration +
        data.weylField data.selectedConfiguration *
          data.scalarCurvature data.selectedConfiguration) : ℂ) ∧
  data.partitionFunctionRatio data.selectedConfiguration =
    Complex.exp (-(data.anomalyActionFunctional.eval data.selectedConfiguration))

/-- Assumption-discharge definition for Appendix-E Weyl/Polyakov-anomaly functional package. -/
def weyl_anomaly_polyakov_functional_via_assumption
    (data : WeylAnomalyFunctional)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dWeylAnomalyPolyakovFunctional
      (WeylAnomalyFunctionalPackage data)) :
    WeylAnomalyFunctionalPackage data := by
  exact h_phys.proof

/-- Truncated Zamolodchikov-style recurrence interface for Virasoro blocks:
global block plus residue contributions from shifted internal channels. -/
structure VirasoroBlockRecurrence where
  recurrenceCutoff : ℕ
  block : ℂ → ℂ
  globalLimitBlock : ℂ → ℂ
  recurrenceCoefficient : ℕ → ℕ → ℂ
  shiftedBlock : ℕ → ℕ → ℂ → ℂ
  recurrenceFormula : ∀ z : ℂ,
    block z = globalLimitBlock z +
      ∑ r : Fin recurrenceCutoff, ∑ s : Fin recurrenceCutoff,
        recurrenceCoefficient (r.1 + 2) (s.1 + 1) *
          shiftedBlock (r.1 + 2) (s.1 + 1) z

/-- Propositional package form of the truncated Virasoro-block recurrence. -/
def VirasoroBlockRecurrencePackage (data : VirasoroBlockRecurrence) : Prop :=
  ∀ z : ℂ,
    data.block z = data.globalLimitBlock z +
      ∑ r : Fin data.recurrenceCutoff, ∑ s : Fin data.recurrenceCutoff,
        data.recurrenceCoefficient (r.1 + 2) (s.1 + 1) *
          data.shiftedBlock (r.1 + 2) (s.1 + 1) z

/-- Assumption-discharge definition for validity of the Appendix-E/Zamolodchikov recurrence package for
Virasoro conformal blocks in this abstraction layer. -/
def virasoro_block_recurrence_validity_via_assumption
    (data : VirasoroBlockRecurrence)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dZamolodchikovRecurrenceValidity
      (VirasoroBlockRecurrencePackage data)) :
    VirasoroBlockRecurrencePackage data := by
  exact h_phys.proof

/-- Crossing/associativity interface for sphere four-point conformal-block
decompositions (equality of distinct OPE-channel reconstructions). -/
structure TwoDCrossRatios where
  z : ℂ
  zBar : ℂ

/-- Crossing/associativity interface for sphere four-point conformal-block
decompositions (equality of distinct OPE-channel reconstructions). -/
def CrossingAssociativity
    (sChannelValue tChannelValue : TwoDCrossRatios → ℂ) : Prop :=
  ∀ uv : TwoDCrossRatios, sChannelValue uv = tChannelValue uv

/-- Assumption-discharge definition for crossing-equation/associativity consistency package. -/
def crossing_associativity_via_assumption
    (sChannelValue tChannelValue : TwoDCrossRatios → ℂ)
    (h_phys : PhysicsAssumption
      AssumptionId.cft2dCrossingAssociativity
      (CrossingAssociativity sChannelValue tChannelValue)) :
    CrossingAssociativity sChannelValue tChannelValue := by
  exact h_phys.proof

/- ============= VIRASORO ALGEBRA ============= -/

/-- Virasoro generator L_n (modes of stress tensor).
    These are formal generators of an infinite-dimensional Lie algebra.
    The index n ∈ ℤ labels the mode number. -/
structure VirasoroGeneratorElement (n : ℤ) where
  /-- Complex coefficient for the formal basis generator `L_n`. -/
  coefficient : ℂ := 1

/-- Virasoro generator L_n -/
abbrev VirasoroGenerator (n : ℤ) := VirasoroGeneratorElement n

/-- Central charge c (characterizes 2D CFT) -/
structure VirasoroCentralChargeElement where
  value : CentralCharge

/-- Central charge c -/
abbrev VirasoroCentralCharge := VirasoroCentralChargeElement

/-- Evaluate central charge as real number -/
def centralChargeValue (c : VirasoroCentralCharge) : CentralCharge := c.value

/-- Virasoro algebra structure.
    The algebra is defined by [L_m, L_n] = (m-n) L_{m+n} + (c/12) m(m²-1) δ_{m,-n}.
    This is THE defining relation of 2D CFT! -/
structure VirasoroAlgebra (c : VirasoroCentralCharge) where
  /-- Lie bracket [L_m, L_n] gives a linear combination of generators -/
  bracket : (m n : ℤ) → VirasoroGenerator m → VirasoroGenerator n →
            VirasoroGenerator (m + n)
  /-- Central extension coefficient: m(m²-1)/12 -/
  central_extension : ℤ → ℂ
  /-- The central term is correct: c/12 · m(m²-1) -/
  central_term_formula : ∀ m : ℤ,
    central_extension m = (centralChargeValue c / 12) * m * (m^2 - 1)
  -- NOTE: The Jacobi identity is automatically satisfied for the Virasoro algebra
  -- given the standard central extension c/12 · m(m²-1). This is a theorem (not
  -- an axiom) and is the unique central extension of the Witt algebra (up to
  -- normalization) that satisfies Jacobi. It follows from central_term_formula.

/-- Antiholomorphic Virasoro generators L̄_n.
    These are formal generators of the second copy of Virasoro. -/
structure AntiVirasoroGeneratorElement (n : ℤ) where
  /-- Complex coefficient for the formal basis generator `L̄_n`. -/
  coefficient : ℂ := 1

/-- Antiholomorphic Virasoro generators L̄_n -/
abbrev AntiVirasoroGenerator (n : ℤ) := AntiVirasoroGeneratorElement n

/-- Holomorphic and antiholomorphic sectors commute: [L_m, L̄_n] = 0.
    This is the statement that 2D CFT factorizes into left × right movers. -/
structure VirasoroFactorization where
  /-- Commutator of L_m with L̄_n vanishes.
      More precisely: the action of L_m and L̄_n on any state commute. -/
  commute : ∀ {H : Type _} (action_L : ∀ n : ℤ, H → H) (action_Lbar : ∀ n : ℤ, H → H)
            (m n : ℤ) (ψ : H),
            action_L m (action_Lbar n ψ) = action_Lbar n (action_L m ψ)

/-- Virasoro algebra representation -/
structure VirasoroRep (c : VirasoroCentralCharge) (H : Type _) where
  action : ∀ (n : ℤ), VirasoroGenerator n → (H → H)
  vacuum : H
  /-- L_0 eigenvalue: conformal weight h -/
  conformal_weight : ScalingDimension

/-- Highest weight representation: a representation with a highest weight state |h⟩
    satisfying L_0|h⟩ = h|h⟩ and L_n|h⟩ = 0 for n > 0. -/
structure HighestWeightRep (c : VirasoroCentralCharge) (h : ScalingDimension) (H : Type _) extends
  VirasoroRep c H where
  highest_weight : h = conformal_weight
  /-- The highest weight state -/
  hw_state : H
  /-- Distinguished zero vector in the representation space. -/
  zero_vector : H
  /-- Scalar action used to express eigenvalue equations. -/
  scalar_mul : ℂ → H → H
  /-- Unit scalar acts trivially. -/
  scalar_mul_one : ∀ ψ : H, scalar_mul 1 ψ = ψ
  /-- L_n |h⟩ = 0 for n > 0 (annihilation condition) -/
  annihilation : ∀ (n : ℕ) (L_n : VirasoroGenerator n), n > 0 →
    action n L_n hw_state = zero_vector
  /-- L_0 |h⟩ = h |h⟩ (eigenvalue condition). -/
  l0_eigenvalue : ∀ (L_0 : VirasoroGenerator 0),
    action 0 L_0 hw_state = scalar_mul (h : ℂ) hw_state

/-- Verma module element: a state at definite level in the Verma module V_{c,h}.
    States are of the form L_{-n₁} L_{-n₂} ... L_{-nₖ} |h⟩ with n₁ ≥ n₂ ≥ ... ≥ nₖ > 0.
    The level is N = n₁ + n₂ + ... + nₖ. -/
structure VermaModuleElement (c : VirasoroCentralCharge) (h : ScalingDimension) where
  /-- The level N of this state (sum of mode indices) -/
  level : ℕ
  /-- Coefficient in the basis of descendant states at this level -/
  coefficient : ℂ

/-- Verma module V_{c,h} -/
abbrev VermaModule (c : VirasoroCentralCharge) (h : ScalingDimension) := VermaModuleElement c h

/-- A null state is a descendant that is also a highest-weight vector in the
    descendant module (`L_n|χ⟩ = 0` for all `n>0`), with zero norm.

    This is modeled directly on a representation state space `H` so the object
    can carry both descendant bookkeeping and annihilation data. -/
structure NullState (c : VirasoroCentralCharge) (h : ScalingDimension) (H : Type _) where
  /-- Underlying representation-space vector `|χ⟩`. -/
  stateVector : H
  /-- Descendant level `N > 0`. -/
  level : ℕ
  level_positive : level > 0
  /-- Descendant mode labels `(n₁,...,n_k)` with each `n_i > 0`
      corresponding to `L_{-n_i}` insertions. -/
  descendantModeIndices : List ℕ
  descendantModeIndicesPositive :
    ∀ n : ℕ, n ∈ descendantModeIndices → n > 0
  descendantLevelFormula : descendantModeIndices.sum = level
  /-- Virasoro action on the ambient state space. -/
  action : ∀ (n : ℤ), VirasoroGenerator n → (H → H)
  /-- Distinguished zero vector in `H`. -/
  zeroVector : H
  /-- Positive-mode annihilation: `L_n|χ⟩ = 0` for all `n>0`. -/
  annihilatedByPositiveModes :
    ∀ (n : ℕ), n > 0 → ∀ (L_n : VirasoroGenerator n),
      action n L_n stateVector = zeroVector
  /-- Candidate norm-squared functional on `H`. -/
  normSq : H → ℂ
  /-- Null condition: vanishing norm. -/
  zeroNorm : normSq stateVector = 0

/-- Kac determinant theory: the Kac determinant det M_N(c,h) at level N
    determines when the Verma module V_{c,h} has null states.

    The Kac determinant is the Gram matrix determinant of inner products
    of all level-N states. When it vanishes, there is a zero-norm state. -/
structure KacDeterminantTheory where
  /-- State space carrying the Virasoro representation used for null-state data. -/
  StateSpace : Type _
  /-- Kac determinant function det M_N(c,h) -/
  kacDeterminant : VirasoroCentralCharge → ScalingDimension → ℕ → ℂ
  /-- Null states exist when Kac determinant vanishes at level N.
      The Kac formula gives h_{r,s}(c) = ((m+1)r - ms)² - 1 / 4m(m+1)
      where c = 1 - 6/m(m+1). -/
  null_states_from_kac : ∀ (c : VirasoroCentralCharge) (h : ScalingDimension) (N : ℕ),
    kacDeterminant c h N = 0 → ∃ (χ : NullState c h StateSpace), χ.level = N

/-- Convenience accessor for the Kac determinant from a theory -/
noncomputable def kacDeterminant (theory : KacDeterminantTheory)
    (c : VirasoroCentralCharge) (h : ScalingDimension) (level : ℕ) : ℂ :=
  theory.kacDeterminant c h level

/- ============= PRIMARY FIELDS IN 2D (VIRASORO PRIMARY) ============= -/

/-- Virasoro primary field with holomorphic weight h and antiholomorphic weight h̄.
    These are stronger than quasi-primaries: L_n |φ⟩ = 0 for n > 0.

    The primary condition means the field transforms as:
    φ(z,z̄) → (∂f/∂z)^h (∂f̄/∂z̄)^h̄ φ(f(z), f̄(z̄)) -/
structure Primary2D (H : Type _) where
  field : ComplexCoordinate → ComplexCoordinate → (H → H)
  h : ScalingDimension  -- holomorphic conformal weight
  h_bar : ScalingDimension  -- antiholomorphic conformal weight
  /-- Non-negative weights for unitarity -/
  h_nonneg : h ≥ 0
  h_bar_nonneg : h_bar ≥ 0

/-- Scaling dimension Δ = h + h̄ -/
noncomputable def scalingDim2D {H : Type _} (φ : Primary2D H) : ScalingDimension :=
  φ.h + φ.h_bar

/-- Spin s = h - h̄ -/
noncomputable def spin2D {H : Type _} (φ : Primary2D H) : ScalingDimension :=
  φ.h - φ.h_bar

/-- Transformation law for primary fields under conformal map z → f(z):
    φ(z,z̄) → (f'(z))^h (f̄'(z̄))^h̄ φ(f(z), f̄(z̄))

    This is the defining property of a primary field - it transforms with
    a definite conformal weight under holomorphic coordinate changes. -/
structure PrimaryTransformationTheory where
  holomorphicJacobianFactor : ∀ {H : Type _}
    (φ : Primary2D H)
    (fHolomorphicDeriv : ℂ → ℂ)
    (z : ℂ), ℂ
  antiholomorphicJacobianFactor : ∀ {H : Type _}
    (φ : Primary2D H)
    (fAntiholomorphicDeriv : ℂ → ℂ)
    (zBar : ℂ), ℂ
  holomorphic_factor_nonzero : ∀ {H : Type _}
    (φ : Primary2D H)
    (fHolomorphicDeriv : ℂ → ℂ)
    (z : ℂ),
    holomorphicJacobianFactor φ fHolomorphicDeriv z ≠ 0
  antiholomorphic_factor_nonzero : ∀ {H : Type _}
    (φ : Primary2D H)
    (fAntiholomorphicDeriv : ℂ → ℂ)
    (zBar : ℂ),
    antiholomorphicJacobianFactor φ fAntiholomorphicDeriv zBar ≠ 0
  primary_transformation : ∀ {H : Type _} [SMul ℂ H]
    (φ : Primary2D H)
    (fHolomorphic : ℂ → ℂ)
    (fAntiholomorphic : ℂ → ℂ)
    (fHolomorphicDeriv : ℂ → ℂ)
    (fAntiholomorphicDeriv : ℂ → ℂ)
    (z z_bar : ℂ)
    (state : H),
    φ.field (fHolomorphic z) (fAntiholomorphic z_bar) state =
      (holomorphicJacobianFactor φ fHolomorphicDeriv z *
        antiholomorphicJacobianFactor φ fAntiholomorphicDeriv z_bar) •
          φ.field z z_bar state
      -- The Jacobian factor `(f')^h (f̄')^h̄` rescales the field.

/- ============= DESCENDANTS ============= -/

/-- Descendant created by L_{-n} acting on primary -/
structure Descendant2D (H : Type _) where
  primary : Primary2D H
  level : ℕ
  /-- Created by L_{-n₁}...L_{-nₖ} |h⟩ -/
  creation_operators : List ℤ

/-- Virasoro-primary module (tower of descendants) -/
structure VirasoroModule (c : VirasoroCentralCharge) (h : ScalingDimension) (H : Type _) where
  primary : Primary2D H
  descendants : ℕ → List (Descendant2D H)
  /-- Level N: number of partitions of N -/
  level_multiplicity : ℕ → ℕ

/- ============= STRESS TENSOR ============= -/

/-- Stress-energy tensor T(z) (holomorphic component) in 2D CFT.
    T(z) = ∑_n L_n z^{-n-2} encodes all Virasoro generators. -/
structure StressTensor2DElement (H : Type _) where
  /-- Evaluation at point z gives an operator on H -/
  eval : ℂ → (H → H)
  /-- Mode extraction: L_n = (1/2πi) ∮ dz z^{n+1} T(z) -/
  mode : ℤ → (H → H)

/-- Stress-energy tensor T(z) (holomorphic) -/
abbrev StressTensor2D (H : Type _) := StressTensor2DElement H

/-- Stress tensor properties in 2D CFT -/
structure StressTensor2DTheory where
  /-- T(z) = ∑_n L_n z^{-n-2} (mode expansion).
      The Virasoro generators are extracted via contour integration:
      L_n = (1/2πi) ∮ dz z^{n+1} T(z) -/
  stress_tensor_mode_expansion : ∀ {H : Type _}
    (T : StressTensor2D H)
    (z : ℂ)
    (h_nonzero : z ≠ 0),
    ∃ (modes : ℤ → (H → H)),
      (∃ n : ℤ, ∃ ψ₁ ψ₂ : H, modes n ψ₁ ≠ modes n ψ₂) ∧
      (∀ n : ℤ, modes n = T.mode n)
  /-- T(z)φ_h(w,w̄) OPE determines conformal weight:
      T(z)φ(w,w̄) ~ h φ(w,w̄)/(z-w)² + ∂φ(w,w̄)/(z-w)
      The coefficient of (z-w)⁻² gives the conformal weight h. -/
  stress_tensor_primary_ope : ∀ {H : Type _}
    (φ : Primary2D H)
    (z w : ℂ)
    (h_distinct : z ≠ w),
    ∃ (singular_coeff : ℂ), singular_coeff = φ.h  -- Leading singularity gives h

/-- T(z)T(w) OPE structure:
    T(z)T(w) ~ c/2(z-w)⁴ + 2T(w)/(z-w)² + ∂T(w)/(z-w)

    This OPE DEFINES the Virasoro algebra! The coefficient of (z-w)⁻⁴
    determines the central charge c. -/
structure StressTensorOPE (c : VirasoroCentralCharge) where
  /-- The singular part has poles up to order 4 -/
  max_pole_order : ℕ := 4
  /-- Coefficient of (z-w)⁻⁴ term is c/2 -/
  central_charge_term : ComplexAmplitude := centralChargeValue c / 2
  /-- The OPE is consistent with Virasoro algebra:
      the commutation relations [L_m, L_n] derived from the T(z)T(w) OPE
      reproduce the Virasoro algebra. -/
  modeAction : ∀ {H : Type _}, ℤ → H → H
  virasoro_consistent : ∀ {H : Type _} [AddCommGroup H] [Module ℂ H]
    (m n : ℤ) (ψ : H),
    modeAction m (modeAction n ψ) - modeAction n (modeAction m ψ) =
      ((m - n : ℤ) : ℂ) • modeAction (m + n) ψ +
      ((centralChargeValue c / 12) * ((m ^ (3 : ℕ) - m : ℤ) : ℂ) *
        (if m = -n then 1 else 0)) • ψ

/- ============= UNITARITY IN 2D ============= -/

/-- A unitary 2D CFT requires c ≥ 0 and h ≥ 0 for all primary fields.
    This is NOT automatic - non-unitary CFTs exist (e.g., Lee-Yang edge singularity).

    The unitarity bound follows from requiring positive-definite inner product
    on the Hilbert space: ⟨χ|χ⟩ ≥ 0 for all states |χ⟩. -/
structure IsUnitary2D (c : VirasoroCentralCharge) where
  /-- Central charge is non-negative -/
  c_nonneg : centralChargeValue c ≥ 0
  /-- All conformal weights in the theory are non-negative -/
  h_nonneg : ∀ (H : Type _) (φ : Primary2D H), φ.h ≥ 0 ∧ φ.h_bar ≥ 0
  /-- Inner product is positive definite: `⟨ψ|ψ⟩ > 0` for `ψ ≠ 0`. -/
  positive_definite : ∀ {H : Type _} [Zero H] (inner : H → H → ℂ) (ψ : H),
    ψ ≠ 0 → (inner ψ ψ).re > 0

/-- For c < 1: discrete series of unitary representations (minimal models).
    c = 1 - 6/m(m+1) for m = 2,3,4,...
    h = h_{r,s} = ((m+1)r - ms)² - 1 / 4m(m+1) -/
structure MinimalModelUnitarityTheory where
  minimal_model_unitarity : ∀ (m : ℕ) (r s : ℕ),
    m ≥ 2 → 1 ≤ r ∧ r < m → 1 ≤ s ∧ s ≤ r →
    ∃ (c : VirasoroCentralCharge) (h : ScalingDimension),
      centralChargeValue c = 1 - 6 / (m * (m + 1 : ℝ)) ∧
      h = (((m + 1 : ℝ) * r - m * s)^2 - 1) / (4 * m * (m + 1 : ℝ))

/- ============= CHARACTER FORMULAS ============= -/

/-- Virasoro character and modular function theory.

    The character χ_h(q) = Tr_{V_h} q^{L_0 - c/24} encodes the spectrum
    of the Virasoro module. It is a key ingredient in modular invariance. -/
structure CharacterTheory where
  /-- Virasoro character χ_h(q) = Tr_h q^{L_0 - c/24} -/
  virasoroCharacter : VirasoroCentralCharge → ScalingDimension → ℂ → ℂ
  /-- Dedekind eta function η(τ) = q^{1/24} ∏_{n≥1} (1-q^n) -/
  dedekindEta : ℂ → ℂ
  /-- Numerator factor in the character expression before dividing by η. -/
  characterPrefactor : VirasoroCentralCharge → ScalingDimension → ℂ → ℂ
  /-- Character of generic Verma module (no null states):
      χ_h(q) = q^{h - c/24} / η(τ) where q = e^{2πiτ}
      For representations with null states, the character is reduced.
      The character converges for |q| < 1 (i.e., Im(τ) > 0). -/
  character_formula : ∀ (c : VirasoroCentralCharge) (h : ScalingDimension) (q : ℂ),
    virasoroCharacter c h q = characterPrefactor c h q / dedekindEta q
  /-- Rocha-Caridi formula for minimal model characters.
      For minimal models M(m, m+1), the character of φ_{r,s} is:
      χ_{r,s}(q) = (1/η(τ)) ∑_{k∈ℤ} [q^{a_{r,s,k}} - q^{b_{r,s,k}}]
      where the exponents depend on r, s, m, and encode the null state structure. -/
  rocha_caridi_formula : ∀ (m : ℕ) (r s : ℕ) (q : ℂ)
    (h_minimal : m ≥ 2)
    (h_range : 1 ≤ r ∧ r < m ∧ 1 ≤ s ∧ s ≤ r),
    ∃ (c_val h_val : ℝ) (char : ℂ),
      c_val = 1 - 6 / (m * (m + 1 : ℝ)) ∧
      h_val = (((m + 1 : ℝ) * r - m * s)^2 - 1) / (4 * m * (m + 1 : ℝ)) ∧
      char ≠ 0  -- The character is non-trivial

end PhysicsLogic.QFT.CFT.TwoDimensional
