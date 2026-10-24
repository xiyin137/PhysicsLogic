import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Supersymmetric Vacuum-Energy Semantics

Witten's 1981 dynamical-breaking analysis and his 1982 index calculation
independently use the same narrow inference. A zero-energy state fixes the
ground-state energy to zero, and the global-supersymmetry breaking criterion
identifies spontaneous breaking with nonzero ground-state energy.

The original selected-regime route is retained below. A separate common-domain
operator refinement now computes the Hamiltonian from actual charges, proves
energy positivity and the normalized-state kernel criterion, and derives
positive-energy pairing from a Hermitian odd charge. Source representation,
operator domains, ground-state attainment, indices, Goldstini, and the
global-versus-local supersymmetry distinction remain separately qualified.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uRegime uEnergy uTheory uWorld uDerivation

/-!
## Actual Charge-Energy Operators

Witten 1981, pp. 515-516, equation (1), uses a sum of Hermitian charge
squares. Witten 1982, pp. 255-256, equations (1)-(3), uses one normalized
charge with Q^2 = H and its odd action on the actual fermion grading.
The source normalizations are not identified silently.

The inner-product space below may be a common invariant operator domain;
it need not be complete or finite dimensional. Symmetry on this domain is
an explicit premise, not a claim of essential self-adjointness. A physical
representation must separately justify the domain, normalization, spectrum,
and any attained ground state. No Poincare algebra, continuum regulator,
trace-class property, or infinite-volume conclusion follows from this core.
-/

namespace SupersymmetricOperator

noncomputable section

universe uCharge uSpace

variable {Charge : Type uCharge} {Space : Type uSpace}
variable [NormedAddCommGroup Space] [InnerProductSpace Complex Space]

/-- A common invariant inner-product domain, not an assertion of essential self-adjointness. -/
structure ChargeEnergyData (Charge : Type uCharge) (Space : Type uSpace)
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space] where
  normalization : Real
  charge : Charge -> Module.End Complex Space

def NormalizedAt (state : Space) : Prop := ‖state‖ = 1

namespace ChargeEnergyData

variable [Fintype Charge]

def hamiltonian (data : ChargeEnergyData Charge Space) : Module.End Complex Space :=
  (data.normalization : Complex) • ∑ charge, data.charge charge * data.charge charge

def energy (data : ChargeEnergyData Charge Space) (state : Space) : Real :=
  (inner Complex state (data.hamiltonian state)).re

def SymmetricChargesAt (data : ChargeEnergyData Charge Space) : Prop :=
  ∀ charge, (data.charge charge).IsSymmetric

def CommonKernelAt (data : ChargeEnergyData Charge Space) (state : Space) : Prop :=
  ∀ charge, data.charge charge state = 0

def GroundStateAt (data : ChargeEnergyData Charge Space) (state : Space) : Prop :=
  NormalizedAt state ∧
    ∀ candidate, NormalizedAt candidate -> data.energy state ≤ data.energy candidate

def AttainedGroundEnergyAt (data : ChargeEnergyData Charge Space) (value : Real) : Prop :=
  ∃ state, data.GroundStateAt state ∧ data.energy state = value

def HasSupersymmetricState (data : ChargeEnergyData Charge Space) : Prop :=
  ∃ state, NormalizedAt state ∧ data.CommonKernelAt state

def NonvacuousUnbrokenChargeVacuumAt
    (data : ChargeEnergyData Charge Space) (state : Space) : Prop :=
  0 < data.normalization ∧ data.SymmetricChargesAt ∧
    NormalizedAt state ∧ data.CommonKernelAt state ∧
      data.hamiltonian state = 0 ∧ data.energy state = 0 ∧
        data.GroundStateAt state

theorem actual_energy_is_sum_of_charge_norm_squares
    (data : ChargeEnergyData Charge Space)
    (symmetric : data.SymmetricChargesAt) (state : Space) :
    data.energy state =
      data.normalization * ∑ charge, ‖data.charge charge state‖ ^ 2 := by
  calc
    data.energy state =
        data.normalization *
          ∑ charge, (inner Complex state (data.charge charge (data.charge charge state))).re := by
      unfold energy hamiltonian
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [Module.End.mul_apply]
      rw [inner_smul_right, inner_sum]
      simp
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro charge _
      rw [← symmetric charge state (data.charge charge state)]
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast

theorem symmetric_charge_squares_have_nonnegative_energy
    (data : ChargeEnergyData Charge Space)
    (nonnegative : 0 ≤ data.normalization)
    (symmetric : data.SymmetricChargesAt) (state : Space) :
    0 ≤ data.energy state := by
  rw [data.actual_energy_is_sum_of_charge_norm_squares symmetric]
  exact mul_nonneg nonnegative (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem zero_energy_iff_every_actual_charge_annihilates
    (data : ChargeEnergyData Charge Space)
    (positive : 0 < data.normalization)
    (symmetric : data.SymmetricChargesAt) (state : Space) :
    data.energy state = 0 ↔ data.CommonKernelAt state := by
  rw [data.actual_energy_is_sum_of_charge_norm_squares symmetric]
  constructor
  · intro zero
    have sumZero := (mul_eq_zero.mp zero).resolve_left (ne_of_gt positive)
    intro charge
    have each : ‖data.charge charge state‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sumZero
        charge (Finset.mem_univ charge)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp each)
  · intro kernel
    simp [CommonKernelAt] at kernel
    simp [kernel]

theorem actual_hamiltonian_kernel_iff_common_charge_kernel
    (data : ChargeEnergyData Charge Space)
    (positive : 0 < data.normalization)
    (symmetric : data.SymmetricChargesAt) (state : Space) :
    data.hamiltonian state = 0 ↔ data.CommonKernelAt state := by
  constructor
  · intro zero
    apply (data.zero_energy_iff_every_actual_charge_annihilates positive symmetric state).mp
    simp [energy, zero]
  · intro kernel
    unfold hamiltonian
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    change ∀ charge, data.charge charge state = 0 at kernel
    simp [kernel]

theorem actual_zero_expectation_iff_zero_energy_eigenstate
    (data : ChargeEnergyData Charge Space)
    (positive : 0 < data.normalization)
    (symmetric : data.SymmetricChargesAt) (state : Space) :
    data.energy state = 0 ↔ data.hamiltonian state = 0 :=
  (data.zero_energy_iff_every_actual_charge_annihilates positive symmetric state).trans
    (data.actual_hamiltonian_kernel_iff_common_charge_kernel positive symmetric state).symm

theorem a_normalized_common_kernel_state_is_an_actual_ground_state
    (data : ChargeEnergyData Charge Space)
    (positive : 0 < data.normalization)
    (symmetric : data.SymmetricChargesAt) (state : Space)
    (normalized : NormalizedAt state) (kernel : data.CommonKernelAt state) :
    data.GroundStateAt state := by
  refine ⟨normalized, ?_⟩
  intro candidate _
  rw [(data.zero_energy_iff_every_actual_charge_annihilates positive symmetric state).mpr kernel]
  exact data.symmetric_charge_squares_have_nonnegative_energy positive.le symmetric candidate

theorem actual_normalized_kernel_realizes_nonvacuous_unbroken_vacuum
    (data : ChargeEnergyData Charge Space)
    (positive : 0 < data.normalization)
    (symmetric : data.SymmetricChargesAt) (state : Space)
    (normalized : NormalizedAt state) (kernel : data.CommonKernelAt state) :
    data.NonvacuousUnbrokenChargeVacuumAt state :=
  ⟨positive, symmetric, normalized, kernel,
    (data.actual_hamiltonian_kernel_iff_common_charge_kernel positive symmetric state).mpr kernel,
    (data.zero_energy_iff_every_actual_charge_annihilates positive symmetric state).mpr kernel,
    data.a_normalized_common_kernel_state_is_an_actual_ground_state
      positive symmetric state normalized kernel⟩

theorem nonvacuous_charge_vacuum_iff_positive_symmetric_normalized_kernel
    (data : ChargeEnergyData Charge Space) (state : Space) :
    data.NonvacuousUnbrokenChargeVacuumAt state ↔
      0 < data.normalization ∧ (∀ charge, (data.charge charge).IsSymmetric) ∧
        ‖state‖ = 1 ∧ ∀ charge, data.charge charge state = 0 := by
  constructor
  · intro vacuum
    exact ⟨vacuum.1, vacuum.2.1, vacuum.2.2.1, vacuum.2.2.2.1⟩
  · rintro ⟨positive, symmetric, normalized, kernel⟩
    exact data.actual_normalized_kernel_realizes_nonvacuous_unbroken_vacuum
      positive symmetric state normalized kernel

theorem zero_attained_ground_energy_iff_normalizable_supersymmetric_state
    (data : ChargeEnergyData Charge Space)
    (positive : 0 < data.normalization) (symmetric : data.SymmetricChargesAt)
    (value : Real) (attained : data.AttainedGroundEnergyAt value) :
    value = 0 ↔ data.HasSupersymmetricState := by
  obtain ⟨ground, groundState, energyValue⟩ := attained
  constructor
  · intro zero
    refine ⟨ground, groundState.1, ?_⟩
    exact (data.zero_energy_iff_every_actual_charge_annihilates positive symmetric ground).mp
      (energyValue.trans zero)
  · rintro ⟨state, normalized, kernel⟩
    have zero := (data.zero_energy_iff_every_actual_charge_annihilates
      positive symmetric state).mpr kernel
    have lower := groundState.2 state normalized
    have nonnegative :=
      data.symmetric_charge_squares_have_nonnegative_energy positive.le symmetric ground
    linarith

theorem absence_of_a_supersymmetric_state_gives_positive_attained_ground_energy
    (data : ChargeEnergyData Charge Space)
    (positive : 0 < data.normalization) (symmetric : data.SymmetricChargesAt)
    (value : Real) (attained : data.AttainedGroundEnergyAt value)
    (absent : ¬data.HasSupersymmetricState) :
    0 < value := by
  have nonzero : value ≠ 0 := fun zero =>
    absent ((data.zero_attained_ground_energy_iff_normalizable_supersymmetric_state
      positive symmetric value attained).mp zero)
  obtain ⟨ground, _, energyValue⟩ := attained
  have nonnegative :=
    data.symmetric_charge_squares_have_nonnegative_energy positive.le symmetric ground
  rw [energyValue] at nonnegative
  exact lt_of_le_of_ne nonnegative (Ne.symm nonzero)

omit [InnerProductSpace Complex Space] in
theorem a_normalized_state_is_not_the_zero_vector
    (state : Space) (normalized : NormalizedAt state) : state ≠ 0 := by
  intro zero
  simp [NormalizedAt, zero] at normalized

omit [Fintype Charge] in
theorem an_annihilated_state_has_zero_charge_anticommutator_expectation
    (data : ChargeEnergyData Charge Space) (symmetric : data.SymmetricChargesAt)
    (state : Space) (kernel : data.CommonKernelAt state)
    (charge : Charge) (operator : Module.End Complex Space) :
    inner Complex state
      ((data.charge charge * operator + operator * data.charge charge) state) = 0 := by
  simp only [LinearMap.add_apply, Module.End.mul_apply, inner_add_right]
  rw [← symmetric charge state (operator state), kernel charge]
  simp

def shiftedHamiltonian (data : ChargeEnergyData Charge Space) (shift : Real) :
    Module.End Complex Space :=
  data.hamiltonian + (shift : Complex) • LinearMap.id

theorem changing_the_energy_origin_changes_the_actual_expectation
    (data : ChargeEnergyData Charge Space) (shift : Real) (state : Space) :
    (inner Complex state (data.shiftedHamiltonian shift state)).re =
      data.energy state + shift * ‖state‖ ^ 2 := by
  change (inner Complex state (data.hamiltonian state + (shift : Complex) • state)).re = _
  rw [inner_add_right, inner_smul_right]
  have square : (inner Complex state state).re = ‖state‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, square]
  rfl

end ChargeEnergyData

/-- One normalized Hermitian charge and an actual fermion grading. -/
structure GradedChargeData (Space : Type uSpace)
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space] where
  charge : Module.End Complex Space
  grading : Module.End Complex Space

namespace GradedChargeData

def hamiltonian (data : GradedChargeData Space) : Module.End Complex Space :=
  data.charge * data.charge

def energyData (data : GradedChargeData Space) : ChargeEnergyData Unit Space where
  normalization := 1
  charge := fun _ => data.charge

def AlgebraAt (data : GradedChargeData Space) : Prop :=
  data.charge.IsSymmetric ∧ data.grading.IsSymmetric ∧
    data.grading * data.grading = 1 ∧
      data.grading * data.charge = -(data.charge * data.grading)

def HasEnergyAt (data : GradedChargeData Space) (value : Real) (state : Space) : Prop :=
  data.hamiltonian state = (value : Complex) • state

def EvenAt (data : GradedChargeData Space) (state : Space) : Prop :=
  data.grading state = state

def OddAt (data : GradedChargeData Space) (state : Space) : Prop :=
  data.grading state = -state

def partner (data : GradedChargeData Space) (value : Real) (state : Space) : Space :=
  (Real.sqrt value : Complex)⁻¹ • data.charge state

def NonvacuousPositivePairAt
    (data : GradedChargeData Space) (value : Real) (state : Space) : Prop :=
  data.AlgebraAt ∧ 0 < value ∧ NormalizedAt state ∧
    data.EvenAt state ∧ data.HasEnergyAt value state ∧
      NormalizedAt (data.partner value state) ∧ data.OddAt (data.partner value state) ∧
        data.HasEnergyAt value (data.partner value state) ∧
          data.charge state = (Real.sqrt value : Complex) • data.partner value state ∧
            data.charge (data.partner value state) = (Real.sqrt value : Complex) • state ∧
              inner Complex state (data.partner value state) = 0

theorem normalized_single_charge_has_the_same_hamiltonian
    (data : GradedChargeData Space) :
    data.energyData.hamiltonian = data.hamiltonian := by
  simp [energyData, ChargeEnergyData.hamiltonian, hamiltonian]

theorem actual_eigenstate_has_its_energy_expectation
    (data : GradedChargeData Space) (value : Real) (state : Space)
    (eigenstate : data.HasEnergyAt value state) :
    data.energyData.energy state = value * ‖state‖ ^ 2 := by
  unfold ChargeEnergyData.energy
  rw [data.normalized_single_charge_has_the_same_hamiltonian, eigenstate,
    inner_smul_right]
  have square : (inner Complex state state).re = ‖state‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, square]

theorem actual_charge_norm_is_fixed_by_the_eigenvalue
    (data : GradedChargeData Space) (symmetric : data.charge.IsSymmetric)
    (value : Real) (state : Space) (eigenstate : data.HasEnergyAt value state) :
    ‖data.charge state‖ ^ 2 = value * ‖state‖ ^ 2 := by
  have normIdentity := data.energyData.actual_energy_is_sum_of_charge_norm_squares
    (fun _ => symmetric) state
  rw [data.actual_eigenstate_has_its_energy_expectation value state eigenstate] at normIdentity
  simpa [energyData] using normIdentity.symm

theorem actual_positive_energy_partner_preserves_norm
    (data : GradedChargeData Space) (symmetric : data.charge.IsSymmetric)
    (value : Real) (positive : 0 < value) (state : Space)
    (eigenstate : data.HasEnergyAt value state) :
    ‖data.partner value state‖ = ‖state‖ := by
  have chargeNorm := data.actual_charge_norm_is_fixed_by_the_eigenvalue
    symmetric value state eigenstate
  have scalarNorm : ‖(Real.sqrt value : Complex)⁻¹‖ = (Real.sqrt value)⁻¹ := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg value)]
  have normSquare : ‖data.partner value state‖ ^ 2 = ‖state‖ ^ 2 := by
    rw [partner, norm_smul, scalarNorm, mul_pow, inv_pow,
      Real.sq_sqrt positive.le, chargeNorm]
    field_simp
  nlinarith [norm_nonneg (data.partner value state), norm_nonneg state]

theorem actual_positive_energy_partner_has_the_same_energy
    (data : GradedChargeData Space) (value : Real) (state : Space)
    (eigenstate : data.HasEnergyAt value state) :
    data.HasEnergyAt value (data.partner value state) := by
  change data.charge (data.charge state) = (value : Complex) • state at eigenstate
  change data.charge (data.charge
    ((Real.sqrt value : Complex)⁻¹ • data.charge state)) =
      (value : Complex) • ((Real.sqrt value : Complex)⁻¹ • data.charge state)
  simp only [map_smul]
  rw [eigenstate, map_smul]
  simp only [smul_smul, mul_comm]

theorem actual_charge_reverses_grading
    (data : GradedChargeData Space) (algebra : data.AlgebraAt) (state : Space) :
    data.grading (data.charge state) = -data.charge (data.grading state) := by
  have applied := LinearMap.congr_fun algebra.2.2.2 state
  simpa only [Module.End.mul_apply, LinearMap.neg_apply] using applied

theorem actual_positive_energy_partner_is_fermionic
    (data : GradedChargeData Space) (algebra : data.AlgebraAt)
    (value : Real) (state : Space) (even : data.EvenAt state) :
    data.OddAt (data.partner value state) := by
  unfold OddAt partner
  rw [map_smul, data.actual_charge_reverses_grading algebra, even, smul_neg]

theorem actual_positive_energy_pair_has_the_source_charge_actions
    (data : GradedChargeData Space) (value : Real) (positive : 0 < value)
    (state : Space) (eigenstate : data.HasEnergyAt value state) :
    data.charge state = (Real.sqrt value : Complex) • data.partner value state ∧
      data.charge (data.partner value state) = (Real.sqrt value : Complex) • state := by
  have rootNonzero : (Real.sqrt value : Complex) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 positive))
  have rootSquare : (Real.sqrt value : Complex) ^ 2 = (value : Complex) := by
    exact_mod_cast Real.sq_sqrt positive.le
  constructor
  · simp [partner, smul_smul, rootNonzero]
  · change data.charge (data.charge state) = (value : Complex) • state at eigenstate
    simp only [partner, map_smul, eigenstate, smul_smul]
    rw [← rootSquare]
    congr 1
    field_simp

theorem applying_the_normalized_positive_energy_partner_twice_recovers_the_state
    (data : GradedChargeData Space) (value : Real) (positive : 0 < value)
    (state : Space) (eigenstate : data.HasEnergyAt value state) :
    data.partner value (data.partner value state) = state := by
  have actions := data.actual_positive_energy_pair_has_the_source_charge_actions
    value positive state eigenstate
  have rootNonzero : (Real.sqrt value : Complex) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 positive))
  change (Real.sqrt value : Complex)⁻¹ • data.charge (data.partner value state) = state
  rw [actions.2]
  simp only [smul_smul, inv_mul_cancel₀ rootNonzero, one_smul]

theorem actual_opposite_grading_states_are_orthogonal
    (data : GradedChargeData Space) (symmetric : data.grading.IsSymmetric)
    (even odd : Space) (evenParity : data.EvenAt even) (oddParity : data.OddAt odd) :
    inner Complex even odd = 0 := by
  have equality := symmetric even odd
  rw [evenParity, oddParity, inner_neg_right] at equality
  linear_combination (1 / 2 : Complex) * equality

theorem actual_supersymmetry_algebra_derives_a_nonvacuous_positive_pair
    (data : GradedChargeData Space) (algebra : data.AlgebraAt)
    (value : Real) (positive : 0 < value) (state : Space)
    (normalized : NormalizedAt state) (even : data.EvenAt state)
    (eigenstate : data.HasEnergyAt value state) :
    data.NonvacuousPositivePairAt value state := by
  have partnerNorm := data.actual_positive_energy_partner_preserves_norm
    algebra.1 value positive state eigenstate
  have partnerOdd := data.actual_positive_energy_partner_is_fermionic
    algebra value state even
  have actions := data.actual_positive_energy_pair_has_the_source_charge_actions
    value positive state eigenstate
  exact ⟨algebra, positive, normalized, even, eigenstate,
    partnerNorm.trans normalized, partnerOdd,
    data.actual_positive_energy_partner_has_the_same_energy value state eigenstate,
    actions.1, actions.2,
    data.actual_opposite_grading_states_are_orthogonal
      algebra.2.1 state (data.partner value state) even partnerOdd⟩

theorem a_zero_energy_state_is_annihilated_not_paired_by_the_charge
    (data : GradedChargeData Space) (symmetric : data.charge.IsSymmetric)
    (state : Space) (zero : data.HasEnergyAt 0 state) :
    data.charge state = 0 := by
  have normZero := data.actual_charge_norm_is_fixed_by_the_eigenvalue
    symmetric 0 state zero
  have : ‖data.charge state‖ ^ 2 = 0 := by simpa using normZero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)

end GradedChargeData

end

end SupersymmetricOperator

/-!
## Scalar Supersymmetric Zero Modes

Witten 1981, pp. 537-539, and the quantum-mechanical diagnostic of Witten
1982, pp. 259-260, require the same distinction: a solution of a first-order
charge equation is a physical candidate only when it is square integrable.
The equations below act on actual complex functions on the real line.
Their solution spaces are complex submodules, and their dimensions are
derived from the exponential solution and its actual Lebesgue L2 condition.

The grading convention puts the negative-exponent component first.
The differential charge is a formal factorization, not a claim that its
unbounded Hilbert-space closure, adjoint domain, discrete spectrum, or
regulated trace has been constructed. Those analytic identifications
remain separate, precise realization obligations in a physical application.
-/

namespace ScalarSupersymmetricZeroMode

open MeasureTheory Set

noncomputable section

structure Data where
  planck : Real
  potential : Real -> Real
  primitive : Real -> Real

namespace Data

def PrimitiveAt (data : Data) : Prop :=
  0 < data.planck ∧
    ∀ position, HasDerivAt data.primitive (data.potential position) position

def exponent (data : Data) (sign position : Real) : Real :=
  sign * (data.primitive position - data.primitive 0) / data.planck

def profile (data : Data) (sign : Real) (position : Real) : Complex :=
  Real.exp (data.exponent sign position)

def ZeroEquationAt (data : Data) (sign : Real) (wave : Real -> Complex) : Prop :=
  ∀ position, HasDerivAt wave
    (((sign * data.potential position / data.planck : Real) : Complex) * wave position) position

def NormalizableZeroModeAt (data : Data) (sign : Real) (wave : Real -> Complex) : Prop :=
  data.ZeroEquationAt sign wave ∧ MemLp wave 2 volume ∧ wave 0 ≠ 0

def NonvacuousZeroModeObstructionAt (data : Data) (sign : Real) : Prop :=
  data.PrimitiveAt ∧
    data.ZeroEquationAt sign (data.profile sign) ∧ data.profile sign 0 = 1 ∧
      ¬MemLp (data.profile sign) 2 volume ∧
        ∀ wave, data.ZeroEquationAt sign wave -> MemLp wave 2 volume -> wave = 0

theorem the_profile_is_one_at_the_reference_point (data : Data) (sign : Real) :
    data.profile sign 0 = 1 := by
  simp [profile, exponent]

theorem the_exponent_has_the_actual_superpotential_derivative
    (data : Data) (primitive : data.PrimitiveAt) (sign position : Real) :
    HasDerivAt (data.exponent sign) (sign * data.potential position / data.planck) position := by
  simpa [exponent] using
    (((primitive.2 position).sub_const (data.primitive 0)).const_mul sign).div_const data.planck

theorem the_exponential_profile_solves_the_actual_zero_mode_equation
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real) :
    data.ZeroEquationAt sign (data.profile sign) := by
  intro position
  have derivative :=
    (data.the_exponent_has_the_actual_superpotential_derivative primitive sign position).exp.ofReal_comp
  convert derivative using 1
  simp [profile]
  ring

theorem every_zero_mode_is_the_exponential_profile_times_its_initial_value
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real) (wave : Real -> Complex)
    (equation : data.ZeroEquationAt sign wave) :
    wave = fun position => wave 0 * data.profile sign position := by
  let factor : Real -> Complex := data.profile (-sign)
  have factorEquation :=
    data.the_exponential_profile_solves_the_actual_zero_mode_equation primitive (-sign)
  have productDerivative (position : Real) :
      HasDerivAt (fun x => wave x * factor x) 0 position := by
    convert (equation position).mul (factorEquation position) using 1
    dsimp [factor]
    push_cast
    ring
  have constant (position : Real) : wave position * factor position = wave 0 := by
    have same := is_const_of_deriv_eq_zero
      (fun x => (productDerivative x).differentiableAt)
      (fun x => (productDerivative x).deriv) position 0
    simpa [factor, data.the_profile_is_one_at_the_reference_point] using same
  funext position
  have inverse : factor position * data.profile sign position = 1 := by
    dsimp [factor, profile]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have cancel : data.exponent (-sign) position + data.exponent sign position = 0 := by
      unfold exponent
      ring
    simp [cancel]
  calc
    wave position = wave position * (factor position * data.profile sign position) := by rw [inverse, mul_one]
    _ = wave 0 * data.profile sign position := by rw [← mul_assoc, constant]

theorem a_nonzero_square_integrable_solution_requires_a_square_integrable_profile
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real) (wave : Real -> Complex)
    (equation : data.ZeroEquationAt sign wave) (integrable : MemLp wave 2 volume)
    (nonzero : wave 0 ≠ 0) : MemLp (data.profile sign) 2 volume := by
  have representation :=
    data.every_zero_mode_is_the_exponential_profile_times_its_initial_value primitive sign wave equation
  have scaled := integrable.const_mul (wave 0)⁻¹
  have identifies : (fun position => (wave 0)⁻¹ * wave position) = data.profile sign := by
    funext position
    nth_rw 2 [representation]
    simp [nonzero]
  rwa [identifies] at scaled

theorem a_nonintegrable_profile_excludes_every_nonzero_normalizable_solution
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real)
    (notIntegrable : ¬MemLp (data.profile sign) 2 volume) :
    data.NonvacuousZeroModeObstructionAt sign := by
  refine ⟨primitive, data.the_exponential_profile_solves_the_actual_zero_mode_equation primitive sign,
    data.the_profile_is_one_at_the_reference_point sign, notIntegrable, ?_⟩
  intro wave equation integrable
  have initialZero : wave 0 = 0 := by
    by_contra nonzero
    exact notIntegrable
      (data.a_nonzero_square_integrable_solution_requires_a_square_integrable_profile
        primitive sign wave equation integrable nonzero)
  rw [data.every_zero_mode_is_the_exponential_profile_times_its_initial_value
    primitive sign wave equation]
  funext position
  simp [initialZero]

theorem an_integrable_profile_is_an_actual_nonzero_normalizable_zero_mode
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real)
    (integrable : MemLp (data.profile sign) 2 volume) :
    data.NormalizableZeroModeAt sign (data.profile sign) :=
  ⟨data.the_exponential_profile_solves_the_actual_zero_mode_equation primitive sign,
    integrable, by rw [data.the_profile_is_one_at_the_reference_point]; exact one_ne_zero⟩

theorem nondecay_on_an_infinite_measure_set_excludes_square_integrability
    (data : Data) (sign : Real) (region : Set Real)
    (measurable : MeasurableSet region) (infiniteMeasure : volume region = ⊤)
    (nondecay : ∀ position ∈ region, 0 ≤ data.exponent sign position) :
    ¬MemLp (data.profile sign) 2 volume := by
  intro integrable
  have squared := (memLp_two_iff_integrable_sq_norm integrable.1).mp integrable
  have constant : IntegrableOn (fun _ : Real => (1 : Real)) region := by
    apply squared.integrableOn.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurable] with position member
    have lower : 1 ≤ Real.exp (data.exponent sign position) := Real.one_le_exp (nondecay position member)
    simp only [norm_one, profile, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    nlinarith
  have impossible := (integrableOn_const_iff (C := (1 : Real))).mp constant
  simp [infiniteMeasure] at impossible

theorem a_nondecaying_positive_tail_excludes_normalizable_zero_modes
    (data : Data) (primitive : data.PrimitiveAt) (sign threshold : Real)
    (nondecay : ∀ position, threshold < position -> 0 ≤ data.exponent sign position) :
    data.NonvacuousZeroModeObstructionAt sign := by
  apply data.a_nonintegrable_profile_excludes_every_nonzero_normalizable_solution primitive sign
  exact data.nondecay_on_an_infinite_measure_set_excludes_square_integrability
    sign (Ioi threshold) measurableSet_Ioi (by simp) nondecay

theorem a_nondecaying_negative_tail_excludes_normalizable_zero_modes
    (data : Data) (primitive : data.PrimitiveAt) (sign threshold : Real)
    (nondecay : ∀ position, position < threshold -> 0 ≤ data.exponent sign position) :
    data.NonvacuousZeroModeObstructionAt sign := by
  apply data.a_nonintegrable_profile_excludes_every_nonzero_normalizable_solution primitive sign
  exact data.nondecay_on_an_infinite_measure_set_excludes_square_integrability
    sign (Iio threshold) measurableSet_Iio (by simp) nondecay

def zeroModeSpace (data : Data) (sign : Real) : Submodule Complex (Real -> Complex) where
  carrier := {wave | data.ZeroEquationAt sign wave ∧ MemLp wave 2 volume}
  zero_mem' := by
    refine ⟨?_, MemLp.zero⟩
    intro position
    simpa using (hasDerivAt_const position (0 : Complex))
  add_mem' := by
    intro first second firstMode secondMode
    refine ⟨?_, firstMode.2.add secondMode.2⟩
    intro position
    convert (firstMode.1 position).add (secondMode.1 position) using 1
    simp [mul_add]
  smul_mem' := by
    intro scalar wave mode
    refine ⟨?_, mode.2.const_smul scalar⟩
    intro position
    convert (mode.1 position).const_mul scalar using 1
    simp [Pi.smul_apply, smul_eq_mul]
    ring

def initialValue (data : Data) (sign : Real) : data.zeroModeSpace sign →ₗ[Complex] Complex where
  toFun := fun wave => wave.val 0
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem actual_zero_mode_initial_values_determine_the_entire_wave
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real) :
    Function.Injective (data.initialValue sign) := by
  intro first second equal
  apply Subtype.ext
  rw [data.every_zero_mode_is_the_exponential_profile_times_its_initial_value
      primitive sign first.val first.property.1,
    data.every_zero_mode_is_the_exponential_profile_times_its_initial_value
      primitive sign second.val second.property.1]
  change first.val 0 = second.val 0 at equal
  rw [equal]

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_normalizable_zero_mode_space_is_finite_dimensional
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real) :
    FiniteDimensional Complex (data.zeroModeSpace sign) :=
  FiniteDimensional.of_injective (data.initialValue sign)
    (data.actual_zero_mode_initial_values_determine_the_entire_wave primitive sign)

theorem an_integrable_profile_spans_the_actual_normalizable_kernel
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real)
    (integrable : MemLp (data.profile sign) 2 volume) :
    data.zeroModeSpace sign = Submodule.span Complex {data.profile sign} := by
  apply le_antisymm
  · intro wave mode
    have representation : wave = wave 0 • data.profile sign :=
      data.every_zero_mode_is_the_exponential_profile_times_its_initial_value
        primitive sign wave mode.1
    rw [representation]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro wave member
    obtain rfl := Set.mem_singleton_iff.mp member
    exact ⟨data.the_exponential_profile_solves_the_actual_zero_mode_equation primitive sign, integrable⟩

theorem an_obstruction_makes_the_actual_normalizable_kernel_zero
    (data : Data) (sign : Real) (obstruction : data.NonvacuousZeroModeObstructionAt sign) :
    data.zeroModeSpace sign = ⊥ := by
  apply (data.zeroModeSpace sign).eq_bot_iff.mpr
  intro wave mode
  exact obstruction.2.2.2.2 wave mode.1 mode.2

def zeroModeCount (data : Data) (sign : Real) : Nat :=
  Module.finrank Complex (data.zeroModeSpace sign)

def gradedKernelIndex (data : Data) : Int :=
  (data.zeroModeCount (-1) : Int) - data.zeroModeCount 1

theorem an_integrable_profile_has_exactly_one_normalizable_zero_mode
    (data : Data) (primitive : data.PrimitiveAt) (sign : Real)
    (integrable : MemLp (data.profile sign) 2 volume) : data.zeroModeCount sign = 1 := by
  rw [zeroModeCount, data.an_integrable_profile_spans_the_actual_normalizable_kernel
    primitive sign integrable]
  apply finrank_span_singleton
  intro zero
  have atOrigin := congrFun zero 0
  rw [data.the_profile_is_one_at_the_reference_point] at atOrigin
  exact one_ne_zero atOrigin

theorem an_obstruction_has_no_normalizable_zero_modes
    (data : Data) (sign : Real) (obstruction : data.NonvacuousZeroModeObstructionAt sign) :
    data.zeroModeCount sign = 0 := by
  rw [zeroModeCount, data.an_obstruction_makes_the_actual_normalizable_kernel_zero sign obstruction]
  simp

def supercharge (data : Data) (wave : (Real -> Complex) × (Real -> Complex)) :
    (Real -> Complex) × (Real -> Complex) :=
  (fun position => -(data.planck : Complex) * deriv wave.2 position +
    (data.potential position : Complex) * wave.2 position,
   fun position => (data.planck : Complex) * deriv wave.1 position +
    (data.potential position : Complex) * wave.1 position)

def grading (wave : (Real -> Complex) × (Real -> Complex)) :
    (Real -> Complex) × (Real -> Complex) := (wave.1, -wave.2)

theorem the_actual_first_order_charge_reverses_the_grading
    (data : Data) (wave : (Real -> Complex) × (Real -> Complex)) :
    data.supercharge (grading wave) = -grading (data.supercharge wave) := by
  apply Prod.ext <;> funext position
  all_goals simp [supercharge, grading]
  all_goals ring

theorem two_actual_zero_mode_equations_annihilate_the_first_order_charge
    (data : Data) (primitive : data.PrimitiveAt)
    (even odd : Real -> Complex)
    (evenEquation : data.ZeroEquationAt (-1) even)
    (oddEquation : data.ZeroEquationAt 1 odd) :
    data.supercharge (even, odd) = 0 := by
  have nonzero : (data.planck : Complex) ≠ 0 := by exact_mod_cast primitive.1.ne'
  apply Prod.ext <;> funext position
  all_goals change _ = (0 : Complex)
  · simp only [supercharge, oddEquation position |>.deriv, one_mul, Complex.ofReal_div]
    field_simp
    ring
  · simp only [supercharge, evenEquation position |>.deriv,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    field_simp
    ring

end Data

end

end ScalarSupersymmetricZeroMode


/--
The selected vacuum-energy calculation retains its physical regime, the two
energy values being compared, and exactly the three relation families used by
the shared routes. It stores no proof of a zero-energy state, spectral bridge,
supersymmetry status, theory use, or physical representation.
-/
structure SupersymmetricVacuumEnergyCalculationModel
    (Regime : Type uRegime) (Energy : Type uEnergy) where
  regime : Regime
  groundEnergy : Energy
  zeroEnergy : Energy
  hasZeroEnergyState : Regime → Prop
  groundStateEnergy : Regime → Energy
  supersymmetryBrokenAt : Regime → Prop

/--
Proof-free physical indices selected by the repeated zero-state route. The
constraint stores no zero-state witness, spectral bridge, breaking criterion,
or unbroken conclusion.
-/
structure SupersymmetricVacuumRouteConstraint
    (Regime : Type uRegime) (Energy : Type uEnergy) where
  regime : Regime
  groundEnergy : Energy
  zeroEnergy : Energy

/--
The ordinary vacuum constraint plus one typed paper-local derivation. The
derivation relation remains proposition-valued and independent of the source
description, so common zero-energy output cannot identify two paper routes.
-/
structure SupersymmetricVacuumDerivationConstraint
    (Regime : Type uRegime)
    (Energy : Type uEnergy)
    (Derivation : Type uDerivation) where
  vacuumConstraint : SupersymmetricVacuumRouteConstraint Regime Energy
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected zero-energy, supersymmetry-unbroken phenomenon. Its occurrence
still requires the route; the record itself stores no proof.
-/
structure UnbrokenZeroEnergyVacuumPhenomenon
    (Regime : Type uRegime) (Energy : Type uEnergy) where
  regime : Regime
  groundEnergy : Energy
  zeroEnergy : Energy

namespace SupersymmetricVacuumEnergyCalculationModel

variable
  {Regime : Type uRegime} {Energy : Type uEnergy}

/--
Direct content of an unbroken zero-energy vacuum. The selected ground-energy
coordinate, actual zero-energy state, one-way spectral bridge, breaking
criterion, zero-energy output, and unbroken conclusion all hold together on
one proof-free model.
-/
def NonvacuousUnbrokenZeroEnergyVacuumAt
    (model : SupersymmetricVacuumEnergyCalculationModel Regime Energy) :
    Prop :=
  model.groundEnergy = model.groundStateEnergy model.regime ∧
    model.hasZeroEnergyState model.regime ∧
      (model.hasZeroEnergyState model.regime →
        model.groundStateEnergy model.regime = model.zeroEnergy) ∧
        (model.supersymmetryBrokenAt model.regime ↔
          model.groundStateEnergy model.regime ≠ model.zeroEnergy) ∧
          model.groundEnergy = model.zeroEnergy ∧
            ¬model.supersymmetryBrokenAt model.regime

/-- The proof-free route constraint selected by one vacuum-energy model. -/
def selectedUnbrokenVacuumRouteConstraint
    (model : SupersymmetricVacuumEnergyCalculationModel Regime Energy) :
    SupersymmetricVacuumRouteConstraint Regime Energy where
  regime := model.regime
  groundEnergy := model.groundEnergy
  zeroEnergy := model.zeroEnergy

/-- The selected route constraint with one paper-local derivation. -/
def selectedUnbrokenVacuumDerivationConstraint
    (model : SupersymmetricVacuumEnergyCalculationModel Regime Energy)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SupersymmetricVacuumDerivationConstraint Regime Energy Derivation where
  vacuumConstraint := model.selectedUnbrokenVacuumRouteConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free unbroken-vacuum phenomenon selected by one model. -/
def selectedUnbrokenZeroEnergyVacuumPhenomenon
    (model : SupersymmetricVacuumEnergyCalculationModel Regime Energy) :
    UnbrokenZeroEnergyVacuumPhenomenon Regime Energy where
  regime := model.regime
  groundEnergy := model.groundEnergy
  zeroEnergy := model.zeroEnergy

end SupersymmetricVacuumEnergyCalculationModel

/-- The containing supersymmetric theory is distinct from the calculation. -/
structure SupersymmetricVacuumEnergyTheory
    (Theory : Type uTheory)
    (Regime : Type uRegime) (Energy : Type uEnergy) where
  theory : Theory
  calculation :
    SupersymmetricVacuumEnergyCalculationModel Regime Energy

/-- The represented physical system is distinct from model and theory. -/
structure SupersymmetricVacuumEnergyWorld
    (World : Type uWorld)
    (Regime : Type uRegime) (Energy : Type uEnergy) where
  world : World
  calculation :
    SupersymmetricVacuumEnergyCalculationModel Regime Energy

/--
Only the repeated vacuum-energy claims transfer. Supercharge algebras,
indices, Goldstini, instantons, and gauge-theory identities are not
constructors.
-/
inductive SupersymmetricVacuumEnergyClaim where
  | selectedSupersymmetricVacuumEnergyData
  | zeroEnergyState
  | zeroStateFixesGroundEnergy
  | breakingEnergyCriterion
  | unbrokenRouteApplicable
  | zeroGroundEnergy
  | supersymmetryUnbroken
  | unbrokenZeroEnergyVacuum
  | nonvacuousUnbrokenZeroEnergyVacuum
  | establishedUnbrokenZeroEnergyVacuum
deriving DecidableEq, Repr

/--
Paper-local meanings for a selected vacuum-energy calculation, the theory
using it, and the physical system it represents.
-/
structure SupersymmetricVacuumEnergyInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Regime : Type uRegime)
    (Energy : Type uEnergy) where
  theoryUsesSupersymmetricVacuumEnergyModel :
    Theory →
      SupersymmetricVacuumEnergyCalculationModel Regime Energy →
      Prop
  supersymmetricVacuumEnergyModelRepresentsWorld :
    SupersymmetricVacuumEnergyCalculationModel Regime Energy →
      World → Prop
  theoryClaim :
    Theory →
      SupersymmetricVacuumEnergyCalculationModel Regime Energy →
      SupersymmetricVacuumEnergyClaim → Prop
  physicalClaim :
    World →
      SupersymmetricVacuumEnergyCalculationModel Regime Energy →
      SupersymmetricVacuumEnergyClaim → Prop

def supersymmetricVacuumEnergyTheoryAt
    {Theory : Type uTheory}
    {Regime : Type uRegime} {Energy : Type uEnergy}
    (theory : Theory)
    (calculation :
      SupersymmetricVacuumEnergyCalculationModel Regime Energy) :
    SupersymmetricVacuumEnergyTheory Theory Regime Energy :=
  ⟨theory, calculation⟩

def supersymmetricVacuumEnergyWorldAt
    {World : Type uWorld}
    {Regime : Type uRegime} {Energy : Type uEnergy}
    (world : World)
    (calculation :
      SupersymmetricVacuumEnergyCalculationModel Regime Energy) :
    SupersymmetricVacuumEnergyWorld World Regime Energy :=
  ⟨world, calculation⟩

structure SupersymmetricVacuumEnergyContext
    (Regime : Type uRegime) (Energy : Type uEnergy) where
  selectedRegime : Regime
  hasZeroEnergyState : Regime → Prop
  groundStateEnergy : Regime → Energy
  zeroEnergy : Energy
  supersymmetryBrokenAt : Regime → Prop

/-- Construct the exact proof-free vacuum-energy model at one regime. -/
def supersymmetricVacuumEnergyCalculationModelAt
    {Regime : Type uRegime} {Energy : Type uEnergy}
    (context : SupersymmetricVacuumEnergyContext Regime Energy)
    (regime : Regime) :
    SupersymmetricVacuumEnergyCalculationModel Regime Energy where
  regime := regime
  groundEnergy := context.groundStateEnergy regime
  zeroEnergy := context.zeroEnergy
  hasZeroEnergyState := context.hasZeroEnergyState
  groundStateEnergy := context.groundStateEnergy
  supersymmetryBrokenAt := context.supersymmetryBrokenAt

namespace SupersymmetricVacuumEnergyContext

variable
  {Regime : Type uRegime} {Energy : Type uEnergy}
  (context : SupersymmetricVacuumEnergyContext Regime Energy)

/-- The unique vacuum-energy model selected by this paper-local context. -/
def selectedModel :
    SupersymmetricVacuumEnergyCalculationModel Regime Energy :=
  supersymmetricVacuumEnergyCalculationModelAt
    context context.selectedRegime

/--
The selected model carries exactly the context's energy values and relation
families. This certificate asserts no route premise or conclusion.
-/
def SelectedSupersymmetricVacuumEnergyDataAt
    (calculation :
      SupersymmetricVacuumEnergyCalculationModel Regime Energy) : Prop :=
  calculation = context.selectedModel

/--
The paper-local spectral bridge from existence of a zero-energy state to the
value of the ground-state energy.
-/
def ZeroStateFixesGroundEnergyAt (regime : Regime) : Prop :=
  context.hasZeroEnergyState regime →
    context.groundStateEnergy regime = context.zeroEnergy

/--
The global-supersymmetry criterion identifying spontaneous breaking with
nonzero ground-state energy.
-/
def BreakingEnergyCriterionAt (regime : Regime) : Prop :=
  context.supersymmetryBrokenAt regime ↔
    context.groundStateEnergy regime ≠ context.zeroEnergy

/-- Exact selection of the proof-free vacuum-energy model at this regime. -/
def SelectedVacuumEnergySetupAt (regime : Regime) : Prop :=
  context.SelectedSupersymmetricVacuumEnergyDataAt
    (supersymmetricVacuumEnergyCalculationModelAt context regime)

def UnbrokenVacuumRouteApplicableAt (regime : Regime) : Prop :=
  context.SelectedVacuumEnergySetupAt regime ∧
    context.hasZeroEnergyState regime ∧
      context.ZeroStateFixesGroundEnergyAt regime ∧
        context.BreakingEnergyCriterionAt regime

def UnbrokenZeroEnergyVacuumAt (regime : Regime) : Prop :=
  context.hasZeroEnergyState regime ∧
    context.groundStateEnergy regime = context.zeroEnergy ∧
      ¬context.supersymmetryBrokenAt regime

def EstablishedUnbrokenZeroEnergyVacuumAt (regime : Regime) : Prop :=
  context.SelectedVacuumEnergySetupAt regime ∧
    (supersymmetricVacuumEnergyCalculationModelAt context regime).NonvacuousUnbrokenZeroEnergyVacuumAt

/--
Structural semantics for the repeated zero-state route. Constraint
satisfaction requires exact selected semantics and the complete route, while
the phenomenon retains only the selected zero-energy unbroken-vacuum output.
-/
def toStructuralExplanationContext
    (regime : Regime) :
    StructuralExplanationContext
      (SupersymmetricVacuumEnergyCalculationModel Regime Energy)
      (SupersymmetricVacuumRouteConstraint Regime Energy)
      (UnbrokenZeroEnergyVacuumPhenomenon Regime Energy)
      Regime where
  satisfies := fun calculation constraint candidateRegime =>
    calculation =
        supersymmetricVacuumEnergyCalculationModelAt context regime ∧
      constraint = calculation.selectedUnbrokenVacuumRouteConstraint ∧
        candidateRegime = regime ∧
          context.UnbrokenVacuumRouteApplicableAt regime
  phenomenonObtains := fun calculation phenomenon candidateRegime =>
    calculation =
        supersymmetricVacuumEnergyCalculationModelAt context regime ∧
      phenomenon =
          calculation.selectedUnbrokenZeroEnergyVacuumPhenomenon ∧
        candidateRegime = regime ∧
          context.UnbrokenZeroEnergyVacuumAt regime

/--
Source-sensitive structural semantics. The selected model, ordinary route,
and zero-energy phenomenon stay fixed; satisfaction additionally requires one
independently realized paper-local derivation.
-/
def toSourceStructuralExplanationContext
    (regime : Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (SupersymmetricVacuumEnergyCalculationModel Regime Energy)
      (SupersymmetricVacuumDerivationConstraint
        Regime Energy Derivation)
      (UnbrokenZeroEnergyVacuumPhenomenon Regime Energy)
      Regime where
  satisfies := fun calculation constraint candidateRegime =>
    calculation =
        supersymmetricVacuumEnergyCalculationModelAt context regime ∧
      constraint =
          calculation.selectedUnbrokenVacuumDerivationConstraint
            sourceDerivation derivationObtains ∧
        candidateRegime = regime ∧
          derivationObtains sourceDerivation ∧
            context.UnbrokenVacuumRouteApplicableAt regime
  phenomenonObtains := fun calculation phenomenon candidateRegime =>
    calculation =
        supersymmetricVacuumEnergyCalculationModelAt context regime ∧
      phenomenon =
          calculation.selectedUnbrokenZeroEnergyVacuumPhenomenon ∧
        candidateRegime = regime ∧
          context.UnbrokenZeroEnergyVacuumAt regime

/-- Ordinary structural explanation of the selected unbroken vacuum. -/
def DirectStructuralUnbrokenVacuumExplanationAt (regime : Regime) : Prop :=
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  (context.toStructuralExplanationContext regime).StructurallyExplains
    calculation calculation.selectedUnbrokenZeroEnergyVacuumPhenomenon
      regime

/-- Source-sensitive structural explanation of the selected unbroken vacuum. -/
def DirectSourceStructuralUnbrokenVacuumExplanationAt
    (regime : Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  (context.toSourceStructuralExplanationContext
      regime sourceDerivation derivationObtains).StructurallyExplains
    calculation calculation.selectedUnbrokenZeroEnergyVacuumPhenomenon
      regime

def SupersymmetricVacuumEnergyClaimHoldsAt
    (calculation :
      SupersymmetricVacuumEnergyCalculationModel Regime Energy)
    (claim : SupersymmetricVacuumEnergyClaim) : Prop :=
  match claim with
  | .selectedSupersymmetricVacuumEnergyData =>
      context.SelectedSupersymmetricVacuumEnergyDataAt calculation
  | .zeroEnergyState =>
      context.hasZeroEnergyState calculation.regime
  | .zeroStateFixesGroundEnergy =>
      context.ZeroStateFixesGroundEnergyAt calculation.regime
  | .breakingEnergyCriterion =>
      context.BreakingEnergyCriterionAt calculation.regime
  | .unbrokenRouteApplicable =>
      context.UnbrokenVacuumRouteApplicableAt calculation.regime
  | .zeroGroundEnergy =>
      calculation.groundEnergy = calculation.zeroEnergy
  | .supersymmetryUnbroken =>
      ¬context.supersymmetryBrokenAt calculation.regime
  | .unbrokenZeroEnergyVacuum =>
      context.UnbrokenZeroEnergyVacuumAt calculation.regime
  | .nonvacuousUnbrokenZeroEnergyVacuum =>
      calculation.NonvacuousUnbrokenZeroEnergyVacuumAt
  | .establishedUnbrokenZeroEnergyVacuum =>
      context.EstablishedUnbrokenZeroEnergyVacuumAt calculation.regime

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy) :
    TheoryModelContext
      (SupersymmetricVacuumEnergyWorld World Regime Energy)
      (SupersymmetricVacuumEnergyTheory Theory Regime Energy)
      (SupersymmetricVacuumEnergyCalculationModel Regime Energy)
      SupersymmetricVacuumEnergyClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.SelectedSupersymmetricVacuumEnergyDataAt calculation ∧
        interpretation.theoryUsesSupersymmetricVacuumEnergyModel
          theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.SelectedSupersymmetricVacuumEnergyDataAt calculation ∧
        interpretation.supersymmetricVacuumEnergyModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedSupersymmetricVacuumEnergyDataAt calculation ∧
      context.SupersymmetricVacuumEnergyClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesSupersymmetricVacuumEnergyModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.supersymmetricVacuumEnergyModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy)
    (theory : Theory)
    (world : World)
    (regime : Regime) : Prop :=
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      calculation
      (supersymmetricVacuumEnergyTheoryAt theory calculation)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      calculation
      (supersymmetricVacuumEnergyWorldAt world calculation)
      ())

def TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy)
    (theory : Theory)
    (world : World)
    (regime : Regime) : Prop :=
  context.EstablishedUnbrokenZeroEnergyVacuumAt regime ∧
    context.TheoryModelGroundingAt
      interpretation theory world regime

theorem zero_state_and_bridges_make_unbroken_route_applicable
    {regime : Regime}
    (selected : context.SelectedVacuumEnergySetupAt regime)
    (zeroState : context.hasZeroEnergyState regime)
    (fixesGroundEnergy : context.ZeroStateFixesGroundEnergyAt regime)
    (breakingCriterion : context.BreakingEnergyCriterionAt regime) :
    context.UnbrokenVacuumRouteApplicableAt regime :=
  ⟨selected, zeroState, fixesGroundEnergy, breakingCriterion⟩

theorem applicable_unbroken_route_establishes_zero_energy_vacuum
    {regime : Regime}
    (applicable : context.UnbrokenVacuumRouteApplicableAt regime) :
    context.EstablishedUnbrokenZeroEnergyVacuumAt regime := by
  rcases applicable with
    ⟨selected, zeroState, fixesGroundEnergy, breakingCriterion⟩
  have groundZero := fixesGroundEnergy zeroState
  refine
    ⟨selected, rfl, zeroState, fixesGroundEnergy, breakingCriterion,
      groundZero, ?_⟩
  intro broken
  exact (breakingCriterion.mp broken) groundZero

/--
The applicable route exposes its bare selected phenomenon by projecting the
stronger established-vacuum result.
-/
theorem applicable_unbroken_route_exposes_zero_energy_result
    {regime : Regime}
    (applicable : context.UnbrokenVacuumRouteApplicableAt regime) :
    context.UnbrokenZeroEnergyVacuumAt regime := by
  rcases
      context.applicable_unbroken_route_establishes_zero_energy_vacuum
        applicable with
    ⟨_selected, _groundCoordinate, zeroState, _fixesGroundEnergy,
      _breakingCriterion, groundZero, unbroken⟩
  exact ⟨zeroState, groundZero, unbroken⟩

theorem zero_state_and_bridges_establish_unbroken_vacuum
    {regime : Regime}
    (selected : context.SelectedVacuumEnergySetupAt regime)
    (zeroState : context.hasZeroEnergyState regime)
    (fixesGroundEnergy : context.ZeroStateFixesGroundEnergyAt regime)
    (breakingCriterion : context.BreakingEnergyCriterionAt regime) :
    context.EstablishedUnbrokenZeroEnergyVacuumAt regime :=
  context.applicable_unbroken_route_establishes_zero_energy_vacuum
    (context.zero_state_and_bridges_make_unbroken_route_applicable
      selected zeroState fixesGroundEnergy breakingCriterion)

/--
The complete zero-state route structurally explains its selected unbroken
vacuum without consuming an established endpoint.
-/
theorem applicable_unbroken_route_realizes_structural_unbroken_vacuum_explanation
    {regime : Regime}
    (applicable : context.UnbrokenVacuumRouteApplicableAt regime) :
    context.DirectStructuralUnbrokenVacuumExplanationAt regime := by
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext regime)
    calculation calculation.selectedUnbrokenVacuumRouteConstraint
      calculation.selectedUnbrokenZeroEnergyVacuumPhenomenon regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, candidateRoute⟩
    have result :=
      context.applicable_unbroken_route_exposes_zero_energy_result
        candidateRoute
    exact ⟨rfl, rfl, rfl, result⟩

/--
A realized paper-local derivation and complete zero-state route yield the
source-sensitive structural explanation directly.
-/
theorem
    source_derivation_and_applicable_unbroken_route_realize_source_structural_unbroken_vacuum_explanation
    {regime : Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.UnbrokenVacuumRouteApplicableAt regime) :
    context.DirectSourceStructuralUnbrokenVacuumExplanationAt
      regime sourceDerivation derivationObtains := by
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      regime sourceDerivation derivationObtains)
    calculation
      (calculation.selectedUnbrokenVacuumDerivationConstraint
        sourceDerivation derivationObtains)
      calculation.selectedUnbrokenZeroEnergyVacuumPhenomenon regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute⟩
    have result :=
      context.applicable_unbroken_route_exposes_zero_energy_result
        candidateRoute
    exact ⟨rfl, rfl, rfl, result⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_unbroken_vacuum_explanation_exposes_derivation
    {regime : Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralUnbrokenVacuumExplanationAt
        regime sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Source-sensitive explanation entails the ordinary route explanation. -/
theorem
    source_structural_unbroken_vacuum_explanation_entails_ordinary_explanation
    {regime : Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralUnbrokenVacuumExplanationAt
        regime sourceDerivation derivationObtains) :
    context.DirectStructuralUnbrokenVacuumExplanationAt regime := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_unbroken_route_realizes_structural_unbroken_vacuum_explanation
      satisfies.2.2.2.2

/-- Structural explanation entails the selected zero-energy vacuum output. -/
theorem
    structural_unbroken_vacuum_explanation_entails_zero_energy_vacuum
    {regime : Regime}
    (explanation :
      context.DirectStructuralUnbrokenVacuumExplanationAt regime) :
    context.UnbrokenZeroEnergyVacuumAt regime := by
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext regime)
      calculation calculation.selectedUnbrokenZeroEnergyVacuumPhenomenon
        regime explanation
  exact obtains.2.2.2

theorem established_unbroken_vacuum_iff_selected_and_nonvacuous
    {regime : Regime} :
    context.EstablishedUnbrokenZeroEnergyVacuumAt regime ↔
      context.SelectedVacuumEnergySetupAt regime ∧
        (supersymmetricVacuumEnergyCalculationModelAt context regime).NonvacuousUnbrokenZeroEnergyVacuumAt :=
  Iff.rfl

theorem established_unbroken_vacuum_exposes_complete_route
    {regime : Regime}
    (established :
      context.EstablishedUnbrokenZeroEnergyVacuumAt regime) :
    context.UnbrokenVacuumRouteApplicableAt regime := by
  rcases established with
    ⟨selected, _groundCoordinate, zeroState, fixesGroundEnergy,
      breakingCriterion, _groundZero, _unbroken⟩
  exact ⟨selected, zeroState, fixesGroundEnergy, breakingCriterion⟩

theorem established_unbroken_vacuum_exposes_zero_energy_result
    {regime : Regime}
    (established :
      context.EstablishedUnbrokenZeroEnergyVacuumAt regime) :
    context.UnbrokenZeroEnergyVacuumAt regime := by
  rcases established.2 with
    ⟨_groundCoordinate, zeroState, _fixesGroundEnergy,
      _breakingCriterion, groundZero, unbroken⟩
  simpa [supersymmetricVacuumEnergyCalculationModelAt] using
    ⟨zeroState, groundZero, unbroken⟩

/--
An established unbroken route exhibits its selected state, exercised
spectral bridge, criterion, and outputs directly on the proof-free model.
-/
theorem established_unbroken_vacuum_exhibits_nonvacuous_zero_energy_vacuum
    {regime : Regime}
    (established :
      context.EstablishedUnbrokenZeroEnergyVacuumAt regime) :
    (supersymmetricVacuumEnergyCalculationModelAt context regime)
      |>.NonvacuousUnbrokenZeroEnergyVacuumAt :=
  established.2

theorem established_unbroken_vacuum_realizes_every_unbroken_claim
    {regime : Regime}
    (selected :
      context.SelectedSupersymmetricVacuumEnergyDataAt
        (supersymmetricVacuumEnergyCalculationModelAt context regime))
    (established :
      context.EstablishedUnbrokenZeroEnergyVacuumAt regime) :
    ∀ claim,
      context.SupersymmetricVacuumEnergyClaimHoldsAt
        (supersymmetricVacuumEnergyCalculationModelAt context regime)
        claim := by
  intro claim
  have route :=
    context.established_unbroken_vacuum_exposes_complete_route established
  have result :=
    context.established_unbroken_vacuum_exposes_zero_energy_result established
  cases claim with
  | selectedSupersymmetricVacuumEnergyData => exact selected
  | zeroEnergyState => exact result.1
  | zeroStateFixesGroundEnergy => exact route.2.2.1
  | breakingEnergyCriterion => exact route.2.2.2
  | unbrokenRouteApplicable => exact route
  | zeroGroundEnergy =>
      simpa [supersymmetricVacuumEnergyCalculationModelAt] using result.2.1
  | supersymmetryUnbroken => exact result.2.2
  | unbrokenZeroEnergyVacuum => exact result
  | nonvacuousUnbrokenZeroEnergyVacuum =>
      exact
        context.established_unbroken_vacuum_exhibits_nonvacuous_zero_energy_vacuum
          established
  | establishedUnbrokenZeroEnergyVacuum => exact established

/--
Ground an exactly selected vacuum-energy model through paper-local theory use,
world representation, and conditional claim transfer. No zero-state premise,
spectral bridge, breaking criterion, applicable route, or conclusion is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy)
    {theory : Theory}
    {world : World}
    {regime : Regime}
    (selected :
      context.SelectedSupersymmetricVacuumEnergyDataAt
        (supersymmetricVacuumEnergyCalculationModelAt context regime))
    (theoryUse :
      interpretation.theoryUsesSupersymmetricVacuumEnergyModel theory
        (supersymmetricVacuumEnergyCalculationModelAt context regime))
    (worldRepresentation :
      interpretation.supersymmetricVacuumEnergyModelRepresentsWorld
        (supersymmetricVacuumEnergyCalculationModelAt context regime)
        world)
    (theoryTransfer :
      ∀ claim,
        context.SupersymmetricVacuumEnergyClaimHoldsAt
            (supersymmetricVacuumEnergyCalculationModelAt context regime)
            claim →
          interpretation.theoryClaim theory
            (supersymmetricVacuumEnergyCalculationModelAt context regime)
            claim)
    (worldTransfer :
      ∀ claim,
        context.SupersymmetricVacuumEnergyClaimHoldsAt
            (supersymmetricVacuumEnergyCalculationModelAt context regime)
            claim →
          interpretation.physicalClaim world
            (supersymmetricVacuumEnergyCalculationModelAt context regime)
            claim) :
    context.TheoryModelGroundingAt
      interpretation theory world regime := by
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory calculation
        (supersymmetricVacuumEnergyTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound calculation
        (supersymmetricVacuumEnergyWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

theorem established_unbroken_vacuum_and_grounding_establish_theory_model_grounded_vacuum
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy}
    {theory : Theory}
    {world : World}
    {regime : Regime}
    (established :
      context.EstablishedUnbrokenZeroEnergyVacuumAt regime)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world regime) :
    context.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
      interpretation theory world regime :=
  ⟨established, grounding⟩

theorem grounded_unbroken_vacuum_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy}
    {theory : Theory}
    {world : World}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
        interpretation theory world regime) :
    context.UnbrokenVacuumRouteApplicableAt regime :=
  context.established_unbroken_vacuum_exposes_complete_route grounded.1

theorem grounded_unbroken_vacuum_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy}
    {theory : Theory}
    {world : World}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
        interpretation theory world regime) :
    context.TheoryModelGroundingAt
      interpretation theory world regime :=
  grounded.2

theorem grounded_unbroken_vacuum_exposes_zero_energy_and_unbroken_supersymmetry
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy}
    {theory : Theory}
    {world : World}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
        interpretation theory world regime) :
    context.groundStateEnergy regime = context.zeroEnergy ∧
      ¬context.supersymmetryBrokenAt regime :=
  (context.established_unbroken_vacuum_exposes_zero_energy_result
    grounded.1).2

theorem grounded_unbroken_vacuum_transfers_all_unbroken_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SupersymmetricVacuumEnergyInterpretation
        Theory World Regime Energy}
    {theory : Theory}
    {world : World}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
        interpretation theory world regime) :
    let calculation :=
      supersymmetricVacuumEnergyCalculationModelAt context regime
    ∀ claim,
      (context.toTheoryModelContext
          interpretation
        |>.theoryEntails
          (supersymmetricVacuumEnergyTheoryAt theory calculation)
          claim ()) ∧
        (context.toTheoryModelContext
          interpretation
        |>.trueIn
          (supersymmetricVacuumEnergyWorldAt world calculation)
          claim ()) := by
  dsimp only
  intro claim
  let calculation :=
    supersymmetricVacuumEnergyCalculationModelAt context regime
  have modelConclusion :
      context.toTheoryModelContext
          interpretation
        |>.modelEntails calculation claim () := by
    exact
      ⟨grounded.2.1.1.2.1,
        context.established_unbroken_vacuum_realizes_every_unbroken_claim
          grounded.2.1.1.2.1 grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext
          interpretation)
        calculation
        (supersymmetricVacuumEnergyTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext
          interpretation)
        calculation
        (supersymmetricVacuumEnergyWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def zeroStateWithoutGroundBridge :
    SupersymmetricVacuumEnergyContext Unit Bool where
  selectedRegime := ()
  hasZeroEnergyState := fun _ => True
  groundStateEnergy := fun _ => true
  zeroEnergy := false
  supersymmetryBrokenAt := fun _ => True

theorem zero_state_alone_does_not_fix_ground_energy_or_breaking :
    zeroStateWithoutGroundBridge.hasZeroEnergyState () ∧
      ¬zeroStateWithoutGroundBridge.ZeroStateFixesGroundEnergyAt () ∧
      zeroStateWithoutGroundBridge.supersymmetryBrokenAt () := by
  simp [ZeroStateFixesGroundEnergyAt, zeroStateWithoutGroundBridge]

theorem zero_state_without_ground_bridge_is_not_nonvacuously_unbroken :
    ¬(zeroStateWithoutGroundBridge.selectedModel
      |>.NonvacuousUnbrokenZeroEnergyVacuumAt) := by
  simp [SupersymmetricVacuumEnergyCalculationModel.NonvacuousUnbrokenZeroEnergyVacuumAt,
    selectedModel, supersymmetricVacuumEnergyCalculationModelAt,
    zeroStateWithoutGroundBridge]

def zeroGroundEnergyWithoutBreakingCriterion :
    SupersymmetricVacuumEnergyContext Unit Bool where
  selectedRegime := ()
  hasZeroEnergyState := fun _ => True
  groundStateEnergy := fun _ => false
  zeroEnergy := false
  supersymmetryBrokenAt := fun _ => True

theorem zero_ground_energy_does_not_definitionally_mean_unbroken :
    zeroGroundEnergyWithoutBreakingCriterion.hasZeroEnergyState () ∧
      zeroGroundEnergyWithoutBreakingCriterion.groundStateEnergy () =
        zeroGroundEnergyWithoutBreakingCriterion.zeroEnergy ∧
      zeroGroundEnergyWithoutBreakingCriterion.supersymmetryBrokenAt () ∧
      ¬zeroGroundEnergyWithoutBreakingCriterion.BreakingEnergyCriterionAt
        () := by
  refine ⟨trivial, rfl, trivial, ?_⟩
  intro criterion
  exact (criterion.mp trivial) rfl

def directUnbrokenOutputsAtUnselectedRegime :
    SupersymmetricVacuumEnergyContext Bool Bool where
  selectedRegime := false
  hasZeroEnergyState := fun _ => True
  groundStateEnergy := fun _ => false
  zeroEnergy := false
  supersymmetryBrokenAt := fun _ => False

def unselectedUnbrokenOutputModel :
    SupersymmetricVacuumEnergyCalculationModel Bool Bool :=
  supersymmetricVacuumEnergyCalculationModelAt
    directUnbrokenOutputsAtUnselectedRegime true

theorem direct_unbroken_outputs_at_unselected_regime_are_not_established :
    unselectedUnbrokenOutputModel.NonvacuousUnbrokenZeroEnergyVacuumAt ∧
      ¬directUnbrokenOutputsAtUnselectedRegime.SelectedVacuumEnergySetupAt
        true ∧
      ¬(directUnbrokenOutputsAtUnselectedRegime
        |>.EstablishedUnbrokenZeroEnergyVacuumAt true) := by
  simp [
    SupersymmetricVacuumEnergyCalculationModel.NonvacuousUnbrokenZeroEnergyVacuumAt,
    EstablishedUnbrokenZeroEnergyVacuumAt, SelectedVacuumEnergySetupAt,
    SelectedSupersymmetricVacuumEnergyDataAt, selectedModel,
    unselectedUnbrokenOutputModel,
    supersymmetricVacuumEnergyCalculationModelAt,
    directUnbrokenOutputsAtUnselectedRegime]

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedUnbrokenVacuum :
    SupersymmetricVacuumEnergyContext Unit Bool where
  selectedRegime := ()
  hasZeroEnergyState := fun _ => True
  groundStateEnergy := fun _ => false
  zeroEnergy := false
  supersymmetryBrokenAt := fun _ => False

theorem completed_unbroken_vacuum_result :
    completedUnbrokenVacuum.EstablishedUnbrokenZeroEnergyVacuumAt () := by
  apply
    completedUnbrokenVacuum
      |>.applicable_unbroken_route_establishes_zero_energy_vacuum
  refine ⟨rfl, trivial, fun _ => rfl, ?_⟩
  simp [
    BreakingEnergyCriterionAt, completedUnbrokenVacuum]

theorem completed_unbroken_vacuum_exhibits_nonvacuous_zero_energy_vacuum :
    completedUnbrokenVacuum.selectedModel
      |>.NonvacuousUnbrokenZeroEnergyVacuumAt := by
  simpa [selectedModel] using
    completedUnbrokenVacuum
      |>.established_unbroken_vacuum_exhibits_nonvacuous_zero_energy_vacuum
        completed_unbroken_vacuum_result

theorem
    completed_unbroken_vacuum_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedUnbrokenVacuum.EstablishedUnbrokenZeroEnergyVacuumAt () ∧
      completedUnbrokenVacuum.DirectStructuralUnbrokenVacuumExplanationAt
        () ∧
        ¬(completedUnbrokenVacuum
          |>.DirectSourceStructuralUnbrokenVacuumExplanationAt
            () () (fun _ : Unit => False)) := by
  have route :=
    completedUnbrokenVacuum
      |>.established_unbroken_vacuum_exposes_complete_route
        completed_unbroken_vacuum_result
  have ordinary :=
    completedUnbrokenVacuum
      |>.applicable_unbroken_route_realizes_structural_unbroken_vacuum_explanation
        route
  refine ⟨completed_unbroken_vacuum_result, ordinary, ?_⟩
  intro source
  exact
    completedUnbrokenVacuum
      |>.source_structural_unbroken_vacuum_explanation_exposes_derivation
        source

def theoryRejectsEstablishedUnbrokenVacuum :
    SupersymmetricVacuumEnergyInterpretation
      TestTheory TestWorld Unit Bool where
  theoryUsesSupersymmetricVacuumEnergyModel := fun _ _ => True
  supersymmetricVacuumEnergyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedUnbrokenZeroEnergyVacuum
  physicalClaim := fun _ _ _ => True

theorem completed_unbroken_vacuum_does_not_supply_theory_model_grounding :
    completedUnbrokenVacuum.EstablishedUnbrokenZeroEnergyVacuumAt () ∧
      ¬completedUnbrokenVacuum.TheoryModelGroundingAt
        theoryRejectsEstablishedUnbrokenVacuum
        .selected .selected () := by
  refine ⟨completed_unbroken_vacuum_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      SupersymmetricVacuumEnergyClaim.establishedUnbrokenZeroEnergyVacuum
      ⟨rfl,
        by
          simpa [
            SupersymmetricVacuumEnergyClaimHoldsAt,
            supersymmetricVacuumEnergyCalculationModelAt] using
            completed_unbroken_vacuum_result⟩
  exact transferred.2 rfl

def noUnbrokenVacuumRoute :
    SupersymmetricVacuumEnergyContext Unit Unit where
  selectedRegime := ()
  hasZeroEnergyState := fun _ => False
  groundStateEnergy := fun _ => ()
  zeroEnergy := ()
  supersymmetryBrokenAt := fun _ => False

def allVacuumEnergyClaimsDeclaredTrue :
    SupersymmetricVacuumEnergyInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesSupersymmetricVacuumEnergyModel := fun _ _ => True
  supersymmetricVacuumEnergyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem theory_and_world_vacuum_claims_do_not_reconstruct_unbroken_route :
    let calculation :=
      supersymmetricVacuumEnergyCalculationModelAt noUnbrokenVacuumRoute ()
    let semantics :=
      noUnbrokenVacuumRoute.toTheoryModelContext
        allVacuumEnergyClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
          (supersymmetricVacuumEnergyTheoryAt
            TestTheory.selected calculation)
          claim () ∧
        semantics.trueIn
            (supersymmetricVacuumEnergyWorldAt
              TestWorld.selected calculation)
            claim ()) ∧
      ¬noUnbrokenVacuumRoute.UnbrokenVacuumRouteApplicableAt () := by
  dsimp
  refine ⟨?_, ?_⟩
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro applicable
    exact applicable.2.1

def selectedUnbrokenGroundingWithoutRoute :
    noUnbrokenVacuumRoute.TheoryModelGroundingAt
      allVacuumEnergyClaimsDeclaredTrue
      .selected .selected () := by
  apply
    noUnbrokenVacuumRoute
      |>.theory_model_inputs_establish_grounding
        allVacuumEnergyClaimsDeclaredTrue
  · rfl
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_unbroken_vacuum_route :
    noUnbrokenVacuumRoute.TheoryModelGroundingAt
        allVacuumEnergyClaimsDeclaredTrue
        .selected .selected () ∧
      ¬noUnbrokenVacuumRoute.UnbrokenVacuumRouteApplicableAt () := by
  refine ⟨selectedUnbrokenGroundingWithoutRoute, ?_⟩
  · intro applicable
    exact applicable.2.1

/-- A context whose three selected values and three relation families differ. -/
def selectedVacuumEnergyDataContext :
    SupersymmetricVacuumEnergyContext Bool Bool where
  selectedRegime := false
  hasZeroEnergyState := fun regime => regime = false
  groundStateEnergy := fun regime => regime
  zeroEnergy := false
  supersymmetryBrokenAt := fun regime => regime = true

def selectedVacuumEnergyCalculation :=
  selectedVacuumEnergyDataContext.selectedModel

def changedVacuumEnergyRegimeCalculation :=
  { selectedVacuumEnergyCalculation with regime := true }

def changedGroundEnergyCalculation :=
  { selectedVacuumEnergyCalculation with groundEnergy := true }

def changedZeroEnergyCalculation :=
  { selectedVacuumEnergyCalculation with zeroEnergy := true }

def changedHasZeroEnergyStateCalculation :=
  { selectedVacuumEnergyCalculation with hasZeroEnergyState := fun _ => False }

def changedGroundStateEnergyCalculation :=
  { selectedVacuumEnergyCalculation with groundStateEnergy := fun _ => true }

def changedSupersymmetryBrokenCalculation :=
  { selectedVacuumEnergyCalculation with supersymmetryBrokenAt := fun _ => True }

theorem selected_supersymmetric_vacuum_energy_indices_and_relations_are_not_semantically_inert :
    (selectedVacuumEnergyDataContext.SelectedSupersymmetricVacuumEnergyDataAt
        selectedVacuumEnergyCalculation ∧
      ¬selectedVacuumEnergyDataContext.SelectedSupersymmetricVacuumEnergyDataAt
        changedVacuumEnergyRegimeCalculation ∧
      ¬selectedVacuumEnergyDataContext.SelectedSupersymmetricVacuumEnergyDataAt
        changedGroundEnergyCalculation ∧
      ¬selectedVacuumEnergyDataContext.SelectedSupersymmetricVacuumEnergyDataAt
        changedZeroEnergyCalculation) ∧
    (¬selectedVacuumEnergyDataContext.SelectedSupersymmetricVacuumEnergyDataAt
        changedHasZeroEnergyStateCalculation ∧
      ¬selectedVacuumEnergyDataContext.SelectedSupersymmetricVacuumEnergyDataAt
        changedGroundStateEnergyCalculation ∧
      ¬selectedVacuumEnergyDataContext.SelectedSupersymmetricVacuumEnergyDataAt
        changedSupersymmetryBrokenCalculation) := by
  constructor
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · intro equality
      have fieldEquality :=
        congrArg SupersymmetricVacuumEnergyCalculationModel.regime equality
      simp [selectedVacuumEnergyCalculation,
        changedVacuumEnergyRegimeCalculation,
        selectedModel,
        supersymmetricVacuumEnergyCalculationModelAt,
        selectedVacuumEnergyDataContext] at fieldEquality
    · intro equality
      have fieldEquality :=
        congrArg SupersymmetricVacuumEnergyCalculationModel.groundEnergy equality
      simp [selectedVacuumEnergyCalculation, changedGroundEnergyCalculation,
        selectedModel,
        supersymmetricVacuumEnergyCalculationModelAt,
        selectedVacuumEnergyDataContext] at fieldEquality
    · intro equality
      have fieldEquality :=
        congrArg SupersymmetricVacuumEnergyCalculationModel.zeroEnergy equality
      simp [selectedVacuumEnergyCalculation, changedZeroEnergyCalculation,
        selectedModel,
        supersymmetricVacuumEnergyCalculationModelAt,
        selectedVacuumEnergyDataContext] at fieldEquality
  · refine ⟨?_, ?_, ?_⟩
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.hasZeroEnergyState false)
          selected
      simp [changedHasZeroEnergyStateCalculation,
        selectedVacuumEnergyCalculation,
        selectedModel,
        supersymmetricVacuumEnergyCalculationModelAt,
        selectedVacuumEnergyDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.groundStateEnergy false)
          selected
      simp [changedGroundStateEnergyCalculation,
        selectedVacuumEnergyCalculation,
        selectedModel,
        supersymmetricVacuumEnergyCalculationModelAt,
        selectedVacuumEnergyDataContext] at relationEquality
    · intro selected
      have relationEquality :=
        congrArg
          (fun calculation => calculation.supersymmetryBrokenAt false)
          selected
      simp [changedSupersymmetryBrokenCalculation,
        selectedVacuumEnergyCalculation,
        selectedModel,
        supersymmetricVacuumEnergyCalculationModelAt,
        selectedVacuumEnergyDataContext] at relationEquality

theorem selected_unbroken_vacuum_energy_model_realizes_nonvacuous_endpoint :
    selectedVacuumEnergyCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt := by
  simp [SupersymmetricVacuumEnergyCalculationModel.NonvacuousUnbrokenZeroEnergyVacuumAt,
    selectedVacuumEnergyCalculation, selectedModel,
    supersymmetricVacuumEnergyCalculationModelAt,
    selectedVacuumEnergyDataContext]

theorem all_three_selected_unbroken_vacuum_energy_indices_change_direct_semantics :
    selectedVacuumEnergyCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt ∧
      ¬changedVacuumEnergyRegimeCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt ∧
      ¬changedGroundEnergyCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt ∧
      ¬changedZeroEnergyCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt := by
  simp [SupersymmetricVacuumEnergyCalculationModel.NonvacuousUnbrokenZeroEnergyVacuumAt,
    selectedVacuumEnergyCalculation, changedVacuumEnergyRegimeCalculation,
    changedGroundEnergyCalculation, changedZeroEnergyCalculation,
    selectedModel, supersymmetricVacuumEnergyCalculationModelAt,
    selectedVacuumEnergyDataContext]

theorem all_three_unbroken_vacuum_energy_relation_families_change_direct_semantics :
    selectedVacuumEnergyCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt ∧
      ¬changedHasZeroEnergyStateCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt ∧
      ¬changedGroundStateEnergyCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt ∧
      ¬changedSupersymmetryBrokenCalculation.NonvacuousUnbrokenZeroEnergyVacuumAt := by
  simp [SupersymmetricVacuumEnergyCalculationModel.NonvacuousUnbrokenZeroEnergyVacuumAt,
    selectedVacuumEnergyCalculation, changedHasZeroEnergyStateCalculation,
    changedGroundStateEnergyCalculation,
    changedSupersymmetryBrokenCalculation, selectedModel,
    supersymmetricVacuumEnergyCalculationModelAt,
    selectedVacuumEnergyDataContext]

inductive PhysicalSupersymmetricVacuumSource where
  | wittenDynamicalBreaking1981
  | wittenIndex1982
deriving DecidableEq, Repr

inductive PhysicalSupersymmetricVacuumSystem where
  | instantonLiftedSupersymmetricQuantumMechanics
  | finiteVolumePureNOneSUN
deriving DecidableEq, Repr

structure PhysicalSupersymmetricVacuumReadout where
  source : PhysicalSupersymmetricVacuumSource
  system : PhysicalSupersymmetricVacuumSystem
  colors : Nat
  perturbativeZeroEnergyCandidates : Nat
  exactNormalizableZeroEnergyStates : Nat
  finiteVolumeIndexMagnitude : Nat
  groundStateEnergyNumerator : Nat
  groundStateEnergyDenominator : Nat
  superchargeNormSquaredNumerator : Nat
  finiteOrderPerturbativeEnergyVanishes : Bool
  instantonsLiftPerturbativeCandidates : Bool
  finiteVolumeIndexEstablished : Bool
  supersymmetryBroken : Bool
  finiteVolumeRegime : Bool
  infiniteVolumeVacuumIdentificationEstablished : Bool
  gluinoCondensateEstablished : Bool

def physicalWitten1981InstantonLiftedVacuumReadout :
    PhysicalSupersymmetricVacuumReadout where
  source := .wittenDynamicalBreaking1981
  system := .instantonLiftedSupersymmetricQuantumMechanics
  colors := 0
  perturbativeZeroEnergyCandidates := 2
  exactNormalizableZeroEnergyStates := 0
  finiteVolumeIndexMagnitude := 0
  groundStateEnergyNumerator := 1
  groundStateEnergyDenominator := 1
  superchargeNormSquaredNumerator := 1
  finiteOrderPerturbativeEnergyVanishes := true
  instantonsLiftPerturbativeCandidates := true
  finiteVolumeIndexEstablished := false
  supersymmetryBroken := true
  finiteVolumeRegime := false
  infiniteVolumeVacuumIdentificationEstablished := false
  gluinoCondensateEstablished := false

def physicalWitten1982FiniteVolumeVacuumReadout :
    PhysicalSupersymmetricVacuumReadout where
  source := .wittenIndex1982
  system := .finiteVolumePureNOneSUN
  colors := 3
  perturbativeZeroEnergyCandidates := 3
  exactNormalizableZeroEnergyStates := 3
  finiteVolumeIndexMagnitude := 3
  groundStateEnergyNumerator := 0
  groundStateEnergyDenominator := 1
  superchargeNormSquaredNumerator := 0
  finiteOrderPerturbativeEnergyVanishes := true
  instantonsLiftPerturbativeCandidates := false
  finiteVolumeIndexEstablished := true
  supersymmetryBroken := false
  finiteVolumeRegime := true
  infiniteVolumeVacuumIdentificationEstablished := false
  gluinoCondensateEstablished := false

def PhysicalWittenInstantonLiftedVacuumAt
    (readout : PhysicalSupersymmetricVacuumReadout) : Prop :=
  readout.source = .wittenDynamicalBreaking1981 ∧
    readout.system = .instantonLiftedSupersymmetricQuantumMechanics ∧
      readout.perturbativeZeroEnergyCandidates = 2 ∧
        readout.finiteOrderPerturbativeEnergyVanishes = true ∧
          readout.instantonsLiftPerturbativeCandidates = true ∧
            readout.exactNormalizableZeroEnergyStates = 0 ∧
              readout.groundStateEnergyNumerator > 0 ∧
                readout.groundStateEnergyDenominator > 0 ∧
                  readout.groundStateEnergyNumerator =
                      readout.superchargeNormSquaredNumerator ∧
                    readout.supersymmetryBroken = true ∧
                      readout.finiteVolumeIndexEstablished = false

def PhysicalWittenFiniteVolumeZeroEnergyVacuumAt
    (readout : PhysicalSupersymmetricVacuumReadout) : Prop :=
  readout.source = .wittenIndex1982 ∧
    readout.system = .finiteVolumePureNOneSUN ∧
      readout.colors = 3 ∧
        readout.exactNormalizableZeroEnergyStates = readout.colors ∧
          readout.finiteVolumeIndexMagnitude = readout.colors ∧
            readout.finiteVolumeIndexEstablished = true ∧
              readout.groundStateEnergyNumerator = 0 ∧
                readout.groundStateEnergyDenominator > 0 ∧
                  readout.superchargeNormSquaredNumerator = 0 ∧
                    readout.supersymmetryBroken = false ∧
                      readout.finiteVolumeRegime = true ∧
                        readout.infiniteVolumeVacuumIdentificationEstablished =
                            false ∧
                          readout.gluinoCondensateEstablished = false

theorem physical_witten_instanton_lifted_vacuum_is_nonvacuous :
    PhysicalWittenInstantonLiftedVacuumAt
      physicalWitten1981InstantonLiftedVacuumReadout := by
  simp [PhysicalWittenInstantonLiftedVacuumAt,
    physicalWitten1981InstantonLiftedVacuumReadout]

theorem physical_witten_finite_volume_zero_energy_vacuum_is_nonvacuous :
    PhysicalWittenFiniteVolumeZeroEnergyVacuumAt
      physicalWitten1982FiniteVolumeVacuumReadout := by
  simp [PhysicalWittenFiniteVolumeZeroEnergyVacuumAt,
    physicalWitten1982FiniteVolumeVacuumReadout]

def physicalWitten1981PerturbativeVacuaTreatedAsExact :
    PhysicalSupersymmetricVacuumReadout :=
  { physicalWitten1981InstantonLiftedVacuumReadout with
    exactNormalizableZeroEnergyStates := 2 }

def physicalWitten1981IncorrectUnbrokenSupersymmetry :
    PhysicalSupersymmetricVacuumReadout :=
  { physicalWitten1981InstantonLiftedVacuumReadout with
    supersymmetryBroken := false }

def physicalWitten1982MissingNormalizableGroundStates :
    PhysicalSupersymmetricVacuumReadout :=
  { physicalWitten1982FiniteVolumeVacuumReadout with
    exactNormalizableZeroEnergyStates := 0 }

def physicalWitten1982IncorrectInfiniteVolumeIdentification :
    PhysicalSupersymmetricVacuumReadout :=
  { physicalWitten1982FiniteVolumeVacuumReadout with
    infiniteVolumeVacuumIdentificationEstablished := true }

theorem physical_supersymmetric_vacua_reject_perturbative_and_volume_overclaims :
    ¬PhysicalWittenInstantonLiftedVacuumAt
        physicalWitten1981PerturbativeVacuaTreatedAsExact ∧
      ¬PhysicalWittenInstantonLiftedVacuumAt
        physicalWitten1981IncorrectUnbrokenSupersymmetry ∧
        ¬PhysicalWittenFiniteVolumeZeroEnergyVacuumAt
          physicalWitten1982MissingNormalizableGroundStates ∧
          ¬PhysicalWittenFiniteVolumeZeroEnergyVacuumAt
            physicalWitten1982IncorrectInfiniteVolumeIdentification := by
  simp [PhysicalWittenInstantonLiftedVacuumAt,
    PhysicalWittenFiniteVolumeZeroEnergyVacuumAt,
    physicalWitten1981PerturbativeVacuaTreatedAsExact,
    physicalWitten1981IncorrectUnbrokenSupersymmetry,
    physicalWitten1982MissingNormalizableGroundStates,
    physicalWitten1982IncorrectInfiniteVolumeIdentification,
    physicalWitten1981InstantonLiftedVacuumReadout,
    physicalWitten1982FiniteVolumeVacuumReadout]

theorem
    supersymmetric_vacua_distinguish_perturbative_zero_modes_exact_normalizability_and_protected_indices :
    PhysicalWittenInstantonLiftedVacuumAt
        physicalWitten1981InstantonLiftedVacuumReadout ∧
      PhysicalWittenFiniteVolumeZeroEnergyVacuumAt
        physicalWitten1982FiniteVolumeVacuumReadout ∧
        physicalWitten1981InstantonLiftedVacuumReadout.perturbativeZeroEnergyCandidates =
            2 ∧
          physicalWitten1981InstantonLiftedVacuumReadout.exactNormalizableZeroEnergyStates =
              0 ∧
            physicalWitten1981InstantonLiftedVacuumReadout.groundStateEnergyNumerator =
                1 ∧
              physicalWitten1982FiniteVolumeVacuumReadout.finiteVolumeIndexMagnitude =
                  3 ∧
                physicalWitten1982FiniteVolumeVacuumReadout.groundStateEnergyNumerator =
                    0 ∧
                  ¬PhysicalWittenInstantonLiftedVacuumAt
                    physicalWitten1981PerturbativeVacuaTreatedAsExact ∧
                    ¬PhysicalWittenFiniteVolumeZeroEnergyVacuumAt
                      physicalWitten1982IncorrectInfiniteVolumeIdentification := by
  simp [PhysicalWittenInstantonLiftedVacuumAt,
    PhysicalWittenFiniteVolumeZeroEnergyVacuumAt,
    physicalWitten1981PerturbativeVacuaTreatedAsExact,
    physicalWitten1982IncorrectInfiniteVolumeIdentification,
    physicalWitten1981InstantonLiftedVacuumReadout,
    physicalWitten1982FiniteVolumeVacuumReadout]

end Countermodels

end SupersymmetricVacuumEnergyContext

/-!
## Ground-State Attainment Boundary

This constructed Hilbert-space model tests the ground-existence premise in
Witten 1981, pp. 515-516, and Witten 1982, section 2. It is not a model claimed
by either original paper. Its positive energies accumulate at zero, so it
does not satisfy the finite-number-of-states-below-each-energy condition of
Witten's finite-volume setup.
-/

namespace SupersymmetricOperator.GroundAttainmentCountermodels

noncomputable section

abbrev Sequence := lp (fun _ : Nat => Complex) 2
abbrev State := WithLp 2 (Sequence × Sequence)

def coefficient (level : Nat) : Real := 1 / (level + 1 : Real)

theorem coefficient_positive (level : Nat) : 0 < coefficient level := by
  unfold coefficient
  positivity

theorem coefficient_at_most_one (level : Nat) : coefficient level ≤ 1 := by
  unfold coefficient
  apply (div_le_one (by positivity : (0 : Real) < level + 1)).mpr
  have := Nat.cast_nonneg (α := Real) level
  linarith

theorem coefficient_norm (level : Nat) :
    ‖(coefficient level : Complex)‖ = coefficient level := by
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coefficient_positive level)]

def diagonal : Module.End Complex Sequence where
  toFun state := ⟨fun level => (coefficient level : Complex) * state level, by
    apply memℓp_gen
    have original : Summable (fun level => ‖state level‖ ^ 2) := by
      simpa using (lp.memℓp state).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    have bound : ∀ level,
        ‖(coefficient level : Complex) * state level‖ ^ 2 ≤ ‖state level‖ ^ 2 := by
      intro level
      rw [norm_mul, coefficient_norm]
      nlinarith [coefficient_positive level, coefficient_at_most_one level,
        norm_nonneg (state level), sq_nonneg (coefficient level * ‖state level‖ - ‖state level‖)]
    have result := Summable.of_nonneg_of_le
      (fun level => sq_nonneg ‖(coefficient level : Complex) * state level‖)
      bound original
    simpa using result⟩
  map_add' first second := by
    apply lp.ext
    funext level
    change (coefficient level : Complex) * (first level + second level) =
      (coefficient level : Complex) * first level +
        (coefficient level : Complex) * second level
    ring
  map_smul' scalar state := by
    apply lp.ext
    funext level
    simp [mul_left_comm]

theorem diagonal_symmetric : diagonal.IsSymmetric := by
  intro first second
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro level
  change inner Complex ((coefficient level : Complex) * first level) (second level) =
    inner Complex (first level) ((coefficient level : Complex) * second level)
  simp [inner, mul_left_comm, mul_assoc]

theorem diagonal_has_trivial_kernel (state : Sequence) (zero : diagonal state = 0) :
    state = 0 := by
  apply lp.ext
  funext level
  have coordinate := congrArg (fun vector : Sequence => vector level) zero
  change (coefficient level : Complex) * state level = 0 at coordinate
  have nonzero : (coefficient level : Complex) ≠ 0 := by
    exact_mod_cast (ne_of_gt (coefficient_positive level))
  exact (mul_eq_zero.mp coordinate).resolve_left nonzero

theorem diagonal_single (level : Nat) :
    diagonal (lp.single 2 level (1 : Complex)) =
      (coefficient level : Complex) • lp.single 2 level (1 : Complex) := by
  apply lp.ext
  funext other
  change (coefficient other : Complex) * (lp.single 2 level (1 : Complex) : Sequence) other =
    (coefficient level : Complex) * (lp.single 2 level (1 : Complex) : Sequence) other
  by_cases same : other = level
  · subst other
    simp
  · simp [lp.single_apply, same]

def charge : Module.End Complex State where
  toFun state := WithLp.toLp 2 (diagonal (WithLp.ofLp state).2,
    diagonal (WithLp.ofLp state).1)
  map_add' first second := by
    apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    simp [map_add]
  map_smul' scalar state := by
    apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    simp [map_smul]

def grading : Module.End Complex State where
  toFun state := WithLp.toLp 2 ((WithLp.ofLp state).1, -(WithLp.ofLp state).2)
  map_add' first second := by
    apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    simp [add_comm]
  map_smul' scalar state := by
    apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    simp

def accumulatingPairs : GradedChargeData State where
  charge := charge
  grading := grading

theorem accumulating_pairs_obey_actual_supersymmetry_algebra :
    accumulatingPairs.AlgebraAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro first second
    change inner Complex (charge first) second = inner Complex first (charge second)
    simp only [charge, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply]
    rw [diagonal_symmetric, diagonal_symmetric]
    exact add_comm _ _
  · intro first second
    change inner Complex (grading first) second = inner Complex first (grading second)
    simp [grading]
  · apply LinearMap.ext
    intro state
    apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    simp [accumulatingPairs, grading, Module.End.mul_apply]
    rfl
  · apply LinearMap.ext
    intro state
    apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    simp [accumulatingPairs, grading, charge, Module.End.mul_apply]

theorem charge_has_trivial_kernel (state : State) (zero : charge state = 0) :
    state = 0 := by
  have first : diagonal (WithLp.ofLp state).2 = 0 :=
    congrArg (fun vector : State => (WithLp.ofLp vector).1) zero
  have second : diagonal (WithLp.ofLp state).1 = 0 :=
    congrArg (fun vector : State => (WithLp.ofLp vector).2) zero
  apply (WithLp.equiv 2 (Sequence × Sequence)).injective
  exact Prod.ext (diagonal_has_trivial_kernel _ second)
    (diagonal_has_trivial_kernel _ first)

def boson (level : Nat) : State :=
  WithLp.toLp 2 (lp.single 2 level (1 : Complex), 0)

def fermion (level : Nat) : State :=
  WithLp.toLp 2 (0, lp.single 2 level (1 : Complex))

theorem basis_boson_is_normalized (level : Nat) : NormalizedAt (boson level) := by
  have normSquare : ‖boson level‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [boson, lp.norm_single]
  unfold NormalizedAt
  nlinarith [norm_nonneg (boson level)]

theorem charge_on_basis_pairs (level : Nat) :
    charge (boson level) = (coefficient level : Complex) • fermion level ∧
      charge (fermion level) = (coefficient level : Complex) • boson level := by
  constructor
  · apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    change (diagonal 0, diagonal (lp.single 2 level (1 : Complex))) =
      ((coefficient level : Complex) • 0,
        (coefficient level : Complex) • lp.single 2 level (1 : Complex))
    simp only [map_zero, diagonal_single, smul_zero]
  · apply (WithLp.equiv 2 (Sequence × Sequence)).injective
    change (diagonal (lp.single 2 level (1 : Complex)), diagonal 0) =
      ((coefficient level : Complex) • lp.single 2 level (1 : Complex),
        (coefficient level : Complex) • 0)
    simp only [map_zero, diagonal_single, smul_zero]

theorem basis_boson_energy (level : Nat) :
    accumulatingPairs.HasEnergyAt (coefficient level ^ 2) (boson level) := by
  change charge (charge (boson level)) =
    ((coefficient level ^ 2 : Real) : Complex) • boson level
  rw [(charge_on_basis_pairs level).1, map_smul, (charge_on_basis_pairs level).2,
    smul_smul]
  simp only [pow_two, Complex.ofReal_mul]

theorem basis_boson_expectation (level : Nat) :
    accumulatingPairs.energyData.energy (boson level) = coefficient level ^ 2 := by
  rw [accumulatingPairs.actual_eigenstate_has_its_energy_expectation
    (coefficient level ^ 2) (boson level) (basis_boson_energy level),
    basis_boson_is_normalized level]
  norm_num

theorem basis_states_have_opposite_actual_grading (level : Nat) :
    accumulatingPairs.EvenAt (boson level) ∧
      accumulatingPairs.OddAt (fermion level) := by
  simp [GradedChargeData.EvenAt, GradedChargeData.OddAt,
    accumulatingPairs, grading, boson, fermion, ← WithLp.toLp_neg]

theorem every_accumulating_level_realizes_a_nonvacuous_positive_energy_pair (level : Nat) :
    accumulatingPairs.NonvacuousPositivePairAt (coefficient level ^ 2) (boson level) :=
  accumulatingPairs.actual_supersymmetry_algebra_derives_a_nonvacuous_positive_pair
    accumulating_pairs_obey_actual_supersymmetry_algebra _
    (sq_pos_of_pos (coefficient_positive level)) _
    (basis_boson_is_normalized level) (basis_states_have_opposite_actual_grading level).1
    (basis_boson_energy level)

theorem accumulating_pairs_have_no_normalizable_supersymmetric_state :
    ¬accumulatingPairs.energyData.HasSupersymmetricState := by
  rintro ⟨state, normalized, kernel⟩
  have zero : charge state = 0 := kernel ()
  exact ChargeEnergyData.a_normalized_state_is_not_the_zero_vector state normalized
    (charge_has_trivial_kernel state zero)

theorem every_normalized_state_has_strictly_positive_energy
    (state : State) (normalized : NormalizedAt state) :
    0 < accumulatingPairs.energyData.energy state := by
  have symmetric : accumulatingPairs.energyData.SymmetricChargesAt :=
    fun _ => accumulating_pairs_obey_actual_supersymmetry_algebra.1
  have nonnegative := accumulatingPairs.energyData.symmetric_charge_squares_have_nonnegative_energy
    (by norm_num [GradedChargeData.energyData]) symmetric state
  have nonzero : accumulatingPairs.energyData.energy state ≠ 0 := by
    intro zero
    exact accumulating_pairs_have_no_normalizable_supersymmetric_state
      ⟨state, normalized,
        (accumulatingPairs.energyData.zero_energy_iff_every_actual_charge_annihilates
          (by norm_num [GradedChargeData.energyData]) symmetric state).mp zero⟩
  exact lt_of_le_of_ne nonnegative (Ne.symm nonzero)

theorem normalized_positive_energy_states_exist_arbitrarily_close_to_zero
    (epsilon : Real) (positive : 0 < epsilon) :
    ∃ state : State, NormalizedAt state ∧
      0 < accumulatingPairs.energyData.energy state ∧
        accumulatingPairs.energyData.energy state < epsilon := by
  obtain ⟨level, small⟩ := exists_nat_one_div_lt positive
  refine ⟨boson level, basis_boson_is_normalized level,
    every_normalized_state_has_strictly_positive_energy _ (basis_boson_is_normalized level), ?_⟩
  rw [basis_boson_expectation]
  change coefficient level < epsilon at small
  nlinarith [coefficient_positive level, coefficient_at_most_one level]

theorem actual_supersymmetry_and_zero_lower_bound_do_not_supply_an_attained_ground_state :
    accumulatingPairs.AlgebraAt ∧
      (∀ state : State, NormalizedAt state ->
        0 < accumulatingPairs.energyData.energy state) ∧
      (∀ epsilon : Real, 0 < epsilon ->
        ∃ state : State, NormalizedAt state ∧
          0 < accumulatingPairs.energyData.energy state ∧
            accumulatingPairs.energyData.energy state < epsilon) ∧
      ¬∃ value : Real, accumulatingPairs.energyData.AttainedGroundEnergyAt value := by
  refine ⟨accumulating_pairs_obey_actual_supersymmetry_algebra,
    every_normalized_state_has_strictly_positive_energy,
    normalized_positive_energy_states_exist_arbitrarily_close_to_zero, ?_⟩
  rintro ⟨value, ground, groundState, _energy⟩
  obtain ⟨state, normalized, _positive, lower⟩ :=
    normalized_positive_energy_states_exist_arbitrarily_close_to_zero
      (accumulatingPairs.energyData.energy ground)
      (every_normalized_state_has_strictly_positive_energy ground groundState.1)
  exact (not_lt_of_ge (groundState.2 state normalized)) lower

theorem zero_is_the_greatest_lower_bound_of_actual_normalized_energies :
    IsGLB {value : Real | ∃ state : State, NormalizedAt state ∧
      accumulatingPairs.energyData.energy state = value} 0 := by
  constructor
  · rintro value ⟨state, normalized, rfl⟩
    exact (every_normalized_state_has_strictly_positive_energy state normalized).le
  · intro lower lowerBound
    by_contra notBelow
    have positive : 0 < lower := lt_of_not_ge notBelow
    obtain ⟨state, normalized, _positive, smaller⟩ :=
      normalized_positive_energy_states_exist_arbitrarily_close_to_zero lower positive
    exact (not_lt_of_ge (lowerBound ⟨state, normalized, rfl⟩)) smaller

end

end SupersymmetricOperator.GroundAttainmentCountermodels


end PhysicsLogic.Framework
