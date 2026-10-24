import PhysicsLogic.Framework.SpectralGapClustering
import PhysicsLogic.Philosophy.Observability
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
An independent two-outcome commutative observable algebra separates positivity
from positivity of a real part. The distorted linear functional is normalized
and has nonnegative real part on every a* a, but assigns 1/2 + i to a yes/no
projection. It is not a state. The ordinary equal mixture is the control.
Neither functional's auxiliary ground term supplies a ground-state realization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.StatePositivity

open PhysicsLogic.Framework.QuantumGroundSector
open scoped ComplexOrder

abbrev Algebra := Complex × Complex

def distorted : ProjectedCorrelationFunctional Algebra where
  expectation := (1 / 2 + Complex.I) • ContinuousLinearMap.fst Complex Complex Complex +
    (1 / 2 - Complex.I) • ContinuousLinearMap.snd Complex Complex Complex
  groundTerm := 0

def mixture : ProjectedCorrelationFunctional Algebra where
  expectation := (1 / 2 : Complex) • ContinuousLinearMap.fst Complex Complex Complex +
    (1 / 2 : Complex) • ContinuousLinearMap.snd Complex Complex Complex
  groundTerm := 0

def yes : Algebra := (1, 0)

theorem distorted_readout (observable : Algebra) :
    distorted.expectation observable =
      (1 / 2 + Complex.I) * observable.1 + (1 / 2 - Complex.I) * observable.2 := rfl

theorem mixture_readout (observable : Algebra) :
    mixture.expectation observable = (observable.1 + observable.2) / 2 := by
  change (1 / 2 : Complex) * observable.1 + (1 / 2 : Complex) * observable.2 = _
  ring

theorem the_distorted_functional_passes_the_old_definition :
    distorted.expectation 1 = 1 ∧ ∀ observable : Algebra,
      0 ≤ (distorted.expectation (star observable * observable)).re := by
  constructor
  · rw [distorted_readout]
    norm_num
  · intro observable
    rw [distorted_readout]
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im]
    norm_num
    nlinarith [sq_nonneg observable.1.re, sq_nonneg observable.1.im,
      sq_nonneg observable.2.re, sq_nonneg observable.2.im]

theorem yes_is_a_nontrivial_projection :
    IsStarProjection yes ∧ yes ≠ 0 ∧ yes ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> ext <;> norm_num [yes, IsSelfAdjoint, IsIdempotentElem]
  · intro equal
    have := congrArg Prod.fst equal
    norm_num [yes] at this
  · intro equal
    have := congrArg Prod.snd equal
    norm_num [yes] at this

theorem the_distorted_yes_probability_is_not_real :
    distorted.expectation yes = 1 / 2 + Complex.I ∧
      (distorted.expectation yes).im = 1 := by
  simp [distorted_readout, yes]

theorem the_repaired_definition_rejects_the_distorted_functional :
    ¬distorted.NormalizedPositiveAt := by
  intro positive
  have reality := (distorted.normalized_positive_iff_real_nonnegative.mp positive).2 yes
  have square : star yes * yes = yes := by ext <;> norm_num [yes]
  rw [square, the_distorted_yes_probability_is_not_real.2] at reality
  norm_num at reality

theorem the_mixture_is_normalized_positive : mixture.NormalizedPositiveAt := by
  constructor
  · rw [mixture_readout]
    norm_num
  · intro observable
    rw [mixture_readout]
    exact div_nonneg (add_nonneg (star_mul_self_nonneg observable.1)
      (star_mul_self_nonneg observable.2)) (by norm_num)

theorem the_library_bounds_every_projection_probability (projection : Algebra)
    (isProjection : IsStarProjection projection) :
    (mixture.expectation projection).im = 0 ∧
      0 ≤ (mixture.expectation projection).re ∧ (mixture.expectation projection).re ≤ 1 :=
  mixture.projection_expectation_is_real_probability the_mixture_is_normalized_positive
    projection isProjection

theorem the_mixture_assigns_half_to_yes : mixture.expectation yes = 1 / 2 := by
  simp [mixture_readout, yes]

theorem a_normalized_real_part_is_not_a_probability_state :
    (distorted.expectation 1 = 1 ∧ ∀ observable : Algebra,
      0 ≤ (distorted.expectation (star observable * observable)).re) ∧
    IsStarProjection yes ∧ yes ≠ 0 ∧ yes ≠ 1 ∧
    distorted.expectation yes = 1 / 2 + Complex.I ∧
    ¬distorted.NormalizedPositiveAt ∧ mixture.NormalizedPositiveAt ∧
    mixture.expectation yes = 1 / 2 := by
  exact ⟨the_distorted_functional_passes_the_old_definition,
    yes_is_a_nontrivial_projection.1, yes_is_a_nontrivial_projection.2.1,
    yes_is_a_nontrivial_projection.2.2, the_distorted_yes_probability_is_not_real.1,
    the_repaired_definition_rejects_the_distorted_functional,
    the_mixture_is_normalized_positive, the_mixture_assigns_half_to_yes⟩

/-!
An independent noncommutative diagnostic. Availability here means mathematical
admissibility of an ideal binary POVM, not possession of a laboratory apparatus.
The obstruction concerns exact sharp marginals, not approximate measurements,
sequential disturbance, or a state-dependent variance lower bound.
-/
namespace SharpMeasurement

open PhysicsLogic.Philosophy.Observability
open scoped Matrix

abbrev Effect := Matrix (Fin 2) (Fin 2) Complex

def zYes : Effect := !![1, 0; 0, 0]
def xYes : Effect := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

def BinaryMeasurementAt (yesEffect : Effect) : Prop :=
  yesEffect.PosSemidef ∧ (1 - yesEffect).PosSemidef

/-- Four positive effects with both exact binary marginals. Normalization
follows from these equations; it is not an additional physical hypothesis. -/
def JointMeasurementAt (left right : Effect) : Prop :=
  ∃ joint : Bool → Bool → Effect,
    (∀ a b, (joint a b).PosSemidef) ∧
      joint true true + joint true false = left ∧
      joint false true + joint false false = 1 - left ∧
      joint true true + joint false true = right ∧
      joint true false + joint false false = 1 - right

def availability : ObservableAvailabilityContext Unit Effect Unit where
  availableOn := fun effect _ _ => BinaryMeasurementAt effect

theorem both_effects_are_sharp :
    zYesᴴ = zYes ∧ zYes * zYes = zYes ∧
      xYesᴴ = xYes ∧ xYes * xYes = xYes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [zYes, xYes, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sharp_is_binary (effect : Effect)
    (hermitian : effectᴴ = effect) (idempotent : effect * effect = effect) :
    BinaryMeasurementAt effect := by
  constructor
  · simpa only [hermitian, idempotent] using Matrix.posSemidef_conjTranspose_mul_self effect
  · have hermitianComplement : (1 - effect)ᴴ = 1 - effect := by
      simp [Matrix.conjTranspose_sub, hermitian]
    have idempotentComplement : (1 - effect) * (1 - effect) = 1 - effect := by
      noncomm_ring [idempotent]
    simpa only [hermitianComplement, idempotentComplement] using
      Matrix.posSemidef_conjTranspose_mul_self ((1 : Effect) - effect)

theorem both_measurements_are_individually_available :
    availability.NonvacuousAvailableSectorAt () ()
      (fun effect => effect = zYes ∨ effect = xYes) := by
  refine ⟨⟨zYes, Or.inl rfl⟩, ?_⟩
  intro effect selected
  rcases selected with rfl | rfl
  · exact sharp_is_binary zYes both_effects_are_sharp.1 both_effects_are_sharp.2.1
  · exact sharp_is_binary xYes both_effects_are_sharp.2.2.1 both_effects_are_sharp.2.2.2

theorem individual_access_iff_two_positive_binary_measurements :
    availability.NonvacuousAvailableSectorAt () ()
      (fun effect => effect = zYes ∨ effect = xYes) ↔
      BinaryMeasurementAt zYes ∧ BinaryMeasurementAt xYes := by
  rw [nonvacuous_availability_iff_inhabited_and_available]
  constructor
  · rintro ⟨_, available⟩
    exact ⟨available zYes (Or.inl rfl), available xYes (Or.inr rfl)⟩
  · rintro ⟨zPositive, xPositive⟩
    refine ⟨⟨zYes, Or.inl rfl, zPositive⟩, ?_⟩
    intro effect selected
    rcases selected with rfl | rfl
    · exact zPositive
    · exact xPositive

private theorem zero_diagonal_forces_zero_column (effect : Effect)
    (positive : effect.PosSemidef) (i : Fin 2) (zero : effect i i = 0) :
    ∀ j, effect j i = 0 := by
  have vanished := (positive.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp (by
    simpa using zero)
  intro j
  simpa using congrFun vanished j

theorem the_two_sharp_measurements_have_no_exact_joint : ¬JointMeasurementAt zYes xYes := by
  rintro ⟨joint, positive, zTrue, zFalse, xTrue, _xFalse⟩
  have bottom : joint true true 1 1 + joint true false 1 1 = 0 := by
    simpa [zYes] using congrFun (congrFun zTrue 1) 1
  have top : joint false true 0 0 + joint false false 0 0 = 0 := by
    simpa [zYes] using congrFun (congrFun zFalse 0) 0
  have first := (add_eq_zero_iff_of_nonneg (positive true true).diag_nonneg
    (positive true false).diag_nonneg).mp bottom
  have second := (add_eq_zero_iff_of_nonneg (positive false true).diag_nonneg
    (positive false false).diag_nonneg).mp top
  have firstOff := zero_diagonal_forces_zero_column _ (positive true true) 1 first.1 0
  have secondOff := zero_diagonal_forces_zero_column _ (positive false true).transpose
    0 second.1 1
  have impossible := congrFun (congrFun xTrue 0) 1
  change joint true true 0 1 + joint false true 0 1 = _ at impossible
  change joint false true 0 1 = 0 at secondOff
  rw [firstOff, secondOff] at impossible
  norm_num [xYes] at impossible

theorem individual_availability_does_not_supply_a_joint_measurement :
    availability.NonvacuousAvailableSectorAt () ()
      (fun effect => effect = zYes ∨ effect = xYes) ∧
      ¬JointMeasurementAt zYes xYes :=
  ⟨both_measurements_are_individually_available, the_two_sharp_measurements_have_no_exact_joint⟩

theorem repeating_one_sharp_measurement_admits_a_joint : JointMeasurementAt zYes zYes := by
  have positive := sharp_is_binary zYes both_effects_are_sharp.1 both_effects_are_sharp.2.1
  refine ⟨fun a b => if a = b then (if a then zYes else 1 - zYes) else 0, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> simp only [Bool.false_eq_true, if_true, if_false]
    · exact positive.2
    · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.zero
    · exact positive.1
  · simp

theorem half_strength_unsharp_measurements_admit_a_joint :
    JointMeasurementAt ((1 / 2 : Real) • zYes + (1 / 4 : Real) • (1 : Effect))
      ((1 / 2 : Real) • xYes + (1 / 4 : Real) • (1 : Effect)) := by
  have zPositive := sharp_is_binary zYes both_effects_are_sharp.1 both_effects_are_sharp.2.1
  have xPositive := sharp_is_binary xYes both_effects_are_sharp.2.2.1 both_effects_are_sharp.2.2.2
  refine ⟨fun a b => (1 / 4 : Real) •
    ((if a then zYes else 1 - zYes) + (if b then xYes else 1 - xYes)), ?_, ?_⟩
  · intro a b
    apply Matrix.PosSemidef.smul _ (by norm_num : (0 : Real) ≤ 1 / 4)
    apply Matrix.PosSemidef.add
    · cases a <;> simp only [Bool.false_eq_true, if_true, if_false]
      · exact zPositive.2
      · exact zPositive.1
    · cases b <;> simp only [Bool.false_eq_true, if_true, if_false]
      · exact xPositive.2
      · exact xPositive.1
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [zYes, xYes, Matrix.one_apply]

end SharpMeasurement

end PhysicsLogicConsumer.StatePositivity
