import PhysicsLogic.Framework.RandomDisplacementDiffusion
import PhysicsLogic.Philosophy.Determination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

/-!
An independent diagnostic of what a spreading law identifies. Einstein 1905,
pp. 556-559, uses a transition law and a diffusion equation before computing
the second moment; Langevin 1908, pp. 531-532, computes the second moment.
These examples are not attributed to either paper and are not molecular
models. In units with D = 1/2, they have the same mean and mean-square law
at every nonnegative time, but distinct probability laws and fourth moments.
All laws, moments, trajectories and derivatives below are actual objects.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.MomentIdentification

open MeasureTheory PhysicsLogic.Framework.StochasticDisplacement
open PhysicsLogic.Philosophy.Determination

def sampleLaw : Measure (Fin 4) :=
  (1 / 4 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

instance sampleLaw_is_probability : IsProbabilityMeasure sampleLaw := by
  constructor
  norm_num [sampleLaw]
  calc
    _ = (4 : ENNReal)⁻¹ * 4 := by ring
    _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem actual_four_atom_integral (f : Fin 4 -> Real) :
    (∫ sample, f sample ∂sampleLaw) = (f 0 + f 1 + f 2 + f 3) / 4 := by
  have i0 : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  have i1 : Integrable f (Measure.dirac 1) := integrable_dirac (by finiteness)
  have i2 : Integrable f (Measure.dirac 2) := integrable_dirac (by finiteness)
  have i3 : Integrable f (Measure.dirac 3) := integrable_dirac (by finiteness)
  rw [sampleLaw, integral_smul_measure,
    integral_add_measure ((i0.add_measure i1).add_measure i2) i3,
    integral_add_measure (i0.add_measure i1) i2, integral_add_measure i0 i1]
  simp
  ring

def amplitude (sparse : Bool) : Fin 4 -> Real :=
  fun sample => if sparse then
    if sample = 0 then -Real.sqrt 2 else if sample = 3 then Real.sqrt 2 else 0
  else if sample.val < 2 then -1 else 1

def position (sparse : Bool) (time : Real) (sample : Fin 4) : Real :=
  Real.sqrt time * amplitude sparse sample

def observation (sparse : Bool) (time : Real) : Observation (Fin 4) 1 where
  law := sampleLaw
  displacement := fun sample _ => position sparse time sample

def moment (sparse : Bool) (time : Real) (order : Nat) : Real :=
  ∫ sample, position sparse time sample ^ order ∂sampleLaw

def physicalLaw (sparse : Bool) (time : Real) : Measure Real :=
  sampleLaw.map (position sparse time)

theorem both_families_start_at_the_origin (sparse : Bool) (sample : Fin 4) :
    position sparse 0 sample = 0 := by simp [position]

theorem every_readout_has_finite_second_moment (f : Fin 4 -> Real) : MemLp f 2 sampleLaw := by
  apply MemLp.of_bound (by fun_prop) (∑ sample, |f sample|)
  apply Filter.Eventually.of_forall
  intro sample
  simp only [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun value _ => abs_nonneg (f value)) (Finset.mem_univ sample)

theorem observations_are_normalized_and_square_integrable (sparse : Bool) (time : Real) :
    (observation sparse time).PhysicalAt :=
  ⟨sampleLaw_is_probability, fun _ => every_readout_has_finite_second_moment _⟩

theorem the_pushed_forward_laws_are_probability_measures (sparse : Bool) (time : Real) :
    IsProbabilityMeasure (physicalLaw sparse time) := by
  unfold physicalLaw
  exact Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable

theorem moments_are_moments_of_the_actual_law (sparse : Bool) (time : Real) (order : Nat) :
    (∫ value, value ^ order ∂physicalLaw sparse time) = moment sparse time order := by
  unfold physicalLaw moment
  exact integral_map (measurable_of_finite _).aemeasurable (by fun_prop)

theorem both_ensembles_have_zero_mean (sparse : Bool) (time : Real) : moment sparse time 1 = 0 := by
  rw [moment, actual_four_atom_integral]
  cases sparse <;> simp [position, amplitude]

theorem both_ensembles_have_the_same_linear_second_moment
    (sparse : Bool) (time : Real) (nonnegative : 0 ≤ time) : moment sparse time 2 = time := by
  rw [moment, actual_four_atom_integral]
  cases sparse <;> simp [position, amplitude, mul_pow, Real.sq_sqrt nonnegative] <;> ring

theorem fourth_moments_retain_the_shape (sparse : Bool) (time : Real) :
    moment sparse time 4 = (if sparse then 2 else 1) * (Real.sqrt time) ^ 4 := by
  rw [moment, actual_four_atom_integral]
  have fourth : Real.sqrt 2 ^ 4 = (4 : Real) := by nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
  cases sparse
  · simp [position, amplitude]
    ring
  · simp [position, amplitude, mul_pow]
    ring_nf
    rw [fourth]
    ring

theorem both_have_the_same_actual_displacement_growth
    (sparse : Bool) (time : Real) (nonnegative : 0 ≤ time) :
    (∫ sample, (position sparse time sample - position sparse 0 sample) ^ 2 ∂sampleLaw) = time := by
  simp_rw [both_families_start_at_the_origin, sub_zero]
  exact both_ensembles_have_the_same_linear_second_moment sparse time nonnegative

theorem the_full_laws_are_distinct_at_every_positive_time (time : Real) (positive : 0 < time) :
    physicalLaw false time ≠ physicalLaw true time := by
  intro equality
  have moments := congrArg (fun law : Measure Real => ∫ value, value ^ 4 ∂law) equality
  dsimp only at moments
  rw [moments_are_moments_of_the_actual_law, moments_are_moments_of_the_actual_law,
    fourth_moments_retain_the_shape, fourth_moments_retain_the_shape] at moments
  have nonzero := pow_pos (Real.sqrt_pos.2 positive) 4
  norm_num at moments
  linarith

theorem the_library_certifies_real_spreading_for_both_laws (sparse : Bool) (time : Real)
    (positive : 0 < time) : (observation sparse time).NonvacuousSpreadingAt := by
  apply Observation.physical_positive_moment_realizes_nonvacuous_spreading
    _ (observations_are_normalized_and_square_integrable sparse time)
  change 0 < ∫ sample, ∑ _axis : Fin 1, position sparse time sample ^ 2 ∂sampleLaw
  simp only [Fin.sum_univ_one]
  change 0 < moment sparse time 2
  rw [both_ensembles_have_the_same_linear_second_moment sparse time (le_of_lt positive)]
  exact positive

theorem the_library_identifies_the_raw_moment_with_variance_and_rms
    (sparse : Bool) (time : Real) (nonnegative : 0 ≤ time) :
    (observation sparse time).centeredMeanSquare = time ∧
      (observation sparse time).rms ^ 2 = time := by
  have raw : (observation sparse time).meanSquare = time := by
    simpa [Observation.meanSquare, squaredLength, observation, Fin.sum_univ_one, moment] using
      both_ensembles_have_the_same_linear_second_moment sparse time nonnegative
  have centered : (observation sparse time).meanVector = 0 := by
    ext axis
    simpa [Observation.meanVector, observation, moment] using both_ensembles_have_zero_mean sparse time
  exact ⟨(Observation.zero_mean_identifies_raw_and_centered_second_moments _ centered).trans raw,
    (Observation.rms_squared_is_mean_square _).trans raw⟩

/-- Reduction is the measured mean and second moment, not a model label. -/
def momentReduction : DeterminationContext (Measure Real) (Real × Real) Real where
  reduce := fun law => (∫ value, value ∂law, ∫ value, value ^ 2 ∂law)
  admissible := fun law time => law = physicalLaw false time ∨ law = physicalLaw true time

theorem matching_first_two_moments_does_not_determine_the_law
    (time : Real) (positive : 0 < time) :
    momentReduction.AdmissibleDomainInhabitedAt time ∧
      ¬momentReduction.ReducedDeterminesFullAt time := by
  refine ⟨⟨physicalLaw false time, Or.inl rfl⟩, ?_⟩
  intro determined
  have injective := reduced_determination_is_injective_on_admissible_domain momentReduction time determined
  apply the_full_laws_are_distinct_at_every_positive_time time positive
  apply injective _ _ (Or.inl rfl) (Or.inr rfl)
  change (∫ value, value ∂physicalLaw false time, ∫ value, value ^ 2 ∂physicalLaw false time) =
    (∫ value, value ∂physicalLaw true time, ∫ value, value ^ 2 ∂physicalLaw true time)
  have mean (kind : Bool) : (∫ value, value ∂physicalLaw kind time) = 0 := by
    simpa only [pow_one] using
      (moments_are_moments_of_the_actual_law kind time 1).trans (both_ensembles_have_zero_mean kind time)
  rw [mean, mean, moments_are_moments_of_the_actual_law, moments_are_moments_of_the_actual_law,
    both_ensembles_have_the_same_linear_second_moment false time (le_of_lt positive),
    both_ensembles_have_the_same_linear_second_moment true time (le_of_lt positive)]

def StationaryIncrementSecondMoments (sparse : Bool) : Prop :=
  ∀ start elapsed : Real, 0 ≤ start -> 0 ≤ elapsed ->
    (∫ sample, (position sparse (start + elapsed) sample - position sparse start sample) ^ 2 ∂sampleLaw) = elapsed

theorem a_linear_origin_moment_does_not_supply_stationary_increment_moments (sparse : Bool) :
    (∀ time, 0 ≤ time -> moment sparse time 2 = time) ∧
      ¬StationaryIncrementSecondMoments sparse := by
  refine ⟨both_ensembles_have_the_same_linear_second_moment sparse, ?_⟩
  intro stationary
  have atPair := stationary 1 3 (by norm_num) (by norm_num)
  have same : (fun sample => (position sparse (1 + 3) sample - position sparse 1 sample) ^ 2) =
      fun sample => position sparse 1 sample ^ 2 := by
    funext sample
    norm_num [position]
    ring
  rw [same] at atPair
  change moment sparse 1 2 = 3 at atPair
  rw [both_ensembles_have_the_same_linear_second_moment sparse 1 (by norm_num)] at atPair
  norm_num at atPair

def heatGeneratorFourth (value : Real) : Real :=
  (1 / 2) * deriv (deriv (fun coordinate : Real => coordinate ^ 4)) value

theorem the_diffusion_generator_is_the_actual_second_derivative (value : Real) :
    heatGeneratorFourth value = 6 * value ^ 2 := by
  have first : deriv (fun coordinate : Real => coordinate ^ 4) =
      fun coordinate => 4 * coordinate ^ 3 := by
    funext coordinate
    simp
  have second : deriv (fun coordinate : Real => 4 * coordinate ^ 3) value = 12 * value ^ 2 := by
    convert (((hasDerivAt_id value).pow 3).const_mul 4).deriv using 1
    norm_num
    ring
  rw [heatGeneratorFourth, first]
  rw [second]
  norm_num
  ring

/-- Polynomial moment balance for the heat generator with D=1/2. This is not
identified with the full PDE without its own integration/domain hypotheses. -/
def QuarticDiffusionBalanceAt (sparse : Bool) (time : Real) : Prop :=
  HasDerivAt (fun t => moment sparse t 4)
    (∫ sample, heatGeneratorFourth (position sparse time sample) ∂sampleLaw) time

theorem the_fourth_moment_has_a_genuine_time_derivative (sparse : Bool) :
    HasDerivAt (fun t => moment sparse t 4) (if sparse then 4 else 2) 1 := by
  have base := (Real.hasDerivAt_sqrt (by norm_num : (1 : Real) ≠ 0)).pow 4
  have identity : (fun t => moment sparse t 4) =
      fun t => (if sparse then 2 else 1) * (Real.sqrt t) ^ 4 :=
    funext (fourth_moments_retain_the_shape sparse)
  rw [identity]
  cases sparse
  · convert base using 1
    · norm_num
      rfl
    · norm_num
  · convert base.const_mul 2 using 1
    norm_num

theorem equal_linear_spreading_does_not_supply_the_quartic_diffusion_balance (sparse : Bool) :
    (observation sparse 1).NonvacuousSpreadingAt ∧
      moment sparse 1 2 = 1 ∧ ¬QuarticDiffusionBalanceAt sparse 1 := by
  refine ⟨the_library_certifies_real_spreading_for_both_laws sparse 1 (by norm_num),
    both_ensembles_have_the_same_linear_second_moment sparse 1 (by norm_num), ?_⟩
  intro balance
  have required : (∫ sample, heatGeneratorFourth (position sparse 1 sample) ∂sampleLaw) = 6 := by
    simp_rw [the_diffusion_generator_is_the_actual_second_derivative]
    rw [integral_const_mul]
    change 6 * moment sparse 1 2 = 6
    rw [both_ensembles_have_the_same_linear_second_moment sparse 1 (by norm_num)]
    norm_num
  unfold QuarticDiffusionBalanceAt at balance
  rw [required] at balance
  have unique := balance.unique (the_fourth_moment_has_a_genuine_time_derivative sparse)
  cases sparse <;> norm_num at unique

end PhysicsLogicConsumer.MomentIdentification

end
