import PhysicsLogic.Framework.RandomDisplacementDiffusion
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
Independent use of the displacement-law API. Einstein 1905 pp. 556-559
requires independent mesoscopic displacements, not just a Gaussian marginal.
Smoluchowski 1906 pp. 765-768 separately retains persistent directions.
The examples here are two-step Gaussian probes, not Smoluchowski's fixed-angle
collision geometry and not a construction of a continuous Brownian process.
The heat equation and an ontic-randomness interpretation are not inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.BrownianMotion

open MeasureTheory ProbabilityTheory PhysicsLogic.Framework.StochasticDisplacement

def jointLaw : Measure (Real × Real) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance jointLaw_isProbabilityMeasure : IsProbabilityMeasure jointLaw := by
  unfold jointLaw
  infer_instance

def independentPair : Process (Real × Real) 1 where
  law := jointLaw
  increment := fun step sample _axis => if step = 0 then sample.1 else sample.2

def repeatedStep : Process (Real × Real) 1 where
  law := jointLaw
  increment := fun _step sample _axis => sample.1

theorem standard_gaussian_second_moment : (∫ value : Real, value ^ 2 ∂gaussianReal 0 1) = 1 := by
  have variance := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at variance
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using variance

theorem independent_pair_has_actual_probability_moments (count : Nat) :
    ProbabilityMomentDataAt independentPair count := by
  refine ⟨jointLaw_isProbabilityMeasure, ?_⟩
  intro step _stepMem axis
  by_cases zero : step = 0
  · simpa only [independentPair, zero, if_pos rfl] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_fst (gaussianReal 0 1)
  · simpa only [independentPair, if_neg zero] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_snd (gaussianReal 0 1)

theorem repeated_step_has_actual_probability_moments (count : Nat) :
    ProbabilityMomentDataAt repeatedStep count := by
  refine ⟨jointLaw_isProbabilityMeasure, ?_⟩
  intro _step _stepMem _axis
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_fst (gaussianReal 0 1)

theorem independent_pair_is_centered (count : Nat) : CenteredStepsAt independentPair count := by
  intro step _stepMem _axis
  by_cases zero : step = 0 <;>
    simp only [independentPair, zero, ite_true, ite_false, jointLaw]
  · rw [integral_fun_fst (fun value : Real => value)]
    simp only [probReal_univ, one_smul, integral_id_gaussianReal]
  · rw [integral_fun_snd (fun value : Real => value)]
    simp only [probReal_univ, one_smul, integral_id_gaussianReal]

theorem repeated_step_is_centered (count : Nat) : CenteredStepsAt repeatedStep count := by
  intro _step _stepMem _axis
  change (∫ sample : Real × Real, sample.1 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) = 0
  rw [integral_fun_fst (fun value : Real => value)]
  simp only [probReal_univ, one_smul, integral_id_gaussianReal]

theorem the_first_two_pair_steps_are_independent : PairwiseIndependentStepsAt independentPair 2 := by
  have vectorPair : IndepFun (fun sample : Real × Real => fun _axis : Fin 1 => sample.1)
      (fun sample : Real × Real => fun _axis : Fin 1 => sample.2) jointLaw :=
    indepFun_prod (X := fun value : Real => fun _axis : Fin 1 => value)
      (Y := fun value : Real => fun _axis : Fin 1 => value) (by fun_prop) (by fun_prop)
  intro first firstMem second secondMem different
  have firstBound := Finset.mem_range.mp firstMem
  have secondBound := Finset.mem_range.mp secondMem
  interval_cases first <;> interval_cases second
  · exact (different rfl).elim
  · change IndepFun (fun sample : Real × Real => fun _axis : Fin 1 => sample.1)
      (fun sample : Real × Real => fun _axis : Fin 1 => sample.2) jointLaw
    exact vectorPair
  · change IndepFun (fun sample : Real × Real => fun _axis : Fin 1 => sample.2)
      (fun sample : Real × Real => fun _axis : Fin 1 => sample.1) jointLaw
    exact vectorPair.symm
  · exact (different rfl).elim

theorem independent_pair_step_second_moment (step : Nat) : stepCrossMoment independentPair step step = 1 := by
  by_cases zero : step = 0 <;>
    simp only [stepCrossMoment, independentPair, PhysicsLogic.Framework.StochasticDisplacement.dotProduct,
      Fin.sum_univ_one, zero, ite_true, ite_false, ← pow_two, jointLaw]
  · rw [integral_fun_fst (fun value : Real => value ^ 2)]
    simpa only [probReal_univ, one_smul] using standard_gaussian_second_moment
  · rw [integral_fun_snd (fun value : Real => value ^ 2)]
    simpa only [probReal_univ, one_smul] using standard_gaussian_second_moment

theorem repeated_steps_have_unit_cross_moment (first second : Nat) :
    stepCrossMoment repeatedStep first second = 1 := by
  simp only [stepCrossMoment, repeatedStep, PhysicsLogic.Framework.StochasticDisplacement.dotProduct,
    Fin.sum_univ_one, ← pow_two, jointLaw]
  rw [integral_fun_fst (fun value : Real => value ^ 2)]
  simpa only [probReal_univ, one_smul] using standard_gaussian_second_moment

theorem independent_pair_has_additive_mean_square : meanSquareDisplacement independentPair 2 = 2 := by
  simpa only [Nat.cast_ofNat, mul_one] using
    independent_centered_steps_give_linear_mean_square independentPair 2
      (independent_pair_has_actual_probability_moments 2) (independent_pair_is_centered 2)
      the_first_two_pair_steps_are_independent 1 (fun step _ => independent_pair_step_second_moment step)

theorem repeated_steps_have_quadratic_mean_square (count : Nat) :
    meanSquareDisplacement repeatedStep count = (count : Real) ^ 2 := by
  rw [mean_square_is_sum_of_actual_cross_moments repeatedStep count
    (repeated_step_has_actual_probability_moments count).2]
  simp only [repeated_steps_have_unit_cross_moment, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, pow_two]

theorem both_second_observations_are_nonvacuous :
    (observationAt independentPair 2).NonvacuousSpreadingAt /\
      (observationAt repeatedStep 2).NonvacuousSpreadingAt := by
  constructor
  · apply nonvacuous_process_spread_retains_actual_observation
    refine ⟨independent_pair_has_actual_probability_moments 2, by norm_num, ?_⟩
    rw [independent_pair_has_additive_mean_square]
    norm_num
  · apply nonvacuous_process_spread_retains_actual_observation
    refine ⟨repeated_step_has_actual_probability_moments 2, by norm_num, ?_⟩
    rw [repeated_steps_have_quadratic_mean_square]
    norm_num

theorem repeated_centered_steps_are_not_independent : ¬PairwiseIndependentStepsAt repeatedStep 2 := by
  intro independent
  have crossZero := independent_centered_steps_have_zero_cross_moment repeatedStep 2
    (repeated_step_has_actual_probability_moments 2) (repeated_step_is_centered 2)
    independent 0 1 (by decide) (by decide) (by decide)
  rw [repeated_steps_have_unit_cross_moment] at crossZero
  norm_num at crossZero

theorem every_individual_step_has_the_same_gaussian_law (step : Nat) :
    independentPair.law.map (fun sample => independentPair.increment step sample 0) = gaussianReal 0 1 /\
      repeatedStep.law.map (fun sample => repeatedStep.increment step sample 0) = gaussianReal 0 1 := by
  constructor
  · by_cases zero : step = 0 <;>
      simp [independentPair, jointLaw, zero, Measure.map_fst_prod, Measure.map_snd_prod]
  · simp [repeatedStep, jointLaw, Measure.map_fst_prod]

theorem one_observation_does_not_determine_accumulated_spreading :
    observationAt independentPair 1 = observationAt repeatedStep 1 /\
      meanSquareDisplacement independentPair 2 = 2 /\
      meanSquareDisplacement repeatedStep 2 = 4 /\
      ¬PairwiseIndependentStepsAt repeatedStep 2 := by
  refine ⟨?_, independent_pair_has_additive_mean_square, ?_, repeated_centered_steps_are_not_independent⟩
  · unfold observationAt
    congr 1
  · convert repeated_steps_have_quadratic_mean_square 2 using 1
    norm_num

/-- Every prefix has the diffusive Gaussian marginal, while one common
Gaussian variable couples the whole increment history. -/
def marginallyDiffusive : Process Real 1 where
  law := gaussianReal 0 1
  increment := fun step sample _axis =>
    (Real.sqrt (step + 1 : Nat) - Real.sqrt step) * sample

theorem marginal_prefix_is_one_common_gaussian_variable (count : Nat) (sample : Real) :
    prefixDisplacement marginallyDiffusive count sample 0 = Real.sqrt count * sample := by
  induction count with
  | zero => simp [prefixDisplacement]
  | succ count induction =>
    change (∑ step ∈ Finset.range (count + 1), marginallyDiffusive.increment step sample 0) = _
    rw [Finset.sum_range_succ]
    change prefixDisplacement marginallyDiffusive count sample 0 +
      (Real.sqrt (count + 1 : Nat) - Real.sqrt count) * sample = _
    rw [induction]
    ring

theorem marginal_steps_have_probability_moments (count : Nat) :
    ProbabilityMomentDataAt marginallyDiffusive count := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1)), ?_⟩
  intro step _stepMem _axis
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).const_mul _

theorem marginal_steps_are_centered (count : Nat) : CenteredStepsAt marginallyDiffusive count := by
  intro step _stepMem _axis
  change (∫ sample : Real, (Real.sqrt (step + 1 : Nat) - Real.sqrt step) * sample ∂gaussianReal 0 1) = 0
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

theorem every_marginal_prefix_has_the_diffusive_gaussian_law (count : Nat) :
    marginallyDiffusive.law.map
        (fun sample => (observationAt marginallyDiffusive count).displacement sample 0) =
      gaussianReal 0 ⟨count, Nat.cast_nonneg count⟩ := by
  change (gaussianReal 0 1).map (fun sample => prefixDisplacement marginallyDiffusive count sample 0) = _
  simp_rw [marginal_prefix_is_one_common_gaussian_variable]
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one]
  congr 1
  apply Subtype.ext
  exact Real.sq_sqrt (Nat.cast_nonneg count)

theorem marginal_process_has_linear_mean_square (count : Nat) :
    meanSquareDisplacement marginallyDiffusive count = count := by
  simp only [meanSquareDisplacement, squaredLength, Fin.sum_univ_one,
    marginal_prefix_is_one_common_gaussian_variable, mul_pow]
  change (∫ sample : Real, Real.sqrt count ^ 2 * sample ^ 2 ∂gaussianReal 0 1) = count
  rw [integral_const_mul, standard_gaussian_second_moment, mul_one]
  exact Real.sq_sqrt (Nat.cast_nonneg count)

theorem marginal_observations_retain_the_actual_diffusive_moment (count : Nat) :
    (observationAt marginallyDiffusive count).meanSquare = count :=
  (observed_prefix_retains_actual_moments marginallyDiffusive count).1.trans
    (marginal_process_has_linear_mean_square count)

theorem positive_marginal_observations_are_nonvacuous (count : Nat) (positive : 0 < count) :
    (observationAt marginallyDiffusive count).NonvacuousSpreadingAt := by
  refine ⟨probability_moment_data_gives_physical_prefix_observation marginallyDiffusive count
    (marginal_steps_have_probability_moments count), ?_⟩
  rw [marginal_observations_retain_the_actual_diffusive_moment]
  exact_mod_cast positive

theorem marginal_first_two_steps_have_nonzero_cross_moment :
    stepCrossMoment marginallyDiffusive 0 1 = Real.sqrt 2 - 1 := by
  dsimp only [stepCrossMoment, marginallyDiffusive, PhysicsLogic.Framework.StochasticDisplacement.dotProduct]
  simp only [Fin.sum_univ_one]
  norm_num
  calc
    _ = ∫ sample : Real, (Real.sqrt 2 - 1) * sample ^ 2 ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      filter_upwards [] with sample
      ring
    _ = _ := by rw [integral_const_mul, standard_gaussian_second_moment, mul_one]

theorem all_diffusive_gaussian_prefixes_do_not_imply_independent_steps :
    (∀ count, marginallyDiffusive.law.map
        (fun sample => (observationAt marginallyDiffusive count).displacement sample 0) =
      gaussianReal 0 ⟨count, Nat.cast_nonneg count⟩) /\
      (∀ count, 0 < count ->
        (observationAt marginallyDiffusive count).NonvacuousSpreadingAt /\
        (observationAt marginallyDiffusive count).meanSquare = count) /\
      ¬PairwiseIndependentStepsAt marginallyDiffusive 2 := by
  refine ⟨every_marginal_prefix_has_the_diffusive_gaussian_law,
    fun count positive => ⟨positive_marginal_observations_are_nonvacuous count positive,
      marginal_observations_retain_the_actual_diffusive_moment count⟩, ?_⟩
  intro independent
  have crossZero := independent_centered_steps_have_zero_cross_moment marginallyDiffusive 2
    (marginal_steps_have_probability_moments 2) (marginal_steps_are_centered 2)
    independent 0 1 (by decide) (by decide) (by decide)
  rw [marginal_first_two_steps_have_nonzero_cross_moment] at crossZero
  nlinarith [Real.sq_sqrt (show (0 : Real) <= 2 by norm_num), Real.sqrt_nonneg 2]

/-- The same unit Gaussian displacement observed from different fixed
laboratory origins. These are position readouts, not new stochastic laws. -/
def laboratoryPosition (origin : Real) : Observation Real 1 where
  law := gaussianReal 0 1
  displacement := fun value _axis => origin + value

def relativeToInitialPosition (origin : Real) : Observation Real 1 where
  law := (laboratoryPosition origin).law
  displacement := fun value axis => (laboratoryPosition origin).displacement value axis - origin

theorem subtracting_individual_origins_gives_the_same_observation (origin : Real) :
    relativeToInitialPosition origin = laboratoryPosition 0 := by
  unfold relativeToInitialPosition laboratoryPosition
  congr 1
  funext value axis
  ring

theorem laboratory_observation_is_physical (origin : Real) : (laboratoryPosition origin).PhysicalAt := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1)), ?_⟩
  intro _axis
  change MemLp (fun value : Real => origin + value) 2 (gaussianReal 0 1)
  exact (memLp_const origin).add (memLp_id_gaussianReal 2)

theorem laboratory_observation_has_actual_mean (origin : Real) :
    (laboratoryPosition origin).meanVector = fun _axis => origin := by
  funext axis
  change (∫ value : Real, origin + value ∂gaussianReal 0 1) = origin
  have integrableId : Integrable (fun value : Real => value) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  rw [integral_add (integrable_const origin) integrableId, integral_const, integral_id_gaussianReal]
  simp

theorem laboratory_observation_has_actual_second_moment (origin : Real) :
    (laboratoryPosition origin).meanSquare = origin ^ 2 + 1 := by
  have squareMemLp : MemLp (fun value : Real => value) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have integrableId := squareMemLp.integrable (by norm_num)
  simp only [Observation.meanSquare, laboratoryPosition, squaredLength, Fin.sum_univ_one]
  calc
    _ = ∫ value : Real, (origin ^ 2 + (2 * origin) * value) + value ^ 2 ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      exact ae_of_all _ fun value => by ring
    _ = (∫ value : Real, origin ^ 2 + (2 * origin) * value ∂gaussianReal 0 1) +
        ∫ value : Real, value ^ 2 ∂gaussianReal 0 1 := by
      simpa only [Pi.add_apply] using integral_add
        ((integrable_const (origin ^ 2)).add (integrableId.const_mul (2 * origin))) squareMemLp.integrable_sq
    _ = origin ^ 2 + 1 := by
      rw [integral_add (integrable_const (origin ^ 2)) (integrableId.const_mul (2 * origin)),
        integral_const, integral_const_mul, integral_id_gaussianReal, standard_gaussian_second_moment]
      simp

theorem relative_observation_has_unit_dispersion (origin : Real) :
    (relativeToInitialPosition origin).PositiveDispersionAt /\
      (relativeToInitialPosition origin).centeredMeanSquare = 1 := by
  rw [subtracting_individual_origins_gives_the_same_observation]
  have centered : (laboratoryPosition 0).meanVector = 0 := laboratory_observation_has_actual_mean 0
  have central : (laboratoryPosition 0).centeredMeanSquare = 1 := by
    rw [Observation.zero_mean_identifies_raw_and_centered_second_moments _ centered,
      laboratory_observation_has_actual_second_moment]
    norm_num
  exact ⟨⟨laboratory_observation_is_physical 0, by rw [central]; norm_num⟩, central⟩

theorem distinct_laboratory_origins_preserve_relative_displacement_statistics :
    relativeToInitialPosition 3 = relativeToInitialPosition 7 /\
      (laboratoryPosition 3).meanSquare = 10 /\ (laboratoryPosition 7).meanSquare = 50 /\
      (relativeToInitialPosition 3).PositiveDispersionAt /\
      (relativeToInitialPosition 3).centeredMeanSquare = 1 := by
  refine ⟨?_, ?_, ?_, relative_observation_has_unit_dispersion 3⟩
  · rw [subtracting_individual_origins_gives_the_same_observation,
      subtracting_individual_origins_gives_the_same_observation]
  · rw [laboratory_observation_has_actual_second_moment]
    norm_num
  · rw [laboratory_observation_has_actual_second_moment]
    norm_num

/-- The empirical law gives equal weight to two recorded particles. It is
not the physical Gaussian ensemble that generates the pair of records. -/
def particleIndexLaw : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

instance particleIndexLaw_isProbabilityMeasure : IsProbabilityMeasure particleIndexLaw := by
  constructor
  norm_num [particleIndexLaw, Measure.add_apply, Measure.smul_apply]
  exact ENNReal.inv_two_add_inv_two

def empiricalObservation (record : Real × Real) : Observation Bool 1 where
  law := particleIndexLaw
  displacement := fun particle _axis => if particle then record.2 else record.1

theorem finite_empirical_observation_is_physical (record : Real × Real) :
    (empiricalObservation record).PhysicalAt := by
  refine ⟨particleIndexLaw_isProbabilityMeasure, ?_⟩
  intro axis
  change MemLp (fun particle : Bool => if particle then record.2 else record.1) 2 particleIndexLaw
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (|record.1| + |record.2|)
  apply ae_of_all
  intro particle
  cases particle <;> simp only [Bool.false_eq_true, if_false, if_true, Real.norm_eq_abs]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem empirical_mean_square_is_the_finite_record_average (record : Real × Real) :
    (empiricalObservation record).meanSquare = (record.1 ^ 2 + record.2 ^ 2) / 2 := by
  have atomIntegrable (particle : Bool) :
      Integrable (fun selected : Bool => (if selected then record.2 else record.1) ^ 2)
        ((1 / 2 : ENNReal) • Measure.dirac particle) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  simp only [Observation.meanSquare, empiricalObservation, squaredLength, Fin.sum_univ_one, particleIndexLaw]
  rw [integral_add_measure (atomIntegrable false) (atomIntegrable true),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num
  ring

theorem empirical_rms_uses_the_realized_finite_mean (record : Real × Real) :
    (empiricalObservation record).rms ^ 2 = (record.1 ^ 2 + record.2 ^ 2) / 2 := by
  rw [Observation.rms_squared_is_mean_square, empirical_mean_square_is_the_finite_record_average]

theorem gaussian_ensemble_mean_of_empirical_square_is_one :
    (∫ record, (empiricalObservation record).meanSquare ∂jointLaw) = 1 := by
  have first : Integrable (fun record : Real × Real => record.1 ^ 2) jointLaw :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_fst (gaussianReal 0 1)).integrable_sq
  have second : Integrable (fun record : Real × Real => record.2 ^ 2) jointLaw :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_snd (gaussianReal 0 1)).integrable_sq
  simp_rw [empirical_mean_square_is_the_finite_record_average]
  rw [integral_div, integral_add first second]
  unfold jointLaw
  rw [integral_fun_fst (fun value : Real => value ^ 2), integral_fun_snd (fun value : Real => value ^ 2)]
  norm_num [probReal_univ, standard_gaussian_second_moment]

def lowRecordRegion : Set (Real × Real) := Set.Ioo 0 (1 / 2 : Real) ×ˢ Set.Ioo 0 (1 / 2 : Real)

theorem low_gaussian_records_have_positive_probability : 0 < jointLaw lowRecordRegion := by
  have positive : 0 < gaussianReal 0 1 (Set.Ioo 0 (1 / 2 : Real)) := by
    apply pos_iff_ne_zero.mpr
    intro zero
    have volumeZero := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) zero
    norm_num [Real.volume_Ioo] at volumeZero
  rw [jointLaw, lowRecordRegion, Measure.prod_prod]
  exact ENNReal.mul_pos_iff.mpr ⟨positive, positive⟩

def inverseRecordEstimate (record : Real × Real) : Real := (empiricalObservation record).meanSquare⁻¹

theorem low_records_overestimate_the_inverse_ensemble_moment
    (record : Real × Real) (low : record ∈ lowRecordRegion) :
    0 < (empiricalObservation record).rms ^ 2 /\
      (empiricalObservation record).rms ^ 2 < 1 / 4 /\ 4 < inverseRecordEstimate record := by
  have firstPositive : 0 < record.1 := low.1.1
  have firstSmall : record.1 < 1 / 2 := low.1.2
  have secondPositive : 0 < record.2 := low.2.1
  have secondSmall : record.2 < 1 / 2 := low.2.2
  have firstSquare : record.1 ^ 2 < 1 / 4 := by
    nlinarith [mul_pos firstPositive (sub_pos.mpr firstSmall)]
  have secondSquare : record.2 ^ 2 < 1 / 4 := by
    nlinarith [mul_pos secondPositive (sub_pos.mpr secondSmall)]
  have meanPositive : 0 < (record.1 ^ 2 + record.2 ^ 2) / 2 := by positivity
  rw [empirical_rms_uses_the_realized_finite_mean]
  refine ⟨meanPositive, by linarith, ?_⟩
  rw [inverseRecordEstimate, empirical_mean_square_is_the_finite_record_average, ← one_div]
  apply (lt_div_iff₀ meanPositive).mpr
  linarith

theorem noiseless_finite_records_do_not_exactly_recover_the_ensemble_target :
    ((∫ record, (empiricalObservation record).meanSquare ∂jointLaw) = 1 /\
      0 < jointLaw lowRecordRegion /\
      ∀ record, (empiricalObservation record).PhysicalAt /\
        (empiricalObservation record).rms ^ 2 = (record.1 ^ 2 + record.2 ^ 2) / 2) /\
      ¬(∀ᵐ record ∂jointLaw, inverseRecordEstimate record = 1) := by
  refine ⟨⟨gaussian_ensemble_mean_of_empirical_square_is_one,
    low_gaussian_records_have_positive_probability, fun record =>
      ⟨finite_empirical_observation_is_physical record, empirical_rms_uses_the_realized_finite_mean record⟩⟩, ?_⟩
  intro exactRecovery
  have zeroBad := ae_iff.mp exactRecovery
  have contains : lowRecordRegion ⊆ {record | inverseRecordEstimate record ≠ 1} := by
    intro record low same
    have excessive := (low_records_overestimate_the_inverse_ensemble_moment record low).2.2
    rw [same] at excessive
    norm_num at excessive
  have bound := measure_mono (μ := jointLaw) contains
  rw [zeroBad] at bound
  exact (not_le_of_gt low_gaussian_records_have_positive_probability) bound

end PhysicsLogicConsumer.BrownianMotion
