import PhysicsLogic.Framework.FiniteBarrierMetastableDecay
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic

/-!
# Independent Decay-Time Record Tests

Two hypothetical radioactive components have rates 1 and 3 and equal initial
weights. Their tagged lifetime laws are constructed here, not imported from
a paper or production countermodel. The tests concern the probability logic
of homogeneous decay and survivor selection, not a nuclear tunneling model
or measured isotope data. The original motivations are Gamow 1928 pp. 208-209
and Gurney-Condon 1928 p. 439; neither paper is credited with this mixture test.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.RadioactiveDecay

open PhysicsLogic.Framework MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IsotopeMixture

abbrev Record := Bool × Real

def componentRate (fast : Bool) : Real := if fast then 3 else 1

def taggedTime (fast : Bool) (time : Real) : Record := (fast, time)

noncomputable def componentLaw (fast : Bool) : Measure Record :=
  (expMeasure (componentRate fast)).map (taggedTime fast)

noncomputable def componentRecords (fast : Bool) : DecayTimeRecordLaw Record where
  law := componentLaw fast
  decayTime := Prod.snd

noncomputable def mixedLaw : Measure Record :=
  (1 / 2 : NNReal) • componentLaw false + (1 / 2 : NNReal) • componentLaw true

noncomputable def mixedRecords : DecayTimeRecordLaw Record where
  law := mixedLaw
  decayTime := Prod.snd

theorem component_rate_is_positive (fast : Bool) : 0 < componentRate fast := by
  cases fast <;> norm_num [componentRate]

theorem tagged_time_is_measurable (fast : Bool) : Measurable (taggedTime fast) :=
  measurable_const.prodMk measurable_id

theorem component_is_a_probability_law (fast : Bool) : IsProbabilityMeasure (componentLaw fast) := by
  letI := isProbabilityMeasure_expMeasure (component_rate_is_positive fast)
  exact Measure.isProbabilityMeasure_map (tagged_time_is_measurable fast).aemeasurable

theorem component_has_the_actual_exponential_tail (fast : Bool) (time : Real)
    (nonnegative : 0 ≤ time) :
    (componentRecords fast).survivalProbabilityAt time = Real.exp (-(componentRate fast * time)) := by
  change ((expMeasure (componentRate fast)).map (taggedTime fast)).real
    {record : Record | time < record.2} = _
  rw [map_measureReal_apply (tagged_time_is_measurable fast)
    (measurableSet_lt measurable_const measurable_snd)]
  change (expMeasure (componentRate fast)).real (Set.Ioi time) = _
  exact DecayTimeRecordLaw.exponential_survival_probability
    (componentRate fast) time (component_rate_is_positive fast) nonnegative

theorem component_records_are_normalized (fast : Bool) :
    (componentRecords fast).NormalizedPositiveTimeLawAt := by
  refine ⟨component_is_a_probability_law fast, measurable_snd, ?_⟩
  simpa using component_has_the_actual_exponential_tail fast 0 (by norm_num)

theorem each_component_has_actual_memoryless_decay_records
    (fast : Bool) (age elapsed : Real) (nonnegativeAge : 0 ≤ age) (positiveElapsed : 0 < elapsed) :
    (componentRecords fast).NonvacuousExponentialDecayTimeAt (componentRate fast) age elapsed :=
  (componentRecords fast).actual_exponential_records_exhibit_nonvacuous_future_decay
    (componentRate fast) age elapsed (component_records_are_normalized fast)
    ⟨component_rate_is_positive fast, component_has_the_actual_exponential_tail fast⟩
    nonnegativeAge positiveElapsed

theorem the_library_exhibits_both_actual_record_events
    (fast : Bool) (age elapsed : Real) (nonnegativeAge : 0 ≤ age) (positiveElapsed : 0 < elapsed) :
    ((componentRecords fast).jointSurvivalEvent age elapsed).Nonempty ∧
      ((componentRecords fast).escapeEvent age elapsed).Nonempty :=
  (componentRecords fast).nonvacuous_decay_has_actual_surviving_and_decaying_records
    (componentRate fast) age elapsed
    (each_component_has_actual_memoryless_decay_records fast age elapsed nonnegativeAge positiveElapsed)

theorem mixture_is_a_probability_law : IsProbabilityMeasure mixedLaw := by
  letI := component_is_a_probability_law false
  letI := component_is_a_probability_law true
  constructor
  norm_num [mixedLaw, Measure.add_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.inv_two_add_inv_two

theorem mixture_has_the_actual_two_rate_survival (time : Real) (nonnegative : 0 ≤ time) :
    mixedRecords.survivalProbabilityAt time =
      (1 / 2 : Real) * Real.exp (-time) + (1 / 2 : Real) * Real.exp (-(3 * time)) := by
  letI := component_is_a_probability_law false
  letI := component_is_a_probability_law true
  change mixedLaw.real {record : Record | time < record.2} = _
  rw [mixedLaw, measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  change ((1 / 2 : NNReal) : Real) * (componentRecords false).survivalProbabilityAt time +
    ((1 / 2 : NNReal) : Real) * (componentRecords true).survivalProbabilityAt time = _
  rw [component_has_the_actual_exponential_tail false time nonnegative,
    component_has_the_actual_exponential_tail true time nonnegative]
  norm_num [componentRate]

theorem mixture_records_are_normalized : mixedRecords.NormalizedPositiveTimeLawAt := by
  refine ⟨mixture_is_a_probability_law, measurable_snd, ?_⟩
  rw [mixture_has_the_actual_two_rate_survival 0 (by norm_num)]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  norm_num

noncomputable def observationClock : Real := Real.log 2

theorem observation_clock_is_positive : 0 < observationClock :=
  Real.log_pos (by norm_num)

theorem exponential_at_clock_multiple (multiple : Nat) :
    Real.exp (-((multiple : Real) * observationClock)) = (1 / 2 : Real) ^ multiple := by
  rw [← mul_neg, Real.exp_nat_mul, observationClock, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem mixed_survival_at_one_clock : mixedRecords.survivalProbabilityAt observationClock = 5 / 16 := by
  rw [mixture_has_the_actual_two_rate_survival observationClock observation_clock_is_positive.le]
  have first := exponential_at_clock_multiple 1
  have third := exponential_at_clock_multiple 3
  norm_num at first third
  rw [first, third]
  norm_num

theorem mixed_survival_at_two_clocks : mixedRecords.survivalProbabilityAt (observationClock + observationClock) =
    17 / 128 := by
  rw [mixture_has_the_actual_two_rate_survival _ (add_nonneg observation_clock_is_positive.le observation_clock_is_positive.le)]
  have second : Real.exp (-(observationClock + observationClock)) = (1 / 2 : Real) ^ 2 := by
    calc
      _ = Real.exp (-((2 : Real) * observationClock)) := congrArg Real.exp (by ring)
      _ = _ := exponential_at_clock_multiple 2
  have sixth : Real.exp (-(3 * (observationClock + observationClock))) = (1 / 2 : Real) ^ 6 := by
    calc
      _ = Real.exp (-((6 : Real) * observationClock)) := congrArg Real.exp (by ring)
      _ = _ := exponential_at_clock_multiple 6
  rw [second, sixth]
  norm_num

theorem the_library_conditions_the_actual_mixed_population :
    mixedRecords.conditionalSurvivalProbabilityAt observationClock observationClock = 17 / 40 := by
  rw [mixedRecords.conditional_survival_is_the_actual_tail_ratio
    observationClock observationClock observation_clock_is_positive.le,
    mixed_survival_at_two_clocks, mixed_survival_at_one_clock]
  norm_num

theorem older_survivors_do_not_have_the_initial_future_probability :
    mixedRecords.NormalizedPositiveTimeLawAt ∧
      mixedRecords.survivalProbabilityAt observationClock <
        mixedRecords.conditionalSurvivalProbabilityAt observationClock observationClock := by
  refine ⟨mixture_records_are_normalized, ?_⟩
  rw [mixed_survival_at_one_clock, the_library_conditions_the_actual_mixed_population]
  norm_num

theorem the_library_rejects_every_constant_rate_for_the_mixture :
    ∀ rate, ¬mixedRecords.PositiveExponentialTailAt rate := by
  intro rate tail
  have decay := mixedRecords.positive_exponential_tail_realizes_actual_conditioning
    rate mixture_records_are_normalized tail
  have memory := ((mixedRecords.toSurvivalReadout rate).exponential_survival_and_conditional_consistency_imply_memorylessness decay).1
      observationClock observationClock observation_clock_is_positive.le observation_clock_is_positive.le
  have initial := tail.2 observationClock observation_clock_is_positive.le
  change mixedRecords.conditionalSurvivalProbabilityAt observationClock observationClock =
    Real.exp (-(rate * observationClock)) at memory
  rw [the_library_conditions_the_actual_mixed_population] at memory
  rw [mixed_survival_at_one_clock] at initial
  linarith

def slowSurvivors (age : Real) : Set Record :=
  Prod.fst ⁻¹' {false} ∩ {record | age < record.2}

theorem slow_survivors_are_measurable (age : Real) : MeasurableSet (slowSurvivors age) :=
  ((measurableSet_singleton false).preimage measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem actual_slow_survivor_mass (age : Real) (nonnegative : 0 ≤ age) :
    mixedLaw.real (slowSurvivors age) = (1 / 2 : Real) * Real.exp (-age) := by
  letI := component_is_a_probability_law false
  letI := component_is_a_probability_law true
  have lower : taggedTime false ⁻¹' slowSurvivors age = Set.Ioi age := by
    ext time
    simp [taggedTime, slowSurvivors]
  have higher : taggedTime true ⁻¹' slowSurvivors age = ∅ := by
    ext time
    simp [taggedTime, slowSurvivors]
  rw [mixedLaw, measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  unfold componentLaw
  rw [map_measureReal_apply (tagged_time_is_measurable false) (slow_survivors_are_measurable age),
    map_measureReal_apply (tagged_time_is_measurable true) (slow_survivors_are_measurable age),
    lower, higher, measureReal_empty]
  have tail : (expMeasure (componentRate false)).real (Set.Ioi age) =
      Real.exp (-(componentRate false * age)) :=
    DecayTimeRecordLaw.exponential_survival_probability
      (componentRate false) age (component_rate_is_positive false) nonnegative
  rw [tail]
  norm_num [componentRate]

noncomputable def slowFractionAmongSurvivors (age : Real) : Real :=
  mixedLaw.real (slowSurvivors age) / mixedRecords.survivalProbabilityAt age

theorem survivor_selection_enriches_the_slow_component :
    slowFractionAmongSurvivors 0 = 1 / 2 ∧
      slowFractionAmongSurvivors observationClock = 4 / 5 := by
  have atClock := exponential_at_clock_multiple 1
  norm_num at atClock
  constructor
  · rw [slowFractionAmongSurvivors, actual_slow_survivor_mass 0 (by norm_num),
      mixture_records_are_normalized.2.2]
    simp only [neg_zero, Real.exp_zero, mul_one, div_one]
  · rw [slowFractionAmongSurvivors, actual_slow_survivor_mass _ observation_clock_is_positive.le,
      mixed_survival_at_one_clock, atClock]
    norm_num

theorem the_library_distinguishes_elapsed_escape_from_the_survival_drop :
    mixedRecords.law.real (mixedRecords.escapeEvent observationClock observationClock) = 23 / 128 ∧
      mixedRecords.conditionalEscapeProbabilityAt observationClock observationClock = 23 / 40 := by
  have escaped : mixedRecords.law.real (mixedRecords.escapeEvent observationClock observationClock) = 23 / 128 := by
    rw [mixedRecords.escape_probability_is_the_actual_survival_drop mixture_records_are_normalized
      observationClock observationClock observation_clock_is_positive.le,
      mixed_survival_at_one_clock, mixed_survival_at_two_clocks]
    norm_num
  refine ⟨escaped, ?_⟩
  rw [DecayTimeRecordLaw.conditionalEscapeProbabilityAt, escaped, mixed_survival_at_one_clock]
  norm_num

theorem the_library_normalizes_both_actual_conditional_outcomes :
    mixedRecords.conditionalSurvivalProbabilityAt observationClock observationClock +
      mixedRecords.conditionalEscapeProbabilityAt observationClock observationClock = 1 := by
  apply mixedRecords.actual_conditioned_outcomes_are_normalized mixture_records_are_normalized
  rw [mixed_survival_at_one_clock]
  norm_num

theorem the_library_assigns_no_escape_to_zero_elapsed_time :
    mixedRecords.escapeEvent observationClock 0 = ∅ ∧
      mixedRecords.conditionalEscapeProbabilityAt observationClock 0 = 0 :=
  mixedRecords.zero_elapsed_has_no_escape_event observationClock

end IsotopeMixture

namespace CoherentRevival

noncomputable def firstAmplitude (time : Real) : Complex :=
  ((3 / 5 : Real) * Real.cos (2 * time) : Real)

noncomputable def secondAmplitude (time : Real) : Complex :=
  -Complex.I * ((3 / 5 : Real) * Real.sin (2 * time) : Real)

noncomputable def thirdAmplitude (_time : Real) : Complex := (4 / 5 : Real)

/-- Occupation of the first and third levels; the middle level is outside
the selected subspace. The third level is uncoupled, not an extra decay path. -/
noncomputable def interiorOccupation (time : Real) : Real :=
  ‖firstAmplitude time‖ ^ 2 + ‖thirdAmplitude time‖ ^ 2

theorem the_actual_three_level_amplitudes_solve_the_coupled_equations (time : Real) :
    HasDerivAt firstAmplitude (-2 * Complex.I * secondAmplitude time) time ∧
      HasDerivAt secondAmplitude (-2 * Complex.I * firstAmplitude time) time ∧
      HasDerivAt thirdAmplitude 0 time := by
  have cosine : HasDerivAt (fun t : Real => Real.cos (2 * t)) (-Real.sin (2 * time) * 2) time := by
    simpa using ((hasDerivAt_id time).const_mul 2).cos
  have sine : HasDerivAt (fun t : Real => Real.sin (2 * t)) (Real.cos (2 * time) * 2) time := by
    simpa using ((hasDerivAt_id time).const_mul 2).sin
  refine ⟨?_, ?_, hasDerivAt_const time _⟩
  · convert (cosine.const_mul (3 / 5)).ofReal_comp using 1
    unfold secondAmplitude
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    calc
      _ = (2 * (Complex.I * Complex.I)) * ((3 / 5 : Complex) * (Real.sin (2 * time) : Complex)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  · convert (sine.const_mul (3 / 5)).ofReal_comp.const_mul (-Complex.I) using 1
    unfold firstAmplitude
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring

theorem the_actual_three_level_state_stays_normalized (time : Real) :
    ‖firstAmplitude time‖ ^ 2 + ‖secondAmplitude time‖ ^ 2 + ‖thirdAmplitude time‖ ^ 2 = 1 := by
  unfold firstAmplitude secondAmplitude thirdAmplitude
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ = (9 / 25 : Real) * (Real.cos (2 * time) ^ 2 + Real.sin (2 * time) ^ 2) + 16 / 25 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; norm_num

theorem interior_occupation_is_the_actual_two_level_projection (time : Real) :
    interiorOccupation time = (9 / 25 : Real) * Real.cos (2 * time) ^ 2 + 16 / 25 := by
  unfold interiorOccupation firstAmplitude thirdAmplitude
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem the_projected_occupation_has_a_nontrivial_revival :
    interiorOccupation 0 = 1 ∧
      interiorOccupation (Real.pi / 4) = 16 / 25 ∧
      interiorOccupation (Real.pi / 2) = 1 := by
  constructor
  · rw [interior_occupation_is_the_actual_two_level_projection]
    simp only [mul_zero, Real.cos_zero, one_pow, mul_one]
    norm_num
  constructor
  · rw [interior_occupation_is_the_actual_two_level_projection,
      show (2 : Real) * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num
  · rw [interior_occupation_is_the_actual_two_level_projection,
      show (2 : Real) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    norm_num

theorem the_library_rejects_a_lifetime_interpretation_of_coherent_occupation
    {Record : Type*} [MeasurableSpace Record] (records : DecayTimeRecordLaw Record)
    (normalized : records.NormalizedPositiveTimeLawAt) :
    (∀ time, ‖firstAmplitude time‖ ^ 2 + ‖secondAmplitude time‖ ^ 2 + ‖thirdAmplitude time‖ ^ 2 = 1 ∧
      HasDerivAt firstAmplitude (-2 * Complex.I * secondAmplitude time) time ∧
      HasDerivAt secondAmplitude (-2 * Complex.I * firstAmplitude time) time ∧
      HasDerivAt thirdAmplitude 0 time) ∧
      ¬records.RepresentsSurvivalAt interiorOccupation := by
  refine ⟨fun time => ⟨the_actual_three_level_state_stays_normalized time,
    the_actual_three_level_amplitudes_solve_the_coupled_equations time⟩, ?_⟩
  intro represents
  have ordered : Real.pi / 4 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have monotone := records.survival_probability_is_antitone normalized ordered
  rw [represents (Real.pi / 2) (by positivity), represents (Real.pi / 4) (by positivity),
    the_projected_occupation_has_a_nontrivial_revival.2.1,
    the_projected_occupation_has_a_nontrivial_revival.2.2] at monotone
  norm_num at monotone

end CoherentRevival

end PhysicsLogicConsumer.RadioactiveDecay
