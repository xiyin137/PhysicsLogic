import PhysicsLogic.Paradigm.FluctuationsAndArrow
import PhysicsLogic.Framework.NonequilibriumWorkIdentity
import PhysicsLogic.Papers.Jarzynski1997.LiouvilleTransport
import PhysicsLogic.Papers.Jarzynski1997.HamiltonianWork
import PhysicsLogic.Papers.Jarzynski1997.SystemReservoirWork
import PhysicsLogic.Philosophy.ProbabilityRoles
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Jarzynski's 1997 Nonequilibrium Equality

This file formalizes the logical content of the original author submission.
Phase-space averages are actual measure integrals. Normalized initial
densities and finite-time, invertible Liouville realizations give the final
ensemble by pushforward; Lean derives its density integral and the work
cancellation. Hamiltonian flow existence, partition evaluations, thermostat
calculations, and the cumulant expansion remain explicit inputs. Lean checks
their consequences for free-energy extraction, protocol independence,
equilibrium limits, the mean-work inequality, and practical scope.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Jarzynski1997

universe uConfiguration uProtocol uRealization

section FiniteSampling

open MeasureTheory ProbabilityTheory PhysicsLogic.Framework
open scoped BigOperators ENNReal

universe u

/-- A repeated-trial law and declared accuracy, confidence, and resource budget.
The original manuscript pp. 7 and 9 distinguish these from the exact ensemble identity. -/
structure FiniteWorkSamplingPlan {Realization : Type u}
    (ensemble : ClassicalWorkEnsemble Realization) where
  sampleLaw : (count : Nat) ->
    letI := ensemble.measurableSpace
    Measure (Fin count -> Realization)
  maxAffordableSamples : Nat
  relativeTolerance : Real
  failureAllowance : Real
  rareEvent : Set Realization
  rarityCap : Real
  dominanceShare : Real
  lowWorkCutoff : Real
  lowWorkDeviationFactor : Real
  largeFluctuationFactor : Real

namespace FiniteWorkSamplingPlan

variable {Realization : Type u} {ensemble : ClassicalWorkEnsemble Realization}

def exponentialMean (beta : Real) (work : Realization -> Real)
    {count : Nat} (sample : Fin count -> Realization) : Real :=
  (∑ index, Real.exp (-beta * work (sample index))) / count

def freeEnergyEstimate (beta : Real) (work : Realization -> Real)
    {count : Nat} (sample : Fin count -> Realization) : Real :=
  -(beta⁻¹) * Real.log (exponentialMean beta work sample)

def referenceMean (beta : Real) (work : Realization -> Real) : Real :=
  ensemble.expectation (fun realization => Real.exp (-beta * work realization))

def failureProbability (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) (count : Nat) (tolerance : Real) : ℝ≥0∞ :=
  letI := ensemble.measurableSpace
  plan.sampleLaw count {sample | tolerance * referenceMean (ensemble := ensemble) beta work <
    |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work|}

def IndependentRepetitions (plan : FiniteWorkSamplingPlan ensemble) : Prop :=
  letI := ensemble.measurableSpace
  ∀ count, plan.sampleLaw count = Measure.pi (fun _ : Fin count => ensemble.measure)

def SamplingDomain (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) : Prop :=
  letI := ensemble.measurableSpace
  0 < beta ∧ ensemble.ExponentialWorkDomainAt beta work ∧ Measurable work ∧
    (∀ count, IsProbabilityMeasure (plan.sampleLaw count)) ∧
    0 < plan.maxAffordableSamples ∧ 0 < plan.relativeTolerance ∧ plan.relativeTolerance < 1 ∧
      0 < plan.failureAllowance ∧ plan.failureAllowance < 1

def RareLowWorkDominance (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) : Prop :=
  letI := ensemble.measurableSpace
  MemLp work 2 ensemble.measure ∧ MeasurableSet plan.rareEvent ∧
    0 < plan.rarityCap ∧ plan.rarityCap < 1 / 2 ∧
    1 / 2 < plan.dominanceShare ∧ plan.dominanceShare < 1 ∧
    0 < ensemble.measure plan.rareEvent ∧
    ensemble.measure plan.rareEvent ≤ ENNReal.ofReal plan.rarityCap ∧
    1 < plan.lowWorkDeviationFactor ∧
    plan.lowWorkCutoff ≤ ensemble.expectation work -
      plan.lowWorkDeviationFactor * Real.sqrt (variance work ensemble.measure) ∧
    (∀ realization ∈ plan.rareEvent, work realization ≤ plan.lowWorkCutoff) ∧
    plan.dominanceShare * referenceMean (ensemble := ensemble) beta work ≤
      ∫ realization in plan.rareEvent, Real.exp (-beta * work realization) ∂ensemble.measure

def LargeWorkFluctuations (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) : Prop :=
  letI := ensemble.measurableSpace
  MemLp work 2 ensemble.measure ∧ 1 < plan.largeFluctuationFactor ∧
    plan.largeFluctuationFactor ^ 2 < beta ^ 2 * variance work ensemble.measure

def ReliableAtCount (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) (count : Nat) : Prop :=
  0 < count ∧ plan.failureProbability beta work count plan.relativeTolerance ≤
    ENNReal.ofReal plan.failureAllowance

def BudgetFailureBounds (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) : Prop :=
  ∀ count, 0 < count -> count ≤ plan.maxAffordableSamples ->
    ENNReal.ofReal plan.failureAllowance <
      plan.failureProbability beta work count plan.relativeTolerance

def NoAffordableReliableCount (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) : Prop :=
  0 < plan.maxAffordableSamples ∧
    ∀ count, 0 < count -> count ≤ plan.maxAffordableSamples ->
      ¬plan.ReliableAtCount beta work count

def missedRareEvent (plan : FiniteWorkSamplingPlan ensemble) (count : Nat) :
    Set (Fin count -> Realization) :=
  {sample | ∀ index, sample index ∉ plan.rareEvent}

def ExponentialMeanConsistent (plan : FiniteWorkSamplingPlan ensemble)
    (beta : Real) (work : Realization -> Real) : Prop :=
  letI := ensemble.measurableSpace
  ∀ tolerance : Real, 0 < tolerance -> ∀ allowance : Real, 0 < allowance ->
    ∃ firstCount : Nat, 0 < firstCount ∧ ∀ count, firstCount ≤ count ->
      plan.sampleLaw count {sample | tolerance <
        |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work|} ≤
          ENNReal.ofReal allowance

def FreeEnergyConsistent (plan : FiniteWorkSamplingPlan ensemble)
    (beta freeEnergy : Real) (work : Realization -> Real) : Prop :=
  letI := ensemble.measurableSpace
  ∀ tolerance : Real, 0 < tolerance -> ∀ allowance : Real, 0 < allowance ->
    ∃ firstCount : Nat, 0 < firstCount ∧ ∀ count, firstCount ≤ count ->
      plan.sampleLaw count {sample | tolerance <
        |freeEnergyEstimate beta work sample - freeEnergy|} ≤ ENNReal.ofReal allowance

theorem a_nonempty_sample_has_a_strictly_positive_exponential_mean
    (beta : Real) (work : Realization -> Real) {count : Nat}
    (positive : 0 < count) (sample : Fin count -> Realization) :
    0 < exponentialMean beta work sample := by
  apply div_pos _ (Nat.cast_pos.mpr positive)
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, positive⟩, Finset.mem_univ _⟩

theorem budget_failure_bounds_exclude_only_affordable_reliable_counts
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (positiveBudget : 0 < plan.maxAffordableSamples)
    (bounds : plan.BudgetFailureBounds beta work) :
    plan.NoAffordableReliableCount beta work := by
  refine ⟨positiveBudget, ?_⟩
  intro count positive affordable reliable
  exact (not_lt_of_ge reliable.2) (bounds count positive affordable)

theorem independent_repetitions_have_normalized_sample_laws
    (plan : FiniteWorkSamplingPlan ensemble) (normalized : ensemble.NormalizedAt)
    (independent : plan.IndependentRepetitions) (count : Nat) :
    letI := ensemble.measurableSpace
    IsProbabilityMeasure (plan.sampleLaw count) := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  rw [independent count]
  infer_instance

theorem independent_repetitions_compute_the_probability_of_missing_the_rare_event
    (plan : FiniteWorkSamplingPlan ensemble) (normalized : ensemble.NormalizedAt)
    (independent : plan.IndependentRepetitions) (count : Nat) :
    letI := ensemble.measurableSpace
    plan.sampleLaw count (plan.missedRareEvent count) = (ensemble.measure plan.rareEventᶜ) ^ count := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  have event : plan.missedRareEvent count = Set.pi Set.univ (fun _ : Fin count => plan.rareEventᶜ) := by
    ext sample
    simp [missedRareEvent]
  rw [independent count, event, Measure.pi_pi]
  simp

theorem missing_all_low_work_events_can_force_the_actual_estimator_to_fail
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (cap : Real) (below : cap < (1 - plan.relativeTolerance) * referenceMean (ensemble := ensemble) beta work)
    (bounded : ∀ realization, realization ∉ plan.rareEvent -> Real.exp (-beta * work realization) ≤ cap)
    {count : Nat} (positive : 0 < count) {sample : Fin count -> Realization}
    (missed : sample ∈ plan.missedRareEvent count) :
    plan.relativeTolerance * referenceMean (ensemble := ensemble) beta work <
      |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work| := by
  have sumBound : (∑ index, Real.exp (-beta * work (sample index))) ≤ (count : Real) * cap := by
    calc
      _ ≤ ∑ _index : Fin count, cap := Finset.sum_le_sum fun index _ => bounded _ (missed index)
      _ = _ := by simp
  have meanBound : exponentialMean beta work sample ≤ cap :=
    (div_le_iff₀ (Nat.cast_pos.mpr positive)).mpr (by simpa [mul_comm] using sumBound)
  have absolute := neg_le_abs (exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work)
  nlinarith

theorem missing_event_probability_is_a_lower_bound_on_estimator_failure
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (cap : Real) (below : cap < (1 - plan.relativeTolerance) * referenceMean (ensemble := ensemble) beta work)
    (bounded : ∀ realization, realization ∉ plan.rareEvent -> Real.exp (-beta * work realization) ≤ cap)
    (count : Nat) (positive : 0 < count) :
    letI := ensemble.measurableSpace
    plan.sampleLaw count (plan.missedRareEvent count) ≤
      plan.failureProbability beta work count plan.relativeTolerance := by
  letI := ensemble.measurableSpace
  apply measure_mono
  intro sample missed
  exact plan.missing_all_low_work_events_can_force_the_actual_estimator_to_fail
    beta work cap below bounded positive missed

theorem an_independent_missed_tail_bound_controls_every_affordable_count
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (normalized : ensemble.NormalizedAt) (independent : plan.IndependentRepetitions)
    (cap : Real) (below : cap < (1 - plan.relativeTolerance) * referenceMean (ensemble := ensemble) beta work)
    (bounded : ∀ realization, realization ∉ plan.rareEvent -> Real.exp (-beta * work realization) ≤ cap)
    (missedBudget : letI := ensemble.measurableSpace
      ENNReal.ofReal plan.failureAllowance <
        (ensemble.measure plan.rareEventᶜ) ^ plan.maxAffordableSamples) :
    plan.BudgetFailureBounds beta work := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  intro count positive affordable
  have probabilityBound : ensemble.measure plan.rareEventᶜ ≤ 1 := prob_le_one
  have powerBound := pow_le_pow_right_of_le_one' probabilityBound affordable
  apply lt_of_lt_of_le (missedBudget.trans_le powerBound)
  rw [← plan.independent_repetitions_compute_the_probability_of_missing_the_rare_event
    normalized independent count]
  exact plan.missing_event_probability_is_a_lower_bound_on_estimator_failure
    beta work cap below bounded count positive

theorem the_exact_positive_reference_has_the_correct_free_energy_readout
    (beta freeEnergy : Real) (work : Realization -> Real) (positiveBeta : 0 < beta)
    (identity : referenceMean (ensemble := ensemble) beta work = Real.exp (-beta * freeEnergy)) :
    -(beta⁻¹) * Real.log (referenceMean (ensemble := ensemble) beta work) = freeEnergy := by
  rw [identity, Real.log_exp]
  field_simp

theorem relative_exponential_accuracy_controls_the_free_energy_error
    (plan : FiniteWorkSamplingPlan ensemble) (beta freeEnergy : Real) (work : Realization -> Real)
    (positiveBeta : 0 < beta)
    (identity : referenceMean (ensemble := ensemble) beta work = Real.exp (-beta * freeEnergy))
    (positiveTolerance : 0 < plan.relativeTolerance) (smallTolerance : plan.relativeTolerance < 1)
    {count : Nat} (positiveCount : 0 < count) (sample : Fin count -> Realization)
    (accurate : |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work| ≤
      plan.relativeTolerance * referenceMean (ensemble := ensemble) beta work) :
    freeEnergy - Real.log (1 + plan.relativeTolerance) / beta ≤ freeEnergyEstimate beta work sample ∧
      freeEnergyEstimate beta work sample ≤ freeEnergy - Real.log (1 - plan.relativeTolerance) / beta := by
  have positiveMean : 0 < referenceMean (ensemble := ensemble) beta work := by
    rw [identity]
    exact Real.exp_pos _
  have positiveSample := a_nonempty_sample_has_a_strictly_positive_exponential_mean beta work positiveCount sample
  have lower : (1 - plan.relativeTolerance) * referenceMean (ensemble := ensemble) beta work ≤
      exponentialMean beta work sample := by
    have := (abs_le.mp accurate).1
    nlinarith
  have upper : exponentialMean beta work sample ≤
      (1 + plan.relativeTolerance) * referenceMean (ensemble := ensemble) beta work := by
    have := (abs_le.mp accurate).2
    nlinarith
  have lowerLog := Real.log_le_log (mul_pos (sub_pos.mpr smallTolerance) positiveMean) lower
  have upperLog := Real.log_le_log positiveSample upper
  rw [Real.log_mul (ne_of_gt (sub_pos.mpr smallTolerance)) (ne_of_gt positiveMean)] at lowerLog
  rw [Real.log_mul (by linarith : 1 + plan.relativeTolerance ≠ 0) (ne_of_gt positiveMean)] at upperLog
  have lowerScaled := mul_le_mul_of_nonneg_left lowerLog (le_of_lt (inv_pos.mpr positiveBeta))
  have upperScaled := mul_le_mul_of_nonneg_left upperLog (le_of_lt (inv_pos.mpr positiveBeta))
  have calibration := the_exact_positive_reference_has_the_correct_free_energy_readout
    beta freeEnergy work positiveBeta identity
  unfold freeEnergyEstimate
  simp only [div_eq_mul_inv]
  constructor <;> nlinarith

theorem consistency_of_the_exponential_mean_transfers_through_the_logarithm
    (plan : FiniteWorkSamplingPlan ensemble) (beta freeEnergy : Real) (work : Realization -> Real)
    (positiveBeta : 0 < beta)
    (identity : referenceMean (ensemble := ensemble) beta work = Real.exp (-beta * freeEnergy))
    (consistent : plan.ExponentialMeanConsistent beta work) :
    plan.FreeEnergyConsistent beta freeEnergy work := by
  letI := ensemble.measurableSpace
  have positiveMean : 0 < referenceMean (ensemble := ensemble) beta work := by
    rw [identity]
    exact Real.exp_pos _
  have calibration := the_exact_positive_reference_has_the_correct_free_energy_readout
    beta freeEnergy work positiveBeta identity
  have continuousReadout : ContinuousAt (fun average : Real => -(beta⁻¹) * Real.log average)
      (referenceMean (ensemble := ensemble) beta work) :=
    continuousAt_const.mul (Real.continuousAt_log (ne_of_gt positiveMean))
  intro tolerance positiveTolerance allowance positiveAllowance
  obtain ⟨radius, positiveRadius, near⟩ := Metric.continuousAt_iff.mp continuousReadout tolerance positiveTolerance
  obtain ⟨firstCount, positiveFirstCount, bounds⟩ :=
    consistent (radius / 2) (half_pos positiveRadius) allowance positiveAllowance
  refine ⟨firstCount, positiveFirstCount, ?_⟩
  intro count lateEnough
  apply le_trans (measure_mono ?_) (bounds count lateEnough)
  intro sample bad
  by_contra noMeanError
  change ¬radius / 2 < |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work| at noMeanError
  have closeMean := le_of_not_gt noMeanError
  have within : dist (exponentialMean beta work sample)
      (referenceMean (ensemble := ensemble) beta work) < radius := by
    rw [Real.dist_eq]
    linarith
  have closeReadout := near within
  rw [calibration, Real.dist_eq] at closeReadout
  exact (not_lt_of_ge (le_of_lt closeReadout)) bad

theorem a_normalized_integrable_work_ensemble_has_a_positive_exponential_reference
    (beta : Real) (work : Realization -> Real)
    (domain : ensemble.ExponentialWorkDomainAt beta work) :
    0 < referenceMean (ensemble := ensemble) beta work := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := domain.1
  exact integral_exp_pos domain.2

theorem independent_finite_exponential_means_are_square_integrable
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (normalized : ensemble.NormalizedAt) (independent : plan.IndependentRepetitions)
    (square : letI := ensemble.measurableSpace
      MemLp (fun realization => Real.exp (-beta * work realization)) 2 ensemble.measure)
    (count : Nat) :
    letI := ensemble.measurableSpace
    MemLp (fun sample : Fin count -> Realization => exponentialMean beta work sample) 2 (plan.sampleLaw count) := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  rw [independent count]
  have coordinate (index : Fin count) :=
    square.comp_measurePreserving (measurePreserving_eval (fun _ : Fin count => ensemble.measure) index)
  have sumSquare := memLp_finset_sum Finset.univ (fun index _ => coordinate index)
  simpa [exponentialMean, div_eq_mul_inv, mul_comm, Function.comp_def] using sumSquare.const_mul (count : Real)⁻¹

theorem independent_finite_exponential_means_are_unbiased
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (normalized : ensemble.NormalizedAt) (independent : plan.IndependentRepetitions)
    (integrable : ensemble.IntegrableAt (fun realization => Real.exp (-beta * work realization)))
    (count : Nat) (positive : 0 < count) :
    letI := ensemble.measurableSpace
    (∫ sample : Fin count -> Realization, exponentialMean beta work sample ∂plan.sampleLaw count) =
      referenceMean (ensemble := ensemble) beta work := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  rw [independent count]
  have coordinateIntegral (index : Fin count) : Integrable
      (fun sample : Fin count -> Realization => Real.exp (-beta * work (sample index)))
      (Measure.pi (fun _ : Fin count => ensemble.measure)) :=
    integrable_comp_eval (μ := fun _ : Fin count => ensemble.measure) (i := index) integrable
  have coordinateMean (index : Fin count) :
      (∫ sample : Fin count -> Realization, Real.exp (-beta * work (sample index))
        ∂Measure.pi (fun _ : Fin count => ensemble.measure)) =
      ensemble.expectation (fun realization => Real.exp (-beta * work realization)) :=
    integral_comp_eval (μ := fun _ : Fin count => ensemble.measure) (i := index) integrable.aestronglyMeasurable
  unfold exponentialMean
  rw [integral_div, integral_finset_sum Finset.univ (fun index _ => coordinateIntegral index)]
  simp only [coordinateMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold referenceMean
  field_simp

theorem independent_finite_exponential_means_retain_the_inverse_sample_count_variance
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (normalized : ensemble.NormalizedAt) (independent : plan.IndependentRepetitions)
    (square : letI := ensemble.measurableSpace
      MemLp (fun realization => Real.exp (-beta * work realization)) 2 ensemble.measure)
    (count : Nat) (positive : 0 < count) :
    letI := ensemble.measurableSpace
    variance (fun sample : Fin count -> Realization => exponentialMean beta work sample) (plan.sampleLaw count) =
      variance (fun realization => Real.exp (-beta * work realization)) ensemble.measure / count := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  rw [independent count]
  have coordinate (index : Fin count) :=
    square.comp_measurePreserving (measurePreserving_eval (fun _ : Fin count => ensemble.measure) index)
  have independentVariables : iIndepFun
      (fun index : Fin count => fun sample : Fin count -> Realization => Real.exp (-beta * work (sample index)))
      (Measure.pi (fun _ : Fin count => ensemble.measure)) := iIndepFun_pi fun _ => square.aemeasurable
  have sumVariance := IndepFun.variance_sum (s := Finset.univ)
    (fun index _ => coordinate index)
    (fun _ _ _ _ different => independentVariables.indepFun different)
  have functionSum : (∑ index : Fin count,
      (fun realization => Real.exp (-beta * work realization)) ∘ Function.eval index) =
      fun sample : Fin count -> Realization => ∑ index, Real.exp (-beta * work (sample index)) := by
    funext sample
    simp
  rw [functionSum] at sumVariance
  have formula : (fun sample : Fin count -> Realization => exponentialMean beta work sample) =
      fun sample => (count : Real)⁻¹ * (∑ index, Real.exp (-beta * work (sample index))) := by
    funext sample
    simp [exponentialMean, div_eq_mul_inv, mul_comm]
  rw [formula, variance_const_mul]
  have sumFormula : variance
      (fun sample : Fin count -> Realization => ∑ index, Real.exp (-beta * work (sample index)))
      (Measure.pi (fun _ : Fin count => ensemble.measure)) =
      ∑ index : Fin count, variance (fun sample : Fin count -> Realization => Real.exp (-beta * work (sample index)))
        (Measure.pi (fun _ : Fin count => ensemble.measure)) := by
    exact sumVariance
  rw [sumFormula]
  simp only [(measurePreserving_eval (fun _ : Fin count => ensemble.measure) _).variance_fun_comp square.aemeasurable,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rfl

theorem independent_finite_exponential_means_have_a_computed_chebyshev_bound
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (normalized : ensemble.NormalizedAt) (independent : plan.IndependentRepetitions)
    (square : letI := ensemble.measurableSpace
      MemLp (fun realization => Real.exp (-beta * work realization)) 2 ensemble.measure)
    (count : Nat) (positive : 0 < count) (tolerance : Real) (positiveTolerance : 0 < tolerance) :
    letI := ensemble.measurableSpace
    plan.sampleLaw count {sample | tolerance <
      |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work|} ≤
      ENNReal.ofReal (variance (fun realization => Real.exp (-beta * work realization)) ensemble.measure /
        (count * tolerance ^ 2)) := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  letI : IsProbabilityMeasure (plan.sampleLaw count) :=
    plan.independent_repetitions_have_normalized_sample_laws normalized independent count
  have chebyshev := meas_ge_le_variance_div_sq
    (plan.independent_finite_exponential_means_are_square_integrable beta work normalized independent square count)
    positiveTolerance
  rw [plan.independent_finite_exponential_means_are_unbiased beta work normalized independent
    (square.integrable (by norm_num)) count positive,
    plan.independent_finite_exponential_means_retain_the_inverse_sample_count_variance
      beta work normalized independent square count positive, div_div] at chebyshev
  apply le_trans (b := plan.sampleLaw count {sample | tolerance ≤
    |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work|}) ?_ chebyshev
  apply measure_mono
  intro sample bad
  change tolerance < |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work| at bad
  change tolerance ≤ |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work|
  exact le_of_lt bad

theorem finite_second_moment_and_independent_repetition_supply_consistency
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (normalized : ensemble.NormalizedAt) (independent : plan.IndependentRepetitions)
    (square : letI := ensemble.measurableSpace
      MemLp (fun realization => Real.exp (-beta * work realization)) 2 ensemble.measure) :
    plan.ExponentialMeanConsistent beta work := by
  letI := ensemble.measurableSpace
  letI : IsProbabilityMeasure ensemble.measure := normalized
  intro tolerance positiveTolerance allowance positiveAllowance
  obtain ⟨first, threshold⟩ := exists_nat_gt
    (variance (fun realization => Real.exp (-beta * work realization)) ensemble.measure /
      (allowance * tolerance ^ 2))
  refine ⟨first + 1, Nat.succ_pos _, ?_⟩
  intro count lateEnough
  have positiveCount : 0 < count := (Nat.succ_pos first).trans_le lateEnough
  have thresholdCount : (first : Real) < count := by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self first) lateEnough)
  have positiveScale : 0 < allowance * tolerance ^ 2 := by positivity
  have numeratorBound := (div_lt_iff₀ positiveScale).mp threshold
  have weakBound : variance (fun realization => Real.exp (-beta * work realization)) ensemble.measure /
      (count * tolerance ^ 2) ≤ allowance := by
    apply (div_le_iff₀ (by positivity : (0 : Real) < count * tolerance ^ 2)).mpr
    have := mul_pos positiveScale (sub_pos.mpr thresholdCount)
    nlinarith
  exact (plan.independent_finite_exponential_means_have_a_computed_chebyshev_bound
    beta work normalized independent square count positiveCount tolerance positiveTolerance).trans
      (ENNReal.ofReal_le_ofReal weakBound)

theorem a_reliable_count_has_an_actual_accurate_sample
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (domain : plan.SamplingDomain beta work) (count : Nat)
    (reliable : plan.ReliableAtCount beta work count) :
    ∃ sample : Fin count -> Realization,
      |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work| ≤
        plan.relativeTolerance * referenceMean (ensemble := ensemble) beta work := by
  letI := ensemble.measurableSpace
  obtain ⟨_beta, _ensemble, _measurable, laws, _budget, _tolerance, _smallTolerance, _allowance, smallAllowance⟩ := domain
  letI : IsProbabilityMeasure (plan.sampleLaw count) := laws count
  by_contra absent
  have allFail : {sample : Fin count -> Realization |
      plan.relativeTolerance * referenceMean (ensemble := ensemble) beta work <
        |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work|} = Set.univ := by
    ext sample
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_contra notFailure
    exact absent ⟨sample, le_of_not_gt notFailure⟩
  have bound := reliable.2
  unfold failureProbability at bound
  rw [allFail, measure_univ] at bound
  exact (not_le_of_gt (ENNReal.ofReal_lt_one.mpr smallAllowance)) bound

def toAccuracySelectionContext
    (plan : FiniteWorkSamplingPlan ensemble) (beta freeEnergy : Real)
    (work : Realization -> Real) (count : Nat) :
    letI := ensemble.measurableSpace
    PhysicsLogic.Philosophy.ProbabilityRoles.TypicalitySelectionContext
      (Fin count -> Realization) Unit (Measure (Fin count -> Realization)) :=
  letI := ensemble.measurableSpace
  { typical := fun measure sample => measure = plan.sampleLaw count ∧ 0 < count ∧
      |exponentialMean beta work sample - referenceMean (ensemble := ensemble) beta work| ≤
        plan.relativeTolerance * referenceMean (ensemble := ensemble) beta work
    hasProperty := fun sample _ =>
      freeEnergy - Real.log (1 + plan.relativeTolerance) / beta ≤ freeEnergyEstimate beta work sample ∧
        freeEnergyEstimate beta work sample ≤ freeEnergy - Real.log (1 - plan.relativeTolerance) / beta
    propertyTypicalFor := fun measure _ => measure = plan.sampleLaw count ∧
      plan.SamplingDomain beta work ∧
      referenceMean (ensemble := ensemble) beta work = Real.exp (-beta * freeEnergy) ∧
      plan.ReliableAtCount beta work count }

theorem the_accuracy_selection_bridge_uses_the_logarithmic_error_bound
    (plan : FiniteWorkSamplingPlan ensemble) (beta freeEnergy : Real)
    (work : Realization -> Real) (count : Nat) :
    (plan.toAccuracySelectionContext beta freeEnergy work count).TypicalPropertyBridge := by
  intro measure _property predicted sample selected
  obtain ⟨_same, domain, identity, _reliable⟩ := predicted
  obtain ⟨_sameSample, positiveCount, accurate⟩ := selected
  obtain ⟨positiveBeta, _ensemble, _measurable, _laws, _budget, positiveTolerance, smallTolerance, _allowance⟩ := domain
  exact plan.relative_exponential_accuracy_controls_the_free_energy_error
    beta freeEnergy work positiveBeta identity positiveTolerance smallTolerance positiveCount sample accurate

theorem reliable_sampling_exhibits_a_nonvacuous_accuracy_property
    (plan : FiniteWorkSamplingPlan ensemble) (beta freeEnergy : Real)
    (work : Realization -> Real) (count : Nat)
    (domain : plan.SamplingDomain beta work)
    (identity : referenceMean (ensemble := ensemble) beta work = Real.exp (-beta * freeEnergy))
    (reliable : plan.ReliableAtCount beta work count) :
    (plan.toAccuracySelectionContext beta freeEnergy work count).NonvacuousTypicalPropertyFor
      (plan.sampleLaw count) () := by
  obtain ⟨sample, accurate⟩ := plan.a_reliable_count_has_an_actual_accurate_sample beta work domain count reliable
  exact ⟨⟨rfl, domain, identity, reliable⟩, sample, rfl, reliable.1, accurate⟩

theorem statistical_reliability_transfers_the_error_bound_only_to_a_selected_sample
    (plan : FiniteWorkSamplingPlan ensemble) (beta freeEnergy : Real)
    (work : Realization -> Real) (count : Nat)
    (predicted : (plan.toAccuracySelectionContext beta freeEnergy work count).propertyTypicalFor
      (plan.sampleLaw count) ())
    (sample : Fin count -> Realization)
    (selected : (plan.toAccuracySelectionContext beta freeEnergy work count).typical
      (plan.sampleLaw count) sample) :
    (plan.toAccuracySelectionContext beta freeEnergy work count).hasProperty sample () :=
  PhysicsLogic.Philosophy.ProbabilityRoles.typical_state_has_typical_property_through_bridge
    (plan.toAccuracySelectionContext beta freeEnergy work count) (plan.sampleLaw count) sample ()
    predicted selected (plan.the_accuracy_selection_bridge_uses_the_logarithmic_error_bound beta freeEnergy work count)

theorem consistency_supplies_reliable_finite_counts_beyond_any_fixed_budget
    (plan : FiniteWorkSamplingPlan ensemble) (beta : Real) (work : Realization -> Real)
    (domain : plan.SamplingDomain beta work)
    (consistent : plan.ExponentialMeanConsistent beta work) (budget : Nat) :
    ∃ count : Nat, budget < count ∧ plan.ReliableAtCount beta work count := by
  letI := ensemble.measurableSpace
  obtain ⟨_positiveBeta, ensembleDomain, _measurable, _laws, _budget, positiveTolerance, _smallTolerance,
    positiveAllowance, _smallAllowance⟩ := domain
  have positiveMean := a_normalized_integrable_work_ensemble_has_a_positive_exponential_reference beta work ensembleDomain
  obtain ⟨first, positiveFirst, bound⟩ := consistent
    (plan.relativeTolerance * referenceMean (ensemble := ensemble) beta work)
    (mul_pos positiveTolerance positiveMean) plan.failureAllowance positiveAllowance
  refine ⟨max first (budget + 1), (Nat.lt_succ_self budget).trans_le (le_max_right _ _),
    positiveFirst.trans_le (le_max_left _ _), ?_⟩
  exact bound _ (le_max_left _ _)

end FiniteWorkSamplingPlan

end FiniteSampling

/-- Typed name for Jarzynski's Hamiltonian average-work derivation. -/
inductive JarzynskiHamiltonianAverageWorkDerivation where
  | canonicalHamiltonianLiouvillePartitionRatioAndJensen
deriving DecidableEq, Repr

/--
Value-level readout of the trajectory-work definition in the original
manuscript equation (3). The time integral is an actual Mathlib interval integral;
the selected duration, constant rate, parameter path, trajectory, Hamiltonian
derivative, and work value remain visible as one proposition.
-/
structure TrajectoryWorkFormulaReadout
    (Realization : Type uRealization) where
  switchingTimeValue : Real
  switchingRateValue : Real
  parameterValueAt : Real → Real
  trajectoryValueAt : Realization → Real → Realization
  hamiltonianParameterDerivativeValueAt : Real → Realization → Real
  workValueAt : Realization → Real

namespace TrajectoryWorkFormulaReadout

variable {Realization : Type uRealization}

def boundedTimeIntegral (_readout : TrajectoryWorkFormulaReadout Realization)
    (start finish : Real) (integrand : Real → Real) : Real :=
  ∫ time in start..finish, integrand time

/-- The printed switching interval has positive duration. -/
def FormulaDomainAt
    (readout : TrajectoryWorkFormulaReadout Realization) : Prop :=
  0 < readout.switchingTimeValue

/-- Times for which the source specifies the finite switching protocol. -/
def SwitchingIntervalAt
    (readout : TrajectoryWorkFormulaReadout Realization)
    (time : Real) : Prop :=
  0 ≤ time ∧ time ≤ readout.switchingTimeValue

/--
Original manuscript p. 3, equation (3), together with the preceding constant
switching-rate convention lambda(t) = t / t_s on 0 ≤ t ≤ t_s.
-/
def EquationThreeAt
    (readout : TrajectoryWorkFormulaReadout Realization) : Prop :=
  readout.FormulaDomainAt ∧
    readout.switchingRateValue = readout.switchingTimeValue⁻¹ ∧
      (∀ time,
        readout.SwitchingIntervalAt time →
          readout.parameterValueAt time =
            time / readout.switchingTimeValue) ∧
        ∀ realization,
          IntervalIntegrable
            (fun time => readout.switchingRateValue *
              readout.hamiltonianParameterDerivativeValueAt (readout.parameterValueAt time)
                (readout.trajectoryValueAt realization time)) MeasureTheory.volume 0 readout.switchingTimeValue ∧
          readout.workValueAt realization =
            readout.boundedTimeIntegral 0 readout.switchingTimeValue
              (fun time =>
                readout.switchingRateValue *
                  readout.hamiltonianParameterDerivativeValueAt
                    (readout.parameterValueAt time)
                    (readout.trajectoryValueAt realization time))

/--
The constant-rate convention in equation (3) really connects the selected
time interval to the endpoint parameter values.
-/
theorem equation_three_retains_zero_and_unit_parameter_endpoints
    (readout : TrajectoryWorkFormulaReadout Realization)
    (formula : readout.EquationThreeAt) :
    readout.parameterValueAt 0 = 0 ∧
      readout.parameterValueAt readout.switchingTimeValue = 1 := by
  rcases formula with ⟨durationPositive, _rate, parameter, _work⟩
  have durationNe : readout.switchingTimeValue ≠ 0 :=
    ne_of_gt durationPositive
  constructor
  · simpa using
      parameter 0 ⟨le_refl 0, le_of_lt durationPositive⟩
  · simpa [durationNe] using
      parameter readout.switchingTimeValue
        ⟨le_of_lt durationPositive, le_refl _⟩

/-- The positive-duration work-definition domain used by the countermodel. -/
def NamedTrajectoryWorkDefinitionAt
    (readout : TrajectoryWorkFormulaReadout Realization) : Prop :=
  readout.FormulaDomainAt

def wrongNamedTrajectoryWorkFormula :
    TrajectoryWorkFormulaReadout Unit where
  switchingTimeValue := 1
  switchingRateValue := 1
  parameterValueAt := fun time => time
  trajectoryValueAt := fun _ _ => ()
  hamiltonianParameterDerivativeValueAt := fun _ _ => 0
  workValueAt := fun _ => 1

/--
A named trajectory-work output can hold at a positive duration while the
printed equation (3) fails. The label cannot replace the value-level formula.
-/
theorem named_trajectory_work_definition_does_not_supply_equation_three :
    NamedTrajectoryWorkDefinitionAt wrongNamedTrajectoryWorkFormula ∧
      wrongNamedTrajectoryWorkFormula.FormulaDomainAt ∧
        ¬wrongNamedTrajectoryWorkFormula.EquationThreeAt := by
  constructor
  · norm_num [NamedTrajectoryWorkDefinitionAt, FormulaDomainAt,
      wrongNamedTrajectoryWorkFormula]
  constructor
  · norm_num [FormulaDomainAt, wrongNamedTrajectoryWorkFormula]
  · intro formula
    have work := (formula.2.2.2 ()).2
    norm_num [EquationThreeAt, wrongNamedTrajectoryWorkFormula, boundedTimeIntegral] at work

end TrajectoryWorkFormulaReadout

namespace HamiltonianWork.SwitchingHistory

def toTrajectoryWorkFormula {n : Nat} (history : SwitchingHistory n) :
    TrajectoryWorkFormulaReadout (Phase n) where
  switchingTimeValue := history.duration
  switchingRateValue := history.duration⁻¹
  parameterValueAt := history.parameter
  trajectoryValueAt := history.trajectory
  hamiltonianParameterDerivativeValueAt := history.hamiltonian.controlGradient
  workValueAt := history.work

theorem actual_history_supplies_equation_three {n : Nat} (history : SwitchingHistory n)
    (physical : history.RealizesSwitching) : history.toTrajectoryWorkFormula.EquationThreeAt :=
  ⟨physical.1, rfl, fun _ _ => rfl, fun point => ⟨(physical.2 point).2.2.2, rfl⟩⟩

end HamiltonianWork.SwitchingHistory

namespace SystemReservoirCoupling

def toTrajectoryWorkFormula {n : Nat} (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n) : TrajectoryWorkFormulaReadout (HamiltonianWork.Phase n) where
  switchingTimeValue := history.duration
  switchingRateValue := history.duration⁻¹
  parameterValueAt := history.parameter
  trajectoryValueAt := history.trajectory
  hamiltonianParameterDerivativeValueAt := coupling.systemControlDerivative
  workValueAt := coupling.systemWork history

theorem actual_coupled_history_supplies_equation_three {n : Nat}
    (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n)) (history : HamiltonianWork.SwitchingHistory n)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian) (physical : history.RealizesSwitching) :
    (coupling.toTrajectoryWorkFormula history).EquationThreeAt :=
  ⟨physical.1, rfl, fun _ _ => rfl, fun point =>
    ⟨coupling.controlled_system_power_is_integrable history decomposition physical point, rfl⟩⟩

end SystemReservoirCoupling

/--
Paper-local data for a family of switching experiments. Proposition-valued
fields classify preparations, dynamics, regimes, and practical behavior; they
do not supply proofs of any conclusion.
-/
structure SwitchingFramework
    (Configuration : Type uConfiguration)
    (Protocol : Type uProtocol)
    (Realization : Type uRealization) where
  beta : Real
  freeEnergy : Configuration → Real
  initialConfiguration : Protocol → Configuration
  finalConfiguration : Protocol → Configuration
  work : Protocol → Realization → Real
  trajectoryWorkFormulaReadout :
    Protocol → TrajectoryWorkFormulaReadout Realization
  trajectoryWorkFormulaRepresentsAt :
    TrajectoryWorkFormulaReadout Realization → Protocol → Prop
  workEnsemble : Protocol → PhysicsLogic.Framework.ClassicalWorkEnsemble Realization
  meanWork : Protocol → Real
  workVariance : Protocol → Real
  systemPartitionRatio : Protocol → Real
  fullPartitionRatio : Protocol → Real
  thermodynamicIntegrationValue : Protocol → Real
  suddenHamiltonianDifference : Protocol → Realization → Real
  initialHamiltonianValue : Protocol → Realization → Real
  finalHamiltonianValue : Protocol → Realization → Real
  initialPhaseDensity : Protocol → Realization → Real
  finalPhaseDensity : Protocol → Realization → Real
  initialPointForFinalPoint : Protocol → Realization → Realization
  phaseSpaceMeasure : (protocol : Protocol) →
    letI := (workEnsemble protocol).measurableSpace
    MeasureTheory.Measure Realization
  phaseEvolution : (protocol : Protocol) →
    letI := (workEnsemble protocol).measurableSpace
    Realization ≃ᵐ Realization
  initialPartitionFunction : Protocol → Real
  finalPartitionFunction : Protocol → Real
  fullInitialHamiltonianValue : Protocol → Realization → Real
  fullFinalHamiltonianValue : Protocol → Realization → Real
  fullInitialPhaseDensity : Protocol → Realization → Real
  fullFinalPhaseDensity : Protocol → Realization → Real
  fullInitialPointForFinalPoint : Protocol → Realization → Realization
  fullPhaseSpaceMeasure : (protocol : Protocol) →
    letI := (workEnsemble protocol).measurableSpace
    MeasureTheory.Measure Realization
  fullPhaseEvolution : (protocol : Protocol) →
    letI := (workEnsemble protocol).measurableSpace
    Realization ≃ᵐ Realization
  fullInitialPartitionFunction : Protocol → Real
  fullFinalPartitionFunction : Protocol → Real
  reservoirCoupling : Protocol → SystemReservoirCoupling Realization
  combinedHamiltonian : Protocol → Real → Realization → Real

  finiteClassicalSystem : Protocol → Prop
  admissibleSwitchingProtocol : Protocol → Prop
  canonicalInitialPreparation : Protocol → Prop
  isolatedHamiltonianEvolution : Protocol → Prop
  liouvilleDensityConservation : Protocol → Prop
  initialPointForFinalPointFollowsUniqueTrajectoryAt :
    Protocol → Realization → Realization → Prop

  reservoirLargeEnoughForCanonicalSystemSampling : Protocol → Prop
  fullInitialPointForFinalPointFollowsUniqueTrajectoryAt :
    Protocol → Realization → Realization → Prop
  sufficientlyWeakSystemReservoirCoupling : Protocol → Prop

  quasistaticSwitching : Protocol → Prop
  instantaneousSwitching : Protocol → Prop
  hardWallSuddenLimitExcluded : Protocol → Prop

  noseHooverDynamics : Protocol → Prop
  noseHooverCanonicalInitialDensity : Protocol → Prop
  noseHooverDensityEvolutionEquation : Protocol → Prop
  noseHooverAccumulatedWorkEquation : Protocol → Prop

  metropolisDynamics : Protocol → Prop
  metropolisCanonicalInitialDistribution : Protocol → Prop
  discreteWorkSumDefinition : Protocol → Prop

  gaussianWorkDistribution : Protocol → Prop
  cumulantExpansionValid : Protocol → Prop
  classicalRegime : Protocol → Prop

namespace SwitchingFramework

variable
  {Configuration : Type uConfiguration}
  {Protocol : Type uProtocol}
  {Realization : Type uRealization}

/-- A full control-family decomposition with calibrated system and combined
endpoint energies. Bath and interaction energies have no control argument. -/
def systemReservoirHamiltonianEmbedding
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) : Prop :=
  (∀ control point, framework.combinedHamiltonian protocol control point =
    (framework.reservoirCoupling protocol).totalEnergy control point) ∧
  framework.fullInitialHamiltonianValue protocol = framework.combinedHamiltonian protocol 0 ∧
  framework.fullFinalHamiltonianValue protocol = framework.combinedHamiltonian protocol 1 ∧
  framework.initialHamiltonianValue protocol = (fun point =>
    (framework.reservoirCoupling protocol).systemEnergy 0 ((framework.reservoirCoupling protocol).split point).1) ∧
  framework.finalHamiltonianValue protocol = (fun point =>
    (framework.reservoirCoupling protocol).systemEnergy 1 ((framework.reservoirCoupling protocol).split point).1)

def workEqualsTotalEnergyChange
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) : Prop :=
  ∀ finalPoint, framework.work protocol finalPoint = framework.fullFinalHamiltonianValue protocol finalPoint -
    framework.fullInitialHamiltonianValue protocol (framework.fullInitialPointForFinalPoint protocol finalPoint)

def ensembleAverage
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (observable : Realization → Real) : Real :=
  (framework.workEnsemble protocol).expectation observable

def phaseSpaceIntegral
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (integrand : Realization → Real) : Real :=
  letI := (framework.workEnsemble protocol).measurableSpace
  ∫ point, integrand point ∂framework.phaseSpaceMeasure protocol

def fullPhaseSpaceIntegral
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (integrand : Realization → Real) : Real :=
  letI := (framework.workEnsemble protocol).measurableSpace
  ∫ point, integrand point ∂framework.fullPhaseSpaceMeasure protocol

def isolatedTransport
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) :
    letI := (framework.workEnsemble protocol).measurableSpace
    PhaseTransport Realization :=
  letI := (framework.workEnsemble protocol).measurableSpace
  { phaseVolume := framework.phaseSpaceMeasure protocol
    evolution := framework.phaseEvolution protocol
    initialDensity := framework.initialPhaseDensity protocol }

def combinedTransport
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) :
    letI := (framework.workEnsemble protocol).measurableSpace
    PhaseTransport Realization :=
  letI := (framework.workEnsemble protocol).measurableSpace
  { phaseVolume := framework.fullPhaseSpaceMeasure protocol
    evolution := framework.fullPhaseEvolution protocol
    initialDensity := framework.fullInitialPhaseDensity protocol }

/-- The selected experiment is the pushforward of its normalized initial
phase density by the same invertible, phase-volume-preserving evolution. -/
def HamiltonianTransportAt
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) : Prop :=
  letI := (framework.workEnsemble protocol).measurableSpace
  (framework.isolatedTransport protocol).ProbabilityDensityAt ∧
    (framework.isolatedTransport protocol).LiouvilleAt ∧
      (framework.workEnsemble protocol).measure = (framework.isolatedTransport protocol).finalLaw ∧
        framework.initialPointForFinalPoint protocol = (framework.phaseEvolution protocol).symm

/-- The reservoir argument has its own full phase volume and trajectory map.
It is not identified with reduced-system volume preservation. -/
def FullHamiltonianTransportAt
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) : Prop :=
  letI := (framework.workEnsemble protocol).measurableSpace
  (framework.combinedTransport protocol).ProbabilityDensityAt ∧
    (framework.combinedTransport protocol).LiouvilleAt ∧
      (framework.workEnsemble protocol).measure = (framework.combinedTransport protocol).finalLaw ∧
        framework.fullInitialPointForFinalPoint protocol = (framework.fullPhaseEvolution protocol).symm

/-- The repeated, canonically prepared work experiment has a normalized
realization measure and a finite exponential work moment. -/
def NormalizedExponentialWorkEnsembleAt
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  (framework.workEnsemble protocol).ExponentialWorkDomainAt framework.beta
    (framework.work protocol)

/--
Equation (3) is selected for the same protocol and work observable used by
the switching framework. The representation bridge prevents an unrelated
scalar integral from being relabeled as the physical trajectory work.
-/
def SelectedTrajectoryWorkFormulaAt
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.trajectoryWorkFormulaRepresentsAt
      (framework.trajectoryWorkFormulaReadout protocol) protocol ∧
    (∀ realization,
      (framework.trajectoryWorkFormulaReadout protocol).workValueAt
          realization =
        framework.work protocol realization) ∧
      (framework.trajectoryWorkFormulaReadout protocol).EquationThreeAt

/--
The paper's work observable is not an opaque label: it is the selected
equation-(3) trajectory integral.
-/
def workDefinedByGeneralizedForceIntegral
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.SelectedTrajectoryWorkFormulaAt protocol

/-- Data calibration to one actual Hamiltonian history. No energy-balance
conclusion or proof of the work identity is stored in this proposition. -/
def RepresentsHamiltonianHistory {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (history : HamiltonianWork.SwitchingHistory n) : Prop :=
  framework.trajectoryWorkFormulaReadout protocol = history.toTrajectoryWorkFormula ∧
    framework.work protocol = history.work ∧
      framework.initialHamiltonianValue protocol = history.hamiltonian.energy 0 ∧
        framework.finalHamiltonianValue protocol = history.hamiltonian.energy 1 ∧
          framework.initialPointForFinalPoint protocol = history.evolution.symm

theorem actual_hamiltonian_history_supplies_the_selected_work_formula {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsHamiltonianHistory protocol history)
    (physical : history.RealizesSwitching)
    (selected : framework.trajectoryWorkFormulaRepresentsAt history.toTrajectoryWorkFormula protocol) :
    framework.workDefinedByGeneralizedForceIntegral protocol := by
  change framework.SelectedTrajectoryWorkFormulaAt protocol
  unfold SelectedTrajectoryWorkFormulaAt
  rw [represented.1]
  exact ⟨selected, fun point => (congrFun represented.2.1 point).symm,
    history.actual_history_supplies_equation_three physical⟩

theorem selected_work_definition_retains_equation_three_formula
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol) :
    (framework.trajectoryWorkFormulaReadout protocol).EquationThreeAt :=
  workDefinition.2.2

def FreeEnergyDifference
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Real :=
  framework.freeEnergy (framework.finalConfiguration protocol) -
    framework.freeEnergy (framework.initialConfiguration protocol)

def ExponentialWorkAverage
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Real :=
  framework.ensembleAverage protocol fun realization =>
    Real.exp (-framework.beta * framework.work protocol realization)

def SameEndpoints
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (first second : Protocol) : Prop :=
  framework.initialConfiguration first =
      framework.initialConfiguration second ∧
    framework.finalConfiguration first =
      framework.finalConfiguration second

/--
Two protocols use the same full system-reservoir Hamiltonians at both
endpoints. The temperature is already fixed by the ambient framework.
-/
def SameFullHamiltonianEndpoints
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (first second : Protocol) : Prop :=
  (∀ realization,
      framework.fullInitialHamiltonianValue first realization =
        framework.fullInitialHamiltonianValue second realization) ∧
    (∀ realization,
      framework.fullFinalHamiltonianValue first realization =
        framework.fullFinalHamiltonianValue second realization)

/--
The protocols have the same system configurations and the same complete
system-reservoir endpoint Hamiltonians. This makes the fixed reservoir and
interaction content of Jarzynski's comparison explicit.
-/
def SameEndpointSetup
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (first second : Protocol) : Prop :=
  framework.SameEndpoints first second ∧
    framework.SameFullHamiltonianEndpoints first second

/-- Equation (2a), stated for one switching protocol. -/
def JarzynskiEquality
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.ExponentialWorkAverage protocol =
    Real.exp
      (-framework.beta * framework.FreeEnergyDifference protocol)

/-- Equation (2b), the logarithmic free-energy extraction form. -/
def JarzynskiLogEquality
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.FreeEnergyDifference protocol =
    -framework.beta⁻¹ *
      Real.log (framework.ExponentialWorkAverage protocol)

/--
For positive inverse temperature, the exponential identity in equation (2a)
really yields the equivalent logarithmic equation (2b).
-/
theorem jarzynski_equality_and_positive_beta_yield_log_form
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (equality : framework.JarzynskiEquality protocol) :
    framework.JarzynskiLogEquality protocol := by
  unfold JarzynskiLogEquality JarzynskiEquality at *
  rw [equality, Real.log_exp]
  have betaNe : framework.beta ≠ 0 := ne_of_gt betaPositive
  field_simp [betaNe]

/-- The ordinary mean is a finite expectation of trajectory work. -/
def MeanWorkDefinition
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  (framework.workEnsemble protocol).IntegrableAt (framework.work protocol) ∧
    framework.meanWork protocol =
      framework.ensembleAverage protocol (framework.work protocol)

/-- The source's sigma squared is the variance of the same actual work law. -/
def WorkVarianceDefinition
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  letI := (framework.workEnsemble protocol).measurableSpace
  (framework.workEnsemble protocol).NormalizedAt ∧
    MeasureTheory.MemLp (framework.work protocol) 2 (framework.workEnsemble protocol).measure ∧
      framework.workVariance protocol =
        ProbabilityTheory.variance (framework.work protocol) (framework.workEnsemble protocol).measure

/-- The system partition-function ratio encodes the endpoint free energy. -/
def SystemPartitionRatioEncodesFreeEnergy
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.systemPartitionRatio protocol =
    Real.exp
      (-framework.beta * framework.FreeEnergyDifference protocol)

def CanonicalInitialDensityEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.initialPartitionFunction protocol ∧
    framework.phaseSpaceIntegral protocol
        (fun realization =>
          Real.exp
            (-framework.beta *
              framework.initialHamiltonianValue protocol realization)) =
        framework.initialPartitionFunction protocol ∧
      ∀ realization,
        framework.initialPhaseDensity protocol realization =
          (framework.initialPartitionFunction protocol)⁻¹ *
            Real.exp
              (-framework.beta *
                framework.initialHamiltonianValue protocol realization)

/--
Liouville transport is evaluated along the selected deterministic trajectory
from a final phase point back to its initial point, not at one unchanged
phase-space coordinate.
-/
def LiouvilleDensityTransportEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.HamiltonianTransportAt protocol ∧ ∀ finalPoint,
    framework.initialPointForFinalPointFollowsUniqueTrajectoryAt
        protocol finalPoint
          (framework.initialPointForFinalPoint protocol finalPoint) ∧
      framework.finalPhaseDensity protocol finalPoint =
        framework.initialPhaseDensity protocol
          (framework.initialPointForFinalPoint protocol finalPoint)

/-- Work-energy balance uses the same selected final-to-initial trajectory. -/
def WorkEnergyDifferenceEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ finalPoint,
    framework.initialPointForFinalPointFollowsUniqueTrajectoryAt
        protocol finalPoint
          (framework.initialPointForFinalPoint protocol finalPoint) →
      framework.work protocol finalPoint =
        framework.finalHamiltonianValue protocol finalPoint -
          framework.initialHamiltonianValue protocol
            (framework.initialPointForFinalPoint protocol finalPoint)

theorem actual_hamiltonian_history_supplies_work_energy_balance {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsHamiltonianHistory protocol history)
    (physical : history.RealizesSwitching) : framework.WorkEnergyDifferenceEquation protocol := by
  intro finalPoint _selectedTrajectory
  rw [represented.2.1, represented.2.2.1, represented.2.2.2.1, represented.2.2.2.2]
  exact history.actual_trajectory_work_equals_endpoint_energy_change physical finalPoint

/-- Equation (6): rewrite the ensemble average as a final-time phase integral. -/
def ExponentialAveragePhaseIntegralEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.ExponentialWorkAverage protocol =
    framework.phaseSpaceIntegral protocol fun realization =>
      framework.finalPhaseDensity protocol realization *
        Real.exp
          (-framework.beta * framework.work protocol realization)

/-- The pointwise density-work cancellation immediately preceding equation (8). -/
def PointwiseBoltzmannCancellation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ realization,
    framework.finalPhaseDensity protocol realization *
        Real.exp
          (-framework.beta * framework.work protocol realization) =
      (framework.initialPartitionFunction protocol)⁻¹ *
        Real.exp
          (-framework.beta *
            framework.finalHamiltonianValue protocol realization)

/-- Extensionality of the actual phase-space integral, derived below. -/
def PhaseSpaceIntegralCongruence
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ (left right : Realization → Real),
    (∀ realization, left realization = right realization) →
      framework.phaseSpaceIntegral protocol left =
        framework.phaseSpaceIntegral protocol right

/-- Scalar-linearity used in equation (8), derived for the actual integral below. -/
def PhaseSpaceIntegralScaling
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ (scalar : Real) (integrand : Realization → Real),
    framework.phaseSpaceIntegral protocol
        (fun realization => scalar * integrand realization) =
      scalar * framework.phaseSpaceIntegral protocol integrand

/-- The final Boltzmann integral is the endpoint partition function. -/
def FinalBoltzmannIntegralEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.finalPartitionFunction protocol ∧
    framework.phaseSpaceIntegral protocol
        (fun realization =>
          Real.exp
            (-framework.beta *
              framework.finalHamiltonianValue protocol realization)) =
      framework.finalPartitionFunction protocol

/-- The paper's `Z₁ / Z₀` interpretation of the system partition ratio. -/
def SystemPartitionRatioDefinition
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.initialPartitionFunction protocol ∧
    0 < framework.finalPartitionFunction protocol ∧
      framework.systemPartitionRatio protocol =
        framework.finalPartitionFunction protocol /
          framework.initialPartitionFunction protocol

def FullCanonicalInitialDensityEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.fullInitialPartitionFunction protocol ∧
    ∀ realization,
      framework.fullInitialPhaseDensity protocol realization =
        (framework.fullInitialPartitionFunction protocol)⁻¹ *
          Real.exp
            (-framework.beta *
              framework.fullInitialHamiltonianValue protocol realization)

/-- Full-space Liouville transport uses the selected combined trajectory. -/
def FullLiouvilleDensityTransportEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.FullHamiltonianTransportAt protocol ∧ ∀ finalPoint,
    framework.fullInitialPointForFinalPointFollowsUniqueTrajectoryAt
        protocol finalPoint
          (framework.fullInitialPointForFinalPoint protocol finalPoint) ∧
      framework.fullFinalPhaseDensity protocol finalPoint =
        framework.fullInitialPhaseDensity protocol
          (framework.fullInitialPointForFinalPoint protocol finalPoint)

/-- Full-space work-energy balance uses that same combined trajectory. -/
def FullWorkEnergyDifferenceEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ finalPoint,
    framework.fullInitialPointForFinalPointFollowsUniqueTrajectoryAt
        protocol finalPoint
          (framework.fullInitialPointForFinalPoint protocol finalPoint) →
      framework.work protocol finalPoint =
        framework.fullFinalHamiltonianValue protocol finalPoint -
          framework.fullInitialHamiltonianValue protocol
            (framework.fullInitialPointForFinalPoint protocol finalPoint)

/-- Calibrate the paper data to the system-controlled work of one full history.
The decomposition and Hamilton equations remain separate physical obligations. -/
def RepresentsCoupledHamiltonianHistory {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n) : Prop :=
  framework.reservoirCoupling protocol = coupling ∧
  framework.combinedHamiltonian protocol = history.hamiltonian.energy ∧
  framework.fullInitialHamiltonianValue protocol = history.hamiltonian.energy 0 ∧
  framework.fullFinalHamiltonianValue protocol = history.hamiltonian.energy 1 ∧
  framework.initialHamiltonianValue protocol = (fun point => coupling.systemEnergy 0 (coupling.split point).1) ∧
  framework.finalHamiltonianValue protocol = (fun point => coupling.systemEnergy 1 (coupling.split point).1) ∧
  framework.fullInitialPointForFinalPoint protocol = history.evolution.symm ∧
  framework.trajectoryWorkFormulaReadout protocol = coupling.toTrajectoryWorkFormula history ∧
  framework.work protocol = coupling.systemWork history

theorem actual_coupled_history_supplies_hamiltonian_embedding {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsCoupledHamiltonianHistory protocol coupling history)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian) :
    framework.systemReservoirHamiltonianEmbedding protocol := by
  obtain ⟨split, full, initial, final, systemInitial, systemFinal, _⟩ := represented
  unfold systemReservoirHamiltonianEmbedding
  rw [split, full, initial, final, systemInitial, systemFinal]
  exact ⟨decomposition, rfl, rfl, rfl, rfl⟩

theorem actual_coupled_history_supplies_the_selected_work_formula {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsCoupledHamiltonianHistory protocol coupling history)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian) (physical : history.RealizesSwitching)
    (selected : framework.trajectoryWorkFormulaRepresentsAt (coupling.toTrajectoryWorkFormula history) protocol) :
    framework.workDefinedByGeneralizedForceIntegral protocol := by
  obtain ⟨_, _, _, _, _, _, _, readout, work⟩ := represented
  change framework.SelectedTrajectoryWorkFormulaAt protocol
  unfold SelectedTrajectoryWorkFormulaAt
  rw [readout]
  exact ⟨selected, fun point => (congrFun work point).symm,
    coupling.actual_coupled_history_supplies_equation_three history decomposition physical⟩

theorem actual_coupled_history_supplies_total_energy_balance {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsCoupledHamiltonianHistory protocol coupling history)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian) (physical : history.RealizesSwitching) :
    framework.workEqualsTotalEnergyChange protocol := by
  obtain ⟨_, _, initial, final, _, _, inverse, _, work⟩ := represented
  intro point
  rw [work, initial, final, inverse]
  exact coupling.controlled_system_work_equals_total_energy_change history decomposition physical point

theorem actual_coupled_history_supplies_full_work_energy_equation {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsCoupledHamiltonianHistory protocol coupling history)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian) (physical : history.RealizesSwitching) :
    framework.FullWorkEnergyDifferenceEquation protocol := by
  intro point _
  exact framework.actual_coupled_history_supplies_total_energy_balance protocol coupling history
    represented decomposition physical point

def FullExponentialAveragePhaseIntegralEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.ExponentialWorkAverage protocol =
    framework.fullPhaseSpaceIntegral protocol fun realization =>
      framework.fullFinalPhaseDensity protocol realization *
        Real.exp
          (-framework.beta * framework.work protocol realization)

def FullPointwiseBoltzmannCancellation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ realization,
    framework.fullFinalPhaseDensity protocol realization *
        Real.exp
          (-framework.beta * framework.work protocol realization) =
      (framework.fullInitialPartitionFunction protocol)⁻¹ *
        Real.exp
          (-framework.beta *
            framework.fullFinalHamiltonianValue protocol realization)

def FullPhaseSpaceIntegralCongruence
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ (left right : Realization → Real),
    (∀ realization, left realization = right realization) →
      framework.fullPhaseSpaceIntegral protocol left =
        framework.fullPhaseSpaceIntegral protocol right

def FullPhaseSpaceIntegralScaling
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ (scalar : Real) (integrand : Realization → Real),
    framework.fullPhaseSpaceIntegral protocol
        (fun realization => scalar * integrand realization) =
      scalar * framework.fullPhaseSpaceIntegral protocol integrand

theorem actual_phase_integral_congruence
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) :
    framework.PhaseSpaceIntegralCongruence protocol := by
  intro left right same
  exact congrArg (framework.phaseSpaceIntegral protocol) (funext same)

theorem actual_phase_integral_scaling
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) :
    framework.PhaseSpaceIntegralScaling protocol := by
  letI := (framework.workEnsemble protocol).measurableSpace
  intro scalar integrand
  exact MeasureTheory.integral_const_mul scalar integrand

theorem actual_full_phase_integral_congruence
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) :
    framework.FullPhaseSpaceIntegralCongruence protocol := by
  intro left right same
  exact congrArg (framework.fullPhaseSpaceIntegral protocol) (funext same)

theorem actual_full_phase_integral_scaling
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol) :
    framework.FullPhaseSpaceIntegralScaling protocol := by
  letI := (framework.workEnsemble protocol).measurableSpace
  intro scalar integrand
  exact MeasureTheory.integral_const_mul scalar integrand

theorem liouville_transport_normalizes_the_actual_work_ensemble
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (transport : framework.HamiltonianTransportAt protocol) :
    (framework.workEnsemble protocol).NormalizedAt := by
  letI := (framework.workEnsemble protocol).measurableSpace
  change MeasureTheory.IsProbabilityMeasure (framework.workEnsemble protocol).measure
  rw [transport.2.2.1]
  exact (framework.isolatedTransport protocol).actual_pushforward_preserves_probability transport.1

theorem full_liouville_transport_normalizes_the_actual_work_ensemble
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (transport : framework.FullHamiltonianTransportAt protocol) :
    (framework.workEnsemble protocol).NormalizedAt := by
  letI := (framework.workEnsemble protocol).measurableSpace
  change MeasureTheory.IsProbabilityMeasure (framework.workEnsemble protocol).measure
  rw [transport.2.2.1]
  exact (framework.combinedTransport protocol).actual_pushforward_preserves_probability transport.1

theorem liouville_transport_gives_the_actual_final_density_integral
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol) (observable : Realization → Real) :
    framework.ensembleAverage protocol observable =
      framework.phaseSpaceIntegral protocol (fun point => framework.finalPhaseDensity protocol point * observable point) := by
  letI := (framework.workEnsemble protocol).measurableSpace
  have transported := (framework.isolatedTransport protocol).liouville_transport_integrates_final_observables
    liouville.1.1 liouville.1.2.1 observable
  have density : ∀ point, framework.finalPhaseDensity protocol point =
      (framework.isolatedTransport protocol).advectedDensity point := by
    intro point
    rw [(liouville.2 point).2, liouville.1.2.2.2]
    rfl
  change (∫ point, observable point ∂(framework.workEnsemble protocol).measure) = _
  rw [liouville.1.2.2.1, transported]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun point => congrArg (fun value => value * observable point) (density point).symm

theorem full_liouville_transport_gives_the_actual_final_density_integral
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (liouville : framework.FullLiouvilleDensityTransportEquation protocol) (observable : Realization → Real) :
    framework.ensembleAverage protocol observable =
      framework.fullPhaseSpaceIntegral protocol (fun point => framework.fullFinalPhaseDensity protocol point * observable point) := by
  letI := (framework.workEnsemble protocol).measurableSpace
  have transported := (framework.combinedTransport protocol).liouville_transport_integrates_final_observables
    liouville.1.1 liouville.1.2.1 observable
  have density : ∀ point, framework.fullFinalPhaseDensity protocol point =
      (framework.combinedTransport protocol).advectedDensity point := by
    intro point
    rw [(liouville.2 point).2, liouville.1.2.2.2]
    rfl
  change (∫ point, observable point ∂(framework.workEnsemble protocol).measure) = _
  rw [liouville.1.2.2.1, transported]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun point => congrArg (fun value => value * observable point) (density point).symm

theorem actual_liouville_transport_derives_equation_six
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol) :
    framework.ExponentialAveragePhaseIntegralEquation protocol :=
  framework.liouville_transport_gives_the_actual_final_density_integral protocol liouville
    (fun point => Real.exp (-framework.beta * framework.work protocol point))

theorem actual_full_liouville_transport_derives_the_work_integral
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (liouville : framework.FullLiouvilleDensityTransportEquation protocol) :
    framework.FullExponentialAveragePhaseIntegralEquation protocol :=
  framework.full_liouville_transport_gives_the_actual_final_density_integral protocol liouville
    (fun point => Real.exp (-framework.beta * framework.work protocol point))

def FullInitialBoltzmannIntegralEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.fullInitialPartitionFunction protocol ∧
    framework.fullPhaseSpaceIntegral protocol
        (fun realization =>
          Real.exp
            (-framework.beta *
              framework.fullInitialHamiltonianValue protocol realization)) =
      framework.fullInitialPartitionFunction protocol

def FullFinalBoltzmannIntegralEquation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.fullFinalPartitionFunction protocol ∧
    framework.fullPhaseSpaceIntegral protocol
        (fun realization =>
          Real.exp
            (-framework.beta *
              framework.fullFinalHamiltonianValue protocol realization)) =
      framework.fullFinalPartitionFunction protocol

/--
Protocols with the same complete endpoint Hamiltonians integrate the
corresponding endpoint Boltzmann factors over the same full phase space.
-/
def FullEndpointBoltzmannIntegralCongruence
    (framework :
      SwitchingFramework Configuration Protocol Realization) : Prop :=
  ∀ first second,
    framework.SameFullHamiltonianEndpoints first second →
      framework.fullPhaseSpaceIntegral first
          (fun realization =>
            Real.exp
              (-framework.beta *
                framework.fullInitialHamiltonianValue first realization)) =
        framework.fullPhaseSpaceIntegral second
          (fun realization =>
            Real.exp
              (-framework.beta *
                framework.fullInitialHamiltonianValue second realization)) ∧
      framework.fullPhaseSpaceIntegral first
          (fun realization =>
            Real.exp
              (-framework.beta *
                framework.fullFinalHamiltonianValue first realization)) =
        framework.fullPhaseSpaceIntegral second
          (fun realization =>
            Real.exp
              (-framework.beta *
                framework.fullFinalHamiltonianValue second realization))

def FullPartitionRatioDefinition
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.fullInitialPartitionFunction protocol ∧
    0 < framework.fullFinalPartitionFunction protocol ∧
      framework.fullPartitionRatio protocol =
        framework.fullFinalPartitionFunction protocol /
          framework.fullInitialPartitionFunction protocol

/-- A canonical system density is strictly positive at every finite-energy state. -/
theorem canonical_initial_density_is_strictly_positive
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (realization : Realization) :
    0 < framework.initialPhaseDensity protocol realization := by
  rw [canonical.2.2 realization]
  exact mul_pos (inv_pos.mpr canonical.1) (Real.exp_pos _)

/-- The source's initial system phase density is a normalized probability density. -/
theorem canonical_initial_density_integrates_to_one
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (integralCongruence : framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling : framework.PhaseSpaceIntegralScaling protocol) :
    framework.phaseSpaceIntegral protocol
        (framework.initialPhaseDensity protocol) = 1 := by
  calc
    framework.phaseSpaceIntegral protocol
          (framework.initialPhaseDensity protocol) =
        framework.phaseSpaceIntegral protocol
          (fun realization =>
            (framework.initialPartitionFunction protocol)⁻¹ *
              Real.exp
                (-framework.beta *
                  framework.initialHamiltonianValue protocol realization)) :=
      integralCongruence _ _ canonical.2.2
    _ = (framework.initialPartitionFunction protocol)⁻¹ *
        framework.phaseSpaceIntegral protocol
          (fun realization =>
            Real.exp
              (-framework.beta *
                framework.initialHamiltonianValue protocol realization)) :=
      integralScaling _ _
    _ = (framework.initialPartitionFunction protocol)⁻¹ *
        framework.initialPartitionFunction protocol := by
      rw [canonical.2.1]
    _ = 1 := inv_mul_cancel₀ (ne_of_gt canonical.1)

/-- The system's source ratio `Z1/Z0` is genuinely positive. -/
theorem system_partition_ratio_is_strictly_positive
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (ratio : framework.SystemPartitionRatioDefinition protocol) :
    0 < framework.systemPartitionRatio protocol := by
  rw [ratio.2.2]
  exact div_pos ratio.2.1 ratio.1

/-- The isolated equation-(8) work average cannot collapse to zero. -/
theorem system_partition_identity_gives_positive_exponential_average
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (ratio : framework.SystemPartitionRatioDefinition protocol)
    (identity :
      framework.ExponentialWorkAverage protocol =
        framework.systemPartitionRatio protocol) :
    0 < framework.ExponentialWorkAverage protocol := by
  rw [identity]
  exact framework.system_partition_ratio_is_strictly_positive protocol ratio

/-- The full system-reservoir canonical density is strictly positive. -/
theorem full_canonical_initial_density_is_strictly_positive
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.FullCanonicalInitialDensityEquation protocol)
    (realization : Realization) :
    0 < framework.fullInitialPhaseDensity protocol realization := by
  rw [canonical.2 realization]
  exact mul_pos (inv_pos.mpr canonical.1) (Real.exp_pos _)

/-- Canonical preparation on the combined phase space is also normalized. -/
theorem full_canonical_initial_density_integrates_to_one
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.FullCanonicalInitialDensityEquation protocol)
    (initialIntegral :
      framework.FullInitialBoltzmannIntegralEquation protocol)
    (integralCongruence :
      framework.FullPhaseSpaceIntegralCongruence protocol)
    (integralScaling : framework.FullPhaseSpaceIntegralScaling protocol) :
    framework.fullPhaseSpaceIntegral protocol
        (framework.fullInitialPhaseDensity protocol) = 1 := by
  calc
    framework.fullPhaseSpaceIntegral protocol
          (framework.fullInitialPhaseDensity protocol) =
        framework.fullPhaseSpaceIntegral protocol
          (fun realization =>
            (framework.fullInitialPartitionFunction protocol)⁻¹ *
              Real.exp
                (-framework.beta *
                  framework.fullInitialHamiltonianValue
                    protocol realization)) :=
      integralCongruence _ _ canonical.2
    _ = (framework.fullInitialPartitionFunction protocol)⁻¹ *
        framework.fullPhaseSpaceIntegral protocol
          (fun realization =>
            Real.exp
              (-framework.beta *
                framework.fullInitialHamiltonianValue
                  protocol realization)) :=
      integralScaling _ _
    _ = (framework.fullInitialPartitionFunction protocol)⁻¹ *
        framework.fullInitialPartitionFunction protocol := by
      rw [initialIntegral.2]
    _ = 1 := inv_mul_cancel₀ (ne_of_gt canonical.1)

/-- The source's exact system-reservoir ratio `Y1/Y0` is positive. -/
theorem full_partition_ratio_is_strictly_positive
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (ratio : framework.FullPartitionRatioDefinition protocol) :
    0 < framework.fullPartitionRatio protocol := by
  rw [ratio.2.2]
  exact div_pos ratio.2.1 ratio.1

/-- The full equation-(9) work average is positive before free-energy transfer. -/
theorem full_partition_identity_gives_positive_exponential_average
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (ratio : framework.FullPartitionRatioDefinition protocol)
    (identity :
      framework.ExponentialWorkAverage protocol =
        framework.fullPartitionRatio protocol) :
    0 < framework.ExponentialWorkAverage protocol := by
  rw [identity]
  exact framework.full_partition_ratio_is_strictly_positive protocol ratio

/--
The combined endpoint partition ratio depends only on the full initial and
final system-reservoir Hamiltonians and the temperature, not on the path or
switching time between them.
-/
def FullPartitionRatioEndpointInvariant
    (framework :
      SwitchingFramework Configuration Protocol Realization) : Prop :=
  ∀ first second,
    framework.SameFullHamiltonianEndpoints first second →
      framework.fullPartitionRatio first =
        framework.fullPartitionRatio second

/--
The weak-coupling equilibrium input used to replace the combined
system-reservoir partition ratio by the system ratio.
-/
def WeakCouplingPartitionReduction
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.sufficientlyWeakSystemReservoirCoupling protocol →
    framework.fullPartitionRatio protocol =
      framework.systemPartitionRatio protocol

def WeakReservoirConditions
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  0 < framework.beta ∧
    framework.finiteClassicalSystem protocol ∧
    framework.admissibleSwitchingProtocol protocol ∧
    framework.classicalRegime protocol ∧
    framework.canonicalInitialPreparation protocol ∧
    framework.workDefinedByGeneralizedForceIntegral protocol ∧
    framework.systemReservoirHamiltonianEmbedding protocol ∧
    framework.reservoirLargeEnoughForCanonicalSystemSampling protocol ∧
    framework.workEqualsTotalEnergyChange protocol ∧
    framework.liouvilleDensityConservation protocol ∧
    framework.sufficientlyWeakSystemReservoirCoupling protocol

theorem weak_reservoir_conditions_retain_large_reservoir_sampling_scope
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (conditions : framework.WeakReservoirConditions protocol) :
    framework.reservoirLargeEnoughForCanonicalSystemSampling protocol := by
  rcases conditions with
    ⟨_betaPositive, _finite, _admissible, _classical,
      _canonicalPreparation, _workDefinition, _embedding,
      largeReservoir, _totalWorkEnergy, _liouvilleConservation,
      _weakCoupling⟩
  exact largeReservoir

/-- The paper's central result, scoped to its declared physical regime. -/
def WeakReservoirJarzynskiLaw
    (framework :
      SwitchingFramework Configuration Protocol Realization) : Prop :=
  ∀ protocol,
    framework.WeakReservoirConditions protocol →
      framework.JarzynskiEquality protocol

/-- Work is the same thermodynamic-integration value on every slow run. -/
def QuasistaticWorkFormula
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ realization,
    framework.work protocol realization =
      framework.thermodynamicIntegrationValue protocol

/--
Every admissible finite-time switching protocol has a quasistatic comparison
that remains in the weak-reservoir regime and has the same system endpoints
and complete system-reservoir endpoint Hamiltonians. The comparison work is
the thermodynamic-integration value, and the established equilibrium identity
identifies that value with the endpoint free-energy difference.
-/
def HasQuasistaticReference
    (framework :
      SwitchingFramework Configuration Protocol Realization) : Prop :=
  ∀ protocol,
    framework.WeakReservoirConditions protocol →
      ∃ reference,
        framework.WeakReservoirConditions reference ∧
          framework.SameEndpointSetup protocol reference ∧
          framework.quasistaticSwitching reference ∧
          framework.QuasistaticWorkFormula reference ∧
          framework.FreeEnergyDifference reference =
            framework.thermodynamicIntegrationValue reference

/--
Every protocol in the weak-reservoir regime has a quasistatic comparison at
the same complete endpoint setup whose exponential work average is already
the endpoint free-energy exponential. This is the source-ordered bridge
between the quasistatic calculation and the later all-path law.
-/
def HasQuasistaticComparisonEquality
    (framework :
      SwitchingFramework Configuration Protocol Realization) : Prop :=
  ∀ protocol,
    framework.WeakReservoirConditions protocol →
      ∃ reference,
        framework.WeakReservoirConditions reference ∧
          framework.SameEndpointSetup protocol reference ∧
          framework.quasistaticSwitching reference ∧
          framework.ExponentialWorkAverage reference =
            Real.exp
              (-framework.beta *
                framework.FreeEnergyDifference protocol)

/-- In the sudden limit, work is the endpoint Hamiltonian difference. -/
def SuddenWorkFormula
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ realization,
    framework.work protocol realization =
      framework.suddenHamiltonianDifference protocol realization

/-- Jensen's exponential inequality specialized to the work ensemble. -/
def ExponentialJensenBound
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  Real.exp
      (-framework.beta *
        framework.ensembleAverage protocol (framework.work protocol)) ≤
    framework.ExponentialWorkAverage protocol

theorem normalized_work_ensemble_derives_exponential_jensen
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (domain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol) :
    framework.ExponentialJensenBound protocol :=
  (framework.workEnsemble protocol).exponential_jensen_for_work _ _
    ((framework.workEnsemble protocol).exponential_domain_and_finite_mean_give_work_moment_domain
      _ _ domain meanDefinition.1)

def MeanWorkBound
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.FreeEnergyDifference protocol ≤ framework.meanWork protocol

def PathwiseWorkBound
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  ∀ realization,
    framework.FreeEnergyDifference protocol ≤
      framework.work protocol realization

def DissipatedWork
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Real :=
  framework.meanWork protocol - framework.FreeEnergyDifference protocol

/--
Exact mathematical output of truncating the work cumulant expansion for a
Gaussian distribution. The physical identification with `Delta F` remains a
separate use of Jarzynski's equality.
-/
def GaussianCumulantCalculation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.MeanWorkDefinition protocol →
    framework.WorkVarianceDefinition protocol →
    framework.gaussianWorkDistribution protocol →
      framework.cumulantExpansionValid protocol →
        framework.ExponentialWorkAverage protocol =
          Real.exp
            (-framework.beta *
              (framework.meanWork protocol -
                framework.beta * framework.workVariance protocol / 2))

/--
Exact output of the Nosé-Hoover extended-phase-space calculation in the
paper. No weak-coupling or chaos premise occurs in this implication.
-/
def NoseHooverPhaseSpaceCalculation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.noseHooverDynamics protocol →
    framework.noseHooverCanonicalInitialDensity protocol →
      framework.noseHooverDensityEvolutionEquation protocol →
        framework.noseHooverAccumulatedWorkEquation protocol →
          framework.JarzynskiEquality protocol

/-- Exact output of the paper's discrete Metropolis extension. -/
def MetropolisCalculation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) : Prop :=
  framework.metropolisDynamics protocol →
    framework.metropolisCanonicalInitialDistribution protocol →
      framework.discreteWorkSumDefinition protocol →
        framework.JarzynskiEquality protocol

def RealizesNonequilibriumWorkContext
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (context :
      PhysicsLogic.Paradigm.FluctuationsAndArrow.NonequilibriumWorkContext
        Protocol) : Prop :=
  (∀ protocol,
      context.exactExponentialIdentity protocol ↔
        framework.JarzynskiEquality protocol) ∧
    ∀ protocol,
      context.averageWorkBound protocol ↔
        framework.MeanWorkBound protocol

def selectedNonequilibriumWorkContext
    (framework :
      SwitchingFramework Configuration Protocol Realization) :
    PhysicsLogic.Paradigm.FluctuationsAndArrow.NonequilibriumWorkContext
      Protocol where
  exactExponentialIdentity := framework.JarzynskiEquality
  averageWorkBound := framework.MeanWorkBound

def selectedProtocolWorkContext
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) :
    PhysicsLogic.Paradigm.FluctuationsAndArrow.NonequilibriumWorkContext
      Unit where
  exactExponentialIdentity := fun _ =>
    framework.JarzynskiEquality protocol
  averageWorkBound := fun _ =>
    framework.MeanWorkBound protocol

theorem exponential_jensen_realizes_generic_convexity_transfer
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    PhysicsLogic.Paradigm.FluctuationsAndArrow.NonequilibriumWorkContext.ConvexityTransfersIdentityToAverageBound
      (framework.selectedProtocolWorkContext protocol) := by
  intro process identity
  cases process
  change framework.JarzynskiEquality protocol at identity
  change framework.MeanWorkBound protocol
  unfold MeanWorkDefinition at meanDefinition
  unfold ExponentialJensenBound at jensen
  unfold JarzynskiEquality at identity
  unfold MeanWorkBound
  rw [meanDefinition.2]
  rw [identity] at jensen
  have exponentBound :=
    Real.exp_le_exp.mp jensen
  nlinarith

theorem canonical_liouville_and_work_energy_give_pointwise_cancellation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol) :
    framework.PointwiseBoltzmannCancellation protocol := by
  intro finalPoint
  have transported := liouville.2 finalPoint
  rw [transported.2,
    canonical.2.2 (framework.initialPointForFinalPoint protocol finalPoint),
    workEnergy finalPoint transported.1]
  calc
    (framework.initialPartitionFunction protocol)⁻¹ *
          Real.exp
            (-framework.beta *
              framework.initialHamiltonianValue protocol
                (framework.initialPointForFinalPoint protocol finalPoint)) *
        Real.exp
          (-framework.beta *
            (framework.finalHamiltonianValue protocol finalPoint -
              framework.initialHamiltonianValue protocol
                (framework.initialPointForFinalPoint protocol finalPoint))) =
        (framework.initialPartitionFunction protocol)⁻¹ *
          (Real.exp
              (-framework.beta *
                framework.initialHamiltonianValue protocol
                  (framework.initialPointForFinalPoint protocol finalPoint)) *
            Real.exp
              (-framework.beta *
                (framework.finalHamiltonianValue protocol finalPoint -
                  framework.initialHamiltonianValue protocol
                    (framework.initialPointForFinalPoint
                      protocol finalPoint)))) := by
          ring
    _ = (framework.initialPartitionFunction protocol)⁻¹ *
          Real.exp
            (-framework.beta *
                framework.initialHamiltonianValue protocol
                  (framework.initialPointForFinalPoint protocol finalPoint) +
              -framework.beta *
                (framework.finalHamiltonianValue protocol finalPoint -
                  framework.initialHamiltonianValue protocol
                    (framework.initialPointForFinalPoint
                      protocol finalPoint))) := by
          rw [Real.exp_add]
    _ = (framework.initialPartitionFunction protocol)⁻¹ *
          Real.exp
            (-framework.beta *
              framework.finalHamiltonianValue protocol finalPoint) := by
          congr 2
          ring

theorem liouville_transport_retains_selected_initial_point_on_unique_trajectory
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol) :
    ∀ finalPoint,
      framework.initialPointForFinalPointFollowsUniqueTrajectoryAt
        protocol finalPoint
          (framework.initialPointForFinalPoint protocol finalPoint) :=
  fun finalPoint => (liouville.2 finalPoint).1

theorem pointwise_cancellation_integrates_to_partition_ratio
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (pointwise :
      framework.PointwiseBoltzmannCancellation protocol) :
    framework.ExponentialWorkAverage protocol =
      framework.systemPartitionRatio protocol := by
  calc
    framework.ExponentialWorkAverage protocol =
        framework.phaseSpaceIntegral protocol (fun realization =>
          framework.finalPhaseDensity protocol realization *
            Real.exp
              (-framework.beta * framework.work protocol realization)) :=
      averageIntegral
    _ = framework.phaseSpaceIntegral protocol (fun realization =>
          (framework.initialPartitionFunction protocol)⁻¹ *
            Real.exp
              (-framework.beta *
                framework.finalHamiltonianValue protocol realization)) := by
      apply integralCongruence
      exact pointwise
    _ = (framework.initialPartitionFunction protocol)⁻¹ *
        framework.phaseSpaceIntegral protocol (fun realization =>
          Real.exp
            (-framework.beta *
              framework.finalHamiltonianValue protocol realization)) :=
      integralScaling _ _
    _ = (framework.initialPartitionFunction protocol)⁻¹ *
        framework.finalPartitionFunction protocol := by
      rw [finalIntegral.2]
    _ = framework.finalPartitionFunction protocol /
        framework.initialPartitionFunction protocol := by
      rw [div_eq_mul_inv]
      ring
    _ = framework.systemPartitionRatio protocol :=
      ratioDefinition.2.2.symm

theorem full_canonical_liouville_and_work_energy_give_pointwise_cancellation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.FullCanonicalInitialDensityEquation protocol)
    (liouville :
      framework.FullLiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.FullWorkEnergyDifferenceEquation protocol) :
    framework.FullPointwiseBoltzmannCancellation protocol := by
  intro finalPoint
  have transported := liouville.2 finalPoint
  rw [transported.2,
    canonical.2 (framework.fullInitialPointForFinalPoint protocol finalPoint),
    workEnergy finalPoint transported.1]
  calc
    (framework.fullInitialPartitionFunction protocol)⁻¹ *
          Real.exp
            (-framework.beta *
              framework.fullInitialHamiltonianValue protocol
                (framework.fullInitialPointForFinalPoint protocol finalPoint)) *
        Real.exp
          (-framework.beta *
            (framework.fullFinalHamiltonianValue protocol finalPoint -
              framework.fullInitialHamiltonianValue protocol
                (framework.fullInitialPointForFinalPoint
                  protocol finalPoint))) =
        (framework.fullInitialPartitionFunction protocol)⁻¹ *
          (Real.exp
              (-framework.beta *
                framework.fullInitialHamiltonianValue protocol
                  (framework.fullInitialPointForFinalPoint
                    protocol finalPoint)) *
            Real.exp
              (-framework.beta *
                (framework.fullFinalHamiltonianValue protocol finalPoint -
                  framework.fullInitialHamiltonianValue
                    protocol
                      (framework.fullInitialPointForFinalPoint
                        protocol finalPoint)))) := by
          ring
    _ = (framework.fullInitialPartitionFunction protocol)⁻¹ *
          Real.exp
            (-framework.beta *
                framework.fullInitialHamiltonianValue protocol
                  (framework.fullInitialPointForFinalPoint
                    protocol finalPoint) +
              -framework.beta *
                (framework.fullFinalHamiltonianValue protocol finalPoint -
                  framework.fullInitialHamiltonianValue
                    protocol
                      (framework.fullInitialPointForFinalPoint
                        protocol finalPoint))) := by
          rw [Real.exp_add]
    _ = (framework.fullInitialPartitionFunction protocol)⁻¹ *
          Real.exp
            (-framework.beta *
              framework.fullFinalHamiltonianValue protocol finalPoint) := by
          congr 2
          ring

theorem full_liouville_transport_retains_selected_initial_point_on_unique_trajectory
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (liouville : framework.FullLiouvilleDensityTransportEquation protocol) :
    ∀ finalPoint,
      framework.fullInitialPointForFinalPointFollowsUniqueTrajectoryAt
        protocol finalPoint
          (framework.fullInitialPointForFinalPoint protocol finalPoint) :=
  fun finalPoint => (liouville.2 finalPoint).1

theorem full_pointwise_cancellation_integrates_to_partition_ratio
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (averageIntegral :
      framework.FullExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.FullPhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.FullPhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FullFinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.FullPartitionRatioDefinition protocol)
    (pointwise :
      framework.FullPointwiseBoltzmannCancellation protocol) :
    framework.ExponentialWorkAverage protocol =
      framework.fullPartitionRatio protocol := by
  calc
    framework.ExponentialWorkAverage protocol =
        framework.fullPhaseSpaceIntegral protocol (fun realization =>
          framework.fullFinalPhaseDensity protocol realization *
            Real.exp
              (-framework.beta * framework.work protocol realization)) :=
      averageIntegral
    _ = framework.fullPhaseSpaceIntegral protocol (fun realization =>
          (framework.fullInitialPartitionFunction protocol)⁻¹ *
            Real.exp
              (-framework.beta *
                framework.fullFinalHamiltonianValue
                  protocol realization)) := by
      apply integralCongruence
      exact pointwise
    _ = (framework.fullInitialPartitionFunction protocol)⁻¹ *
        framework.fullPhaseSpaceIntegral protocol (fun realization =>
          Real.exp
            (-framework.beta *
              framework.fullFinalHamiltonianValue
                protocol realization)) :=
      integralScaling _ _
    _ = (framework.fullInitialPartitionFunction protocol)⁻¹ *
        framework.fullFinalPartitionFunction protocol := by
      rw [finalIntegral.2]
    _ = framework.fullFinalPartitionFunction protocol /
        framework.fullInitialPartitionFunction protocol := by
      rw [div_eq_mul_inv]
      ring
    _ = framework.fullPartitionRatio protocol :=
      ratioDefinition.2.2.symm

theorem endpoint_boltzmann_integrals_yield_partition_ratio_invariance
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (initialIntegral :
      ∀ protocol,
        framework.FullInitialBoltzmannIntegralEquation protocol)
    (finalIntegral :
      ∀ protocol,
        framework.FullFinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      ∀ protocol,
        framework.FullPartitionRatioDefinition protocol)
    (endpointIntegralCongruence :
      framework.FullEndpointBoltzmannIntegralCongruence) :
    framework.FullPartitionRatioEndpointInvariant := by
  intro first second sameHamiltonians
  have integralEqualities :=
    endpointIntegralCongruence first second sameHamiltonians
  have initialPartitionFunctionsEqual :
      framework.fullInitialPartitionFunction first =
        framework.fullInitialPartitionFunction second := by
    rw [← (initialIntegral first).2, ← (initialIntegral second).2]
    exact integralEqualities.1
  have finalPartitionFunctionsEqual :
      framework.fullFinalPartitionFunction first =
        framework.fullFinalPartitionFunction second := by
    rw [← (finalIntegral first).2, ← (finalIntegral second).2]
    exact integralEqualities.2
  calc
    framework.fullPartitionRatio first =
        framework.fullFinalPartitionFunction first /
          framework.fullInitialPartitionFunction first :=
      (ratioDefinition first).2.2
    _ = framework.fullFinalPartitionFunction second /
        framework.fullInitialPartitionFunction second := by
      rw [initialPartitionFunctionsEqual, finalPartitionFunctionsEqual]
    _ = framework.fullPartitionRatio second :=
      (ratioDefinition second).2.2.symm

theorem full_partition_ratio_identity_yields_path_rate_independence
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (first second : Protocol)
    (fullRatio :
      ∀ protocol,
        framework.ExponentialWorkAverage protocol =
          framework.fullPartitionRatio protocol)
    (endpointInvariant :
      framework.FullPartitionRatioEndpointInvariant)
    (sameEndpointSetup : framework.SameEndpointSetup first second) :
    framework.ExponentialWorkAverage first =
      framework.ExponentialWorkAverage second := by
  calc
    framework.ExponentialWorkAverage first =
        framework.fullPartitionRatio first :=
      fullRatio first
    _ = framework.fullPartitionRatio second :=
      endpointInvariant first second sameEndpointSetup.2
    _ = framework.ExponentialWorkAverage second :=
      (fullRatio second).symm

theorem quasistatic_reference_yields_endpoint_exponential_average
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol reference : Protocol)
    (sameEndpoints : framework.SameEndpoints protocol reference)
    (_quasistatic : framework.quasistaticSwitching reference)
    (workFormula : framework.QuasistaticWorkFormula reference)
    (thermodynamicIntegration :
      framework.FreeEnergyDifference reference =
        framework.thermodynamicIntegrationValue reference)
    (averageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          framework.ensembleAverage reference left =
            framework.ensembleAverage reference right)
    (averageConstant :
      ∀ value : Real,
        framework.ensembleAverage reference (fun _ => value) = value) :
    framework.ExponentialWorkAverage reference =
      Real.exp
        (-framework.beta * framework.FreeEnergyDifference protocol) := by
  have freeEnergySame :
      framework.FreeEnergyDifference reference =
        framework.FreeEnergyDifference protocol := by
    rcases sameEndpoints with ⟨sameInitial, sameFinal⟩
    simp [FreeEnergyDifference, sameInitial, sameFinal]
  unfold ExponentialWorkAverage
  calc
    framework.ensembleAverage reference
        (fun realization =>
          Real.exp (-framework.beta * framework.work reference realization)) =
      framework.ensembleAverage reference
        (fun _ =>
          Real.exp
            (-framework.beta *
              framework.thermodynamicIntegrationValue reference)) := by
        apply averageCongruence
        intro realization
        rw [workFormula realization]
    _ = Real.exp
        (-framework.beta *
          framework.thermodynamicIntegrationValue reference) :=
      averageConstant _
    _ = Real.exp
        (-framework.beta * framework.FreeEnergyDifference protocol) := by
      rw [← thermodynamicIntegration, freeEnergySame]

/--
The quasistatic comparison is established before the all-path law: slow work
is constant on the comparison ensemble, and thermodynamic integration fixes
that constant to the endpoint free-energy difference.
-/
theorem quasistatic_references_yield_comparison_equality
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (references : framework.HasQuasistaticReference)
    (averageCongruence :
      ∀ protocol (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          framework.ensembleAverage protocol left =
            framework.ensembleAverage protocol right)
    (averageConstant :
      ∀ protocol (value : Real),
        framework.ensembleAverage protocol (fun _ => value) = value) :
    framework.HasQuasistaticComparisonEquality := by
  intro protocol conditions
  obtain
    ⟨reference, referenceConditions, sameEndpointSetup, quasistatic, workFormula,
      thermodynamicIntegration⟩ :=
    references protocol conditions
  refine
    ⟨reference, referenceConditions, sameEndpointSetup, quasistatic, ?_⟩
  exact
    quasistatic_reference_yields_endpoint_exponential_average
      framework protocol reference sameEndpointSetup.1 quasistatic workFormula
        thermodynamicIntegration (averageCongruence reference)
          (averageConstant reference)

/--
Equation (9) transports the already-established quasistatic comparison
average to every protocol with the same complete endpoint Hamiltonians.
-/
theorem full_partition_ratio_and_quasistatic_comparison_yield_jarzynski_law
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (fullRatio :
      ∀ protocol,
        framework.ExponentialWorkAverage protocol =
          framework.fullPartitionRatio protocol)
    (endpointInvariant :
      framework.FullPartitionRatioEndpointInvariant)
    (comparisons : framework.HasQuasistaticComparisonEquality) :
    framework.WeakReservoirJarzynskiLaw := by
  intro protocol conditions
  obtain
    ⟨reference, _referenceConditions, sameEndpointSetup, _quasistatic,
      referenceAverage⟩ :=
    comparisons protocol conditions
  unfold JarzynskiEquality
  calc
    framework.ExponentialWorkAverage protocol =
        framework.fullPartitionRatio protocol :=
      fullRatio protocol
    _ = framework.fullPartitionRatio reference :=
      endpointInvariant protocol reference sameEndpointSetup.2
    _ = framework.ExponentialWorkAverage reference :=
      (fullRatio reference).symm
    _ = Real.exp
        (-framework.beta * framework.FreeEnergyDifference protocol) :=
      referenceAverage

theorem full_partition_ratio_and_quasistatic_references_yield_jarzynski_law
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (fullRatio :
      ∀ protocol,
        framework.ExponentialWorkAverage protocol =
          framework.fullPartitionRatio protocol)
    (endpointInvariant :
      framework.FullPartitionRatioEndpointInvariant)
    (references : framework.HasQuasistaticReference)
    (averageCongruence :
      ∀ protocol (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          framework.ensembleAverage protocol left =
            framework.ensembleAverage protocol right)
    (averageConstant :
      ∀ protocol (value : Real),
        framework.ensembleAverage protocol (fun _ => value) = value) :
    framework.WeakReservoirJarzynskiLaw :=
  full_partition_ratio_and_quasistatic_comparison_yield_jarzynski_law
    framework fullRatio endpointInvariant
      (quasistatic_references_yield_comparison_equality
        framework references averageCongruence averageConstant)

theorem isolated_hamiltonian_switching_yields_jarzynski
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol) :
    framework.JarzynskiEquality protocol := by
  have pointwise :=
    canonical_liouville_and_work_energy_give_pointwise_cancellation
      framework protocol canonical liouville workEnergy
  have ratio :=
    pointwise_cancellation_integrates_to_partition_ratio
      framework protocol averageIntegral integralCongruence integralScaling
        finalIntegral ratioDefinition pointwise
  unfold JarzynskiEquality
  exact ratio.trans partition

/-- No separately assigned averaging equation or integral axioms are needed:
the finite-time Liouville realization supplies equation (6). -/
theorem actual_isolated_transport_yields_jarzynski
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (finalIntegral : framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition : framework.SystemPartitionRatioDefinition protocol)
    (partition : framework.SystemPartitionRatioEncodesFreeEnergy protocol) :
    framework.JarzynskiEquality protocol :=
  framework.isolated_hamiltonian_switching_yields_jarzynski protocol canonical liouville workEnergy
    (framework.actual_liouville_transport_derives_equation_six protocol liouville)
    (framework.actual_phase_integral_congruence protocol) (framework.actual_phase_integral_scaling protocol)
    finalIntegral ratioDefinition partition

/-- Equation (3) and work-energy balance come from the same actual history;
the existing Liouville and partition deductions then give the work identity. -/
theorem actual_hamiltonian_history_yields_jarzynski {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsHamiltonianHistory protocol history)
    (physical : history.RealizesSwitching)
    (selected : framework.trajectoryWorkFormulaRepresentsAt history.toTrajectoryWorkFormula protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (finalIntegral : framework.FinalBoltzmannIntegralEquation protocol)
    (ratio : framework.SystemPartitionRatioDefinition protocol)
    (partition : framework.SystemPartitionRatioEncodesFreeEnergy protocol) :
    framework.workDefinedByGeneralizedForceIntegral protocol ∧ framework.JarzynskiEquality protocol :=
  ⟨framework.actual_hamiltonian_history_supplies_the_selected_work_formula protocol history represented physical selected,
    framework.actual_isolated_transport_yields_jarzynski protocol canonical liouville
      (framework.actual_hamiltonian_history_supplies_work_energy_balance protocol history represented physical)
      finalIntegral ratio partition⟩

/-- The exact full-space result precedes any weak-coupling reduction to the
reduced system partition function or any quasistatic comparison. -/
theorem actual_combined_transport_yields_full_partition_ratio
    (framework : SwitchingFramework Configuration Protocol Realization) (protocol : Protocol)
    (canonical : framework.FullCanonicalInitialDensityEquation protocol)
    (liouville : framework.FullLiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.FullWorkEnergyDifferenceEquation protocol)
    (finalIntegral : framework.FullFinalBoltzmannIntegralEquation protocol)
    (ratioDefinition : framework.FullPartitionRatioDefinition protocol) :
    framework.ExponentialWorkAverage protocol = framework.fullPartitionRatio protocol :=
  framework.full_pointwise_cancellation_integrates_to_partition_ratio protocol
    (framework.actual_full_liouville_transport_derives_the_work_integral protocol liouville)
    (framework.actual_full_phase_integral_congruence protocol) (framework.actual_full_phase_integral_scaling protocol)
    finalIntegral ratioDefinition
    (framework.full_canonical_liouville_and_work_energy_give_pointwise_cancellation protocol canonical liouville workEnergy)

/-- Exact combined partition ratio from system-controlled work and actual full
Hamilton equations. Neither a large reservoir nor weak coupling is assumed. -/
theorem actual_coupled_history_yields_full_partition_ratio {n : Nat}
    (framework : SwitchingFramework Configuration Protocol (HamiltonianWork.Phase n))
    (protocol : Protocol) (coupling : SystemReservoirCoupling (HamiltonianWork.Phase n))
    (history : HamiltonianWork.SwitchingHistory n)
    (represented : framework.RepresentsCoupledHamiltonianHistory protocol coupling history)
    (decomposition : coupling.DescribesHamiltonian history.hamiltonian) (physical : history.RealizesSwitching)
    (selected : framework.trajectoryWorkFormulaRepresentsAt (coupling.toTrajectoryWorkFormula history) protocol)
    (canonical : framework.FullCanonicalInitialDensityEquation protocol)
    (liouville : framework.FullLiouvilleDensityTransportEquation protocol)
    (finalIntegral : framework.FullFinalBoltzmannIntegralEquation protocol)
    (ratio : framework.FullPartitionRatioDefinition protocol) :
    framework.systemReservoirHamiltonianEmbedding protocol ∧
    framework.workDefinedByGeneralizedForceIntegral protocol ∧
    framework.workEqualsTotalEnergyChange protocol ∧
    framework.ExponentialWorkAverage protocol = framework.fullPartitionRatio protocol :=
  ⟨framework.actual_coupled_history_supplies_hamiltonian_embedding protocol coupling history represented decomposition,
    framework.actual_coupled_history_supplies_the_selected_work_formula protocol coupling history
      represented decomposition physical selected,
    framework.actual_coupled_history_supplies_total_energy_balance protocol coupling history represented decomposition physical,
    framework.actual_combined_transport_yields_full_partition_ratio protocol canonical liouville
      (framework.actual_coupled_history_supplies_full_work_energy_equation protocol coupling history
        represented decomposition physical) finalIntegral ratio⟩

theorem weakly_coupled_reservoir_yields_jarzynski
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.FullCanonicalInitialDensityEquation protocol)
    (liouville :
      framework.FullLiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.FullWorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.FullExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.FullPhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.FullPhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FullFinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.FullPartitionRatioDefinition protocol)
    (weakCoupling :
      framework.sufficientlyWeakSystemReservoirCoupling protocol)
    (reduction : framework.WeakCouplingPartitionReduction protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol) :
    framework.JarzynskiEquality protocol := by
  have pointwise :=
    full_canonical_liouville_and_work_energy_give_pointwise_cancellation
      framework protocol canonical liouville workEnergy
  have fullRatio :=
    full_pointwise_cancellation_integrates_to_partition_ratio
      framework protocol averageIntegral integralCongruence integralScaling
        finalIntegral ratioDefinition pointwise
  unfold JarzynskiEquality
  calc
    framework.ExponentialWorkAverage protocol =
        framework.fullPartitionRatio protocol :=
      fullRatio
    _ = framework.systemPartitionRatio protocol :=
      reduction weakCoupling
    _ = Real.exp
        (-framework.beta * framework.FreeEnergyDifference protocol) :=
      partition

theorem weakly_coupled_reservoir_law_from_full_partition_ratio
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (fullRatio :
      ∀ protocol,
        framework.ExponentialWorkAverage protocol =
          framework.fullPartitionRatio protocol)
    (reduction :
      ∀ protocol, framework.WeakCouplingPartitionReduction protocol)
    (partition :
      ∀ protocol,
        framework.SystemPartitionRatioEncodesFreeEnergy protocol) :
    framework.WeakReservoirJarzynskiLaw := by
  intro protocol conditions
  rcases conditions with
    ⟨_betaPositive, _finite, _admissible, _classical,
      _canonicalPreparation, _workDefinition, _embedding,
      _largeReservoir, _totalWorkEnergy, _liouvilleConservation,
      weakCoupling⟩
  unfold JarzynskiEquality
  calc
    framework.ExponentialWorkAverage protocol =
        framework.fullPartitionRatio protocol :=
      fullRatio protocol
    _ = framework.systemPartitionRatio protocol :=
      reduction protocol weakCoupling
    _ = Real.exp
        (-framework.beta * framework.FreeEnergyDifference protocol) :=
      partition protocol

theorem weakly_coupled_reservoir_law
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (canonical :
      ∀ protocol,
        framework.FullCanonicalInitialDensityEquation protocol)
    (liouville :
      ∀ protocol,
        framework.FullLiouvilleDensityTransportEquation protocol)
    (workEnergy :
      ∀ protocol, framework.FullWorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      ∀ protocol,
        framework.FullExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      ∀ protocol, framework.FullPhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      ∀ protocol, framework.FullPhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      ∀ protocol, framework.FullFinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      ∀ protocol, framework.FullPartitionRatioDefinition protocol)
    (reduction :
      ∀ protocol, framework.WeakCouplingPartitionReduction protocol)
    (partition :
      ∀ protocol,
        framework.SystemPartitionRatioEncodesFreeEnergy protocol) :
    framework.WeakReservoirJarzynskiLaw := by
  apply weakly_coupled_reservoir_law_from_full_partition_ratio
      framework
  · intro protocol
    have pointwise :=
      full_canonical_liouville_and_work_energy_give_pointwise_cancellation
        framework protocol (canonical protocol) (liouville protocol)
          (workEnergy protocol)
    exact
      full_pointwise_cancellation_integrates_to_partition_ratio
        framework protocol (averageIntegral protocol)
          (integralCongruence protocol) (integralScaling protocol)
            (finalIntegral protocol) (ratioDefinition protocol)
              pointwise
  · exact reduction
  · exact partition

theorem exponential_work_average_is_endpoint_independent
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (first second : Protocol)
    (sameEndpoints : framework.SameEndpoints first second)
    (firstEquality : framework.JarzynskiEquality first)
    (secondEquality : framework.JarzynskiEquality second) :
    framework.ExponentialWorkAverage first =
      framework.ExponentialWorkAverage second := by
  rcases sameEndpoints with ⟨sameInitial, sameFinal⟩
  rw [firstEquality, secondEquality]
  simp [FreeEnergyDifference, sameInitial, sameFinal]

theorem free_energy_from_exponential_work_average
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaNonzero : framework.beta ≠ 0)
    (equality : framework.JarzynskiEquality protocol) :
    framework.FreeEnergyDifference protocol =
      -framework.beta⁻¹ *
        Real.log (framework.ExponentialWorkAverage protocol) := by
  rw [equality, Real.log_exp]
  field_simp

theorem quasistatic_limit_recovers_thermodynamic_integration
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (_quasistatic : framework.quasistaticSwitching protocol)
    (workFormula : framework.QuasistaticWorkFormula protocol)
    (averageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          framework.ensembleAverage protocol left =
            framework.ensembleAverage protocol right)
    (averageConstant :
      ∀ value : Real,
        framework.ensembleAverage protocol (fun _ => value) = value)
    (equality : framework.JarzynskiEquality protocol) :
    framework.FreeEnergyDifference protocol =
      framework.thermodynamicIntegrationValue protocol := by
  have exponentialAverage :
      framework.ExponentialWorkAverage protocol =
        Real.exp
          (-framework.beta *
            framework.thermodynamicIntegrationValue protocol) := by
    unfold ExponentialWorkAverage
    calc
      framework.ensembleAverage protocol
          (fun realization =>
            Real.exp (-framework.beta * framework.work protocol realization)) =
          framework.ensembleAverage protocol
            (fun _ =>
              Real.exp
                (-framework.beta *
                  framework.thermodynamicIntegrationValue protocol)) := by
            apply averageCongruence
            intro realization
            rw [workFormula realization]
      _ = Real.exp
          (-framework.beta *
            framework.thermodynamicIntegrationValue protocol) :=
        averageConstant _
  have exponentEquality :
      -framework.beta *
          framework.thermodynamicIntegrationValue protocol =
        -framework.beta * framework.FreeEnergyDifference protocol := by
    apply Real.exp_injective
    exact exponentialAverage.symm.trans equality
  nlinarith

theorem sudden_limit_recovers_free_energy_perturbation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaNonzero : framework.beta ≠ 0)
    (_instantaneous : framework.instantaneousSwitching protocol)
    (_noHardWallException :
      framework.hardWallSuddenLimitExcluded protocol)
    (workFormula : framework.SuddenWorkFormula protocol)
    (averageCongruence :
      ∀ (left right : Realization → Real),
        (∀ realization, left realization = right realization) →
          framework.ensembleAverage protocol left =
            framework.ensembleAverage protocol right)
    (equality : framework.JarzynskiEquality protocol) :
    framework.FreeEnergyDifference protocol =
      -framework.beta⁻¹ *
        Real.log
          (framework.ensembleAverage protocol fun realization =>
            Real.exp
              (-framework.beta *
                framework.suddenHamiltonianDifference protocol realization)) := by
  have averageRewrite :
      framework.ExponentialWorkAverage protocol =
        framework.ensembleAverage protocol (fun realization =>
          Real.exp
            (-framework.beta *
              framework.suddenHamiltonianDifference protocol realization)) := by
    unfold ExponentialWorkAverage
    apply averageCongruence
    intro realization
    rw [workFormula realization]
  rw [← averageRewrite]
  exact
    free_energy_from_exponential_work_average
      framework protocol betaNonzero equality

theorem jarzynski_and_jensen_imply_mean_work_bound
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (equality : framework.JarzynskiEquality protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    framework.MeanWorkBound protocol :=
  PhysicsLogic.Paradigm.FluctuationsAndArrow.exact_ensemble_identity_yields_average_bound_through_convexity
    (framework.selectedProtocolWorkContext protocol) () equality
      (framework.exponential_jensen_realizes_generic_convexity_transfer
        protocol betaPositive meanDefinition jensen)

theorem mean_work_bound_gives_nonnegative_dissipated_work
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (bound : framework.MeanWorkBound protocol) :
    0 ≤ framework.DissipatedWork protocol := by
  unfold MeanWorkBound at bound
  unfold DissipatedWork
  linarith

theorem jarzynski_and_gaussian_cumulants_give_fluctuation_dissipation_relation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (equality : framework.JarzynskiEquality protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (varianceDefinition : framework.WorkVarianceDefinition protocol)
    (gaussian : framework.gaussianWorkDistribution protocol)
    (cumulants : framework.cumulantExpansionValid protocol)
    (calculation : framework.GaussianCumulantCalculation protocol) :
    framework.DissipatedWork protocol =
      framework.beta * framework.workVariance protocol / 2 := by
  have gaussianAverage :=
    calculation meanDefinition varianceDefinition gaussian cumulants
  have exponentEquality :
      -framework.beta *
          (framework.meanWork protocol -
            framework.beta * framework.workVariance protocol / 2) =
        -framework.beta * framework.FreeEnergyDifference protocol := by
    apply Real.exp_injective
    exact gaussianAverage.symm.trans equality
  have freeEnergyFormula :
      framework.FreeEnergyDifference protocol =
        framework.meanWork protocol -
          framework.beta * framework.workVariance protocol / 2 := by
    nlinarith
  unfold DissipatedWork
  linarith

theorem gaussian_fluctuation_dissipation_uses_the_actual_work_variance
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (betaPositive : 0 < framework.beta)
    (equality : framework.JarzynskiEquality protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (varianceDefinition : framework.WorkVarianceDefinition protocol)
    (gaussian : framework.gaussianWorkDistribution protocol)
    (cumulants : framework.cumulantExpansionValid protocol)
    (calculation : framework.GaussianCumulantCalculation protocol) :
    letI := (framework.workEnsemble protocol).measurableSpace
    framework.DissipatedWork protocol = framework.beta *
      ProbabilityTheory.variance (framework.work protocol) (framework.workEnsemble protocol).measure / 2 := by
  rw [framework.jarzynski_and_gaussian_cumulants_give_fluctuation_dissipation_relation protocol
    betaPositive equality meanDefinition varianceDefinition gaussian cumulants calculation,
    varianceDefinition.2.2]

theorem nose_hoover_switching_yields_jarzynski_without_weak_coupling
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (dynamics : framework.noseHooverDynamics protocol)
    (canonical :
      framework.noseHooverCanonicalInitialDensity protocol)
    (densityEquation :
      framework.noseHooverDensityEvolutionEquation protocol)
    (workEquation :
      framework.noseHooverAccumulatedWorkEquation protocol)
    (calculation : framework.NoseHooverPhaseSpaceCalculation protocol) :
    framework.JarzynskiEquality protocol :=
  calculation dynamics canonical densityEquation workEquation

theorem metropolis_switching_yields_jarzynski
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (dynamics : framework.metropolisDynamics protocol)
    (canonical :
      framework.metropolisCanonicalInitialDistribution protocol)
    (workSum : framework.discreteWorkSumDefinition protocol)
    (calculation : framework.MetropolisCalculation protocol) :
    framework.JarzynskiEquality protocol :=
  calculation dynamics canonical workSum

/-- The practical warning needs a quantitative sampling-risk assessment for
the selected budget. It does not deny all finite counts or asymptotic consistency. -/
def RareEventSamplingRiskAssessment
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (plan : FiniteWorkSamplingPlan (framework.workEnsemble protocol)) : Prop :=
  plan.RareLowWorkDominance framework.beta (framework.work protocol) →
    plan.BudgetFailureBounds framework.beta (framework.work protocol)

theorem rare_event_risk_bounds_obstruct_only_sampling_within_the_declared_budget
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (plan : FiniteWorkSamplingPlan (framework.workEnsemble protocol))
    (domain : plan.SamplingDomain framework.beta (framework.work protocol))
    (rareEvents : plan.RareLowWorkDominance framework.beta (framework.work protocol))
    (assessment : framework.RareEventSamplingRiskAssessment protocol plan) :
    plan.NoAffordableReliableCount framework.beta (framework.work protocol) := by
  obtain ⟨_beta, _ensemble, _measurable, _laws, positiveBudget, _accuracy⟩ := domain
  exact plan.budget_failure_bounds_exclude_only_affordable_reliable_counts
    framework.beta (framework.work protocol) positiveBudget (assessment rareEvents)

/-- The original p. 9 convergence claim is a mathematical input about actual
repeated-trial laws. Independence with a finite exponential second moment is
one sufficient realization, not an extra assumption on every exact identity. -/
def ExponentialSamplingConsistencyCalculation
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (plan : FiniteWorkSamplingPlan (framework.workEnsemble protocol)) : Prop :=
  plan.SamplingDomain framework.beta (framework.work protocol) →
    plan.ExponentialMeanConsistent framework.beta (framework.work protocol)

theorem actual_work_sampling_consistency_gives_free_energy_consistency
    (framework : SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) (plan : FiniteWorkSamplingPlan (framework.workEnsemble protocol))
    (domain : plan.SamplingDomain framework.beta (framework.work protocol))
    (equality : framework.JarzynskiEquality protocol)
    (calculation : framework.ExponentialSamplingConsistencyCalculation protocol plan) :
    plan.FreeEnergyConsistent framework.beta (framework.FreeEnergyDifference protocol) (framework.work protocol) :=
  plan.consistency_of_the_exponential_mean_transfers_through_the_logarithm
    framework.beta (framework.FreeEnergyDifference protocol) (framework.work protocol)
    domain.1 equality (calculation domain)

theorem realizes_generic_nonequilibrium_work_semantics
    (framework :
      SwitchingFramework Configuration Protocol Realization) :
    framework.RealizesNonequilibriumWorkContext
      framework.selectedNonequilibriumWorkContext := by
  constructor
  · intro protocol
    rfl
  · intro protocol
    rfl

open PhysicsLogic.Framework

/--
Raw paper-local inputs constituting Jarzynski's Hamiltonian derivation of the
exponential-work identity and average-work bound. The token stores neither a
shared applicable route nor an established or nonvacuous endpoint.
-/
def JarzynskiHamiltonianAverageWorkDerivationObtains
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) :
    JarzynskiHamiltonianAverageWorkDerivation → Prop
  | .canonicalHamiltonianLiouvillePartitionRatioAndJensen =>
      0 < framework.beta ∧
        framework.finiteClassicalSystem protocol ∧
          framework.admissibleSwitchingProtocol protocol ∧
            framework.canonicalInitialPreparation protocol ∧
              framework.SystemPartitionRatioEncodesFreeEnergy protocol ∧
                framework.workDefinedByGeneralizedForceIntegral protocol ∧
                  framework.NormalizedExponentialWorkEnsembleAt protocol ∧
                  framework.CanonicalInitialDensityEquation protocol ∧
                    framework.LiouvilleDensityTransportEquation protocol ∧
                      framework.WorkEnergyDifferenceEquation protocol ∧
                        framework.ExponentialAveragePhaseIntegralEquation
                            protocol ∧
                          framework.PhaseSpaceIntegralCongruence protocol ∧
                            framework.PhaseSpaceIntegralScaling protocol ∧
                              framework.FinalBoltzmannIntegralEquation
                                  protocol ∧
                                framework.SystemPartitionRatioDefinition
                                    protocol ∧
                                  framework.MeanWorkDefinition protocol ∧
                                    framework.ExponentialJensenBound protocol

/--
The shared technical context retains the work, averaging, free-energy, and
mean-work assignments together with the route-used setup predicates, while
leaving Jarzynski's Hamiltonian phase-space derivation paper-local.
-/
def toNonequilibriumWorkIdentityContext
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) :
    NonequilibriumWorkIdentityContext Protocol Realization where
  selectedProcess := protocol
  beta := framework.beta
  work := framework.work
  ensemble := framework.workEnsemble
  freeEnergyDifference := framework.FreeEnergyDifference
  meanWork := framework.meanWork
  finiteClassicalSystem := framework.finiteClassicalSystem
  admissibleNonequilibriumProcess :=
    framework.admissibleSwitchingProtocol
  canonicalInitialPreparation := framework.canonicalInitialPreparation
  equilibriumReferenceFreeEnergies :=
    framework.SystemPartitionRatioEncodesFreeEnergy
  workObservableDefined :=
    framework.workDefinedByGeneralizedForceIntegral

def sharedNonequilibriumWorkModel
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) :
    NonequilibriumWorkCalculationModel Protocol Realization :=
  (framework.toNonequilibriumWorkIdentityContext protocol).selectedModel

theorem nonequilibrium_work_model_retains_paper_semantics
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.SelectedNonequilibriumWorkSemanticsAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  rfl

theorem jarzynski_inputs_realize_shared_nonequilibrium_work_setup
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.SelectedSetupAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  ⟨betaPositive, finite, admissible, canonicalPreparation,
    partition, workDefinition, ensembleDomain⟩

theorem hamiltonian_transport_realizes_shared_work_identity_calculation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.IdentityCalculationAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  intro sharedSetup
  change framework.JarzynskiEquality protocol
  exact
    framework.isolated_hamiltonian_switching_yields_jarzynski
      protocol canonical liouville workEnergy averageIntegral
        integralCongruence integralScaling finalIntegral ratioDefinition
          sharedSetup.2.2.2.2.1

theorem exponential_jensen_realizes_shared_work_convexity_bridge
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.ConvexityBridgeAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  intro sharedSetup meanDefinition identity
  change framework.MeanWorkDefinition protocol at meanDefinition
  change framework.JarzynskiEquality protocol at identity
  change framework.MeanWorkBound protocol
  exact
    framework.jarzynski_and_jensen_imply_mean_work_bound
      protocol sharedSetup.1 identity meanDefinition jensen

theorem jarzynski_inputs_make_shared_nonequilibrium_work_route_applicable
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.MeanWorkBoundRouteApplicableAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  let shared := framework.toNonequilibriumWorkIdentityContext protocol
  have selected :=
    framework.nonequilibrium_work_model_retains_paper_semantics protocol
  have setup :=
    framework.jarzynski_inputs_realize_shared_nonequilibrium_work_setup
      protocol betaPositive finite admissible canonicalPreparation
        partition workDefinition ensembleDomain
  have identityCalculation :=
    framework
      |>.hamiltonian_transport_realizes_shared_work_identity_calculation
        protocol canonical liouville workEnergy averageIntegral
          integralCongruence integralScaling finalIntegral ratioDefinition
  have identityRoute :=
    shared.setup_and_identity_calculation_make_identity_route_applicable
      selected setup identityCalculation
  have convexity :=
    framework.exponential_jensen_realizes_shared_work_convexity_bridge
      protocol jensen
  exact
    shared
      |>.identity_route_mean_definition_and_convexity_make_bound_route_applicable
        identityRoute meanDefinition convexity

/--
Jarzynski's canonical-density, Liouville-transport, work-energy, phase-space,
partition-ratio, mean-definition, and Jensen route directly realizes the
shared derivational reduction from the exact ensemble identity to the
average-work bound.

Primary-source anchors: original author TeX lines 201-269 for the Hamiltonian
identity calculation and lines 370-379 for the convexity inference.
-/
theorem jarzynski_hamiltonian_route_realizes_shared_average_work_derivational_reduction
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectAverageWorkDerivationalReductionAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  (framework.toNonequilibriumWorkIdentityContext protocol)
    |>.applicable_bound_route_realizes_average_work_derivational_reduction
      (framework.jarzynski_inputs_make_shared_nonequilibrium_work_route_applicable
        protocol betaPositive finite admissible canonicalPreparation
          partition workDefinition ensembleDomain canonical liouville workEnergy
            averageIntegral integralCongruence integralScaling finalIntegral
              ratioDefinition meanDefinition jensen)

/--
Jarzynski's raw Hamiltonian route structurally explains the selected
free-energy/mean-work bound without consuming an established work result or
derivational-reduction endpoint.
-/
theorem
    jarzynski_hamiltonian_inputs_realize_structural_nonequilibrium_work_explanation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectStructuralNonequilibriumWorkExplanationAt
        (framework.sharedNonequilibriumWorkModel protocol) :=
  (framework.toNonequilibriumWorkIdentityContext protocol)
    |>.applicable_bound_route_realizes_structural_nonequilibrium_work_explanation
      (framework.jarzynski_inputs_make_shared_nonequilibrium_work_route_applicable
        protocol betaPositive finite admissible canonicalPreparation
          partition workDefinition ensembleDomain canonical liouville workEnergy
            averageIntegral integralCongruence integralScaling finalIntegral
              ratioDefinition meanDefinition jensen)

/--
Jarzynski's typed Hamiltonian derivation reconstructs the raw shared bound
route without storing an established endpoint or ordinary explanation.
-/
theorem
    jarzynski_source_derivation_makes_shared_work_route_applicable
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (source :
      framework.JarzynskiHamiltonianAverageWorkDerivationObtains protocol
        .canonicalHamiltonianLiouvillePartitionRatioAndJensen) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.MeanWorkBoundRouteApplicableAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  rcases source with
    ⟨betaPositive, finite, admissible, canonicalPreparation, partition,
      workDefinition, ensembleDomain, canonical, liouville, workEnergy, averageIntegral,
      integralCongruence, integralScaling, finalIntegral, ratioDefinition,
      meanDefinition, jensen⟩
  exact
    framework.jarzynski_inputs_make_shared_nonequilibrium_work_route_applicable
      protocol betaPositive finite admissible canonicalPreparation
        partition workDefinition ensembleDomain canonical liouville workEnergy
          averageIntegral integralCongruence integralScaling finalIntegral
            ratioDefinition meanDefinition jensen

/--
Jarzynski's typed Hamiltonian derivation realizes the source-sensitive work
explanation while remaining distinct from Crooks's forward/reverse route.
-/
theorem
    jarzynski_source_inputs_realize_source_structural_nonequilibrium_work_explanation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (source :
      framework.JarzynskiHamiltonianAverageWorkDerivationObtains protocol
        .canonicalHamiltonianLiouvillePartitionRatioAndJensen) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectSourceStructuralNonequilibriumWorkExplanationAt
        (framework.sharedNonequilibriumWorkModel protocol)
        .canonicalHamiltonianLiouvillePartitionRatioAndJensen
        (framework.JarzynskiHamiltonianAverageWorkDerivationObtains
          protocol) := by
  apply
    framework.toNonequilibriumWorkIdentityContext protocol
      |>.source_derivation_and_applicable_bound_route_realize_source_structural_nonequilibrium_work_explanation
        .canonicalHamiltonianLiouvillePartitionRatioAndJensen
        (framework.JarzynskiHamiltonianAverageWorkDerivationObtains
          protocol)
  · exact source
  · exact
      framework.jarzynski_source_derivation_makes_shared_work_route_applicable
        protocol source

/--
Jarzynski's raw Hamiltonian inputs realize a source-sensitive average-work
derivational reduction without identifying this calculation with Crooks's
forward/reverse path-weight route.

Primary-source anchors: original author TeX lines 201-269 for canonical
density, Liouville transport, work-energy change, and the partition ratio;
lines 370-379 for the convexity inference.
-/
theorem
    jarzynski_source_inputs_realize_source_average_work_derivational_reduction
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.DirectSourceAverageWorkDerivationalReductionAt
        (framework.sharedNonequilibriumWorkModel protocol)
        .canonicalHamiltonianLiouvillePartitionRatioAndJensen
        (framework.JarzynskiHamiltonianAverageWorkDerivationObtains
          protocol) := by
  have route :=
    framework.jarzynski_inputs_make_shared_nonequilibrium_work_route_applicable
      protocol betaPositive finite admissible canonicalPreparation
        partition workDefinition ensembleDomain canonical liouville workEnergy
          averageIntegral integralCongruence integralScaling finalIntegral
            ratioDefinition meanDefinition jensen
  exact
    framework.toNonequilibriumWorkIdentityContext protocol
      |>.source_derivation_and_applicable_bound_route_realize_source_average_work_derivational_reduction
        .canonicalHamiltonianLiouvillePartitionRatioAndJensen
        (framework.JarzynskiHamiltonianAverageWorkDerivationObtains
          protocol)
        ⟨betaPositive, finite, admissible, canonicalPreparation, partition,
          workDefinition, ensembleDomain, canonical, liouville, workEnergy, averageIntegral,
          integralCongruence, integralScaling, finalIntegral, ratioDefinition,
          meanDefinition, jensen⟩ route

theorem jarzynski_hamiltonian_route_realizes_shared_nonequilibrium_work_result
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.EstablishedExponentialWorkIdentityAndBoundAt
        (framework.sharedNonequilibriumWorkModel protocol) := by
  have selected :=
    framework.nonequilibrium_work_model_retains_paper_semantics protocol
  have setup :=
    framework.jarzynski_inputs_realize_shared_nonequilibrium_work_setup
      protocol betaPositive finite admissible canonicalPreparation
        partition workDefinition ensembleDomain
  have identityCalculation :=
    framework
      |>.hamiltonian_transport_realizes_shared_work_identity_calculation
        protocol canonical liouville workEnergy averageIntegral
          integralCongruence integralScaling finalIntegral ratioDefinition
  have identity := identityCalculation setup
  have convexity :=
    framework.exponential_jensen_realizes_shared_work_convexity_bridge
      protocol jensen
  have bound := convexity setup meanDefinition identity
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1, setup.2.2.2.2.2.2,
      identity, meanDefinition, bound⟩

/--
Jarzynski's original author TeX states the exponential-work identity in
iden1.tex lines 78-90, derives it from isolated Hamiltonian transport in
lines 201-269, and obtains the mean-work inequality by exponential convexity
in lines 370-379. The completed paper-local route therefore exhibits one
direct shared process where the positive-temperature setup, exact identity,
mean-work definition, and bound all hold together.
-/
theorem
    jarzynski_hamiltonian_route_exhibits_nonvacuous_shared_nonequilibrium_work_identity_and_bound
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    framework.sharedNonequilibriumWorkModel protocol
      |>.NonvacuousNonequilibriumWorkIdentityAndBoundAt :=
  (framework
    |>.jarzynski_hamiltonian_route_realizes_shared_nonequilibrium_work_result
      protocol betaPositive finite admissible canonicalPreparation
        partition workDefinition ensembleDomain canonical liouville workEnergy
          averageIntegral integralCongruence integralScaling
            finalIntegral ratioDefinition meanDefinition jensen).2

inductive JarzynskiWorkTheory where
  | isolatedHamiltonianSwitching
deriving DecidableEq

inductive JarzynskiWorkWorld where
  | selectedSwitchingEnsemble
deriving DecidableEq

def toNonequilibriumWorkInterpretation
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol) :
    NonequilibriumWorkInterpretation
      JarzynskiWorkTheory JarzynskiWorkWorld Protocol Realization where
  theoryUsesNonequilibriumWorkModel := fun theory model =>
    theory = .isolatedHamiltonianSwitching ∧
      model = framework.sharedNonequilibriumWorkModel protocol ∧
        framework.classicalRegime model.process ∧
          framework.isolatedHamiltonianEvolution model.process ∧
            framework.liouvilleDensityConservation model.process
  nonequilibriumWorkModelRepresentsWorld := fun model world =>
    world = .selectedSwitchingEnsemble ∧
      model = framework.sharedNonequilibriumWorkModel protocol ∧
        framework.finiteClassicalSystem model.process ∧
          framework.admissibleSwitchingProtocol model.process ∧
            framework.canonicalInitialPreparation model.process
  theoryClaim := fun _ model claim =>
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.NonequilibriumWorkClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.NonequilibriumWorkClaimHoldsAt model claim

theorem jarzynski_model_inputs_establish_theory_model_grounding
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (classical : framework.classicalRegime protocol)
    (isolated : framework.isolatedHamiltonianEvolution protocol)
    (liouvilleConservation :
      framework.liouvilleDensityConservation protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.TheoryModelGroundingAt
        (framework.toNonequilibriumWorkInterpretation protocol)
          .isolatedHamiltonianSwitching
          .selectedSwitchingEnsemble
          (framework.sharedNonequilibriumWorkModel protocol) := by
  let shared := framework.toNonequilibriumWorkIdentityContext protocol
  let model := framework.sharedNonequilibriumWorkModel protocol
  have selected :=
    framework.nonequilibrium_work_model_retains_paper_semantics protocol
  have setup :=
    framework.jarzynski_inputs_realize_shared_nonequilibrium_work_setup
      protocol betaPositive finite admissible canonicalPreparation
        partition workDefinition ensembleDomain
  have theoryUses :
      (framework.toNonequilibriumWorkInterpretation protocol)
        |>.theoryUsesNonequilibriumWorkModel
          .isolatedHamiltonianSwitching model :=
    ⟨rfl, selected, classical, isolated, liouvilleConservation⟩
  have represents :
      (framework.toNonequilibriumWorkInterpretation protocol)
        |>.nonequilibriumWorkModelRepresentsWorld
          model .selectedSwitchingEnsemble :=
    ⟨rfl, selected, finite, admissible, canonicalPreparation⟩
  apply
    shared.theory_model_inputs_establish_grounding
      (framework.toNonequilibriumWorkInterpretation protocol)
  · exact ⟨selected, setup⟩
  · exact theoryUses
  · exact represents
  · intro _claim conclusion
    exact conclusion
  · intro _claim conclusion
    exact conclusion

theorem jarzynski_hamiltonian_route_establishes_grounded_shared_result
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (betaPositive : 0 < framework.beta)
    (finite : framework.finiteClassicalSystem protocol)
    (admissible : framework.admissibleSwitchingProtocol protocol)
    (canonicalPreparation :
      framework.canonicalInitialPreparation protocol)
    (partition :
      framework.SystemPartitionRatioEncodesFreeEnergy protocol)
    (workDefinition :
      framework.workDefinedByGeneralizedForceIntegral protocol)
    (ensembleDomain : framework.NormalizedExponentialWorkEnsembleAt protocol)
    (classical : framework.classicalRegime protocol)
    (isolated : framework.isolatedHamiltonianEvolution protocol)
    (liouvilleConservation :
      framework.liouvilleDensityConservation protocol)
    (canonical : framework.CanonicalInitialDensityEquation protocol)
    (liouville : framework.LiouvilleDensityTransportEquation protocol)
    (workEnergy : framework.WorkEnergyDifferenceEquation protocol)
    (averageIntegral :
      framework.ExponentialAveragePhaseIntegralEquation protocol)
    (integralCongruence :
      framework.PhaseSpaceIntegralCongruence protocol)
    (integralScaling :
      framework.PhaseSpaceIntegralScaling protocol)
    (finalIntegral :
      framework.FinalBoltzmannIntegralEquation protocol)
    (ratioDefinition :
      framework.SystemPartitionRatioDefinition protocol)
    (meanDefinition : framework.MeanWorkDefinition protocol)
    (jensen : framework.ExponentialJensenBound protocol) :
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
        (framework.toNonequilibriumWorkInterpretation protocol)
          .isolatedHamiltonianSwitching
          .selectedSwitchingEnsemble
          (framework.sharedNonequilibriumWorkModel protocol) := by
  have established :=
    framework
      |>.jarzynski_hamiltonian_route_realizes_shared_nonequilibrium_work_result
        protocol betaPositive finite admissible canonicalPreparation
          partition workDefinition ensembleDomain canonical liouville workEnergy
            averageIntegral integralCongruence integralScaling
              finalIntegral ratioDefinition meanDefinition jensen
  exact
    (framework.toNonequilibriumWorkIdentityContext protocol)
      |>.established_work_result_and_grounding_establish_grounded_result
        established
        (framework
          |>.jarzynski_model_inputs_establish_theory_model_grounding
            protocol betaPositive finite admissible canonicalPreparation
              partition workDefinition ensembleDomain classical isolated
                liouvilleConservation)

theorem grounded_jarzynski_work_result_transfers_every_shared_claim
    (framework :
      SwitchingFramework Configuration Protocol Realization)
    (protocol : Protocol)
    (grounded :
      (framework.toNonequilibriumWorkIdentityContext protocol)
        |>.TheoryModelGroundedExponentialWorkIdentityAndBoundAt
          (framework.toNonequilibriumWorkInterpretation protocol)
          .isolatedHamiltonianSwitching
          .selectedSwitchingEnsemble
          (framework.sharedNonequilibriumWorkModel protocol)) :
    ∀ claim,
      ((framework.toNonequilibriumWorkIdentityContext protocol)
        |>.toTheoryModelContext
          (framework.toNonequilibriumWorkInterpretation protocol)
        |>.theoryEntails
          (NonequilibriumWorkIdentityContext.nonequilibriumWorkTheoryAt
            JarzynskiWorkTheory.isolatedHamiltonianSwitching
            (framework.sharedNonequilibriumWorkModel protocol))
          claim ()) ∧
        ((framework.toNonequilibriumWorkIdentityContext protocol)
          |>.toTheoryModelContext
            (framework.toNonequilibriumWorkInterpretation protocol)
          |>.trueIn
            (NonequilibriumWorkIdentityContext.nonequilibriumWorkWorldAt
              JarzynskiWorkWorld.selectedSwitchingEnsemble
              (framework.sharedNonequilibriumWorkModel protocol))
            claim ()) :=
  (framework.toNonequilibriumWorkIdentityContext protocol)
    |>.grounded_work_result_transfers_all_shared_claims grounded


/-! ## Finite discrete-work realization

The original Metropolis paragraph permits a finite-state specialization.
Its primitive transition probabilities and controlled energy changes now
produce the calculation input, rather than merely naming its result.
This does not identify all Gibbs-preserving updates with Metropolis dynamics.
-/

section FiniteProtocol

open PhysicsLogic.Framework

variable {State : Type uRealization} [Fintype State] [Nonempty State] {steps : Nat}

def FiniteWorkProtocolRepresentationAt
    (framework : SwitchingFramework Configuration Protocol (FiniteDrivenWork.History State steps))
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt) : Prop :=
  framework.beta = data.beta ∧
    framework.freeEnergy (framework.initialConfiguration protocol) = (data.canonicalAt 0).freeEnergy ∧
      framework.freeEnergy (framework.finalConfiguration protocol) =
        (data.canonicalAt (Fin.last steps)).freeEnergy ∧
        framework.work protocol = data.work ∧ framework.workEnsemble protocol = data.ensemble rows ∧
          framework.meanWork protocol = (data.ensemble rows).expectation data.work

theorem finite_canonical_updates_derive_the_paper_work_identity_and_mean_bound
    (framework : SwitchingFramework Configuration Protocol (FiniteDrivenWork.History State steps))
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt)
    (preserving : data.GibbsPreservingStepsAt) (positiveBeta : 0 < data.beta)
    (representation : framework.FiniteWorkProtocolRepresentationAt protocol data rows) :
    data.NonvacuousFiniteDrivenWorkAt ∧ framework.JarzynskiEquality protocol ∧ framework.MeanWorkBound protocol := by
  rcases representation with ⟨beta, initialFreeEnergy, finalFreeEnergy, work, ensemble, mean⟩
  refine ⟨data.canonical_preparation_and_actual_updates_realize_nonvacuous_driven_work preserving positiveBeta,
    ?_, ?_⟩
  · unfold JarzynskiEquality ExponentialWorkAverage ensembleAverage FreeEnergyDifference
    rw [beta, work, ensemble, initialFreeEnergy, finalFreeEnergy]
    exact data.gibbs_preserving_driving_derives_exponential_work_identity preserving (ne_of_gt positiveBeta)
  · unfold MeanWorkBound FreeEnergyDifference
    rw [initialFreeEnergy, finalFreeEnergy, mean]
    exact data.gibbs_preserving_driving_derives_mean_work_bound preserving positiveBeta

theorem finite_work_readouts_define_a_genuine_ensemble_mean
    (framework : SwitchingFramework Configuration Protocol (FiniteDrivenWork.History State steps))
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt)
    (representation : framework.FiniteWorkProtocolRepresentationAt protocol data rows) :
    framework.MeanWorkDefinition protocol := by
  rcases representation with ⟨_beta, _initial, _final, work, ensemble, mean⟩
  unfold MeanWorkDefinition ensembleAverage
  rw [work, ensemble, mean]
  exact ⟨(data.finite_protocol_ensemble_has_genuine_work_moments rows).2.1, rfl⟩

theorem actual_finite_updates_supply_the_discrete_metropolis_calculation
    (framework : SwitchingFramework Configuration Protocol (FiniteDrivenWork.History State steps))
    (protocol : Protocol) (data : FiniteDrivenWork.Data State steps) (rows : data.StochasticStepsAt)
    (preserving : data.GibbsPreservingStepsAt) (positiveBeta : 0 < data.beta)
    (representation : framework.FiniteWorkProtocolRepresentationAt protocol data rows) :
    framework.MetropolisCalculation protocol := by
  intro _metropolis _canonical _work
  exact (framework.finite_canonical_updates_derive_the_paper_work_identity_and_mean_bound
    protocol data rows preserving positiveBeta representation).2.1

end FiniteProtocol

end SwitchingFramework

namespace Countermodels

/-- Scalar source data separating a canonical formula from its probability domain. -/
structure ReducedCanonicalNormalizationReadout where
  partitionValue : Real
  boltzmannIntegralValue : Real
  boltzmannWeightValue : Real
  phaseDensityValue : Real
  phaseDensityIntegralValue : Real

def HasFormalCanonicalDensity
    (readout : ReducedCanonicalNormalizationReadout) : Prop :=
  0 < readout.boltzmannWeightValue ∧
    readout.phaseDensityValue =
      readout.partitionValue⁻¹ * readout.boltzmannWeightValue

def HasFormalPartitionIntegral
    (readout : ReducedCanonicalNormalizationReadout) : Prop :=
  readout.boltzmannIntegralValue = readout.partitionValue

def HasPositiveCanonicalPartition
    (readout : ReducedCanonicalNormalizationReadout) : Prop :=
  0 < readout.partitionValue

def HasNormalizedCanonicalDensity
    (readout : ReducedCanonicalNormalizationReadout) : Prop :=
  readout.phaseDensityIntegralValue = 1

def HasPositiveCanonicalDensity
    (readout : ReducedCanonicalNormalizationReadout) : Prop :=
  0 < readout.phaseDensityValue

def zeroPartitionFormalCanonicalDensity :
    ReducedCanonicalNormalizationReadout where
  partitionValue := 0
  boltzmannIntegralValue := 0
  boltzmannWeightValue := 1
  phaseDensityValue := 0
  phaseDensityIntegralValue := 0

def positivePartitionWithoutNormalizedDensity :
    ReducedCanonicalNormalizationReadout where
  partitionValue := 1
  boltzmannIntegralValue := 1
  boltzmannWeightValue := 1
  phaseDensityValue := 1
  phaseDensityIntegralValue := 2

def normalizedPhysicalCanonicalDensity :
    ReducedCanonicalNormalizationReadout where
  partitionValue := 2
  boltzmannIntegralValue := 2
  boltzmannWeightValue := 1
  phaseDensityValue := 1 / 2
  phaseDensityIntegralValue := 1

theorem normalized_physical_canonical_density_is_nonvacuously_realized :
    HasFormalCanonicalDensity normalizedPhysicalCanonicalDensity ∧
      HasFormalPartitionIntegral normalizedPhysicalCanonicalDensity ∧
        HasPositiveCanonicalPartition normalizedPhysicalCanonicalDensity ∧
          HasNormalizedCanonicalDensity normalizedPhysicalCanonicalDensity ∧
            HasPositiveCanonicalDensity normalizedPhysicalCanonicalDensity := by
  norm_num [HasFormalCanonicalDensity, HasFormalPartitionIntegral,
    HasPositiveCanonicalPartition, HasNormalizedCanonicalDensity,
    HasPositiveCanonicalDensity, normalizedPhysicalCanonicalDensity]

theorem formal_canonical_density_does_not_supply_positive_partition :
    HasFormalCanonicalDensity zeroPartitionFormalCanonicalDensity ∧
      ¬HasPositiveCanonicalPartition zeroPartitionFormalCanonicalDensity := by
  norm_num [HasFormalCanonicalDensity, HasPositiveCanonicalPartition,
    zeroPartitionFormalCanonicalDensity]

theorem formal_canonical_density_does_not_supply_normalized_ensemble :
    HasFormalCanonicalDensity zeroPartitionFormalCanonicalDensity ∧
      ¬HasNormalizedCanonicalDensity zeroPartitionFormalCanonicalDensity := by
  norm_num [HasFormalCanonicalDensity, HasNormalizedCanonicalDensity,
    zeroPartitionFormalCanonicalDensity]

theorem formal_canonical_density_does_not_supply_positive_density :
    HasFormalCanonicalDensity zeroPartitionFormalCanonicalDensity ∧
      ¬HasPositiveCanonicalDensity zeroPartitionFormalCanonicalDensity := by
  norm_num [HasFormalCanonicalDensity, HasPositiveCanonicalDensity,
    zeroPartitionFormalCanonicalDensity]

theorem formal_partition_integral_does_not_supply_positive_partition :
    HasFormalPartitionIntegral zeroPartitionFormalCanonicalDensity ∧
      ¬HasPositiveCanonicalPartition zeroPartitionFormalCanonicalDensity := by
  norm_num [HasFormalPartitionIntegral, HasPositiveCanonicalPartition,
    zeroPartitionFormalCanonicalDensity]

theorem positive_partition_and_density_formula_do_not_supply_normalization :
    (HasPositiveCanonicalPartition positivePartitionWithoutNormalizedDensity ∧
        HasFormalCanonicalDensity positivePartitionWithoutNormalizedDensity) ∧
      ¬HasNormalizedCanonicalDensity
        positivePartitionWithoutNormalizedDensity := by
  norm_num [HasPositiveCanonicalPartition, HasFormalCanonicalDensity,
    HasNormalizedCanonicalDensity, positivePartitionWithoutNormalizedDensity]

structure ReducedPartitionRatioReadout where
  initialPartitionValue : Real
  finalPartitionValue : Real
  partitionRatioValue : Real

def HasFormalPartitionRatio
    (readout : ReducedPartitionRatioReadout) : Prop :=
  readout.partitionRatioValue =
    readout.finalPartitionValue / readout.initialPartitionValue

def HasPositiveInitialPartition
    (readout : ReducedPartitionRatioReadout) : Prop :=
  0 < readout.initialPartitionValue

def HasPositiveFinalPartition
    (readout : ReducedPartitionRatioReadout) : Prop :=
  0 < readout.finalPartitionValue

def HasPositivePartitionRatio
    (readout : ReducedPartitionRatioReadout) : Prop :=
  0 < readout.partitionRatioValue

def formalRatioWithZeroInitialPartition : ReducedPartitionRatioReadout where
  initialPartitionValue := 0
  finalPartitionValue := 1
  partitionRatioValue := 0

def formalRatioWithZeroFinalPartition : ReducedPartitionRatioReadout where
  initialPartitionValue := 1
  finalPartitionValue := 0
  partitionRatioValue := 0

theorem formal_partition_ratio_does_not_supply_positive_initial_partition :
    HasFormalPartitionRatio formalRatioWithZeroInitialPartition ∧
      ¬HasPositiveInitialPartition formalRatioWithZeroInitialPartition := by
  norm_num [HasFormalPartitionRatio, HasPositiveInitialPartition,
    formalRatioWithZeroInitialPartition]

theorem formal_partition_ratio_does_not_supply_positive_final_partition :
    HasFormalPartitionRatio formalRatioWithZeroFinalPartition ∧
      ¬HasPositiveFinalPartition formalRatioWithZeroFinalPartition := by
  norm_num [HasFormalPartitionRatio, HasPositiveFinalPartition,
    formalRatioWithZeroFinalPartition]

theorem formal_partition_ratio_does_not_supply_positive_ratio :
    HasFormalPartitionRatio formalRatioWithZeroInitialPartition ∧
      ¬HasPositivePartitionRatio formalRatioWithZeroInitialPartition := by
  norm_num [HasFormalPartitionRatio, HasPositivePartitionRatio,
    formalRatioWithZeroInitialPartition]

theorem positive_initial_partition_does_not_supply_positive_final_partition :
    (HasFormalPartitionRatio formalRatioWithZeroFinalPartition ∧
        HasPositiveInitialPartition formalRatioWithZeroFinalPartition) ∧
      ¬HasPositiveFinalPartition formalRatioWithZeroFinalPartition := by
  norm_num [HasFormalPartitionRatio, HasPositiveInitialPartition,
    HasPositiveFinalPartition, formalRatioWithZeroFinalPartition]

inductive TestProtocol where
  | fast
  | slow
deriving DecidableEq

def protocolDependentExponentialAverage : TestProtocol → Real
  | .fast => 1
  | .slow => 2

def protocolDependentFullPartitionRatio : TestProtocol → Real :=
  protocolDependentExponentialAverage

def commonInitialConfiguration : TestProtocol → Unit :=
  fun _ => ()

def commonFinalConfiguration : TestProtocol → Unit :=
  fun _ => ()

def protocolDependentFullInitialHamiltonian :
    TestProtocol → Unit → Real
  | .fast, _ => 0
  | .slow, _ => 1

def protocolDependentFullFinalHamiltonian :
    TestProtocol → Unit → Real
  | .fast, _ => 2
  | .slow, _ => 3

theorem same_system_endpoints_do_not_determine_full_endpoint_data :
    commonInitialConfiguration .fast =
        commonInitialConfiguration .slow ∧
      commonFinalConfiguration .fast =
        commonFinalConfiguration .slow ∧
      (∃ realization,
        protocolDependentFullInitialHamiltonian .fast realization ≠
          protocolDependentFullInitialHamiltonian .slow realization) ∧
      (∃ realization,
        protocolDependentFullFinalHamiltonian .fast realization ≠
          protocolDependentFullFinalHamiltonian .slow realization) ∧
      protocolDependentFullPartitionRatio .fast ≠
        protocolDependentFullPartitionRatio .slow := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact ⟨(), by
      norm_num [protocolDependentFullInitialHamiltonian]⟩
  · exact ⟨(), by
      norm_num [protocolDependentFullFinalHamiltonian]⟩
  · norm_num [protocolDependentFullPartitionRatio,
      protocolDependentExponentialAverage]

theorem full_partition_ratio_identity_alone_does_not_give_path_rate_independence :
    (∀ protocol,
      protocolDependentExponentialAverage protocol =
        protocolDependentFullPartitionRatio protocol) ∧
      protocolDependentExponentialAverage .fast ≠
        protocolDependentExponentialAverage .slow := by
  constructor
  · intro protocol
    rfl
  · norm_num [protocolDependentExponentialAverage]

def zeroFreeEnergyDifference : TestProtocol → Real :=
  fun _ => 0

theorem full_partition_ratio_identity_does_not_supply_weak_reservoir_law :
    (∀ protocol,
      protocolDependentExponentialAverage protocol =
        protocolDependentFullPartitionRatio protocol) ∧
      ¬∀ protocol,
        protocolDependentExponentialAverage protocol =
          Real.exp (-(1 : Real) * zeroFreeEnergyDifference protocol) := by
  constructor
  · intro protocol
    rfl
  · intro law
    have slow := law .slow
    norm_num [protocolDependentExponentialAverage,
      zeroFreeEnergyDifference] at slow

def endpointInvariantExponentialAverage : TestProtocol → Real :=
  fun _ => 2

def endpointInvariantFullPartitionRatio : TestProtocol → Real :=
  endpointInvariantExponentialAverage

/--
Even an exact equation-(9) identity with an endpoint-invariant full partition
ratio does not identify that common value with the free-energy exponential.
The quasistatic comparison equality is a substantive bridge, not bookkeeping.
-/
theorem endpoint_invariant_full_partition_ratio_does_not_supply_weak_reservoir_law_without_quasistatic_comparison :
    (∀ protocol,
      endpointInvariantExponentialAverage protocol =
        endpointInvariantFullPartitionRatio protocol) ∧
      (∀ first second,
        endpointInvariantFullPartitionRatio first =
          endpointInvariantFullPartitionRatio second) ∧
      ¬∀ protocol,
        endpointInvariantExponentialAverage protocol =
          Real.exp (-(1 : Real) * zeroFreeEnergyDifference protocol) := by
  constructor
  · intro protocol
    rfl
  constructor
  · intro first second
    rfl
  · intro law
    have fast := law .fast
    norm_num [endpointInvariantExponentialAverage,
      zeroFreeEnergyDifference] at fast

/-- A normalized two-point average with weights `1/3` and `2/3`. -/
def weightedTwoPointAverage (observable : Bool → Real) : Real :=
  (observable false + 2 * observable true) / 3

/--
One realization performs work below `Delta F = 0`, while the other performs
work above it. Their exponential average nevertheless satisfies Jarzynski's
identity exactly.
-/
def fluctuatingWork : Bool → Real
  | false => -Real.log 2
  | true => Real.log 2

theorem fluctuating_work_satisfies_exact_exponential_identity :
    weightedTwoPointAverage
        (fun realization => Real.exp (-fluctuatingWork realization)) =
      Real.exp (0 : Real) := by
  have logTwo : Real.exp (Real.log 2) = 2 :=
    Real.exp_log (by norm_num)
  have expNegativeLogTwo :
      Real.exp (-Real.log 2) = (2 : Real)⁻¹ := by
    rw [Real.exp_neg, logTwo]
  simp [weightedTwoPointAverage, fluctuatingWork, logTwo,
    expNegativeLogTwo]
  norm_num

theorem exact_ensemble_identity_does_not_imply_pathwise_reversible_work :
    weightedTwoPointAverage
        (fun realization => Real.exp (-fluctuatingWork realization)) =
        Real.exp (0 : Real) ∧
      (∃ realization, fluctuatingWork realization < 0) ∧
      (∃ realization, 0 < fluctuatingWork realization) := by
  refine
    ⟨fluctuating_work_satisfies_exact_exponential_identity,
      ⟨false, ?_⟩, ⟨true, ?_⟩⟩
  · simp [fluctuatingWork]
    exact Real.log_pos (by norm_num)
  · simp [fluctuatingWork]
    exact Real.log_pos (by norm_num)

/--
Canonical density and Liouville transport alone do not produce the paper's
pointwise cancellation when trajectory work fails to equal the energy change.
-/
theorem canonical_density_and_liouville_need_work_energy_balance :
    (∀ _ : Unit,
        (1 : Real) =
          (1 : Real)⁻¹ * Real.exp (-(1 : Real) * 0)) ∧
      (∀ _ : Unit, (1 : Real) = 1) ∧
      ¬(∀ _ : Unit,
          (1 : Real) * Real.exp (-(1 : Real) * 1) =
            (1 : Real)⁻¹ * Real.exp (-(1 : Real) * 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro realization
    cases realization
    simp
  · intro realization
    cases realization
    rfl
  · intro cancellation
    have falseEquality :
        Real.exp (-(1 : Real)) = 1 := by
      simpa using cancellation ()
    have strictInequality :
        Real.exp (-(1 : Real)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith

/-- Endpoint densities do not determine the inverse Hamiltonian trajectory. -/
structure ReducedHamiltonianTransportReadout where
  selectedInitialPhasePoint : Real
  selectedFinalPhasePoint : Real
  forwardPhaseFlow : Real → Real
  backwardPhaseSelection : Real → Real
  initialPhaseDensityAt : Real → Real
  finalPhaseDensityAt : Real → Real

def HasEndpointPhaseDensityEquality
    (readout : ReducedHamiltonianTransportReadout) : Prop :=
  readout.finalPhaseDensityAt readout.selectedFinalPhasePoint =
    readout.initialPhaseDensityAt readout.selectedInitialPhasePoint

def HasSelectedHamiltonianTrajectoryBackMap
    (readout : ReducedHamiltonianTransportReadout) : Prop :=
  readout.backwardPhaseSelection readout.selectedFinalPhasePoint =
      readout.selectedInitialPhasePoint ∧
    readout.forwardPhaseFlow
        (readout.backwardPhaseSelection readout.selectedFinalPhasePoint) =
      readout.selectedFinalPhasePoint

def equalDensityWithoutSelectedBackMap :
    ReducedHamiltonianTransportReadout where
  selectedInitialPhasePoint := 0
  selectedFinalPhasePoint := 1
  forwardPhaseFlow := fun phasePoint => phasePoint + 1
  backwardPhaseSelection := fun phasePoint => phasePoint
  initialPhaseDensityAt := fun _phasePoint => 1
  finalPhaseDensityAt := fun _phasePoint => 1

theorem endpoint_density_equality_does_not_supply_trajectory_back_map :
    HasEndpointPhaseDensityEquality equalDensityWithoutSelectedBackMap ∧
      ¬HasSelectedHamiltonianTrajectoryBackMap
        equalDensityWithoutSelectedBackMap := by
  constructor
  · norm_num [HasEndpointPhaseDensityEquality,
      equalDensityWithoutSelectedBackMap]
  · intro correspondence
    norm_num [HasSelectedHamiltonianTrajectoryBackMap,
      equalDensityWithoutSelectedBackMap] at correspondence

/-- Interaction strength, reservoir size, and canonical sampling are separate. -/
structure ReducedPhysicalReservoirReadout where
  thermalEnergyScale : Real
  interactionEnergy : Real
  reservoirDegreeCount : Nat
  minimumReservoirDegreeCount : Nat
  canonicalSystemMarginalResidual : Real

def HasSufficientlyWeakInteraction
    (readout : ReducedPhysicalReservoirReadout) : Prop :=
  0 < readout.thermalEnergyScale ∧
    |readout.interactionEnergy| < readout.thermalEnergyScale

def HasLargeReservoir
    (readout : ReducedPhysicalReservoirReadout) : Prop :=
  0 < readout.minimumReservoirDegreeCount ∧
    readout.minimumReservoirDegreeCount ≤ readout.reservoirDegreeCount

def HasCanonicalSystemSampling
    (readout : ReducedPhysicalReservoirReadout) : Prop :=
  readout.canonicalSystemMarginalResidual = 0

def HasLargeReservoirCanonicalSampling
    (readout : ReducedPhysicalReservoirReadout) : Prop :=
  HasLargeReservoir readout ∧ HasCanonicalSystemSampling readout

def weakButUndersizedNoncanonicalReservoir :
    ReducedPhysicalReservoirReadout where
  thermalEnergyScale := 1
  interactionEnergy := 0
  reservoirDegreeCount := 1
  minimumReservoirDegreeCount := 100
  canonicalSystemMarginalResidual := 1

def largeButNoncanonicalReservoir : ReducedPhysicalReservoirReadout :=
  { weakButUndersizedNoncanonicalReservoir with reservoirDegreeCount := 100 }

theorem weak_coupling_does_not_supply_large_reservoir_sampling_scope :
    HasSufficientlyWeakInteraction weakButUndersizedNoncanonicalReservoir ∧
      ¬HasLargeReservoirCanonicalSampling
        weakButUndersizedNoncanonicalReservoir := by
  constructor
  · norm_num [HasSufficientlyWeakInteraction,
      weakButUndersizedNoncanonicalReservoir]
  · intro reservoir
    norm_num [HasLargeReservoirCanonicalSampling, HasLargeReservoir,
      weakButUndersizedNoncanonicalReservoir] at reservoir

theorem large_reservoir_size_does_not_supply_canonical_system_sampling :
    HasLargeReservoir largeButNoncanonicalReservoir ∧
      ¬HasCanonicalSystemSampling largeButNoncanonicalReservoir := by
  constructor
  · norm_num [HasLargeReservoir, largeButNoncanonicalReservoir,
      weakButUndersizedNoncanonicalReservoir]
  · intro sampling
    norm_num [HasCanonicalSystemSampling, largeButNoncanonicalReservoir,
      weakButUndersizedNoncanonicalReservoir] at sampling

theorem gaussian_cumulant_output_does_not_identify_free_energy_without_jarzynski :
    (1 : Real) =
        Real.exp
          (-(1 : Real) * ((0 : Real) - (1 : Real) * 0 / 2)) ∧
      ¬(1 : Real) = Real.exp (-(1 : Real) * (1 : Real)) := by
  constructor
  · simp
  · intro equality
    have strictInequality :
        Real.exp (-(1 : Real)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num at equality
    linarith

/--
Jarzynski's identity and Jensen's inequality for the actual work ensemble do
not constrain a separate number merely called `meanWork`. Equation (1)
therefore requires the explicit identification of that number with the
ensemble average of trajectory work.
-/
theorem ensemble_jensen_does_not_bound_an_unrelated_mean_work_label :
    (1 : Real) = Real.exp (-(1 : Real) * 0) ∧
      Real.exp (-(1 : Real) * 0) ≤ (1 : Real) ∧
      ¬(0 : Real) ≤ -1 := by
  simp

end Countermodels


/- Constructed finite Hamiltonian quenches test the scope of the original sampling claims.
They are consistency and separation witnesses, not examples attributed to the paper. -/
namespace FiniteSamplingControls

open MeasureTheory ProbabilityTheory PhysicsLogic.Framework
open scoped BigOperators ENNReal

namespace RareQuench

open FiniteWorkSamplingPlan

local instance : MeasurableSpace Bool := ⊤

def initial : FiniteCanonicalData Bool where
  beta := 1
  energy := fun occupied => if occupied then Real.log 99 else 0

def finalState : FiniteCanonicalData Bool where
  beta := 1
  energy := fun occupied => initial.energy occupied - if occupied then 100 else 0

def work (occupied : Bool) : Real := finalState.energy occupied - initial.energy occupied

def law : Measure Bool := initial.law

instance : IsProbabilityMeasure law := initial.finite_canonical_probability_law_is_normalized

abbrev ensemble : ClassicalWorkEnsemble Bool where
  measurableSpace := ⊤
  measure := law

def freeEnergy : Real := finalState.freeEnergy - initial.freeEnergy

abbrev plan : FiniteWorkSamplingPlan ensemble where
  sampleLaw := fun count => Measure.pi (fun _ : Fin count => law)
  maxAffordableSamples := 10
  relativeTolerance := 1 / 2
  failureAllowance := 1 / 100
  rareEvent := {true}
  rarityCap := 1 / 50
  dominanceShare := 9 / 10
  lowWorkCutoff := -50
  lowWorkDeviationFactor := 2
  largeFluctuationFactor := 4

theorem work_is_the_actual_controlled_energy_change : work false = 0 ∧ work true = -100 := by
  norm_num [work, finalState, initial]

theorem the_rare_initial_state_has_its_computed_canonical_probability :
    initial.probability false = 99 / 100 ∧ initial.probability true = 1 / 100 := by
  norm_num [FiniteCanonicalData.probability, FiniteCanonicalData.partition,
    FiniteCanonicalData.boltzmannWeight, initial, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : Real) < 99)]
  change ((1 : Real) / 99 + Real.exp (0 : Real))⁻¹ = 99 / 100 ∧
    1 / 99 / (1 / 99 + Real.exp (0 : Real)) = 1 / 100
  rw [Real.exp_zero]
  norm_num

theorem actual_initial_probability_weights : law {false} = 99 / 100 ∧ law {true} = 1 / 100 := by
  constructor
  · rw [law, FiniteCanonicalData.law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (initial.probability false) = _
    rw [the_rare_initial_state_has_its_computed_canonical_probability.1]
    norm_num [ENNReal.ofReal_div_of_pos]
  · rw [law, FiniteCanonicalData.law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (initial.probability true) = _
    rw [the_rare_initial_state_has_its_computed_canonical_probability.2]
    norm_num [ENNReal.ofReal_div_of_pos]

theorem the_canonical_law_computes_every_observable_mean (observable : Bool -> Real) :
    (∫ state, observable state ∂law) = 99 / 100 * observable false + 1 / 100 * observable true := by
  rw [law, initial.finite_canonical_mean_is_the_actual_weighted_state_sum]
  simp [the_rare_initial_state_has_its_computed_canonical_probability, add_comm]

theorem the_mean_work_is_minus_one : ensemble.expectation work = -1 := by
  change (∫ state, work state ∂law) = _
  rw [the_canonical_law_computes_every_observable_mean]
  norm_num [work_is_the_actual_controlled_energy_change]

theorem every_two_state_observable_has_a_finite_second_moment (observable : Bool -> Real) :
    MemLp observable 2 law := by
  apply MemLp.of_bound (measurable_of_finite observable).aestronglyMeasurable
    (|observable false| + |observable true|)
  apply Filter.Eventually.of_forall
  intro state
  cases state <;> simp only [Real.norm_eq_abs] <;>
    linarith [abs_nonneg (observable false), abs_nonneg (observable true)]

theorem the_actual_work_variance_is_ninety_nine : variance work law = 99 := by
  rw [variance_eq_sub (every_two_state_observable_has_a_finite_second_moment work)]
  rw [the_canonical_law_computes_every_observable_mean, the_canonical_law_computes_every_observable_mean]
  norm_num [work_is_the_actual_controlled_energy_change]
  change (100 : Real) - 1 = 99
  norm_num

theorem the_exponential_mean_is_computed_from_the_same_law :
    referenceMean (ensemble := ensemble) 1 work = (99 + Real.exp 100) / 100 := by
  change (∫ state, Real.exp (-1 * work state) ∂law) = _
  rw [the_canonical_law_computes_every_observable_mean]
  norm_num [work_is_the_actual_controlled_energy_change]
  change (99 : Real) / 100 + (1 / 100) * Real.exp (100 : Real) = (99 + Real.exp 100) / 100
  ring

theorem the_exponential_second_moment_has_its_actual_variance :
    variance (fun state => Real.exp (-1 * work state)) law =
      99 * (Real.exp 100 - 1) ^ 2 / 10000 := by
  rw [variance_eq_sub (every_two_state_observable_has_a_finite_second_moment _)]
  rw [the_canonical_law_computes_every_observable_mean, the_canonical_law_computes_every_observable_mean]
  norm_num [work_is_the_actual_controlled_energy_change]
  change ((99 : Real) / 100 + (1 / 100) * Real.exp (100 : Real) ^ 2) -
    (99 / 100 + (1 / 100) * Real.exp (100 : Real)) ^ 2 = 99 * (Real.exp (100 : Real) - 1) ^ 2 / 10000
  ring

theorem the_energy_quench_has_the_actual_jarzynski_identity :
    referenceMean (ensemble := ensemble) 1 work = Real.exp (-1 * freeEnergy) := by
  change (∫ state, Real.exp (-initial.beta * (finalState.energy state - initial.energy state)) ∂law) = _
  rw [law, initial.finite_canonical_mean_is_the_actual_weighted_state_sum]
  simp_rw [initial.actual_energy_change_reweights_the_canonical_probability finalState rfl]
  rw [← Finset.mul_sum, finalState.finite_canonical_probabilities_sum_to_one, mul_one]
  exact initial.finite_partition_ratio_is_exponential_free_energy_difference finalState rfl (by norm_num [initial])

theorem the_low_work_boltzmann_weight_is_large : (2601 : Real) ≤ Real.exp 100 := by
  have lower : (51 : Real) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : Real)]
  have square : Real.exp 100 = (Real.exp 50) ^ 2 := by
    rw [show (100 : Real) = 50 + 50 by norm_num, Real.exp_add, pow_two]
  rw [square]
  nlinarith [sq_nonneg (Real.exp 50 - 51)]

theorem the_sampling_domain_is_physically_inhabited : plan.SamplingDomain 1 work := by
  refine ⟨by norm_num, ⟨show IsProbabilityMeasure law from inferInstance, Integrable.of_finite⟩, measurable_of_finite work,
    (fun _ => inferInstance), ?_⟩
  norm_num

theorem the_repeated_trials_are_independent : plan.IndependentRepetitions := by
  intro count
  rfl

theorem the_selected_work_fluctuations_exceed_the_declared_thermal_scale :
    plan.LargeWorkFluctuations 1 work := by
  refine ⟨every_two_state_observable_has_a_finite_second_moment work, by norm_num, ?_⟩
  change (4 : Real) ^ 2 < 1 ^ 2 * variance work law
  rw [the_actual_work_variance_is_ninety_nine]
  norm_num

theorem the_actual_rare_low_work_event_dominates_the_exponential_mean :
    plan.RareLowWorkDominance 1 work := by
  refine ⟨every_two_state_observable_has_a_finite_second_moment work, measurableSet_singleton true, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · change (0 : ℝ≥0∞) < law {true}
    rw [actual_initial_probability_weights.2]
    norm_num [ENNReal.ofReal_div_of_pos]
  · change law {true} ≤ ENNReal.ofReal (1 / 50)
    rw [actual_initial_probability_weights.2]
    norm_num [ENNReal.ofReal_div_of_pos]
  · change (-50 : Real) ≤ ensemble.expectation work - 2 * Real.sqrt (variance work law)
    rw [the_mean_work_is_minus_one, the_actual_work_variance_is_ninety_nine]
    have bound : Real.sqrt 99 ≤ 10 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 99), Real.sqrt_nonneg (99 : Real)]
    linarith
  · intro state member
    have same : state = true := member
    subst state
    norm_num [work_is_the_actual_controlled_energy_change]
  · change 9 / 10 * referenceMean (ensemble := ensemble) 1 work ≤
      ∫ state in ({true} : Set Bool), Real.exp (-1 * work state) ∂law
    rw [the_exponential_mean_is_computed_from_the_same_law, integral_singleton]
    norm_num [measureReal_def, actual_initial_probability_weights, work_is_the_actual_controlled_energy_change]
    change (9 : Real) / 10 * ((99 + Real.exp (100 : Real)) / 100) ≤ (1 : Real) / 100 * Real.exp (100 : Real)
    nlinarith [the_low_work_boltzmann_weight_is_large]

theorem the_independent_quench_estimator_is_consistent : plan.ExponentialMeanConsistent 1 work :=
  plan.finite_second_moment_and_independent_repetition_supply_consistency 1 work
    (show IsProbabilityMeasure law from inferInstance) the_repeated_trials_are_independent
    (every_two_state_observable_has_a_finite_second_moment _)

theorem the_quench_free_energy_estimator_is_consistent : plan.FreeEnergyConsistent 1 freeEnergy work :=
  plan.consistency_of_the_exponential_mean_transfers_through_the_logarithm 1 freeEnergy work
    (by norm_num) the_energy_quench_has_the_actual_jarzynski_identity the_independent_quench_estimator_is_consistent

theorem rare_low_work_dominance_does_not_preclude_reliable_finite_sampling :
    plan.RareLowWorkDominance 1 work ∧
      ∃ count : Nat, plan.maxAffordableSamples < count ∧ plan.ReliableAtCount 1 work count :=
  ⟨the_actual_rare_low_work_event_dominates_the_exponential_mean,
    plan.consistency_supplies_reliable_finite_counts_beyond_any_fixed_budget 1 work
      the_sampling_domain_is_physically_inhabited the_independent_quench_estimator_is_consistent
      plan.maxAffordableSamples⟩

theorem missing_the_rare_state_leaves_only_unit_exponential_weight
    (state : Bool) (notRare : state ∉ plan.rareEvent) : Real.exp (-1 * work state) ≤ 1 := by
  cases state <;> norm_num [plan, work_is_the_actual_controlled_energy_change] at *

theorem unit_weight_is_outside_the_declared_relative_accuracy :
    (1 : Real) < (1 - plan.relativeTolerance) * referenceMean (ensemble := ensemble) 1 work := by
  rw [the_exponential_mean_is_computed_from_the_same_law]
  change (1 : Real) < (1 - 1 / 2) * ((99 + Real.exp (100 : Real)) / 100)
  nlinarith [the_low_work_boltzmann_weight_is_large]

theorem the_probability_of_missing_the_rare_state_exceeds_the_budget_allowance :
    ENNReal.ofReal plan.failureAllowance < (law plan.rareEventᶜ) ^ plan.maxAffordableSamples := by
  have complement : plan.rareEventᶜ = ({false} : Set Bool) := by
    ext state
    cases state <;> simp
  rw [complement, actual_initial_probability_weights.1]
  change ENNReal.ofReal ((1 : Real) / 100) < ((99 : ℝ≥0∞) / 100) ^ 10
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_pow]

theorem the_quench_has_computed_failure_bounds_at_every_affordable_count :
    plan.BudgetFailureBounds 1 work :=
  plan.an_independent_missed_tail_bound_controls_every_affordable_count 1 work
    (show IsProbabilityMeasure law from inferInstance) the_repeated_trials_are_independent 1
    unit_weight_is_outside_the_declared_relative_accuracy missing_the_rare_state_leaves_only_unit_exponential_weight
    the_probability_of_missing_the_rare_state_exceeds_the_budget_allowance

theorem the_quench_obstructs_the_budget_without_obstructing_consistency :
    plan.NoAffordableReliableCount 1 work ∧ plan.ExponentialMeanConsistent 1 work ∧
      plan.FreeEnergyConsistent 1 freeEnergy work :=
  ⟨plan.budget_failure_bounds_exclude_only_affordable_reliable_counts 1 work (by norm_num [plan])
      the_quench_has_computed_failure_bounds_at_every_affordable_count,
    the_independent_quench_estimator_is_consistent, the_quench_free_energy_estimator_is_consistent⟩

def commonSample (count : Nat) : Fin count -> Bool := fun _ => false

theorem an_all_common_sample_has_unit_exponential_mean (count : Nat) (positive : 0 < count) :
    exponentialMean 1 work (commonSample count) = 1 := by
  simp [exponentialMean, commonSample, work_is_the_actual_controlled_energy_change, Nat.ne_of_gt positive]

theorem every_finite_all_common_sample_has_positive_probability (count : Nat) :
    0 < plan.sampleLaw count {commonSample count} := by
  change (0 : ℝ≥0∞) < Measure.pi (fun _ : Fin count => law) {commonSample count}
  rw [Measure.pi_singleton]
  simp only [commonSample, actual_initial_probability_weights.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_pos (by norm_num) _

theorem every_nonempty_all_common_sample_fails_the_actual_accuracy_test
    (count : Nat) (positive : 0 < count) :
    ¬(|exponentialMean 1 work (commonSample count) - referenceMean (ensemble := ensemble) 1 work| ≤
      plan.relativeTolerance * referenceMean (ensemble := ensemble) 1 work) := by
  apply not_le_of_gt
  apply plan.missing_all_low_work_events_can_force_the_actual_estimator_to_fail 1 work 1
    unit_weight_is_outside_the_declared_relative_accuracy missing_the_rare_state_leaves_only_unit_exponential_weight positive
  intro index
  simp [commonSample]

theorem reliable_finite_sampling_does_not_make_every_dataset_accurate :
    ∃ count : Nat, plan.ReliableAtCount 1 work count ∧
      0 < plan.sampleLaw count {commonSample count} ∧
      ¬(|exponentialMean 1 work (commonSample count) - referenceMean (ensemble := ensemble) 1 work| ≤
        plan.relativeTolerance * referenceMean (ensemble := ensemble) 1 work) := by
  obtain ⟨count, _outside, reliable⟩ := rare_low_work_dominance_does_not_preclude_reliable_finite_sampling.2
  exact ⟨count, reliable, every_finite_all_common_sample_has_positive_probability count,
    every_nonempty_all_common_sample_fails_the_actual_accuracy_test count reliable.1⟩

def oneRareSample : Fin 100 -> Bool := fun index => if index = 0 then true else false

theorem a_selected_finite_dataset_has_the_exact_exponential_mean :
    exponentialMean 1 work oneRareSample = referenceMean (ensemble := ensemble) 1 work := by
  have summand (index : Fin 100) : Real.exp (-1 * work (oneRareSample index)) =
      1 + if index = 0 then Real.exp 100 - 1 else 0 := by
    by_cases same : index = 0 <;>
      simp [oneRareSample, same, work_is_the_actual_controlled_energy_change]
  rw [exponentialMean]
  simp_rw [summand]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_pos]
  rw [the_exponential_mean_is_computed_from_the_same_law]
  ring

theorem a_selected_finite_dataset_returns_the_exact_free_energy :
    freeEnergyEstimate 1 work oneRareSample = freeEnergy := by
  rw [freeEnergyEstimate, a_selected_finite_dataset_has_the_exact_exponential_mean]
  exact the_exact_positive_reference_has_the_correct_free_energy_readout
    1 freeEnergy work (by norm_num) the_energy_quench_has_the_actual_jarzynski_identity

theorem a_correct_completed_dataset_does_not_supply_statistical_reliability :
    freeEnergyEstimate 1 work oneRareSample = freeEnergy ∧ ¬plan.ReliableAtCount 1 work 100 := by
  refine ⟨a_selected_finite_dataset_returns_the_exact_free_energy, ?_⟩
  intro reliable
  have lower := plan.missing_event_probability_is_a_lower_bound_on_estimator_failure 1 work 1
    unit_weight_is_outside_the_declared_relative_accuracy
    missing_the_rare_state_leaves_only_unit_exponential_weight 100 (by decide)
  rw [plan.independent_repetitions_compute_the_probability_of_missing_the_rare_event
    (show IsProbabilityMeasure law from inferInstance) the_repeated_trials_are_independent] at lower
  have complement : plan.rareEventᶜ = ({false} : Set Bool) := by
    ext state
    cases state <;> simp
  rw [complement, actual_initial_probability_weights.1] at lower
  have risk : ENNReal.ofReal plan.failureAllowance < ((99 : ℝ≥0∞) / 100) ^ 100 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_pow]
  exact (not_lt_of_ge reliable.2) (risk.trans_le lower)

theorem an_empty_sample_is_not_a_reliable_experiment :
    plan.SamplingDomain 1 work ∧ ¬plan.ReliableAtCount 1 work 0 :=
  ⟨the_sampling_domain_is_physically_inhabited, fun reliable => Nat.not_lt_zero 0 reliable.1⟩

def raisedFinalState : FiniteCanonicalData Bool where
  beta := 1
  energy := fun occupied => initial.energy occupied + if occupied then 100 else 0

def raisedWork (occupied : Bool) : Real := raisedFinalState.energy occupied - initial.energy occupied

theorem raising_the_rare_level_computes_positive_work_and_the_same_large_variance :
    raisedWork false = 0 ∧ raisedWork true = 100 ∧
      ensemble.expectation raisedWork = 1 ∧ variance raisedWork law = 99 := by
  have values : raisedWork false = 0 ∧ raisedWork true = 100 := by
    norm_num [raisedWork, raisedFinalState, initial]
  refine ⟨values.1, values.2, ?_, ?_⟩
  · change (∫ state, raisedWork state ∂law) = 1
    rw [the_canonical_law_computes_every_observable_mean]
    norm_num [values]
  · rw [variance_eq_sub (every_two_state_observable_has_a_finite_second_moment raisedWork)]
    rw [the_canonical_law_computes_every_observable_mean, the_canonical_law_computes_every_observable_mean]
    norm_num [values]
    change (100 : Real) - 1 = 99
    norm_num

theorem large_work_variance_does_not_force_a_rare_low_work_tail :
    plan.LargeWorkFluctuations 1 raisedWork ∧
      ∀ candidate : FiniteWorkSamplingPlan ensemble, ¬candidate.RareLowWorkDominance 1 raisedWork := by
  have values := raising_the_rare_level_computes_positive_work_and_the_same_large_variance
  constructor
  · refine ⟨every_two_state_observable_has_a_finite_second_moment raisedWork, by norm_num, ?_⟩
    change (4 : Real) ^ 2 < 1 ^ 2 * variance raisedWork law
    rw [values.2.2.2]
    norm_num
  · intro candidate rare
    obtain ⟨_, _, _, _, _, _, positiveRare, _, deviation, cutoff, lowWork, _⟩ := rare
    change candidate.lowWorkCutoff ≤ ensemble.expectation raisedWork -
      candidate.lowWorkDeviationFactor * Real.sqrt (variance raisedWork law) at cutoff
    rw [values.2.2.1, values.2.2.2] at cutoff
    have root : (1 : Real) < Real.sqrt 99 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 99), Real.sqrt_nonneg (99 : Real)]
    have negative : candidate.lowWorkCutoff < 0 := by nlinarith
    have empty : candidate.rareEvent = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro state member
      have below := lowWork state member
      cases state <;> simp only [values.1, values.2.1] at below <;> linarith
    rw [empty, measure_empty] at positiveRare
    exact (lt_irrefl 0) positiveRare

abbrev correlatedPlan : FiniteWorkSamplingPlan ensemble :=
  { plan with sampleLaw := fun count => law.map (fun state => fun _ : Fin count => state) }

theorem repeating_one_canonical_draw_preserves_every_single_trial_marginal
    (count : Nat) (index : Fin count) :
    (correlatedPlan.sampleLaw count).map (fun sample => sample index) = law := by
  change (law.map (fun state => fun _ : Fin count => state)).map (fun sample => sample index) = law
  rw [Measure.map_map (measurable_pi_apply index) (measurable_of_finite _)]
  exact Measure.map_id

theorem correlated_repetitions_still_have_normalized_sample_laws :
    correlatedPlan.SamplingDomain 1 work := by
  refine ⟨by norm_num, the_sampling_domain_is_physically_inhabited.2.1,
    measurable_of_finite work, ?_, ?_⟩
  · intro count
    exact law.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  · norm_num

theorem correlated_all_common_data_keep_the_original_probability
    (count : Nat) (positive : 0 < count) :
    correlatedPlan.sampleLaw count {commonSample count} = 99 / 100 := by
  change law.map (fun state => fun _ : Fin count => state) {commonSample count} = _
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have preimage : (fun state => fun _ : Fin count => state) ⁻¹' {commonSample count} = ({false} : Set Bool) := by
    ext state
    constructor
    · intro same
      have value := congrFun (show (fun _ : Fin count => state) = commonSample count from same) ⟨0, positive⟩
      exact value
    · intro same
      have value : state = false := same
      subst state
      rfl
  rw [preimage, actual_initial_probability_weights.1]

theorem canonical_marginals_and_the_exact_identity_do_not_supply_estimator_consistency :
    correlatedPlan.SamplingDomain 1 work ∧
      (∀ count (index : Fin count), (correlatedPlan.sampleLaw count).map (fun sample => sample index) = law) ∧
      referenceMean (ensemble := ensemble) 1 work = Real.exp (-1 * freeEnergy) ∧
      ¬correlatedPlan.ExponentialMeanConsistent 1 work := by
  refine ⟨correlated_repetitions_still_have_normalized_sample_laws,
    repeating_one_canonical_draw_preserves_every_single_trial_marginal,
    the_energy_quench_has_the_actual_jarzynski_identity, ?_⟩
  intro consistent
  obtain ⟨count, positive, bound⟩ := consistent 1 (by norm_num) (1 / 2) (by norm_num)
  have mass : correlatedPlan.sampleLaw count {commonSample count} ≤
      correlatedPlan.sampleLaw count {sample | (1 : Real) <
        |exponentialMean 1 work sample - referenceMean (ensemble := ensemble) 1 work|} := by
    apply measure_mono
    intro sample same
    have value : sample = commonSample count := same
    subst sample
    change (1 : Real) < |exponentialMean 1 work (commonSample count) - referenceMean (ensemble := ensemble) 1 work|
    rw [an_all_common_sample_has_unit_exponential_mean count positive,
      the_exponential_mean_is_computed_from_the_same_law]
    have lower := neg_le_abs ((1 : Real) - (99 + Real.exp 100) / 100)
    nlinarith [the_low_work_boltzmann_weight_is_large]
  rw [correlated_all_common_data_keep_the_original_probability count positive] at mass
  have impossible := mass.trans (bound count le_rfl)
  have impossibleReal := ENNReal.toReal_mono (by finiteness) impossible
  norm_num at impossibleReal

end RareQuench
end FiniteSamplingControls

end PhysicsLogic.Papers.Jarzynski1997
