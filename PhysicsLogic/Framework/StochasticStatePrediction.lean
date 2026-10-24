import PhysicsLogic.Paradigm.Dynamics
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic

/-!
# Stochastic State Prediction

Mori 1965 and Zwanzig 1973 distinguish selected-state closure from the
influence of omitted variables. Bond et al. 1991 require a transition law
conditioned on the whole resolution history, not merely a one-point Gaussian
law. This module retains the actual initial probability measure, observable
process, and ordered observation domain.

Measurable deterministic closure is sufficient, but not necessary, for Markov
prediction. History-independent inputs supply the actual conditional laws of
stochastic updates. Neither a local-looking equation, zero pair covariance,
nor static marginal agreement supplies the required independence.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework.InitialEnsemblePrediction

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Sample State Index : Type*} [Preorder Index] [MeasurableSpace Sample] [MeasurableSpace State]

def currentInformation (process : Index -> Sample -> State) (time : Index) :
    MeasurableSpace Sample :=
  MeasurableSpace.comap (process time) inferInstance

def pastInformation (process : Index -> Sample -> State) (domain : Set Index) (time : Index) :
    MeasurableSpace Sample :=
  ⨆ earlier : {s : Index // s ∈ domain ∧ s ≤ time}, currentInformation process earlier.1

/-- The entire observed past and the current state give the same predictions of all L1 queries. -/
def MarkovOn (process : Index -> Sample -> State) (law : Measure Sample) (domain : Set Index) : Prop :=
  IsProbabilityMeasure law ∧ domain.Nonempty ∧
    (∀ time ∈ domain, Measurable (process time)) ∧
    ∀ current ∈ domain, ∀ future ∈ domain, current ≤ future ->
      ∀ query : State -> Real, Measurable query -> Integrable (query ∘ process future) law ->
        law[query ∘ process future | pastInformation process domain current] =ᵐ[law]
          law[query ∘ process future | currentInformation process current]

/-- A genuine fluctuating observable, in addition to valid conditional prediction. -/
def NonvacuousMarkovOn (process : Index -> Sample -> State) (law : Measure Sample)
    (domain : Set Index) : Prop :=
  MarkovOn process law domain ∧
    ∃ time ∈ domain, ∃ query : State -> Real, Measurable query ∧
      MemLp (query ∘ process time) 2 law ∧
        0 < cov[query ∘ process time, query ∘ process time; law]

/-- Exact closure is a property of the selected observation, not of all hidden coordinates. -/
def MeasurableStateClosureOn (process : Index -> Sample -> State) (domain : Set Index) : Prop :=
  ∀ current ∈ domain, ∀ future ∈ domain, current ≤ future ->
    ∃ update : State -> State, Measurable update ∧
      ∀ initial, process future initial = update (process current initial)

omit [MeasurableSpace Sample] in
theorem current_information_is_part_of_the_actual_past
    (process : Index -> Sample -> State) (domain : Set Index) (time : Index)
    (inside : time ∈ domain) :
    currentInformation process time ≤ pastInformation process domain time :=
  le_iSup_of_le ⟨time, inside, le_rfl⟩ le_rfl

omit [MeasurableSpace Sample] in
theorem every_earlier_observation_is_part_of_the_actual_past
    (process : Index -> Sample -> State) (domain : Set Index) (earlier current : Index)
    (inside : earlier ∈ domain) (before : earlier ≤ current) :
    currentInformation process earlier ≤ pastInformation process domain current :=
  le_iSup_of_le ⟨earlier, inside, before⟩ le_rfl

theorem measurable_observations_give_a_valid_past_information_algebra
    (process : Index -> Sample -> State) (domain : Set Index)
    (measurableProcess : ∀ time ∈ domain, Measurable (process time)) (time : Index) :
    pastInformation process domain time ≤ (inferInstance : MeasurableSpace Sample) := by
  apply iSup_le
  intro earlier
  exact (measurableProcess earlier.1 earlier.2.1).comap_le

omit [MeasurableSpace Sample] in
theorem a_measurable_query_of_an_earlier_state_is_known_from_the_past
    (process : Index -> Sample -> State) (domain : Set Index) (earlier current : Index)
    (inside : earlier ∈ domain) (before : earlier ≤ current)
    (query : State -> Real) (measurableQuery : Measurable query) :
    StronglyMeasurable[pastInformation process domain current] (query ∘ process earlier) := by
  exact (measurableQuery.comp (comap_measurable (process earlier))).stronglyMeasurable.mono
    (every_earlier_observation_is_part_of_the_actual_past process domain earlier current inside before)

theorem measurable_state_closure_gives_the_actual_markov_prediction_property
    (process : Index -> Sample -> State) (law : Measure Sample) (domain : Set Index)
    (normalized : IsProbabilityMeasure law) (inhabited : domain.Nonempty)
    (measurableProcess : ∀ time ∈ domain, Measurable (process time))
    (closed : MeasurableStateClosureOn process domain) :
    MarkovOn process law domain := by
  letI := normalized
  refine ⟨normalized, inhabited, measurableProcess, ?_⟩
  intro current currentInside future futureInside before query measurableQuery integrable
  obtain ⟨update, measurableUpdate, evolves⟩ := closed current currentInside future futureInside before
  have futureMeasurable : StronglyMeasurable[currentInformation process current]
      (query ∘ process future) := by
    have same : query ∘ process future = (query ∘ update) ∘ process current := by
      funext initial
      simp only [Function.comp_apply, evolves]
    rw [same]
    exact ((measurableQuery.comp measurableUpdate).comp
      (comap_measurable (process current))).stronglyMeasurable
  have pastEq : law[query ∘ process future | pastInformation process domain current] =
      query ∘ process future :=
    condExp_of_stronglyMeasurable
      (measurable_observations_give_a_valid_past_information_algebra process domain measurableProcess current)
      (futureMeasurable.mono (current_information_is_part_of_the_actual_past process domain current currentInside))
      integrable
  have currentEq : law[query ∘ process future | currentInformation process current] =
      query ∘ process future :=
    condExp_of_stronglyMeasurable (measurableProcess current currentInside).comap_le
      futureMeasurable integrable
  exact Filter.Eventually.of_forall (fun initial =>
    congrFun (pastEq.trans currentEq.symm) initial)

theorem a_reconstructible_initial_state_gives_exact_observed_state_closure
    (process : Index -> Sample -> State) (domain : Set Index)
    (measurableProcess : ∀ time ∈ domain, Measurable (process time))
    (recovery : ∀ time ∈ domain, ∃ recover : State -> Sample,
      Measurable recover ∧ ∀ initial, recover (process time initial) = initial) :
    MeasurableStateClosureOn process domain := by
  intro current currentInside future futureInside _
  obtain ⟨recover, measurableRecover, recovers⟩ := recovery current currentInside
  exact ⟨process future ∘ recover, (measurableProcess future futureInside).comp measurableRecover,
    fun initial => by simp only [Function.comp_apply, recovers]⟩

omit [MeasurableSpace Sample] in
theorem measurable_closure_has_paradigm_observed_forward_uniqueness
    (process : Index -> Sample -> State) (domain : Set Index)
    (closed : MeasurableStateClosureOn process domain) (current : Index) :
    (PhysicsLogic.Paradigm.Dynamics.ObservedHistory.dynamics process
      (fun now later _ => now ∈ domain ∧ later ∈ domain ∧ now ≤ later) current).ForwardDeterministic := by
  intro future
  apply (PhysicsLogic.Paradigm.Dynamics.ObservedHistory.determined_future_iff_observed_forward_uniqueness
    process (fun now later _ => now ∈ domain ∧ later ∈ domain ∧ now ≤ later) current future).mp
  intro first second firstAllowed _secondAllowed same
  obtain ⟨update, _, evolves⟩ := closed current firstAllowed.1 future
    firstAllowed.2.1 firstAllowed.2.2
  rw [evolves, evolves, same]

omit [MeasurableSpace Sample] in
theorem closed_current_states_cannot_have_different_selected_futures
    (process : Index -> Sample -> State) (domain : Set Index)
    (closed : MeasurableStateClosureOn process domain)
    (current future : Index) (currentInside : current ∈ domain) (futureInside : future ∈ domain)
    (before : current ≤ future) (first second : Sample)
    (same : process current first = process current second) :
    process future first = process future second := by
  have unique := measurable_closure_has_paradigm_observed_forward_uniqueness process domain closed current
  exact unique future (process current first) (process future first) (process future second)
    ⟨first, ⟨currentInside, futureInside, before⟩, rfl, rfl⟩
    ⟨second, ⟨currentInside, futureInside, before⟩, same.symm, rfl⟩

theorem a_fluctuating_future_known_from_the_past_but_independent_of_the_present_is_not_markov
    (process : Index -> Sample -> State) (law : Measure Sample) (domain : Set Index)
    (current future : Index) (currentInside : current ∈ domain) (futureInside : future ∈ domain)
    (before : current ≤ future) (query : State -> Real) (measurableQuery : Measurable query)
    (moment : MemLp (query ∘ process future) 2 law)
    (pastKnows : StronglyMeasurable[pastInformation process domain current]
      (query ∘ process future))
    (independent : IndepFun (query ∘ process future) (process current) law)
    (fluctuates : 0 < cov[query ∘ process future, query ∘ process future; law]) :
    ¬MarkovOn process law domain := by
  intro markov
  letI := markov.1
  have futureMeasurable : Measurable (query ∘ process future) :=
    measurableQuery.comp (markov.2.2.1 future futureInside)
  have currentMeasurable := markov.2.2.1 current currentInside
  have same := markov.2.2.2 current currentInside future futureInside before query measurableQuery
    (moment.integrable (by norm_num))
  rw [condExp_of_stronglyMeasurable
    (measurable_observations_give_a_valid_past_information_algebra process domain markov.2.2.1 current)
    pastKnows (moment.integrable (by norm_num))] at same
  have noInformation := condExp_indep_eq futureMeasurable.comap_le currentMeasurable.comap_le
    (comap_measurable (query ∘ process future)).stronglyMeasurable
    ((IndepFun_iff_Indep _ _ _).mp independent)
  have constant : query ∘ process future =ᵐ[law] fun _ => ∫ initial, query (process future initial) ∂law :=
    same.trans noInformation
  have zero : cov[query ∘ process future, query ∘ process future; law] = 0 := by
    unfold covariance
    apply integral_eq_zero_of_ae
    filter_upwards [constant] with initial value
    dsimp only [Function.comp_apply, Pi.zero_apply] at value ⊢
    simp only [value, sub_self, mul_zero]
  exact (ne_of_gt fluctuates) zero

/-- A past-recoverable innovation can obstruct prediction even when future and present correlate. -/
theorem a_past_known_fluctuating_residual_independent_of_the_present_is_not_markov
    (process : Index -> Sample -> State) (law : Measure Sample) (domain : Set Index)
    (current future : Index) (currentInside : current ∈ domain) (futureInside : future ∈ domain)
    (before : current ≤ future) (query predictor : State -> Real)
    (queryMeasurable : Measurable query) (predictorMeasurable : Measurable predictor)
    (futureMoment : MemLp (query ∘ process future) 2 law)
    (predictorMoment : MemLp (predictor ∘ process current) 2 law)
    (pastKnows : StronglyMeasurable[pastInformation process domain current]
      (query ∘ process future - predictor ∘ process current))
    (independent : IndepFun (query ∘ process future - predictor ∘ process current)
      (process current) law)
    (fluctuates : 0 < cov[query ∘ process future - predictor ∘ process current,
      query ∘ process future - predictor ∘ process current; law]) :
    ¬MarkovOn process law domain := by
  intro markov
  letI := markov.1
  have currentMeasurable := markov.2.2.1 current currentInside
  have pastValid := measurable_observations_give_a_valid_past_information_algebra
    process domain markov.2.2.1 current
  have futureIntegrable := futureMoment.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have predictorIntegrable := predictorMoment.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have predictorKnown := (predictorMeasurable.comp
    (comap_measurable (process current))).stronglyMeasurable
  have presentPredictor :
      law[predictor ∘ process current | currentInformation process current] =
        predictor ∘ process current :=
    condExp_of_stronglyMeasurable currentMeasurable.comap_le predictorKnown predictorIntegrable
  have pastPredictor := condExp_of_stronglyMeasurable pastValid
    (predictorKnown.mono
      (current_information_is_part_of_the_actual_past process domain current currentInside))
    predictorIntegrable
  have predictions := markov.2.2.2 current currentInside future futureInside before
    query queryMeasurable futureIntegrable
  have same :
      law[query ∘ process future - predictor ∘ process current |
        pastInformation process domain current] =ᵐ[law]
      law[query ∘ process future - predictor ∘ process current |
        currentInformation process current] := by
    filter_upwards [condExp_sub futureIntegrable predictorIntegrable
      (pastInformation process domain current),
      condExp_sub futureIntegrable predictorIntegrable (currentInformation process current),
      predictions] with initial pastValue presentValue predicted
    simp only [Pi.sub_apply] at pastValue presentValue
    rw [pastValue, presentValue, predicted, pastPredictor, presentPredictor]
  rw [condExp_of_stronglyMeasurable pastValid pastKnows
    (futureIntegrable.sub predictorIntegrable)] at same
  have residualMeasurable := (queryMeasurable.comp
    (markov.2.2.1 future futureInside)).sub (predictorMeasurable.comp currentMeasurable)
  have noInformation := condExp_indep_eq residualMeasurable.comap_le currentMeasurable.comap_le
    (comap_measurable (query ∘ process future - predictor ∘ process current)).stronglyMeasurable
    ((IndepFun_iff_Indep _ _ _).mp independent)
  have constant := same.trans noInformation
  have zero : cov[query ∘ process future - predictor ∘ process current,
      query ∘ process future - predictor ∘ process current; law] = 0 := by
    unfold covariance
    apply integral_eq_zero_of_ae
    filter_upwards [constant] with initial value
    simp only [value, sub_self, mul_zero, Pi.zero_apply]
  exact (ne_of_gt fluctuates) zero

end

end PhysicsLogic.Framework.InitialEnsemblePrediction


namespace PhysicsLogic.Framework.InitialEnsemblePrediction

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Sample History Noise : Type*}
  [MeasurableSpace Sample] [MeasurableSpace History]
  [MeasurableSpace Noise] [StandardBorelSpace Noise] [Nonempty Noise]

theorem an_independent_input_keeps_its_actual_law_after_conditioning
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (history : Sample -> History) (noise : Sample -> Noise)
    (historyMeasurable : Measurable history) (noiseMeasurable : Measurable noise)
    (independent : IndepFun noise history law) :
    letI := normalized
    condDistrib noise history law =ᵐ[law.map history] Kernel.const History (law.map noise) := by
  letI := normalized
  letI : IsProbabilityMeasure (law.map noise) :=
    Measure.isProbabilityMeasure_map noiseMeasurable.aemeasurable
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable historyMeasurable noiseMeasurable
  rw [Measure.compProd_const]
  exact (indepFun_iff_map_prod_eq_prod_map_map historyMeasurable.aemeasurable
    noiseMeasurable.aemeasurable).mp independent.symm

theorem an_independent_input_gives_the_actual_conditional_query_integral
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (history : Sample -> History) (noise : Sample -> Noise)
    (historyMeasurable : Measurable history) (noiseMeasurable : Measurable noise)
    (independent : IndepFun noise history law)
    (query : History × Noise -> Real) (queryMeasurable : Measurable query)
    (integrable : Integrable (fun initial => query (history initial, noise initial)) law) :
    law[fun initial => query (history initial, noise initial) |
      MeasurableSpace.comap history inferInstance] =ᵐ[law]
        fun initial => ∫ input, query (history initial, input) ∂law.map noise := by
  letI := normalized
  have conditional := condExp_prod_ae_eq_integral_condDistrib historyMeasurable
    noiseMeasurable.aemeasurable queryMeasurable.stronglyMeasurable integrable
  have unchanged := ae_of_ae_map historyMeasurable.aemeasurable
    (an_independent_input_keeps_its_actual_law_after_conditioning law normalized
      history noise historyMeasurable noiseMeasurable independent)
  refine conditional.trans ?_
  filter_upwards [unchanged] with initial same
  rw [same]
  rfl

theorem a_history_independent_input_predicts_through_the_retained_state
    {State : Type*} [MeasurableSpace State]
    (law : Measure Sample) (normalized : IsProbabilityMeasure law)
    (history : Sample -> History) (noise : Sample -> Noise)
    (historyMeasurable : Measurable history) (noiseMeasurable : Measurable noise)
    (independent : IndepFun noise history law)
    (readout : History -> State) (readoutMeasurable : Measurable readout)
    (advance : State × Noise -> State) (advanceMeasurable : Measurable advance)
    (query : State -> Real) (queryMeasurable : Measurable query)
    (integrable : Integrable
      (fun initial => query (advance (readout (history initial), noise initial))) law) :
    law[fun initial => query (advance (readout (history initial), noise initial)) |
      MeasurableSpace.comap history inferInstance] =ᵐ[law]
        law[fun initial => query (advance (readout (history initial), noise initial)) |
          MeasurableSpace.comap (readout ∘ history) inferInstance] := by
  have past := an_independent_input_gives_the_actual_conditional_query_integral
    law normalized history noise historyMeasurable noiseMeasurable independent
      (fun pair => query (advance (readout pair.1, pair.2)))
      (queryMeasurable.comp (advanceMeasurable.comp
        ((readoutMeasurable.comp measurable_fst).prodMk measurable_snd))) integrable
  have current := an_independent_input_gives_the_actual_conditional_query_integral
    law normalized (readout ∘ history) noise (readoutMeasurable.comp historyMeasurable)
      noiseMeasurable
      (by simpa only [Function.id_comp] using
        independent.comp (φ := id) (ψ := readout) measurable_id readoutMeasurable)
      (query ∘ advance) (queryMeasurable.comp advanceMeasurable) integrable
  exact past.trans current.symm

end

end PhysicsLogic.Framework.InitialEnsemblePrediction

namespace PhysicsLogic.Framework.InitialEnsemblePrediction

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Sample State Index Noise : Type*} [Preorder Index]
  [MeasurableSpace Sample] [MeasurableSpace State]
  [MeasurableSpace Noise] [StandardBorelSpace Noise] [Nonempty Noise]

def pastRecord (process : Index -> Sample -> State) (domain : Set Index)
    (current : Index) (initial : Sample) :
    {earlier : Index // earlier ∈ domain ∧ earlier ≤ current} -> State :=
  fun earlier => process earlier.1 initial

theorem measurable_observations_give_a_measurable_record_of_the_whole_past
    (process : Index -> Sample -> State) (domain : Set Index)
    (measurableProcess : ∀ time ∈ domain, Measurable (process time)) (current : Index) :
    Measurable (pastRecord process domain current) :=
  measurable_pi_lambda _ fun earlier => measurableProcess earlier.1 earlier.2.1

omit [MeasurableSpace Sample] in
theorem the_actual_past_record_generates_exactly_the_observed_information
    (process : Index -> Sample -> State) (domain : Set Index) (current : Index) :
    MeasurableSpace.comap (pastRecord process domain current) inferInstance =
      pastInformation process domain current := by
  apply le_antisymm
  · letI : MeasurableSpace Sample := pastInformation process domain current
    have measurableRecord : @Measurable Sample
        ({earlier : Index // earlier ∈ domain ∧ earlier ≤ current} -> State)
        (pastInformation process domain current) inferInstance
        (pastRecord process domain current) := by
      apply measurable_pi_lambda
      intro earlier
      exact (comap_measurable (process earlier.1)).mono
        (every_earlier_observation_is_part_of_the_actual_past process domain
          earlier.1 current earlier.2.1 earlier.2.2) le_rfl
    exact measurableRecord.comap_le
  · apply iSup_le
    intro earlier
    have observation : @Measurable Sample State
        (MeasurableSpace.comap (pastRecord process domain current) inferInstance) inferInstance
        (process earlier.1) :=
      (measurable_pi_apply earlier).comp (comap_measurable (pastRecord process domain current))
    exact observation.comap_le

theorem history_independent_updates_give_the_actual_markov_property
    (process : Index -> Sample -> State) (law : Measure Sample) (domain : Set Index)
    (normalized : IsProbabilityMeasure law) (inhabited : domain.Nonempty)
    (measurableProcess : ∀ time ∈ domain, Measurable (process time))
    (updates : ∀ current ∈ domain, ∀ future ∈ domain, current ≤ future ->
      ∃ input : Sample -> Noise, Measurable input ∧
        IndepFun input (pastRecord process domain current) law ∧
          ∃ advance : State × Noise -> State, Measurable advance ∧
            ∀ initial, process future initial = advance (process current initial, input initial)) :
    MarkovOn process law domain := by
  refine ⟨normalized, inhabited, measurableProcess, ?_⟩
  intro current currentInside future futureInside before query queryMeasurable integrable
  obtain ⟨input, inputMeasurable, independent, advance, advanceMeasurable, evolves⟩ :=
    updates current currentInside future futureInside before
  let currentIndex : {earlier : Index // earlier ∈ domain ∧ earlier ≤ current} :=
    ⟨current, currentInside, le_rfl⟩
  let extract : ({earlier : Index // earlier ∈ domain ∧ earlier ≤ current} -> State) -> State :=
    fun history => history currentIndex
  have extracts : extract ∘ pastRecord process domain current = process current := rfl
  have form : (fun initial =>
      query (advance (extract (pastRecord process domain current initial), input initial))) =
      query ∘ process future := by
    funext initial
    simp only [Function.comp_apply, evolves, extract, pastRecord, currentIndex]
  have predicted := a_history_independent_input_predicts_through_the_retained_state
    law normalized (pastRecord process domain current) input
      (measurable_observations_give_a_measurable_record_of_the_whole_past
        process domain measurableProcess current) inputMeasurable independent
      extract (measurable_pi_apply currentIndex) advance advanceMeasurable query queryMeasurable
      (by rw [form]; exact integrable)
  rw [form, the_actual_past_record_generates_exactly_the_observed_information, extracts] at predicted
  exact predicted

end

end PhysicsLogic.Framework.InitialEnsemblePrediction

namespace PhysicsLogic.Framework.InitialEnsemblePrediction.Countermodels

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

def persistentObservation (_ : Nat) (initial : Real) : Real := initial

def erasedAndRestoredObservation (time : Nat) (initial : Real) : Real :=
  if time = 1 then 0 else initial

theorem persistent_gaussian_observation_has_nonvacuous_prediction :
    NonvacuousMarkovOn persistentObservation (gaussianReal 0 1) Set.univ := by
  refine ⟨measurable_state_closure_gives_the_actual_markov_prediction_property
    persistentObservation (gaussianReal 0 1) Set.univ inferInstance ⟨0, Set.mem_univ _⟩
      (fun _ _ => measurable_id) (fun _ _ _ _ _ => ⟨id, measurable_id, fun _ => rfl⟩),
    0, Set.mem_univ _, id, measurable_id, memLp_id_gaussianReal 2, ?_⟩
  change (0 : Real) < cov[id, id; gaussianReal 0 1]
  rw [covariance_self aemeasurable_id, variance_id_gaussianReal]
  norm_num

theorem restoring_an_erased_observation_is_not_markov :
    ¬MarkovOn erasedAndRestoredObservation (gaussianReal 0 1) Set.univ := by
  apply a_fluctuating_future_known_from_the_past_but_independent_of_the_present_is_not_markov
    erasedAndRestoredObservation (gaussianReal 0 1) Set.univ 1 2
      (Set.mem_univ _) (Set.mem_univ _) (by norm_num) id measurable_id
  · simpa [Function.comp_def, erasedAndRestoredObservation] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  · have known := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      erasedAndRestoredObservation Set.univ 0 1 (Set.mem_univ _) (by norm_num) id measurable_id
    simpa [Function.comp_def, erasedAndRestoredObservation] using known
  · simpa [Function.comp_def, erasedAndRestoredObservation] using
      (indepFun_const_right (X := (id : Real -> Real)) (μ := gaussianReal 0 1) (0 : Real))
  · change (0 : Real) < cov[id, id; gaussianReal 0 1]
    rw [covariance_self aemeasurable_id, variance_id_gaussianReal]
    norm_num

theorem actual_observable_erasure_can_destroy_nonvacuous_markov_prediction :
    NonvacuousMarkovOn persistentObservation (gaussianReal 0 1) Set.univ ∧
      ¬MarkovOn erasedAndRestoredObservation (gaussianReal 0 1) Set.univ :=
  ⟨persistent_gaussian_observation_has_nonvacuous_prediction,
    restoring_an_erased_observation_is_not_markov⟩

end

end PhysicsLogic.Framework.InitialEnsemblePrediction.Countermodels
