import PhysicsLogic.Framework.NonequilibriumWorkIdentity
import PhysicsLogic.Framework.MemoryKernelReduction
import PhysicsLogic.Framework.StochasticStatePrediction
import PhysicsLogic.Framework.CoarseGrainedScaling
import PhysicsLogic.Framework.ReciprocalTransport
import PhysicsLogic.Framework.EquilibriumExcitationResponse
import PhysicsLogic.Paradigm.OrderedLimits
import PhysicsLogic.Paradigm.ReductionAndOntologyPositions
import PhysicsLogic.Philosophy.ProbabilityRoles
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
An independent finite-state specialization of Jarzynski 1997, equations
(2), (5), and (8): instantaneous Hamiltonian switching, its canonical
exponential average, and the mean-work consequence. This is not a proof of
the finite-time reservoir dynamics. A second, three-event test constructs
actual stochastic heating between two quenches, canonical reverse preparation,
and a terminal distribution that is not equilibrated.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.StatMech

open PhysicsLogic.Framework
open scoped BigOperators

variable {State : Type} [Fintype State] [Nonempty State]

def partition (beta : Real) (energy : State -> Real) : Real :=
  ∑ state, Real.exp (-beta * energy state)

theorem partition_pos (beta : Real) (energy : State -> Real) :
    0 < partition beta energy :=
  (FiniteCanonicalData.mk beta energy).finite_partition_is_positive

def gibbsWeight (beta : Real) (energy : State -> Real) (state : State) : Real :=
  Real.exp (-beta * energy state) / partition beta energy

theorem gibbs_weight_pos (beta : Real) (energy : State -> Real) (state : State) :
    0 < gibbsWeight beta energy state :=
  (FiniteCanonicalData.mk beta energy).finite_canonical_probability_is_positive state

theorem gibbs_weights_sum_one (beta : Real) (energy : State -> Real) :
    ∑ state, gibbsWeight beta energy state = 1 :=
  (FiniteCanonicalData.mk beta energy).finite_canonical_probabilities_sum_to_one

def gibbsPMF (beta : Real) (energy : State -> Real) : PMF State :=
  (FiniteCanonicalData.mk beta energy).pmf

@[simp] theorem gibbs_pmf_toReal (beta : Real) (energy : State -> Real) (state : State) :
    (gibbsPMF beta energy state).toReal = gibbsWeight beta energy state := by
  exact (FiniteCanonicalData.mk beta energy).finite_canonical_pmf_has_the_computed_probability state

def ensemble (beta : Real) (energy : State -> Real) : ClassicalWorkEnsemble State :=
  ClassicalWorkEnsemble.ofPMF (gibbsPMF beta energy)

def quenchWork (initialEnergy finalEnergy : State -> Real) (state : State) : Real :=
  finalEnergy state - initialEnergy state

def freeEnergyDifference (beta : Real) (initialEnergy finalEnergy : State -> Real) : Real :=
  -(Real.log (partition beta finalEnergy / partition beta initialEnergy)) / beta

theorem finite_quench_exponential_average
    (beta : Real) (initialEnergy finalEnergy : State -> Real) :
    (ensemble beta initialEnergy).expectation
        (fun state => Real.exp (-beta * quenchWork initialEnergy finalEnergy state)) =
      partition beta finalEnergy / partition beta initialEnergy := by
  rw [ensemble, ClassicalWorkEnsemble.finite_pmf_expectation]
  simp only [gibbs_pmf_toReal]
  have cancel (state : State) :
      gibbsWeight beta initialEnergy state *
          Real.exp (-beta * quenchWork initialEnergy finalEnergy state) =
        Real.exp (-beta * finalEnergy state) / partition beta initialEnergy := by
    unfold gibbsWeight quenchWork
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  simp_rw [cancel]
  rw [← Finset.sum_div]
  rfl

theorem finite_quench_identity
    (beta : Real) (initialEnergy finalEnergy : State -> Real) (positiveBeta : 0 < beta) :
    (ensemble beta initialEnergy).expectation
        (fun state => Real.exp (-beta * quenchWork initialEnergy finalEnergy state)) =
      Real.exp (-beta * freeEnergyDifference beta initialEnergy finalEnergy) := by
  rw [finite_quench_exponential_average]
  have exponent :
      -beta * freeEnergyDifference beta initialEnergy finalEnergy =
        Real.log (partition beta finalEnergy / partition beta initialEnergy) := by
    unfold freeEnergyDifference
    field_simp [ne_of_gt positiveBeta]
  rw [exponent, Real.exp_log (div_pos (partition_pos _ _) (partition_pos _ _))]

theorem finite_quench_mean_work_bound
    (beta : Real) (initialEnergy finalEnergy : State -> Real) (positiveBeta : 0 < beta) :
    freeEnergyDifference beta initialEnergy finalEnergy ≤
      (ensemble beta initialEnergy).expectation (quenchWork initialEnergy finalEnergy) := by
  exact ClassicalWorkEnsemble.exponential_identity_implies_mean_work_bound
    (ensemble beta initialEnergy) beta
    (freeEnergyDifference beta initialEnergy finalEnergy)
    ((ensemble beta initialEnergy).expectation (quenchWork initialEnergy finalEnergy))
    (quenchWork initialEnergy finalEnergy) positiveBeta
    (ClassicalWorkEnsemble.finite_pmf_work_moment_domain _ _ _) rfl
    (finite_quench_identity beta initialEnergy finalEnergy positiveBeta)

def initialEnergy (state : Fin 3) : Real :=
  if state = 2 then Real.log 2 else 0

def finalEnergy (state : Fin 3) : Real :=
  if state = 0 then Real.log 2 else 0

theorem quench_partitions :
    partition 1 initialEnergy = 5 / 2 ∧ partition 1 finalEnergy = 5 / 2 := by
  have initial0 : initialEnergy 0 = 0 := by simp [initialEnergy]
  have initial1 : initialEnergy 1 = 0 := by simp [initialEnergy]
  have initial2 : initialEnergy 2 = Real.log 2 := by simp [initialEnergy]
  have final0 : finalEnergy 0 = Real.log 2 := by simp [finalEnergy]
  have final1 : finalEnergy 1 = 0 := by simp [finalEnergy]
  have final2 : finalEnergy 2 = 0 := by simp [finalEnergy]
  have expNegativeLog : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]
    norm_num
  norm_num [partition, Fin.sum_univ_succ, initial0, initial1, initial2,
    final0, final1, final2, expNegativeLog]

theorem quench_free_energy : freeEnergyDifference 1 initialEnergy finalEnergy = 0 := by
  simp [freeEnergyDifference, quench_partitions.1, quench_partitions.2]

/-- The ensemble inequality holds although a positive-probability run violates
the corresponding pointwise inequality. -/
theorem three_state_quench_separates_average_from_each_run :
    freeEnergyDifference 1 initialEnergy finalEnergy ≤
        (ensemble 1 initialEnergy).expectation (quenchWork initialEnergy finalEnergy) ∧
      (gibbsPMF 1 initialEnergy (2 : Fin 3)).toReal = 1 / 5 ∧
        quenchWork initialEnergy finalEnergy (2 : Fin 3) <
          freeEnergyDifference 1 initialEnergy finalEnergy := by
  refine ⟨finite_quench_mean_work_bound _ _ _ (by norm_num), ?_, ?_⟩
  · norm_num [gibbs_pmf_toReal, gibbsWeight, initialEnergy, quench_partitions.1,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]
  · rw [quench_free_energy]
    have positiveLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simpa [quenchWork, initialEnergy, finalEnergy] using neg_neg_of_pos positiveLog


namespace DrivenProtocol

open FiniteDrivenWork

def energyA (state : Fin 2) : Real := if state = 0 then 0 else Real.log 3 / 2

def energyM (state : Fin 2) : Real := if state = 0 then 0 else Real.log 2 / 2

def energyB (state : Fin 2) : Real := if state = 0 then Real.log 2 / 2 else 0

def thermalUpdate : FiniteTransitionKernel (Fin 2) where
  transition := fun initial final =>
    if initial = 0 then (if final = 0 then 3 / 4 else 1 / 4) else 1 / 2

def protocol : Data (Fin 2) 3 where
  beta := 2
  energy := ![energyA, energyM, energyM, energyB]
  update := ![FiniteTransitionKernel.identity (Fin 2), thermalUpdate,
    FiniteTransitionKernel.identity (Fin 2)]

theorem half_log_energy_has_the_computed_boltzmann_weight (ratio : Real) (positive : 0 < ratio) :
    Real.exp (-(2 * (Real.log ratio / 2))) = 1 / ratio := by
  rw [show -(2 * (Real.log ratio / 2)) = -Real.log ratio by ring,
    Real.exp_neg, Real.exp_log positive]
  exact (one_div ratio).symm

theorem actual_protocol_partitions (stage : Fin 4) :
    (protocol.canonicalAt stage).partition = ![4 / 3, 3 / 2, 3 / 2, 3 / 2] stage := by
  unfold FiniteCanonicalData.partition
  rw [Fin.sum_univ_two]
  fin_cases stage <;>
    norm_num [Data.canonicalAt, protocol, FiniteCanonicalData.boltzmannWeight,
      energyA, energyM, energyB,
      half_log_energy_has_the_computed_boltzmann_weight 2 (by norm_num),
      half_log_energy_has_the_computed_boltzmann_weight 3 (by norm_num)]

theorem actual_protocol_canonical_probabilities (stage : Fin 4) :
    (protocol.canonicalAt stage).probability =
      ![![3 / 4, 1 / 4], ![2 / 3, 1 / 3], ![2 / 3, 1 / 3], ![1 / 3, 2 / 3]] stage := by
  funext state
  unfold FiniteCanonicalData.probability
  rw [actual_protocol_partitions]
  fin_cases stage <;> fin_cases state <;>
    norm_num [Data.canonicalAt, protocol, FiniteCanonicalData.boltzmannWeight,
      energyA, energyM, energyB,
      half_log_energy_has_the_computed_boltzmann_weight 2 (by norm_num),
      half_log_energy_has_the_computed_boltzmann_weight 3 (by norm_num)]

theorem actual_protocol_updates_are_stochastic : protocol.StochasticStepsAt := by
  intro step
  fin_cases step
  · exact FiniteTransitionKernel.identity_update_is_stochastic
  · constructor
    · intro initial final
      fin_cases initial <;> fin_cases final <;> norm_num [protocol, thermalUpdate]
    · intro initial
      change ∑ final, thermalUpdate.transition initial final = 1
      rw [Fin.sum_univ_two]
      fin_cases initial <;> norm_num [thermalUpdate]
      all_goals rfl
  · exact FiniteTransitionKernel.identity_update_is_stochastic

theorem actual_protocol_updates_obey_canonical_detailed_balance : protocol.DetailedBalanceStepsAt := by
  intro step
  fin_cases step
  · exact FiniteTransitionKernel.identity_update_obeys_detailed_balance _
  · change thermalUpdate.DetailedBalanceAt (protocol.canonicalAt 2).probability
    rw [actual_protocol_canonical_probabilities]
    intro initial final
    fin_cases initial <;> fin_cases final <;>
      norm_num [thermalUpdate, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  · exact FiniteTransitionKernel.identity_update_obeys_detailed_balance _

theorem actual_protocol_separates_control_and_heat : protocol.SeparatedControlAndHeatAt := by
  classical
  intro step
  fin_cases step
  · left
    intro initial final
    rfl
  · exact Or.inr rfl
  · left
    intro initial final
    rfl

theorem actual_protocol_is_gibbs_preserving : protocol.GibbsPreservingStepsAt :=
  protocol.actual_detailed_balance_steps_derive_gibbs_preserving_driving
    actual_protocol_updates_are_stochastic actual_protocol_updates_obey_canonical_detailed_balance

theorem actual_three_event_protocol_realizes_forward_and_reverse_work :
    protocol.NonvacuousFiniteReverseWorkAt :=
  protocol.actual_canonical_schedules_realize_nonvacuous_forward_reverse_work (by norm_num [protocol])
    actual_protocol_updates_are_stochastic actual_protocol_updates_obey_canonical_detailed_balance
    actual_protocol_separates_control_and_heat

theorem actual_three_event_exponential_average :
    (protocol.ensemble actual_protocol_updates_are_stochastic).expectation
      (fun history => Real.exp (-protocol.beta * protocol.work history)) = 9 / 8 := by
  rw [protocol.protocol_expectation_is_the_actual_weighted_path_sum,
    protocol.gibbs_preserving_steps_derive_the_actual_partition_ratio actual_protocol_is_gibbs_preserving,
    actual_protocol_partitions, actual_protocol_partitions]
  change (3 / 2 : Real) / (4 / 3) = 9 / 8
  norm_num

theorem actual_three_event_mean_work_bound :
    protocol.freeEnergyDifference ≤
      (protocol.ensemble actual_protocol_updates_are_stochastic).expectation protocol.work :=
  protocol.gibbs_preserving_driving_derives_mean_work_bound actual_protocol_is_gibbs_preserving
    (by norm_num [protocol])

def trajectory (initial final : Fin 2) : History (Fin 2) 3 := ![initial, initial, final, final]

theorem actual_trajectory_probabilities (initial final : Fin 2) :
    protocol.pathWeight (trajectory initial final) =
      ![3 / 4, 1 / 4] initial * thermalUpdate.transition initial final := by
  unfold Data.pathWeight Data.conditionalWeight
  rw [actual_protocol_canonical_probabilities, Fin.prod_univ_three]
  change ![3 / 4, 1 / 4] initial *
    (((FiniteTransitionKernel.identity (Fin 2)).transition initial initial *
      thermalUpdate.transition initial final) *
        (FiniteTransitionKernel.identity (Fin 2)).transition final final) = _
  simp [FiniteTransitionKernel.identity]

theorem actual_terminal_distribution :
    protocol.terminalProbability = ![11 / 16, 5 / 16] := by
  classical
  funext final
  unfold Data.terminalProbability
  simp only [Data.sum_coordinates_splits_first_state, Fintype.sum_unique]
  unfold Data.pathWeight Data.conditionalWeight
  simp only [actual_protocol_canonical_probabilities, Fin.prod_univ_three]
  change (∑ initial : Fin 2, ∑ afterControl : Fin 2, ∑ afterHeat : Fin 2, ∑ lastState : Fin 2,
    if lastState = final then ![3 / 4, 1 / 4] initial *
      (((FiniteTransitionKernel.identity (Fin 2)).transition initial afterControl *
        thermalUpdate.transition afterControl afterHeat) *
          (FiniteTransitionKernel.identity (Fin 2)).transition afterHeat lastState) else 0) = _
  simp only [Fin.sum_univ_two]
  fin_cases final <;>
    norm_num [FiniteTransitionKernel.identity, thermalUpdate]

theorem identity_and_reversal_do_not_require_finite_window_equilibration :
    protocol.NonvacuousFiniteReverseWorkAt ∧
      protocol.terminalProbability ≠ (protocol.canonicalAt 3).probability := by
  refine ⟨actual_three_event_protocol_realizes_forward_and_reverse_work, ?_⟩
  intro equilibrated
  have component := congrFun equilibrated (0 : Fin 2)
  rw [actual_terminal_distribution, actual_protocol_canonical_probabilities] at component
  norm_num [Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] at component


theorem actual_free_energy_difference :
    protocol.freeEnergyDifference = -Real.log (9 / 8) / 2 := by
  have identity := protocol.gibbs_preserving_driving_derives_exponential_work_identity
    actual_protocol_is_gibbs_preserving (by norm_num [protocol])
  rw [actual_three_event_exponential_average] at identity
  have logarithm := congrArg Real.log identity
  rw [Real.log_exp] at logarithm
  change Real.log (9 / 8) = -(2 : Real) * protocol.freeEnergyDifference at logarithm
  linarith

theorem actual_selected_low_work : protocol.work (trajectory 1 1) = -Real.log 3 / 2 := by
  unfold Data.work
  rw [Fin.sum_univ_three]
  change ((Real.log 2 / 2 - Real.log 3 / 2) + (Real.log 2 / 2 - Real.log 2 / 2)) +
    (0 - Real.log 2 / 2) = _
  ring

theorem actual_heat_exchange_retains_the_first_law :
    protocol.work (trajectory 0 1) = -Real.log 2 / 2 ∧
      protocol.heat (trajectory 0 1) = Real.log 2 / 2 ∧
        protocol.work (trajectory 0 1) + protocol.heat (trajectory 0 1) =
          protocol.energy 3 (trajectory 0 1 3) - protocol.energy 0 (trajectory 0 1 0) := by
  refine ⟨?_, ?_, protocol.path_work_and_heat_give_the_actual_endpoint_energy_change _⟩
  · unfold Data.work
    rw [Fin.sum_univ_three]
    change ((0 - 0) + (0 - 0)) + (0 - Real.log 2 / 2) = _
    ring
  · unfold Data.heat
    rw [Fin.sum_univ_three]
    change ((0 - 0) + (Real.log 2 / 2 - 0)) + (0 - 0) = _
    ring

theorem actual_reverse_trajectory_probabilities (initial final : Fin 2) :
    protocol.reverse.pathWeight (Data.reverseHistory (trajectory initial final)) =
      ![1 / 3, 2 / 3] final * thermalUpdate.transition final initial := by
  unfold Data.pathWeight
  rw [protocol.reversed_conditional_weight_uses_reversed_transitions, Fin.prod_univ_three]
  have preparation : protocol.reverse.canonicalAt 0 = protocol.canonicalAt 3 := rfl
  rw [preparation, actual_protocol_canonical_probabilities]
  change ![1 / 3, 2 / 3] final *
    (((FiniteTransitionKernel.identity (Fin 2)).transition initial initial *
      thermalUpdate.transition final initial) *
        (FiniteTransitionKernel.identity (Fin 2)).transition final final) = _
  simp [FiniteTransitionKernel.identity]

theorem actual_forward_reverse_work_weights (history : History (Fin 2) 3) :
    protocol.pathWeight history =
      Real.exp (protocol.beta * (protocol.work history - protocol.freeEnergyDifference)) *
        protocol.reverse.pathWeight (Data.reverseHistory history) :=
  protocol.canonical_preparations_and_detailed_balance_derive_path_work_ratio
    actual_protocol_updates_obey_canonical_detailed_balance (by norm_num [protocol]) history

theorem actual_identity_allows_a_positive_probability_run_below_free_energy :
    protocol.NonvacuousFiniteReverseWorkAt ∧
      protocol.pathWeight (trajectory 1 1) = 1 / 8 ∧
        protocol.work (trajectory 1 1) < protocol.freeEnergyDifference := by
  refine ⟨actual_three_event_protocol_realizes_forward_and_reverse_work, ?_, ?_⟩
  · rw [actual_trajectory_probabilities]
    norm_num [thermalUpdate]
  · rw [actual_selected_low_work, actual_free_energy_difference]
    have ordered : Real.log (9 / 8 : Real) < Real.log 3 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith

def terminalRepreparedReverseWeight (history : History (Fin 2) 3) : Real :=
  protocol.terminalProbability (history 0) * protocol.reverse.conditionalWeight history

theorem reverse_experiment_prepared_from_the_actual_final_law_is_normalized :
    (∑ history : History (Fin 2) 3, terminalRepreparedReverseWeight history) = 1 := by
  unfold terminalRepreparedReverseWeight
  rw [protocol.reverse.stochastic_path_sum_is_the_initial_mass
    (protocol.reversing_the_update_order_preserves_stochastic_rows actual_protocol_updates_are_stochastic)]
  exact (protocol.actual_terminal_marginal_is_a_normalized_probability_law
    actual_protocol_updates_are_stochastic).2

theorem actual_terminal_repreparation_does_not_supply_the_canonical_work_ratio :
    protocol.NonvacuousFiniteReverseWorkAt ∧
      (∑ history : History (Fin 2) 3, terminalRepreparedReverseWeight history) = 1 ∧
        protocol.pathWeight (trajectory 1 1) ≠
          Real.exp (protocol.beta * (protocol.work (trajectory 1 1) - protocol.freeEnergyDifference)) *
            terminalRepreparedReverseWeight (Data.reverseHistory (trajectory 1 1)) := by
  refine ⟨actual_three_event_protocol_realizes_forward_and_reverse_work,
    reverse_experiment_prepared_from_the_actual_final_law_is_normalized, ?_⟩
  have weight : terminalRepreparedReverseWeight (Data.reverseHistory (trajectory 1 1)) = 5 / 32 := by
    unfold terminalRepreparedReverseWeight
    rw [protocol.reversed_conditional_weight_uses_reversed_transitions,
      actual_terminal_distribution, Fin.prod_univ_three]
    change (5 / 16 : Real) *
      ((FiniteTransitionKernel.identity (Fin 2)).transition 1 1 * thermalUpdate.transition 1 1 *
        (FiniteTransitionKernel.identity (Fin 2)).transition 1 1) = 5 / 32
    norm_num [FiniteTransitionKernel.identity, thermalUpdate]
  have correct := actual_forward_reverse_work_weights (trajectory 1 1)
  rw [actual_trajectory_probabilities, actual_reverse_trajectory_probabilities] at correct
  norm_num [thermalUpdate] at correct
  intro incorrect
  rw [actual_trajectory_probabilities, weight] at incorrect
  norm_num [thermalUpdate] at incorrect
  nlinarith

theorem actual_endpoint_entropy_retains_the_nonequilibrium_correction :
    protocol.beta * (protocol.work (trajectory 1 1) - protocol.freeEnergyDifference) <
      protocol.actualEndpointEntropy (trajectory 1 1) := by
  have positive : 0 < protocol.pathWeight (trajectory 1 1) := by
    rw [actual_trajectory_probabilities]
    norm_num [thermalUpdate]
  have domain := protocol.a_positive_weight_path_has_a_genuine_endpoint_entropy_domain
    actual_protocol_updates_are_stochastic _ positive
  have correction := protocol.actual_endpoint_entropy_has_a_final_nonequilibrium_correction
    (by norm_num [protocol]) (trajectory 1 1) domain
  rw [actual_terminal_distribution, actual_protocol_canonical_probabilities] at correction
  change protocol.actualEndpointEntropy (trajectory 1 1) =
    protocol.beta * (protocol.work (trajectory 1 1) - protocol.freeEnergyDifference) +
      Real.log ((2 / 3) / (5 / 16)) at correction
  norm_num at correction
  have positiveLog : 0 < Real.log (32 / 15 : Real) := Real.log_pos (by norm_num)
  linarith


end DrivenProtocol

end PhysicsLogicConsumer.StatMech

/-!
Independent finite-time memory tests use a decaying plus oscillatory kernel,
an actually changing history, and computed primitive-error budgets. They do not
assume a half-line absolute integral, a noise law, or a trajectory approximation.
Rectangular cancellation and noncommuting matrix order are checked separately.
-/

namespace PhysicsLogicConsumer.StatMech.CausalMemoryReuse

open MeasureTheory Set PhysicsLogic.Framework.CausalMemoryLocalization

noncomputable section

def kernel (lag : Real) : Real := 100 * Real.exp (-100 * lag) + Real.cos (100 * lag)

def primitive (lag : Real) : Real :=
  1 - Real.exp (-100 * lag) + Real.sin (100 * lag) / 100

def history (time : Real) : Real := 1 + time

def lagProfile (lag : Real) : Real := 2 - lag

def coefficientError (lag : Real) : Real →L[Real] Real :=
  scalarOperator (primitive lag) - scalarOperator (1 : Real)

theorem the_chosen_primitive_has_the_actual_kernel_as_derivative (lag : Real) :
    HasDerivAt primitive (kernel lag) lag := by
  have decay := ((hasDerivAt_id lag).const_mul (-100)).exp
  have oscillation := ((hasDerivAt_id lag).const_mul 100).sin
  convert ((decay.const_sub 1).add (oscillation.div_const 100)) using 1
  simp [kernel]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem the_operator_primitive_has_its_zero_initial_value_and_actual_dynamics :
    KernelPrimitiveOn (fun lag => scalarOperator (kernel lag))
      (fun lag => scalarOperator (primitive lag)) 1 := by
  refine ⟨?_, ?_⟩
  · ext
    simp [primitive, scalar_operator_acts_by_actual_multiplication]
  · intro lag _inside
    exact (the_chosen_primitive_has_the_actual_kernel_as_derivative lag).smul_const
      (ContinuousLinearMap.id Real Real)

theorem the_library_identifies_the_actual_finite_coefficient :
    scalarOperator (primitive 1) =
      finiteCoefficient (fun lag => scalarOperator (kernel lag))
        (fun _ => ContinuousLinearMap.id Real Real) 1 := by
  apply a_kernel_primitive_is_the_actual_finite_coefficient _ _ _
    the_operator_primitive_has_its_zero_initial_value_and_actual_dynamics
  exact (by unfold scalarOperator kernel; fun_prop :
    Continuous (fun lag => scalarOperator (kernel lag))).intervalIntegrable 0 1

set_option backward.isDefEq.respectTransparency false in
theorem the_primitive_error_norm_is_the_actual_scalar_error (lag : Real) :
    ‖coefficientError lag‖ = |primitive lag - 1| := by
  have same : coefficientError lag = scalarOperator (primitive lag - 1) := by
    ext
    simp only [coefficientError, ContinuousLinearMap.sub_apply,
      scalar_operator_acts_by_actual_multiplication]
    ring
  rw [same, scalar_operator_preserves_the_coefficient_norm, Real.norm_eq_abs]

theorem cancellation_keeps_the_primitive_error_small (lag : Real) :
    ‖coefficientError lag‖ ≤ Real.exp (-100 * lag) + 1 / 100 := by
  rw [the_primitive_error_norm_is_the_actual_scalar_error]
  have same : primitive lag - 1 = -Real.exp (-100 * lag) + Real.sin (100 * lag) / 100 := by
    unfold primitive
    ring
  rw [same]
  calc
    _ ≤ |-Real.exp (-100 * lag)| + |Real.sin (100 * lag) / 100| := abs_add_le _ _
    _ ≤ Real.exp (-100 * lag) + 1 / 100 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos (by norm_num : (0 : Real) < 100)]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (Real.abs_sin_le_one _) (by norm_num : (0 : Real) ≤ 100))

set_option backward.isDefEq.respectTransparency false in
theorem the_integrated_primitive_error_has_a_computed_budget :
    (∫ lag in (0 : Real)..1, ‖coefficientError lag‖) ≤ 1 / 50 := by
  have actualContinuous : Continuous (fun lag => ‖coefficientError lag‖) := by
    unfold coefficientError scalarOperator primitive
    fun_prop
  have boundContinuous : Continuous (fun lag : Real => Real.exp (-100 * lag) + 1 / 100) := by fun_prop
  have estimate : (∫ lag in (0 : Real)..1, ‖coefficientError lag‖) ≤
      ∫ lag in (0 : Real)..1, Real.exp (-100 * lag) + 1 / 100 :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : Real) ≤ 1)
      (actualContinuous.intervalIntegrable 0 1) (boundContinuous.intervalIntegrable 0 1)
        (fun lag _ => cancellation_keeps_the_primitive_error_small lag)
  have integral : (∫ lag in (0 : Real)..1, Real.exp (-100 * lag) + 1 / 100) =
      (1 - Real.exp (-100)) / 100 + 1 / 100 := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun lag : Real => Real.exp (-100 * lag))).intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-100 : Real) ≠ 0), integral_exp]
    norm_num
    ring
  rw [integral] at estimate
  have positive := Real.exp_pos (-100)
  linarith

theorem the_lag_profile_is_the_actual_changing_history (lag : Real) :
    lagProfile lag = history (1 - lag) ∧ HasDerivAt lagProfile (-1) lag := by
  constructor
  · simp [lagProfile, history]
    ring
  · exact (hasDerivAt_id lag).const_sub 2

set_option backward.isDefEq.respectTransparency false in
theorem the_library_bounds_the_actual_changing_history_memory :
    ‖memory (fun lag => scalarOperator (kernel lag)) history 1 -
      scalarOperator (1 : Real) (history 1)‖ ≤ Real.exp (-100) + 3 / 100 := by
  have memoryRegular : IntervalIntegrable
      (fun lag => scalarOperator (kernel lag) (lagProfile lag)) volume 0 1 :=
    (by unfold scalarOperator kernel lagProfile; fun_prop :
      Continuous (fun lag => scalarOperator (kernel lag) (lagProfile lag))).intervalIntegrable 0 1
  have errorRegular : IntervalIntegrable
      (fun lag => coefficientError lag (-1)) volume 0 1 :=
    (by unfold coefficientError scalarOperator primitive; fun_prop :
      Continuous (fun lag => coefficientError lag (-1))).intervalIntegrable 0 1
  have weightedRegular : IntervalIntegrable
      (fun lag => ‖coefficientError lag‖ * ‖(-1 : Real)‖) volume 0 1 :=
    (by unfold coefficientError scalarOperator primitive; fun_prop :
      Continuous (fun lag => ‖coefficientError lag‖ * ‖(-1 : Real)‖)).intervalIntegrable 0 1
  have coefficientRegular : IntervalIntegrable
      (fun lag => ‖coefficientError lag‖) volume 0 1 :=
    (by unfold coefficientError scalarOperator primitive; fun_prop :
      Continuous (fun lag => ‖coefficientError lag‖)).intervalIntegrable 0 1
  have bounded := a_slow_profile_and_primitive_budget_control_the_local_readout
    (fun lag => scalarOperator (kernel lag)) (fun lag => scalarOperator (primitive lag))
    lagProfile (fun _ => (-1 : Real)) (scalarOperator (1 : Real))
    1 1 (Real.exp (-100) + 1 / 100) (1 / 50) (by norm_num) (by norm_num)
    the_operator_primitive_has_its_zero_initial_value_and_actual_dynamics
    (fun lag _ => (the_lag_profile_is_the_actual_changing_history lag).2)
    memoryRegular errorRegular weightedRegular coefficientRegular (by intro lag _; norm_num)
    (by simpa only [mul_one] using cancellation_keeps_the_primitive_error_small 1)
    the_integrated_primitive_error_has_a_computed_budget
  have readout : memory (fun lag => scalarOperator (kernel lag)) history 1 =
      ∫ lag in (0 : Real)..1, scalarOperator (kernel lag) (lagProfile lag) := by
    unfold memory historyIntegrand
    congr 1
    funext lag
    rw [← (the_lag_profile_is_the_actual_changing_history lag).1]
  rw [readout, show history 1 = lagProfile 0 by norm_num [history, lagProfile]]
  convert bounded using 1
  norm_num [lagProfile]
  ring

theorem the_computed_error_is_less_than_one_twenty_fifth :
    Real.exp (-100) + 3 / 100 < 1 / 25 := by
  have large : (100 : Real) < Real.exp 100 := by
    have lower := Real.add_one_le_exp (100 : Real)
    linarith
  have reciprocal := one_div_lt_one_div_of_lt (by norm_num : (0 : Real) < 100) large
  rw [one_div] at reciprocal
  rw [Real.exp_neg]
  linarith

set_option backward.isDefEq.respectTransparency false in
theorem the_library_resolves_nonzero_memory_for_the_changing_history :
    NonvacuousLocalizationAt (fun lag => scalarOperator (kernel lag)) history
      (scalarOperator (1 : Real)) 1 (1 / 25) := by
  apply a_local_signal_above_the_error_resolves_actual_memory _ _ _ _ _ (by norm_num)
  · exact the_library_bounds_the_actual_changing_history_memory.trans
      the_computed_error_is_less_than_one_twenty_fifth.le
  · norm_num [history, scalar_operator_acts_by_actual_multiplication]

def modifiedFuture (time : Real) : Real := if time ≤ 1 then history time else time ^ 3

theorem the_library_ignores_changes_only_in_the_future_history :
    memory (fun lag => scalarOperator (kernel lag)) modifiedFuture 1 =
      memory (fun lag => scalarOperator (kernel lag)) history 1 := by
  apply identical_past_histories_have_identical_memory _ _ _ _ (by norm_num)
  intro sourceTime inside
  exact if_pos inside.2

def rectangularKernel : (Fin 2 → Real) →L[Real] (Fin 1 → Real) :=
  matrixOperator !![(1 : Real), -1]

theorem a_nonzero_rectangular_kernel_can_cancel_a_nonzero_history :
    rectangularKernel ≠ 0 ∧ (![1, 1] : Fin 2 → Real) ≠ 0 ∧
      memory (fun _ => rectangularKernel) (fun _ => ![1, 1]) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have output := congrArg (fun operator => operator (![1, 0] : Fin 2 → Real) 0) zero
    norm_num [rectangularKernel, matrix_operator_applies_the_actual_coordinate_matrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at output
  · intro zero
    have first := congrFun zero 0
    norm_num at first
  · have canceled : rectangularKernel (![1, 1] : Fin 2 → Real) = 0 := by
      ext row
      fin_cases row
      norm_num [rectangularKernel, matrix_operator_applies_the_actual_coordinate_matrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [memory, historyIntegrand, canceled]

theorem the_library_rejects_a_localization_with_zero_actual_output (error : Real) :
    ¬NonvacuousLocalizationAt (fun _ => rectangularKernel) (fun _ => ![1, 1])
      rectangularKernel 1 error := by
  intro active
  exact active.2.1 a_nonzero_rectangular_kernel_can_cancel_a_nonzero_history.2.2

def projection : Matrix (Fin 2) (Fin 2) Real := !![1, 0; 0, 0]

def shear : Matrix (Fin 2) (Fin 2) Real := !![1, 1; 0, 1]

theorem the_public_operator_adapter_retains_noncommuting_order :
    (matrixOperator projection).comp (matrixOperator shear) = matrixOperator (projection * shear) ∧
    (matrixOperator projection).comp (matrixOperator shear) (![0, 1] : Fin 2 → Real) = ![1, 0] ∧
    (matrixOperator shear).comp (matrixOperator projection) (![0, 1] : Fin 2 → Real) = 0 ∧
    (matrixOperator projection).comp (matrixOperator shear) ≠
      (matrixOperator shear).comp (matrixOperator projection) := by
  have forward : (matrixOperator projection).comp (matrixOperator shear)
      (![0, 1] : Fin 2 → Real) = ![1, 0] := by
    ext component
    fin_cases component <;> norm_num [ContinuousLinearMap.comp_apply,
      matrix_operator_applies_the_actual_coordinate_matrix, projection, shear,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have backward : (matrixOperator shear).comp (matrixOperator projection)
      (![0, 1] : Fin 2 → Real) = 0 := by
    ext component
    fin_cases component <;> norm_num [ContinuousLinearMap.comp_apply,
      matrix_operator_applies_the_actual_coordinate_matrix, projection, shear,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨matrix_operator_composition_preserves_the_order projection shear,
    forward, backward, ?_⟩
  intro equal
  have value := congrArg (fun operator => operator (![0, 1] : Fin 2 → Real) 0) equal
  dsimp only at value
  rw [forward, backward] at value
  norm_num at value

end

end PhysicsLogicConsumer.StatMech.CausalMemoryReuse


/-!
An independent three-coordinate thermal ensemble with two mixed force channels.
The same sample determines every observation time; fixing it removes ensemble noise.
-/

namespace PhysicsLogicConsumer.StatMech.InitialEnsembleReuse

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.FiniteResidualCovariance

def bathLaw : Measure (Fin 3 -> Real) := Measure.pi (fun _ => gaussianReal 0 2)

theorem the_three_thermal_coordinates_have_their_specified_marginals (component : Fin 3) :
    HasLaw (fun initial : Fin 3 -> Real => initial component) (gaussianReal 0 2) bathLaw :=
  ⟨(measurable_pi_apply component).aemeasurable,
    (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 2) component).map_eq⟩

theorem the_independently_prepared_thermal_coordinates_are_jointly_gaussian : IsGaussian bathLaw := by
  have joint : HasGaussianLaw (id : (Fin 3 -> Real) -> Fin 3 -> Real) bathLaw :=
    iIndepFun.hasGaussianLaw
      (fun i => (the_three_thermal_coordinates_have_their_specified_marginals i).hasGaussianLaw)
      (iIndepFun_pi (fun _ : Fin 3 => aemeasurable_id))
  simpa only [Measure.map_id] using joint.isGaussian_map

theorem the_initial_covariance_is_computed_from_the_actual_thermal_law :
    InitialMoments bathLaw ((2 : Real) • (1 : RealMatrix 3 3)) := by
  letI := the_independently_prepared_thermal_coordinates_are_jointly_gaussian
  have coordinate i := the_three_thermal_coordinates_have_their_specified_marginals i
  refine ⟨inferInstance, fun i => (coordinate i).hasGaussianLaw.memLp_two, ?_, ?_⟩
  · intro i
    rw [(coordinate i).integral_eq, integral_id_gaussianReal]
  · intro i j
    by_cases same : i = j
    · subst j
      rw [covariance_self (coordinate i).aemeasurable, (coordinate i).variance_eq]
      norm_num [variance_id_gaussianReal, Matrix.one_apply]
    · have independent : IndepFun (fun initial : Fin 3 -> Real => initial i)
          (fun initial => initial j) bathLaw :=
        (iIndepFun_pi (fun _ : Fin 3 => aemeasurable_id)).indepFun same
      rw [independent.covariance_eq_zero ((coordinate i).hasGaussianLaw.memLp_two)
        ((coordinate j).hasGaussianLaw.memLp_two)]
      simp [same]

def propagator (time : Real) : RealMatrix 3 3 :=
  !![Real.cos time, Real.sin time, 0; -Real.sin time, Real.cos time, 0; 0, 0, 1]

def model : LinearResidualModel 3 2 where
  initialCovariance := (2 : Real) • 1
  forceReadout := !![1, -2, 0; 0, 1, 1]
  propagator := propagator

theorem the_three_coordinate_propagator_has_the_actual_transpose (time : Real) :
    (propagator time).transpose = propagator (-time) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [propagator]

theorem the_three_coordinate_propagator_composes_in_time (first second : Real) :
    propagator first * propagator second = propagator (first + second) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [propagator, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

theorem the_thermal_initial_covariance_is_preserved_by_the_actual_propagator :
    model.StationaryPropagation := by
  intro first second
  change propagator first * ((2 : Real) • (1 : RealMatrix 3 3)) * (propagator second).transpose =
    propagator (first - second) * ((2 : Real) • (1 : RealMatrix 3 3))
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    the_three_coordinate_propagator_has_the_actual_transpose,
    the_three_coordinate_propagator_composes_in_time, sub_eq_add_neg]

theorem the_two_mixed_force_channels_have_the_computed_covariance :
    model.twoTimeCovariance 0 0 = !![10, -4; -4, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LinearResidualModel.twoTimeCovariance, LinearResidualModel.forceMap,
      model, propagator, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Fin.ext_iff]
  all_goals norm_num [Matrix.cons_val_two]

theorem the_actual_thermal_law_realizes_nonzero_correlated_force_channels :
    model.NonvacuousEnsembleResidual bathLaw := by
  apply model.a_realized_initial_law_and_stationary_covariance_give_an_actual_noise_process
    bathLaw the_initial_covariance_is_computed_from_the_actual_thermal_law
      (model.stationary_propagation_gives_force_memory_covariance
        the_thermal_initial_covariance_is_preserved_by_the_actual_propagator)
  refine ⟨0, ?_⟩
  rw [the_two_mixed_force_channels_have_the_computed_covariance]
  norm_num

theorem the_mixed_channels_have_stationary_gaussian_joint_laws :
    IsGaussianProcess model.process bathLaw ∧ model.StationaryJointLaws bathLaw :=
  ⟨model.gaussian_initial_sampling_gives_jointly_gaussian_forces bathLaw
      the_independently_prepared_thermal_coordinates_are_jointly_gaussian,
    model.gaussian_covariance_stationarity_preserves_every_joint_force_law bathLaw
      the_initial_covariance_is_computed_from_the_actual_thermal_law
      the_independently_prepared_thermal_coordinates_are_jointly_gaussian
      (model.stationary_propagation_gives_force_memory_covariance
        the_thermal_initial_covariance_is_preserved_by_the_actual_propagator)⟩

theorem the_cross_channel_second_moment_is_an_actual_integral :
    (∫ initial, model.process 0 initial 0 * model.process 0 initial 1 ∂bathLaw) = -4 := by
  rw [model.the_force_second_moment_is_the_actual_two_time_matrix bathLaw
    the_initial_covariance_is_computed_from_the_actual_thermal_law,
    the_two_mixed_force_channels_have_the_computed_covariance]
  rfl

theorem independent_thermal_inputs_do_not_make_the_mixed_force_channels_independent :
    ¬IndepFun (fun initial => model.process 0 initial 0)
      (fun initial => model.process 0 initial 1) bathLaw := by
  apply model.nonzero_actual_force_covariance_rejects_independent_resampling bathLaw
    the_initial_covariance_is_computed_from_the_actual_thermal_law
  rw [the_two_mixed_force_channels_have_the_computed_covariance]
  norm_num

def clock : Fin 3 -> Real := ![0, Real.pi / 2, 0]

theorem a_joint_law_marginal_is_the_original_force_observation :
    (model.jointLaw bathLaw clock).map (fun values => values 1 0) =
      bathLaw.map (fun initial => model.process (Real.pi / 2) initial 0) :=
  model.the_joint_law_has_the_actual_force_marginal bathLaw clock 1 0

theorem relabeling_observation_times_keeps_the_same_underlying_ensemble :
    (model.jointLaw bathLaw clock).map (fun values index => values ((![2, 1] : Fin 2 -> Fin 3) index)) =
      model.jointLaw bathLaw (clock ∘ (![2, 1] : Fin 2 -> Fin 3)) :=
  model.selecting_observation_times_preserves_the_actual_joint_law bathLaw clock ![2, 1]

theorem repeated_observation_of_one_time_agrees_with_probability_one :
    model.jointLaw bathLaw clock {values | values 0 = values 2} = 1 := by
  letI := the_independently_prepared_thermal_coordinates_are_jointly_gaussian
  rw [LinearResidualModel.jointLaw,
    Measure.map_apply (model.jointReadout clock).measurable
      (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 2))]
  have same : (model.jointReadout clock) ⁻¹' {values | values 0 = values 2} = Set.univ := by
    ext initial
    change (model.process (clock 0) initial = model.process (clock 2) initial) ↔ True
    simp only [show clock 0 = clock 2 from rfl]
  rw [same, measure_univ]

def fixedInitial : Fin 3 -> Real := ![3, 1, -1]

theorem fixing_the_full_initial_state_collapses_the_computed_joint_law :
    model.jointLaw (Measure.dirac fixedInitial) clock =
      Measure.dirac (![![1, 0], ![7, -4], ![1, 0]] : Fin 3 -> Fin 2 -> Real) := by
  rw [model.fixing_all_initial_data_gives_a_dirac_joint_force_law]
  congr 1
  funext index row
  fin_cases index <;> fin_cases row <;>
    norm_num [LinearResidualModel.process, LinearResidualModel.force, LinearResidualModel.forceMap,
      model, propagator, fixedInitial, clock, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.ext_iff, Matrix.cons_val_two]

theorem a_fixed_sample_does_not_retain_the_ensemble_noise_variance :
    ¬model.NonvacuousEnsembleResidual (Measure.dirac fixedInitial) :=
  model.fixed_initial_data_do_not_have_nonzero_noise_variance fixedInitial

end

end PhysicsLogicConsumer.StatMech.InitialEnsembleReuse

/-!
Independent prediction tests: retain a closed two-coordinate subsystem but omit a
third coordinate, and separately observe a three-time Gaussian random walk.
The latter is genuinely stochastic, not an invertible deterministic flow.
-/

namespace PhysicsLogicConsumer.StatMech.StateSufficiencyReuse

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction
open PhysicsLogicConsumer.StatMech.InitialEnsembleReuse

def update (time : Real) (state : Fin 2 -> Real) : Fin 2 -> Real :=
  ![Real.cos time * state 0 + Real.sin time * state 1,
    -Real.sin time * state 0 + Real.cos time * state 1]

def retainedState (time : Real) (initial : Fin 3 -> Real) : Fin 2 -> Real :=
  update time ![initial 0, initial 1]

def position (time : Real) (initial : Fin 3 -> Real) : Real :=
  retainedState time initial 0

theorem the_selected_rotation_composes_without_the_hidden_coordinate (first second : Real)
    (state : Fin 2 -> Real) :
    update first (update second state) = update (first + second) state := by
  funext row
  fin_cases row <;> simp [update, Real.cos_add, Real.sin_add] <;> ring

theorem every_retained_observation_is_measurable (time : Real) :
    Measurable (retainedState time) := by
  apply measurable_pi_lambda
  intro row
  fin_cases row <;> dsimp [retainedState, update] <;> fun_prop

theorem the_retained_subsystem_has_exact_measurable_prediction_closure :
    MeasurableStateClosureOn retainedState (Set.Ici 0) := by
  intro current _ future _ _
  refine ⟨update (future - current), ?_, ?_⟩
  · apply measurable_pi_lambda
    intro row
    fin_cases row <;> dsimp [update] <;> fun_prop
  · intro initial
    simp only [retainedState, the_selected_rotation_composes_without_the_hidden_coordinate,
      sub_add_cancel]

theorem the_actual_thermal_subsystem_is_markov_without_recovering_the_microstate :
    MarkovOn retainedState bathLaw (Set.Ici 0) :=
  measurable_state_closure_gives_the_actual_markov_prediction_property
    retainedState bathLaw (Set.Ici 0)
    the_initial_covariance_is_computed_from_the_actual_thermal_law.1
    ⟨0, by simp⟩ (fun time _ => every_retained_observation_is_measurable time)
    the_retained_subsystem_has_exact_measurable_prediction_closure

theorem exact_prediction_closure_does_not_require_reconstructing_hidden_coordinates :
    (MarkovOn retainedState bathLaw (Set.Ici 0) ∧
      MeasurableStateClosureOn retainedState (Set.Ici 0)) ∧
      ¬∃ recover : (Fin 2 -> Real) -> (Fin 3 -> Real),
        ∀ initial, recover (retainedState 0 initial) = initial := by
  refine ⟨⟨the_actual_thermal_subsystem_is_markov_without_recovering_the_microstate,
    the_retained_subsystem_has_exact_measurable_prediction_closure⟩, ?_⟩
  rintro ⟨recover, recovers⟩
  have equal : retainedState 0 ![0, 0, 0] = retainedState 0 ![0, 0, 1] := by
    simp [retainedState, update]
  have recovered := congrArg recover equal
  rw [recovers, recovers] at recovered
  have hidden := congrFun recovered 2
  norm_num [Matrix.cons_val_two] at hidden

theorem the_scalar_observation_retains_the_actual_rotating_pair (initial : Fin 3 -> Real) :
    position 0 initial = initial 0 ∧
      position (Real.pi / 2) initial = initial 1 ∧ position Real.pi initial = -initial 0 := by
  simp [position, retainedState, update]

theorem projecting_the_closed_thermal_subsystem_loses_markov_prediction :
    MarkovOn retainedState bathLaw (Set.Ici 0) ∧ ¬MarkovOn position bathLaw (Set.Ici 0) := by
  refine ⟨the_actual_thermal_subsystem_is_markov_without_recovering_the_microstate, ?_⟩
  have half : position (Real.pi / 2) = fun initial => initial 1 := by
    funext initial
    exact (the_scalar_observation_retains_the_actual_rotating_pair initial).2.1
  have full : position Real.pi = fun initial => -initial 0 := by
    funext initial
    exact (the_scalar_observation_retains_the_actual_rotating_pair initial).2.2
  apply a_fluctuating_future_known_from_the_past_but_independent_of_the_present_is_not_markov
    position bathLaw (Set.Ici 0) (Real.pi / 2) Real.pi
      (by change 0 ≤ Real.pi / 2; positivity) (by exact Real.pi_pos.le)
      (by linarith [Real.pi_pos]) id measurable_id
  · simpa only [Function.id_comp, full] using
      (the_initial_covariance_is_computed_from_the_actual_thermal_law.2.1 0).neg
  · have known := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      position (Set.Ici 0) 0 (Real.pi / 2) (by simp) (by positivity)
        (fun value : Real => -value) (by fun_prop)
    have same : id ∘ position Real.pi = (fun value : Real => -value) ∘ position 0 := by
      funext initial
      simp [position, retainedState, update]
    rw [same]
    exact known
  · have independent : IndepFun (fun initial : Fin 3 -> Real => initial 0)
        (fun initial => initial 1) bathLaw :=
      (iIndepFun_pi (fun _ : Fin 3 => aemeasurable_id)).indepFun (by decide)
    simpa only [Function.id_comp, full, half, Function.comp_def, id_eq] using
      independent.comp (φ := fun value : Real => -value) (ψ := id)
        (by fun_prop) measurable_id
  · simp only [Function.id_comp, full]
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg,
      the_initial_covariance_is_computed_from_the_actual_thermal_law.2.2.2 0 0]
    norm_num

def clockDomain : Set Real := {0, 1, 2}

def walk (time : Real) (initial : Fin 3 -> Real) : Real :=
  if time = 0 then 0 else if time = 1 then initial 0 else initial 0 + initial 1

theorem the_discrete_walk_has_its_actual_three_observations (initial : Fin 3 -> Real) :
    walk 0 initial = 0 ∧ walk 1 initial = initial 0 ∧ walk 2 initial = initial 0 + initial 1 := by
  norm_num [walk]

theorem every_discrete_walk_observation_is_measurable (time : Real) :
    Measurable (walk time) := by
  unfold walk
  split_ifs <;> fun_prop

theorem the_early_walk_pasts_are_generated_by_the_current_observation :
    pastInformation walk clockDomain 0 = currentInformation walk 0 ∧
      pastInformation walk clockDomain 1 = currentInformation walk 1 := by
  constructor
  · apply le_antisymm
    · apply iSup_le
      rintro ⟨earlier, inside, before⟩
      have selected : earlier = 0 ∨ earlier = 1 ∨ earlier = 2 := by
        simpa [clockDomain] using inside
      rcases selected with rfl | rfl | rfl
      · exact le_rfl
      · norm_num at before
      · norm_num at before
    · exact current_information_is_part_of_the_actual_past walk clockDomain 0
        (by simp [clockDomain])
  · apply le_antisymm
    · apply iSup_le
      rintro ⟨earlier, inside, before⟩
      have selected : earlier = 0 ∨ earlier = 1 ∨ earlier = 2 := by
        simpa [clockDomain] using inside
      rcases selected with rfl | rfl | rfl
      · have zero : walk 0 = fun _ => (0 : Real) := by
          funext initial
          simp [walk]
        simp only [currentInformation, zero, MeasurableSpace.comap_const, bot_le]
      · exact le_rfl
      · norm_num at before
    · exact current_information_is_part_of_the_actual_past walk clockDomain 1
        (by simp [clockDomain])

theorem the_actual_three_time_random_walk_is_markov :
    MarkovOn walk bathLaw clockDomain := by
  letI := the_initial_covariance_is_computed_from_the_actual_thermal_law.1
  refine ⟨inferInstance, ⟨0, by simp [clockDomain]⟩,
    fun time _ => every_discrete_walk_observation_is_measurable time, ?_⟩
  intro current currentInside future futureInside before query measurableQuery integrable
  have selected : current = 0 ∨ current = 1 ∨ current = 2 := by
    simpa [clockDomain] using currentInside
  rcases selected with rfl | rfl | rfl
  · rw [the_early_walk_pasts_are_generated_by_the_current_observation.1]
  · rw [the_early_walk_pasts_are_generated_by_the_current_observation.2]
  · have selectedFuture : future = 0 ∨ future = 1 ∨ future = 2 := by
      simpa [clockDomain] using futureInside
    have last : future = 2 := by
      rcases selectedFuture with zero | one | two
      · linarith
      · linarith
      · exact two
    subst future
    have known : StronglyMeasurable[currentInformation walk 2] (query ∘ walk 2) :=
      (measurableQuery.comp (comap_measurable (walk 2))).stronglyMeasurable
    have pastEq : bathLaw[query ∘ walk 2 | pastInformation walk clockDomain 2] = query ∘ walk 2 :=
      condExp_of_stronglyMeasurable
        (measurable_observations_give_a_valid_past_information_algebra walk clockDomain
          (fun time _ => every_discrete_walk_observation_is_measurable time) 2)
        (known.mono (current_information_is_part_of_the_actual_past
          walk clockDomain 2 (by simp [clockDomain]))) integrable
    have currentEq : bathLaw[query ∘ walk 2 | currentInformation walk 2] = query ∘ walk 2 :=
      condExp_of_stronglyMeasurable (every_discrete_walk_observation_is_measurable 2).comap_le
        known integrable
    exact Filter.Eventually.of_forall (fun initial =>
      congrFun (pastEq.trans currentEq.symm) initial)

def innovation (initial : Fin 3 -> Real) : Real := walk 2 initial - walk 1 initial

theorem the_last_innovation_has_the_actual_nonzero_gaussian_law :
    HasLaw innovation (gaussianReal 0 2) bathLaw := by
  have same : innovation = fun initial => initial 1 := by
    funext initial
    simp [innovation, walk]
  rw [same]
  exact the_three_thermal_coordinates_have_their_specified_marginals 1

theorem the_last_innovation_is_independent_of_the_current_observation :
    IndepFun innovation (walk 1) bathLaw := by
  have same : innovation = fun initial => initial 1 := by
    funext initial
    simp [innovation, walk]
  have current : walk 1 = fun initial => initial 0 := by
    funext initial
    norm_num [walk]
  rw [same, current]
  exact (iIndepFun_pi (fun _ : Fin 3 => aemeasurable_id)).indepFun (by decide)

theorem the_actual_innovation_variance_is_two :
    cov[innovation, innovation; bathLaw] = 2 := by
  have marginal := the_last_innovation_has_the_actual_nonzero_gaussian_law
  rw [covariance_self marginal.aemeasurable, marginal.variance_eq]
  norm_num [variance_id_gaussianReal]

theorem the_random_walk_does_not_have_deterministic_state_closure :
    ¬MeasurableStateClosureOn walk clockDomain := by
  intro closed
  have equal := closed_current_states_cannot_have_different_selected_futures
    walk clockDomain closed 1 2 (by simp [clockDomain]) (by simp [clockDomain])
      (by norm_num) ![0, 0, 0] ![0, 1, 0] (by norm_num [walk])
  norm_num [walk] at equal

theorem markov_prediction_can_retain_genuinely_stochastic_innovations :
    (MarkovOn walk bathLaw clockDomain ∧
      HasLaw innovation (gaussianReal 0 2) bathLaw ∧
      IndepFun innovation (walk 1) bathLaw ∧ cov[innovation, innovation; bathLaw] = 2) ∧
      ¬MeasurableStateClosureOn walk clockDomain :=
  ⟨⟨the_actual_three_time_random_walk_is_markov,
    the_last_innovation_has_the_actual_nonzero_gaussian_law,
    the_last_innovation_is_independent_of_the_current_observation,
    the_actual_innovation_variance_is_two⟩,
    the_random_walk_does_not_have_deterministic_state_closure⟩

end

end PhysicsLogicConsumer.StatMech.StateSufficiencyReuse

namespace PhysicsLogicConsumer.StatMech.ConditionalHistoryReuse

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework
open PhysicsLogic.Framework.InitialEnsemblePrediction
open PhysicsLogicConsumer.StatMech.InitialEnsembleReuse

def linearReadout (first second : Real) (initial : Fin 3 -> Real) : Real :=
  first * initial 0 + second * initial 1

def linearOperator (first second : Real) : (Fin 3 -> Real) →L[Real] Real :=
  first • ContinuousLinearMap.proj 0 + second • ContinuousLinearMap.proj 1

def coarse : StatisticalCoarseGraining.Data (Fin 3 -> Real) Real where
  microscopicLaw := bathLaw
  retain := linearReadout 1 1

def observedPast (initial : Fin 3 -> Real) : Real × Real :=
  (initial 0, initial 0 + initial 1)

theorem the_third_thermal_coordinate_is_independent_of_the_entire_two_observation_past :
    IndepFun (fun initial : Fin 3 -> Real => initial 2) observedPast bathLaw := by
  have blocks := ((iIndepFun_pi (fun _ : Fin 3 =>
    (aemeasurable_id : AEMeasurable id (gaussianReal 0 2)))).indepFun_prodMk
    (fun component => measurable_pi_apply component) 0 1 2 (by decide) (by decide)).symm
  have mapped := blocks.comp (φ := (id : Real -> Real))
    (ψ := fun pair : Real × Real => (pair.1, pair.1 + pair.2))
    measurable_id (by fun_prop)
  simpa only [observedPast, Function.comp_def, id_eq] using mapped

theorem the_actual_conditional_noise_kernel_keeps_its_gaussian_law :
    letI := the_initial_covariance_is_computed_from_the_actual_thermal_law.1
    condDistrib (fun initial : Fin 3 -> Real => initial 2) observedPast bathLaw
      =ᵐ[bathLaw.map observedPast] Kernel.const _ (gaussianReal 0 2) := by
  letI := the_initial_covariance_is_computed_from_the_actual_thermal_law.1
  have unchanged := an_independent_input_keeps_its_actual_law_after_conditioning
    bathLaw the_initial_covariance_is_computed_from_the_actual_thermal_law.1
      observedPast (fun initial : Fin 3 -> Real => initial 2) (by unfold observedPast; fun_prop)
      (measurable_pi_apply 2)
      the_third_thermal_coordinate_is_independent_of_the_entire_two_observation_past
  rwa [(the_three_thermal_coordinates_have_their_specified_marginals 2).map_eq] at unchanged

theorem the_library_predicts_fresh_thermal_noise_through_the_current_coarse_state
    (query : Real -> Real) (measurableQuery : Measurable query)
    (integrable : Integrable (fun initial : Fin 3 -> Real =>
      query (initial 0 + initial 1 + initial 2)) bathLaw) :
    bathLaw[fun initial => query (initial 0 + initial 1 + initial 2) |
      MeasurableSpace.comap observedPast inferInstance] =ᵐ[bathLaw]
      bathLaw[fun initial => query (initial 0 + initial 1 + initial 2) |
        MeasurableSpace.comap coarse.retain inferInstance] := by
  have predicted := a_history_independent_input_predicts_through_the_retained_state
    bathLaw the_initial_covariance_is_computed_from_the_actual_thermal_law.1
      observedPast (fun initial : Fin 3 -> Real => initial 2) (by unfold observedPast; fun_prop)
      (measurable_pi_apply 2)
      the_third_thermal_coordinate_is_independent_of_the_entire_two_observation_past
      Prod.snd measurable_snd (fun pair : Real × Real => pair.1 + pair.2) (by fun_prop)
      query measurableQuery integrable
  have currentMap : Prod.snd ∘ observedPast = coarse.retain := by
    funext initial
    simp [observedPast, coarse, linearReadout]
  rw [currentMap] at predicted
  exact predicted

theorem the_conditional_query_integral_uses_the_actual_variance_two_noise
    (query : Real -> Real) (measurableQuery : Measurable query)
    (integrable : Integrable (fun initial : Fin 3 -> Real =>
      query (initial 0 + initial 1 + initial 2)) bathLaw) :
    bathLaw[fun initial => query (initial 0 + initial 1 + initial 2) |
      MeasurableSpace.comap observedPast inferInstance] =ᵐ[bathLaw]
      fun initial => ∫ noise, query (coarse.retain initial + noise) ∂gaussianReal 0 2 := by
  have predicted := an_independent_input_gives_the_actual_conditional_query_integral
    bathLaw the_initial_covariance_is_computed_from_the_actual_thermal_law.1
      observedPast (fun initial : Fin 3 -> Real => initial 2) (by unfold observedPast; fun_prop)
      (measurable_pi_apply 2)
      the_third_thermal_coordinate_is_independent_of_the_entire_two_observation_past
      (fun pair : (Real × Real) × Real => query (pair.1.2 + pair.2))
      (measurableQuery.comp ((measurable_snd.comp measurable_fst).add measurable_snd)) integrable
  rw [(the_three_thermal_coordinates_have_their_specified_marginals 2).map_eq] at predicted
  simpa only [observedPast, coarse, linearReadout, one_mul] using predicted

theorem every_linear_thermal_readout_is_gaussian (first second : Real) :
    HasGaussianLaw (linearReadout first second) bathLaw := by
  letI := the_independently_prepared_thermal_coordinates_are_jointly_gaussian
  exact IsGaussian.hasGaussianLaw_id.map (linearOperator first second)

theorem the_actual_linear_thermal_covariance (a b c d : Real) :
    cov[linearReadout a b, linearReadout c d; bathLaw] = 2 * (a * c + b * d) := by
  letI := the_initial_covariance_is_computed_from_the_actual_thermal_law.1
  have first := the_initial_covariance_is_computed_from_the_actual_thermal_law.2.1 0
  have second := the_initial_covariance_is_computed_from_the_actual_thermal_law.2.1 1
  change cov[(fun initial : Fin 3 -> Real => a * initial 0) + (fun initial => b * initial 1),
    (fun initial : Fin 3 -> Real => c * initial 0) + (fun initial => d * initial 1); bathLaw] = _
  rw [covariance_add_left (first.const_mul a) (second.const_mul b)
    ((first.const_mul c).add (second.const_mul d)),
    covariance_add_right (first.const_mul a) (first.const_mul c) (second.const_mul d),
    covariance_add_right (second.const_mul b) (first.const_mul c) (second.const_mul d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    the_initial_covariance_is_computed_from_the_actual_thermal_law.2.2.2]
  norm_num [Matrix.smul_apply, Matrix.one_apply]
  ring

def correlatedObservation (time : Nat) : (Fin 3 -> Real) -> Real :=
  if time = 0 then linearReadout 1 0 else if time = 1 then linearReadout 1 1 else linearReadout 1 2

def residual : (Fin 3 -> Real) -> Real := linearReadout (-1 / 2) (1 / 2)

theorem the_prediction_residual_is_the_actual_correlated_future_error :
    correlatedObservation 2 - (fun value => (3 / 2 : Real) * value) ∘ correlatedObservation 1 =
      residual := by
  funext initial
  norm_num [correlatedObservation, residual, linearReadout, Function.comp_def]
  ring

theorem the_prediction_residual_is_independent_of_the_current_coarse_state :
    IndepFun residual coarse.retain bathLaw := by
  letI := the_independently_prepared_thermal_coordinates_are_jointly_gaussian
  have joint : HasGaussianLaw (fun initial => (residual initial, coarse.retain initial)) bathLaw :=
    IsGaussian.hasGaussianLaw_id.map
      ((linearOperator (-1 / 2) (1 / 2)).prod (linearOperator 1 1))
  apply joint.indepFun_of_covariance_eq_zero
  change cov[linearReadout (-1 / 2) (1 / 2), linearReadout 1 1; bathLaw] = 0
  rw [the_actual_linear_thermal_covariance]
  norm_num

theorem the_prediction_residual_has_actual_variance_one : cov[residual, residual; bathLaw] = 1 := by
  rw [residual, the_actual_linear_thermal_covariance]
  norm_num

theorem the_correlated_observation_history_is_not_markov :
    ¬MarkovOn correlatedObservation bathLaw (Set.Iic 2) := by
  apply a_past_known_fluctuating_residual_independent_of_the_present_is_not_markov
    correlatedObservation bathLaw (Set.Iic 2) 1 2 (by norm_num) (by norm_num) (by norm_num)
      id (fun value => (3 / 2 : Real) * value) measurable_id (by fun_prop)
  · simpa [correlatedObservation] using (every_linear_thermal_readout_is_gaussian 1 2).memLp_two
  · simpa [correlatedObservation, Function.comp_def] using
      ((every_linear_thermal_readout_is_gaussian 1 1).memLp_two).const_mul (3 / 2)
  · have first := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      correlatedObservation (Set.Iic 2) 0 1 (by norm_num) (by norm_num) id measurable_id
    have current := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      correlatedObservation (Set.Iic 2) 1 1 (by norm_num) le_rfl id measurable_id
    have known := (current.const_mul (1 / 2)).sub first
    convert known using 1
    funext initial
    norm_num [correlatedObservation, linearReadout, Function.comp_def]
    ring
  · rw [Function.id_comp, the_prediction_residual_is_the_actual_correlated_future_error]
    exact the_prediction_residual_is_independent_of_the_current_coarse_state
  · rw [Function.id_comp, the_prediction_residual_is_the_actual_correlated_future_error,
      the_prediction_residual_has_actual_variance_one]
    norm_num

theorem exact_static_coarse_predictions_do_not_supply_temporal_markov_prediction :
    coarse.NonvacuousRetainedPredictionAt id ∧
      ¬MarkovOn correlatedObservation bathLaw (Set.Iic 2) :=
  ⟨coarse.actual_probability_projection_realizes_nonvacuous_retained_predictions id
    the_initial_covariance_is_computed_from_the_actual_thermal_law.1
      (by unfold coarse linearReadout; fun_prop) measurable_id,
    the_correlated_observation_history_is_not_markov⟩

end

end PhysicsLogicConsumer.StatMech.ConditionalHistoryReuse

namespace PhysicsLogicConsumer.StatMech.OrderedLimitReuse

open Filter Topology PhysicsLogic.Paradigm.OrderedLimits

noncomputable section

/-- Population relaxation from an unoccupied state at a nonnegative rate. -/
def occupation (rate time : Real) : Real := 1 - Real.exp (-rate * time)

theorem the_relaxation_population_is_normalized_and_starts_unoccupied
    (rate time : Real) (rateNonnegative : 0 ≤ rate) (timeNonnegative : 0 ≤ time) :
    occupation rate 0 = 0 /\ 0 ≤ occupation rate time /\ occupation rate time < 1 := by
  have bound : Real.exp (-rate * time) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rateNonnegative) timeNonnegative)
  refine ⟨by simp [occupation], sub_nonneg.mpr bound, ?_⟩
  exact sub_lt_self _ (Real.exp_pos _)

theorem the_same_population_satisfies_the_actual_relaxation_equation (rate time : Real) :
    HasDerivAt (occupation rate) (rate * (1 - occupation rate time)) time := by
  convert ((hasDerivAt_id time).const_mul (-rate)).exp.const_sub 1 using 1
  dsimp only [occupation, id]
  ring

def relaxationFamily : ObservableLimitFamily Real Real Real where
  valueAt := fun time rate => occupation rate time
  firstApproach := atTop
  secondApproach := nhdsWithin 0 (Set.Ioi 0)

theorem every_positive_rate_equilibrates_at_long_times (rate : Real) (positive : 0 < rate) :
    Tendsto (occupation rate) atTop (nhds 1) := by
  have exponent : Tendsto (fun time : Real => -rate * time) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos positive)
  simpa only [sub_zero] using
    (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp exponent) :
      Tendsto (fun time : Real => 1 - Real.exp (-rate * time)) atTop (nhds (1 - 0)))

theorem every_fixed_time_has_zero_vanishing_rate_population (time : Real) :
    Tendsto (fun rate => occupation rate time) (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 0) := by
  have continuous : Continuous (fun rate => occupation rate time) := by unfold occupation; fun_prop
  simpa [occupation] using (continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem the_independent_relaxation_family_has_actual_noncommuting_limits :
    relaxationFamily.HasFirstThenSecondLimitAt 1 /\
      relaxationFamily.swap.HasFirstThenSecondLimitAt 0 /\ relaxationFamily.NoncommutingLimitsAt := by
  have forward : relaxationFamily.HasFirstThenSecondLimitAt 1 := by
    refine ⟨fun _ => 1, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (atTop : Filter Real).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · filter_upwards [self_mem_nhdsWithin] with rate positive
      exact every_positive_rate_equilibrates_at_long_times rate positive
  have reverse : relaxationFamily.swap.HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun _ => 0, ⟨?_, ?_⟩,
      Filter.Eventually.of_forall every_fixed_time_has_zero_vanishing_rate_population, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (atTop : Filter Real).NeBot
      infer_instance
  exact ⟨forward, reverse, 1, 0, forward, reverse, by norm_num⟩

theorem the_library_rejects_interchanging_relaxation_and_vanishing_rate :
    Not relaxationFamily.CommutingLimitsAt :=
  relaxationFamily.actual_noncommutation_excludes_commutation
    the_independent_relaxation_family_has_actual_noncommuting_limits.2.2

theorem the_library_rejects_assigning_zero_to_the_equilibrated_order :
    Not (relaxationFamily.HasFirstThenSecondLimitAt 0) := by
  intro zero
  have impossible := relaxationFamily.two_realizations_of_one_order_have_the_same_value 1 0
    the_independent_relaxation_family_has_actual_noncommuting_limits.1 zero
  norm_num at impossible

def emptyTimeApproach : ObservableLimitFamily Real Real Real :=
  { relaxationFamily with firstApproach := ⊥ }

theorem the_library_rejects_an_empty_time_approach_for_the_same_population :
    Not (emptyTimeApproach.HasFirstThenSecondLimitAt 1) := by
  intro alleged
  have nontrivial := emptyTimeApproach.a_realized_order_requires_both_nontrivial_approaches 1 alleged
  exact nontrivial.1.ne rfl

theorem a_slow_rate_retains_resolved_relaxation_on_its_own_time_scale
    (rate : Real) (positive : 0 < rate) :
    occupation rate (1 / rate) = 1 - Real.exp (-1) /\ 0 < occupation rate (1 / rate) := by
  have value : occupation rate (1 / rate) = 1 - Real.exp (-1) := by
    unfold occupation
    congr 2
    field_simp [positive.ne']
  refine ⟨value, ?_⟩
  rw [value]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

end
end PhysicsLogicConsumer.StatMech.OrderedLimitReuse

/-!
An independent reciprocity client uses the existing variance-two,
three-coordinate thermal preparation. The even observed channel includes
the static third coordinate; this is not the paper's two-coordinate control.
-/
namespace PhysicsLogicConsumer.StatMech.ReciprocityReuse

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.CausalMemoryLocalization
open PhysicsLogic.Framework.FiniteResidualCovariance
open PhysicsLogic.Framework.ReciprocalTransport
open PhysicsLogicConsumer.StatMech.InitialEnsembleReuse

abbrev Phase := Fin 3 → Real

def covariance : RealMatrix 3 3 := (2 : Real) • 1
def readout : RealMatrix 2 3 := !![1, 0, 1; 0, 1, 0]
def reflection : RealMatrix 3 3 := !![1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem propagator_zero : propagator 0 = 1 := by
  ext row column
  fin_cases row <;> fin_cases column <;> norm_num [propagator, Matrix.one_apply]

theorem a_covariance_preserving_map_preserves_the_actual_thermal_preparation
    (matrix : RealMatrix 3 3) (preserved : matrix * covariance * matrix.transpose = covariance) :
    bathLaw.map (matrixOperator matrix) = bathLaw := by
  letI := the_independently_prepared_thermal_coordinates_are_jointly_gaussian
  have moments := the_initial_covariance_is_computed_from_the_actual_thermal_law
  have mapped := linear_pushforward_retains_the_actual_initial_moments bathLaw covariance moments matrix
  apply gaussian_coordinate_moments_determine_the_measure _ _ (by infer_instance) (by infer_instance)
  · intro coordinate
    exact (mapped.2.2.1 coordinate).trans (moments.2.2.1 coordinate).symm
  · intro first second
    rw [mapped.2.2.2, moments.2.2.2, preserved]
    rfl

theorem the_full_thermal_evolution_preserves_the_initial_law (time : Real) :
    bathLaw.map (matrixOperator (propagator time)) = bathLaw := by
  apply a_covariance_preserving_map_preserves_the_actual_thermal_preparation
  have preserved := the_thermal_initial_covariance_is_preserved_by_the_actual_propagator time time
  change propagator time * ((2 : Real) • (1 : RealMatrix 3 3)) * (propagator time).transpose =
    propagator (time - time) * ((2 : Real) • (1 : RealMatrix 3 3)) at preserved
  simpa only [covariance, sub_self, propagator_zero, Matrix.one_mul] using preserved

theorem the_velocity_reflection_preserves_the_initial_law :
    bathLaw.map (matrixOperator reflection) = bathLaw := by
  apply a_covariance_preserving_map_preserves_the_actual_thermal_preparation
  ext row column
  fin_cases row <;> fin_cases column <;>
    norm_num [reflection, covariance, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply, Fin.ext_iff, Matrix.cons_val_two]

theorem the_full_evolution_composes (first second : Real) (sample : Phase) :
    matrixOperator (propagator first) (matrixOperator (propagator second) sample) =
      matrixOperator (propagator (first + second)) sample := by
  simp only [matrix_operator_applies_the_actual_coordinate_matrix, Matrix.mulVec_mulVec,
    the_three_coordinate_propagator_composes_in_time]

theorem the_full_evolution_starts_at_the_same_sample (sample : Phase) :
    matrixOperator (propagator 0) sample = sample := by
  rw [propagator_zero, matrix_operator_applies_the_actual_coordinate_matrix, Matrix.one_mulVec]

def evolutionEquiv (time : Real) : Phase ≃ᵐ Phase where
  toFun := matrixOperator (propagator time)
  invFun := matrixOperator (propagator (-time))
  left_inv sample := by rw [the_full_evolution_composes, neg_add_cancel,
    the_full_evolution_starts_at_the_same_sample]
  right_inv sample := by rw [the_full_evolution_composes, add_neg_cancel,
    the_full_evolution_starts_at_the_same_sample]
  measurable_toFun := (matrixOperator (propagator time)).measurable
  measurable_invFun := (matrixOperator (propagator (-time))).measurable

theorem the_velocity_reflection_is_involutive : Function.Involutive (matrixOperator reflection) := by
  intro sample
  ext coordinate
  fin_cases coordinate <;>
    norm_num [matrix_operator_applies_the_actual_coordinate_matrix, reflection,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  rfl

def reversalEquiv : Phase ≃ᵐ Phase where
  toFun := matrixOperator reflection
  invFun := matrixOperator reflection
  left_inv := the_velocity_reflection_is_involutive
  right_inv := the_velocity_reflection_is_involutive
  measurable_toFun := (matrixOperator reflection).measurable
  measurable_invFun := (matrixOperator reflection).measurable

def dynamics : EquilibriumCorrelation.Dynamics (Fin 2) Unit Phase where
  law := fun _ => bathLaw
  evolve := fun _ => evolutionEquiv
  reverse := reversalEquiv
  reverseField := id
  parity := fun coordinate => if coordinate = 0 then .even else .odd
  observable := fun _ coordinate sample => readout.mulVec sample coordinate

theorem the_actual_thermal_observations_are_square_integrable (coordinate : Fin 2) :
    MemLp (dynamics.observable () coordinate) 2 bathLaw := by
  have base : MemLp (id : Phase → Phase) 2 bathLaw :=
    MemLp.of_eval the_initial_covariance_is_computed_from_the_actual_thermal_law.2.1
  exact ((matrixOperator readout).comp_memLp' base).eval coordinate

theorem the_actual_thermal_dynamics_are_reversible : dynamics.ReversibleAt () := by
  refine ⟨the_velocity_reflection_is_involutive, rfl,
    ⟨(matrixOperator reflection).measurable, the_velocity_reflection_preserves_the_initial_law⟩, ?_, ?_⟩
  · intro time sample
    change matrixOperator reflection (matrixOperator (propagator time) sample) =
      matrixOperator (propagator (-time)) (matrixOperator reflection sample)
    ext coordinate
    fin_cases coordinate <;>
      simp [matrix_operator_applies_the_actual_coordinate_matrix, propagator, reflection,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, add_comm]
  · intro coordinate sample
    change readout.mulVec (matrixOperator reflection sample) coordinate =
      (dynamics.parity coordinate).sign * readout.mulVec sample coordinate
    fin_cases coordinate <;>
      simp [dynamics, readout, reflection, matrix_operator_applies_the_actual_coordinate_matrix,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, TimeReversalParity.sign]

theorem the_actual_thermal_dynamics_are_stationary : dynamics.EquilibriumAt () :=
  ⟨the_initial_covariance_is_computed_from_the_actual_thermal_law.1,
    fun time => ⟨(matrixOperator (propagator time)).measurable,
      the_full_thermal_evolution_preserves_the_initial_law time⟩,
    the_actual_thermal_observations_are_square_integrable⟩

theorem the_actual_thermal_dynamics_obey_time_composition : dynamics.EvolutionAt () :=
  ⟨the_full_evolution_starts_at_the_same_sample,
    fun first second sample => (the_full_evolution_composes first second sample).symm⟩

theorem the_actual_thermal_observations_are_centered : dynamics.CenteredAt () :=
  a_linear_readout_of_centered_initial_data_has_zero_mean bathLaw covariance
    the_initial_covariance_is_computed_from_the_actual_thermal_law readout

theorem the_actual_correlations_are_the_computed_matrix_moments
    (time : Real) (first second : Fin 2) :
    dynamics.correlation () time first second =
      (readout * covariance * (readout * propagator time).transpose) first second := by
  have moments := the_initial_covariance_is_computed_from_the_actual_thermal_law
  letI := moments.1
  have base : MemLp (id : Phase → Phase) 2 bathLaw := MemLp.of_eval moments.2.1
  have initialLp : MemLp (fun sample : Phase => readout.mulVec sample first) 2 bathLaw :=
    ((matrixOperator readout).comp_memLp' base).eval first
  have finalLp : MemLp (fun sample : Phase => (readout * propagator time).mulVec sample second)
      2 bathLaw := ((matrixOperator (readout * propagator time)).comp_memLp' base).eval second
  have actual := actual_initial_moments_give_the_matrix_cross_covariance bathLaw covariance moments
    readout (readout * propagator time) first second
  rw [covariance_eq_sub initialLp finalLp,
    a_linear_readout_of_centered_initial_data_has_zero_mean bathLaw covariance moments readout first,
    zero_mul, sub_zero] at actual
  change (∫ sample, readout.mulVec sample first *
    readout.mulVec (matrixOperator (propagator time) sample) second ∂bathLaw) = _
  simp only [matrix_operator_applies_the_actual_coordinate_matrix, Matrix.mulVec_mulVec]
  exact actual

theorem the_even_thermal_channel_retains_the_static_coordinate (time : Real) :
    dynamics.correlation () time 0 0 = 2 * Real.cos time + 2 := by
  rw [the_actual_correlations_are_the_computed_matrix_moments]
  simp [readout, covariance, propagator, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.cons_val_two]

theorem the_two_thermal_channels_have_positive_unequal_variances :
    dynamics.correlation () 0 0 0 = 4 ∧ dynamics.correlation () 0 1 1 = 2 := by
  constructor <;> rw [the_actual_correlations_are_the_computed_matrix_moments] <;>
    norm_num [readout, covariance, propagator, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.one_apply, Fin.ext_iff, Matrix.cons_val_two]

theorem the_independent_three_coordinate_ensemble_realizes_nonvacuous_reciprocity :
    dynamics.NonvacuousReversalCorrelationAt () 0 1 := by
  apply dynamics.a_reversible_fluctuating_equilibrium_has_nonvacuous_correlation_reversal
  · refine ⟨the_actual_thermal_dynamics_obey_time_composition,
      the_actual_thermal_dynamics_are_stationary, the_actual_thermal_observations_are_centered,
      by decide, ?_, ?_⟩
    · rw [the_two_thermal_channels_have_positive_unequal_variances.1]
      norm_num
    · rw [the_two_thermal_channels_have_positive_unequal_variances.2]
      norm_num
  · exact the_actual_thermal_dynamics_are_reversible

theorem the_shared_reversal_law_excludes_a_nonzero_even_initial_slope
    (slope : Real) (derivative : HasDerivAt
      (fun time => dynamics.correlation () time 0 0) slope 0) : slope = 0 :=
  dynamics.a_differentiable_equal_parity_correlation_has_zero_initial_slope ()
    the_actual_thermal_dynamics_obey_time_composition the_actual_thermal_dynamics_are_stationary
    the_actual_thermal_dynamics_are_reversible rfl 0 0 rfl slope derivative

theorem a_variance_two_moment_fit_has_an_explicit_reciprocity_error_budget
    (estimate : Fin 2 → Fin 2 → Unit → Real) (forwardError backwardError : Real)
    (forward : |dynamics.regressionResidual estimate () 1 2 0 1| ≤ forwardError)
    (backward : |dynamics.regressionResidual estimate () 1 2 1 0| ≤ backwardError) :
    |estimate 0 1 () + estimate 1 0 ()| ≤ (forwardError + backwardError) / 2 := by
  have controlled := dynamics.controlled_regression_errors_bound_the_actual_reciprocity_defect ()
    the_actual_thermal_dynamics_obey_time_composition the_actual_thermal_dynamics_are_stationary
    the_actual_thermal_dynamics_are_reversible estimate 1 2 (by norm_num) (by norm_num)
    0 1 forwardError backwardError forward backward
  simpa [dynamics, TimeReversalParity.sign] using controlled

end
end PhysicsLogicConsumer.StatMech.ReciprocityReuse

namespace PhysicsLogicConsumer.StatMech.ExcitationResponseReuse

open PhysicsLogic.Framework MeasureTheory
noncomputable section

abbrev Modes := Fin 3 × Bool

/-- Independent finite excitation data: momentum magnitude two, energy log 3,
and current normalization three. No paper or production control is imported. -/
def gas : EquilibriumExcitationData Modes where
  statistics := .bose
  inverseTemperature := 1
  currentNormalization := 3
  momentumMeasure := Measure.count
  excitationEnergy := fun _ => Real.log 3
  momentumComponent := fun axis mode =>
    if axis = mode.1 then (if mode.2 then 2 else -2) else 0

theorem the_client_momenta_have_squared_magnitude_four (mode : Modes) :
    gas.momentumSquared mode = 4 := by
  rcases mode with ⟨direction, sign⟩
  fin_cases direction <;> cases sign <;>
    norm_num [EquilibriumExcitationData.momentumSquared, gas, Fin.sum_univ_three]
  all_goals rfl

theorem the_client_occupations_are_one_half (mode : Modes) :
    gas.occupation mode = 1 / 2 := by
  dsimp [EquilibriumExcitationData.occupation, gas]
  rw [one_mul, Real.exp_log (by norm_num)]
  norm_num [ExcitationStatistics.shift]
  change (2 : Real)⁻¹ = 1 / 2
  norm_num

theorem the_library_retains_the_bose_response_enhancement (mode : Modes) :
    gas.responseWeight mode = 3 / 4 := by
  rw [gas.the_response_weight_retains_the_statistics, the_client_occupations_are_one_half]
  norm_num [gas, ExcitationStatistics.shift]

theorem the_library_differentiates_each_actual_mode (axis driftAxis : Fin 3) (mode : Modes) :
    HasDerivAt (fun velocity => gas.momentumComponent axis mode * gas.movingOccupation driftAxis velocity mode)
      (gas.modeResponse axis driftAxis mode) 0 :=
  gas.each_mode_has_the_actual_momentum_current_derivative axis driftAxis mode
    (by norm_num [gas]) (Real.log_pos (by norm_num))

theorem the_client_gas_has_an_actual_response_domain : gas.CalculationDomainAt := by
  refine ⟨by norm_num [gas], by norm_num [gas], ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => Real.log_pos (by norm_num)
  · exact Integrable.of_finite (μ := Measure.count)
  · intro axis driftAxis
    exact Integrable.of_finite (μ := Measure.count)

theorem the_client_current_can_be_differentiated_under_its_finite_integral :
    gas.DifferentiationUnderIntegralAt := by
  intro axis driftAxis
  have calculation := HasDerivAt.fun_sum (u := (Finset.univ : Finset Modes))
    (fun mode _ => the_library_differentiates_each_actual_mode axis driftAxis mode)
  simpa only [gas, integral_count] using calculation

theorem the_client_counting_measure_has_mass_six :
    (Measure.count : Measure Modes).real Set.univ = 6 := by
  have calculation := integral_count (fun _ : Modes => (1 : Real))
  norm_num [Modes] at calculation
  exact calculation

theorem the_client_tensor_is_actually_isotropic : gas.IsotropicResponseIntegralAt := by
  intro axis driftAxis
  unfold EquilibriumExcitationData.weightedMomentumMoment
  simp only [the_client_momenta_have_squared_magnitude_four, the_library_retains_the_bose_response_enhancement]
  fin_cases axis <;> fin_cases driftAxis <;>
    norm_num [gas, integral_count, Fintype.sum_prod_type, Fin.sum_univ_three,
      the_client_counting_measure_has_mass_six, Fin.ext_iff]
  case «0».«0» =>
    change (3 : Real) + 3 + 2 * 0 + 2 * 0 = 6 * 3 / 3
    norm_num
  case «1».«1» =>
    change (2 : Real) * 0 + (3 + 3) + 2 * 0 = 6 * 3 / 3
    norm_num
  case «2».«2» =>
    change (2 : Real) * 0 + 2 * 0 + (3 + 3) = 6 * 3 / 3
    norm_num
  all_goals rfl

theorem the_client_weighted_momentum_moment_is_eighteen :
    gas.weightedMomentumMoment = 18 := by
  unfold EquilibriumExcitationData.weightedMomentumMoment
  simp only [the_client_momenta_have_squared_magnitude_four, the_library_retains_the_bose_response_enhancement]
  norm_num [gas, integral_count, the_client_counting_measure_has_mass_six]
  change (6 : Real) * 3 = 18
  norm_num

theorem the_client_has_nonvacuous_calculation_inputs : gas.NonvacuousCalculationInputsAt := by
  refine ⟨the_client_gas_has_an_actual_response_domain,
    the_client_current_can_be_differentiated_under_its_finite_integral,
    the_client_tensor_is_actually_isotropic, ?_⟩
  rw [the_client_weighted_momentum_moment_is_eighteen]
  norm_num

theorem the_library_derives_the_clients_nonvacuous_current_response :
    gas.NonvacuousEquilibriumExcitationResponse :=
  gas.the_momentum_calculation_realizes_a_nonvacuous_response the_client_has_nonvacuous_calculation_inputs

theorem the_client_response_has_the_correct_momentum_and_current_normalization :
    gas.responseDensity = 2 := by
  unfold EquilibriumExcitationData.responseDensity
  rw [the_client_weighted_momentum_moment_is_eighteen]
  norm_num [gas]
  rfl

theorem the_library_returns_the_actual_directional_current_derivatives (axis driftAxis : Fin 3) :
    HasDerivAt (gas.current axis driftAxis) (if axis = driftAxis then 2 else 0) 0 := by
  have actual := the_library_derives_the_clients_nonvacuous_current_response.2.2 axis driftAxis
  rw [the_client_response_has_the_correct_momentum_and_current_normalization] at actual
  exact actual

theorem the_library_exhibits_a_strictly_positive_current_derivative (axis : Fin 3) :
    0 < deriv (gas.current axis axis) 0 :=
  gas.a_nonvacuous_response_has_a_nonzero_diagonal_derivative
    the_library_derives_the_clients_nonvacuous_current_response axis

def occupationOnlyResponse : Real :=
  gas.inverseTemperature / (3 * gas.currentNormalization) *
    (∫ mode, gas.momentumSquared mode * gas.occupation mode ∂gas.momentumMeasure)

theorem dropping_the_bose_enhancement_computes_a_different_coefficient :
    occupationOnlyResponse = 4 / 3 := by
  unfold occupationOnlyResponse
  simp only [the_client_momenta_have_squared_magnitude_four, the_client_occupations_are_one_half]
  norm_num [gas, integral_count, the_client_counting_measure_has_mass_six]
  change (1 : Real) / 9 * (6 * 2) = 4 / 3
  norm_num

theorem the_library_rejects_the_occupation_only_current_derivative :
    Not (HasDerivAt (gas.current 0 0) occupationOnlyResponse 0) := by
  intro proposed
  have equality := proposed.unique (the_library_returns_the_actual_directional_current_derivatives 0 0)
  rw [dropping_the_bose_enhancement_computes_a_different_coefficient] at equality
  norm_num at equality

end
end PhysicsLogicConsumer.StatMech.ExcitationResponseReuse

/-!
An independent typicality application to two noninteracting two-level
systems at beta = 1 with excitation energy log 3. The canonical measure,
the empirical excitation frequency, and selection of an actual sample are
different objects. No paper module or production countermodel is imported.
-/
namespace PhysicsLogicConsumer.StatMech.TypicalityReuse

open MeasureTheory PhysicsLogic.Philosophy.ProbabilityRoles
open scoped BigOperators ENNReal

noncomputable section

abbrev Configuration := Fin 2 -> Bool

def energy (excited : Bool) : Real := if excited then Real.log 3 else 0

def thermalLaw : Measure Bool := (gibbsPMF 1 energy).toMeasure

instance : IsProbabilityMeasure thermalLaw := inferInstanceAs
  (IsProbabilityMeasure (gibbsPMF 1 energy).toMeasure)

def sampleLaw : Measure Configuration := Measure.pi (fun _ : Fin 2 => thermalLaw)

instance : IsProbabilityMeasure sampleLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.pi (fun _ : Fin 2 => thermalLaw)))

def referenceExcitation : Real := ∫ excited, (if excited then (1 : Real) else 0) ∂thermalLaw

def frequency (sample : Configuration) : Real :=
  ((if sample 0 then (1 : Real) else 0) + (if sample 1 then 1 else 0)) / 2

def Agreement (sample : Configuration) : Prop := |frequency sample - referenceExcitation| ≤ 2 / 5

def doubleExcitation : Configuration := fun _ => true

def mixedSample : Configuration := ![false, true]

theorem the_excitation_probability_is_derived_from_the_hamiltonian : thermalLaw {true} = 1 / 4 := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [thermalLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [gibbs_pmf_toReal]
  norm_num [gibbsWeight, partition, energy, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : Real) < 3)]
  change (1 : Real) / 3 / (1 / 3 + Real.exp (0 : Real)) = 1 / 4
  rw [Real.exp_zero]
  norm_num

theorem the_reference_mean_is_the_actual_gibbs_integral : referenceExcitation = 1 / 4 := by
  rw [referenceExcitation, integral_fintype _ Integrable.of_finite]
  simp [measureReal_def, the_excitation_probability_is_derived_from_the_hamiltonian]

theorem the_agreement_test_excludes_exactly_the_double_excitation (sample : Configuration) :
    Agreement sample ↔ sample ≠ doubleExcitation := by
  rw [Agreement, the_reference_mean_is_the_actual_gibbs_integral]
  cases first : sample 0 <;> cases second : sample 1 <;>
    simp [frequency, doubleExcitation, funext_iff, Fin.forall_fin_two, first, second] <;> norm_num

theorem the_exceptional_sample_has_probability_one_sixteenth :
    sampleLaw {doubleExcitation} = 1 / 16 := by
  rw [sampleLaw, Measure.pi_singleton]
  norm_num [doubleExcitation, Fin.prod_univ_two,
    the_excitation_probability_is_derived_from_the_hamiltonian, ← ENNReal.inv_pow]

theorem the_probability_of_failing_the_empirical_test_is_computed :
    sampleLaw {sample | ¬Agreement sample} = 1 / 16 := by
  have event : {sample | ¬Agreement sample} = {doubleExcitation} := by
    ext sample
    simp [the_agreement_test_excludes_exactly_the_double_excitation]
  rw [event, the_exceptional_sample_has_probability_one_sixteenth]

def context : TypicalitySelectionContext Configuration Unit (Measure Configuration) where
  typical := fun measure sample => measure = sampleLaw ∧ Agreement sample
  hasProperty := fun sample _ => Agreement sample
  propertyTypicalFor := fun measure _ => measure = sampleLaw ∧ IsProbabilityMeasure measure ∧
    measure {sample | ¬Agreement sample} ≤ ENNReal.ofReal (1 / 16)

theorem the_empirical_property_is_typical_for_the_actual_gibbs_measure :
    context.propertyTypicalFor sampleLaw () := by
  refine ⟨rfl, inferInstance, ?_⟩
  rw [the_probability_of_failing_the_empirical_test_is_computed]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem the_selected_mixed_sample_passes_the_test : context.typical sampleLaw mixedSample := by
  refine ⟨rfl, ?_⟩
  rw [Agreement, the_reference_mean_is_the_actual_gibbs_integral]
  norm_num [frequency, mixedSample]

theorem the_typicality_bridge_keeps_the_actual_empirical_property : context.TypicalPropertyBridge := by
  intro measure property _ sample selected
  exact selected.2

theorem the_gibbs_typicality_statement_is_nonvacuous :
    context.NonvacuousTypicalPropertyFor sampleLaw () :=
  ⟨the_empirical_property_is_typical_for_the_actual_gibbs_measure,
    mixedSample, the_selected_mixed_sample_passes_the_test⟩

theorem the_library_exhibits_a_selected_thermal_sample :
    ∃ sample, context.typical sampleLaw sample :=
  nonvacuous_typical_property_exhibits_selected_state context sampleLaw ()
    the_gibbs_typicality_statement_is_nonvacuous

theorem the_library_transfers_the_typical_property_only_to_a_selected_sample
    (sample : Configuration) (selected : context.typical sampleLaw sample) :
    |frequency sample - referenceExcitation| ≤ 2 / 5 :=
  typical_state_has_typical_property_through_bridge context sampleLaw sample ()
    the_empirical_property_is_typical_for_the_actual_gibbs_measure selected
    the_typicality_bridge_keeps_the_actual_empirical_property

theorem high_gibbs_measure_does_not_force_every_actual_sample_to_agree :
    context.NonvacuousTypicalPropertyFor sampleLaw () ∧
      sampleLaw {doubleExcitation} = 1 / 16 ∧
        ¬context.hasProperty doubleExcitation () ∧ ¬context.UniversalProperty () := by
  have exceptional : ¬Agreement doubleExcitation := by
    simp [the_agreement_test_excludes_exactly_the_double_excitation]
  exact ⟨the_gibbs_typicality_statement_is_nonvacuous,
    the_exceptional_sample_has_probability_one_sixteenth, exceptional,
    fun universal => exceptional (universal doubleExcitation)⟩

theorem typical_agreement_does_not_identify_a_finite_frequency_with_the_ensemble_mean :
    context.hasProperty mixedSample () ∧ frequency mixedSample = 1 / 2 ∧ referenceExcitation = 1 / 4 ∧
      frequency mixedSample ≠ referenceExcitation := by
  have agreement := the_library_transfers_the_typical_property_only_to_a_selected_sample
    mixedSample the_selected_mixed_sample_passes_the_test
  refine ⟨agreement, by norm_num [frequency, mixedSample], the_reference_mean_is_the_actual_gibbs_integral, ?_⟩
  rw [the_reference_mean_is_the_actual_gibbs_integral]
  norm_num [frequency, mixedSample]

end
end PhysicsLogicConsumer.StatMech.TypicalityReuse

/- A finite canonical diagnostic for simultaneous typicality. Each selected
test excludes one of the equally weighted configurations. -/
namespace PhysicsLogicConsumer.StatMech.SimultaneousTypicality

open MeasureTheory PhysicsLogic.Philosophy.ProbabilityRoles
open scoped ENNReal

noncomputable section

variable (size : Nat) [NeZero size]

def law : Measure (Fin size) := (gibbsPMF 1 (fun _ : Fin size => 0)).toMeasure

instance : IsProbabilityMeasure (law size) := inferInstanceAs
  (IsProbabilityMeasure (gibbsPMF 1 (fun _ : Fin size => 0)).toMeasure)

theorem each_configuration_has_the_computed_canonical_weight (state : Fin size) :
    law size {state} = 1 / (size : ENNReal) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (by simp [NeZero.ne size])).mp
  rw [law, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), gibbs_pmf_toReal]
  simp [gibbsWeight, partition]

def context (tests selected : Fin size → Prop) :
    TypicalitySelectionContext (Fin size) (Fin size) (Measure (Fin size)) where
  typical := fun measure state => measure = law size ∧ selected state
  hasProperty := fun state excluded => state ≠ excluded
  propertyTypicalFor := fun measure excluded =>
    measure = law size ∧ tests excluded ∧ IsProbabilityMeasure measure ∧
      measure {state | ¬state ≠ excluded} ≤ 1 / (size : ENNReal)

theorem a_test_is_licensed_iff_it_belongs_to_the_selected_family
    (tests selected : Fin size → Prop) (excluded : Fin size) :
    (context size tests selected).propertyTypicalFor (law size) excluded ↔
      tests excluded := by
  constructor
  · exact fun licensed => licensed.2.1
  · intro member
    refine ⟨rfl, member, inferInstance, ?_⟩
    simpa using (each_configuration_has_the_computed_canonical_weight size excluded).le

theorem the_selection_bridge_iff_no_selected_state_is_excluded
    (tests selected : Fin size → Prop) :
    (context size tests selected).TypicalPropertyBridge ↔
      ∀ state, selected state → ¬tests state := by
  rw [typical_property_bridge_iff_selected_state_soundness]
  constructor
  · intro sound state admitted tested
    have self := sound (law size) state ⟨rfl, admitted⟩ state
      ((a_test_is_licensed_iff_it_belongs_to_the_selected_family size tests selected state).mpr tested)
    exact self rfl
  · intro disjoint measure state admitted excluded licensed equal
    exact disjoint state admitted.2 (equal ▸ licensed.2.1)

theorem sound_nonempty_selection_requires_a_state_outside_the_test_family
    (tests selected : Fin size → Prop)
    (bridge : (context size tests selected).TypicalPropertyBridge)
    (inhabited : (context size tests selected).TypicalStateScopeInhabitedFor (law size)) :
    ∃ state, selected state ∧ ¬tests state := by
  obtain ⟨state, admitted, allProperties⟩ :=
    sound_nonempty_selection_has_simultaneous_properties
      (context size tests selected) (law size) bridge inhabited
  refine ⟨state, admitted.2, ?_⟩
  intro tested
  exact allProperties state
    ((a_test_is_licensed_iff_it_belongs_to_the_selected_family size tests selected state).mpr tested) rfl

theorem individually_likely_tests_need_not_have_a_common_passing_state :
    (∀ excluded : Fin 100, law 100 {state | state ≠ excluded} = 99 / 100) ∧
      ¬(∃ state : Fin 100, ∀ excluded : Fin 100, state ≠ excluded) := by
  constructor
  · intro excluded
    have complement : {state : Fin 100 | state ≠ excluded} = ({excluded} : Set (Fin 100))ᶜ := rfl
    rw [complement, measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_univ, each_configuration_has_the_computed_canonical_weight]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by finiteness)]
    norm_num
  · rintro ⟨state, passes⟩
    exact passes state rfl

theorem individual_nonvacuity_does_not_supply_a_sound_joint_selection :
    (∀ excluded : Fin 100,
      (context 100 (fun _ => True) (fun state => state = 0)).NonvacuousTypicalPropertyFor
        (law 100) excluded) ∧
      ¬(context 100 (fun _ => True) (fun state => state = 0)).TypicalPropertyBridge := by
  constructor
  · intro excluded
    exact ⟨(a_test_is_licensed_iff_it_belongs_to_the_selected_family 100 _ _ excluded).mpr trivial,
      0, rfl, rfl⟩
  · rw [the_selection_bridge_iff_no_selected_state_is_excluded]
    intro sound
    exact sound 0 rfl trivial

theorem a_restricted_family_has_a_sound_but_rare_common_passing_set :
    (context 100 (fun excluded => excluded ≠ 0) (fun state => state = 0)).TypicalPropertyBridge ∧
      (context 100 (fun excluded => excluded ≠ 0) (fun state => state = 0)).TypicalStateScopeInhabitedFor
        (law 100) ∧
      {state : Fin 100 | ∀ excluded : Fin 100, excluded ≠ 0 → state ≠ excluded} = {0} ∧
      law 100 {state | ∀ excluded : Fin 100, excluded ≠ 0 → state ≠ excluded} = 1 / 100 := by
  have passing : {state : Fin 100 | ∀ excluded : Fin 100, excluded ≠ 0 → state ≠ excluded} = {0} := by
    ext state
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro allTests
      by_contra nonzero
      exact allTests state nonzero rfl
    · intro zero excluded nonzero equal
      exact nonzero (equal.symm.trans zero)
  refine ⟨?_, ⟨0, rfl, rfl⟩, passing, ?_⟩
  · rw [the_selection_bridge_iff_no_selected_state_is_excluded]
    exact fun _ zero nonzero => nonzero zero
  · rw [passing, each_configuration_has_the_computed_canonical_weight]
    norm_num

end
end PhysicsLogicConsumer.StatMech.SimultaneousTypicality

/- An independent three-state quench tests finite readouts of the shared canonical law.
The one-trial confidence statement and a selected five-trial dataset are kept separate. -/
namespace PhysicsLogicConsumer.StatMech.FiniteWorkSamplingReuse

open MeasureTheory PhysicsLogic.Framework PhysicsLogic.Philosophy.ProbabilityRoles
open scoped BigOperators ENNReal

noncomputable section

def canonical : FiniteCanonicalData (Fin 3) := ⟨1, initialEnergy⟩

def law : Measure (Fin 3) := canonical.law

instance : IsProbabilityMeasure law := canonical.finite_canonical_probability_law_is_normalized

def weight (state : Fin 3) : Real := Real.exp (-1 * quenchWork initialEnergy finalEnergy state)

def sampleMean {count : Nat} (sample : Fin count -> Fin 3) : Real :=
  (∑ index, weight (sample index)) / count

def sampleFreeEnergy {count : Nat} (sample : Fin count -> Fin 3) : Real :=
  -Real.log (sampleMean sample)

def referenceMean : Real := ∫ state, weight state ∂law

def oneTrial (state : Fin 3) : Fin 1 -> Fin 3 := fun _ => state

def balancedSample : Fin 5 -> Fin 3 := ![0, 0, 1, 1, 2]

theorem actual_quench_weights (state : Fin 3) : weight state = ![1 / 2, 1, 2] state := by
  fin_cases state <;>
    norm_num [weight, quenchWork, initialEnergy, finalEnergy, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : Real) < 2), Fin.ext_iff]

theorem actual_canonical_probabilities (state : Fin 3) :
    canonical.probability state = ![2 / 5, 2 / 5, 1 / 5] state := by
  have partition : canonical.partition = 5 / 2 := quench_partitions.1
  rw [FiniteCanonicalData.probability, partition]
  fin_cases state <;> norm_num [canonical, FiniteCanonicalData.boltzmannWeight,
    initialEnergy, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2), Fin.ext_iff]

theorem the_public_canonical_api_computes_the_actual_reference : referenceMean = 1 := by
  rw [referenceMean, law, canonical.finite_canonical_mean_is_the_actual_weighted_state_sum]
  simp_rw [actual_canonical_probabilities, actual_quench_weights]
  norm_num [Fin.sum_univ_succ]
  rfl

theorem a_single_trial_returns_its_actual_boltzmann_weight (state : Fin 3) :
    sampleMean (oneTrial state) = weight state := by simp [sampleMean, oneTrial]

def OneTrialAccurate (state : Fin 3) : Prop :=
  |sampleMean (oneTrial state) - referenceMean| ≤ 1 / 2

theorem the_finite_accuracy_test_excludes_exactly_the_deexcitation (state : Fin 3) :
    OneTrialAccurate state ↔ state ≠ 2 := by
  rw [OneTrialAccurate, a_single_trial_returns_its_actual_boltzmann_weight,
    the_public_canonical_api_computes_the_actual_reference, actual_quench_weights]
  fin_cases state <;> norm_num [Fin.ext_iff]
  change (1 : Real) / 2 < |(1 : Real)|
  norm_num

theorem the_failure_mass_is_one_fifth : law {state | ¬OneTrialAccurate state} = 1 / 5 := by
  have failure : {state | ¬OneTrialAccurate state} = {2} := by
    ext state
    simp [the_finite_accuracy_test_excludes_exactly_the_deexcitation]
  rw [failure, law, FiniteCanonicalData.law,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (canonical.probability 2) = _
  rw [actual_canonical_probabilities]
  change ENNReal.ofReal ((1 : Real) / 5) = 1 / 5
  norm_num [ENNReal.ofReal_div_of_pos]

def context : TypicalitySelectionContext (Fin 3) Unit (Measure (Fin 3)) where
  typical := fun measure state => measure = law ∧ OneTrialAccurate state
  propertyTypicalFor := fun measure _ => measure = law ∧ IsProbabilityMeasure measure ∧
    measure {state | ¬OneTrialAccurate state} ≤ ENNReal.ofReal (1 / 5)
  hasProperty := fun state _ =>
    0 ≤ sampleFreeEnergy (oneTrial state) ∧ sampleFreeEnergy (oneTrial state) ≤ Real.log 2

theorem the_accuracy_bridge_retains_the_actual_logarithmic_readout : context.TypicalPropertyBridge := by
  intro measure _property _prediction state selected
  have accurate := (the_finite_accuracy_test_excludes_exactly_the_deexcitation state).mp selected.2
  change 0 ≤ sampleFreeEnergy (oneTrial state) ∧ sampleFreeEnergy (oneTrial state) ≤ Real.log 2
  rw [sampleFreeEnergy, a_single_trial_returns_its_actual_boltzmann_weight, actual_quench_weights]
  have logPositive := Real.log_pos (by norm_num : (1 : Real) < 2)
  fin_cases state <;> norm_num [Real.log_div, Fin.ext_iff] at * <;> linarith

theorem the_actual_finite_prediction_has_a_selected_thermal_sample :
    context.NonvacuousTypicalPropertyFor law () := by
  refine ⟨⟨rfl, inferInstance, ?_⟩, 0, rfl, ?_⟩
  · rw [the_failure_mass_is_one_fifth]
    norm_num [ENNReal.ofReal_div_of_pos]
  · exact (the_finite_accuracy_test_excludes_exactly_the_deexcitation 0).mpr (by decide)

theorem the_library_transfers_confidence_only_to_a_selected_quench_readout
    (state : Fin 3) (selected : context.typical law state) :
    0 ≤ sampleFreeEnergy (oneTrial state) ∧ sampleFreeEnergy (oneTrial state) ≤ Real.log 2 :=
  typical_state_has_typical_property_through_bridge context law state ()
    the_actual_finite_prediction_has_a_selected_thermal_sample.1 selected
    the_accuracy_bridge_retains_the_actual_logarithmic_readout

theorem a_balanced_finite_dataset_returns_the_exact_free_energy :
    sampleMean balancedSample = referenceMean ∧
      sampleFreeEnergy balancedSample = freeEnergyDifference 1 initialEnergy finalEnergy := by
  have mean : sampleMean balancedSample = 1 := by
    unfold sampleMean
    simp_rw [actual_quench_weights]
    norm_num [balancedSample, Fin.sum_univ_succ, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
    change ((1 : Real) / 2 + (1 / 2 + (1 + (1 + 2)))) / 5 = 1
    norm_num
  exact ⟨by rw [mean, the_public_canonical_api_computes_the_actual_reference],
    by rw [sampleFreeEnergy, mean, Real.log_one, neg_zero, quench_free_energy]⟩

theorem finite_confidence_and_an_exact_dataset_do_not_make_every_trial_correct :
    context.NonvacuousTypicalPropertyFor law () ∧
      sampleFreeEnergy balancedSample = freeEnergyDifference 1 initialEnergy finalEnergy ∧
      law {state | ¬OneTrialAccurate state} = 1 / 5 ∧ ¬context.UniversalProperty () := by
  refine ⟨the_actual_finite_prediction_has_a_selected_thermal_sample,
    a_balanced_finite_dataset_returns_the_exact_free_energy.2, the_failure_mass_is_one_fifth, ?_⟩
  intro universal
  have lower := (universal 2).1
  change 0 ≤ sampleFreeEnergy (oneTrial 2) at lower
  rw [sampleFreeEnergy, a_single_trial_returns_its_actual_boltzmann_weight, actual_quench_weights] at lower
  have positive := Real.log_pos (by norm_num : (1 : Real) < 2)
  change 0 ≤ -Real.log (2 : Real) at lower
  linarith

end
end PhysicsLogicConsumer.StatMech.FiniteWorkSamplingReuse

namespace PhysicsLogicConsumer.StatMech.RepeatedSampling

open PhysicsLogic.Framework PhysicsLogic.Framework.FiniteTransitionKernel Filter
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

def target : Fin 3 -> Real := ![1 / 2, 1 / 3, 1 / 6]
def initial : Fin 3 -> Real := ![1, 0, 0]
def observable : Fin 3 -> Real := ![0, 2, 5]
def centeredObservable (state : Fin 3) : Real := observable state - 3 / 2
def update : FiniteTransitionKernel (Fin 3) := refresh target (1 / 5)
def run (steps : Nat) := update.evolveSteps steps initial

theorem both_laws_are_normalized :
    NormalizedWeightsAt target ∧ NormalizedWeightsAt initial := by
  constructor <;> constructor
  · intro state; fin_cases state <;> norm_num [target]
  · norm_num [target, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  · intro state; fin_cases state <;> norm_num [initial]
  · norm_num [initial, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

theorem the_library_accepts_the_actual_refresh_update :
    update.NonvacuousFiniteStationaryUpdateAt target :=
  refresh_preserves_a_normalized_target target (1 / 5) (by norm_num) both_laws_are_normalized.1

theorem every_actual_run_is_a_probability_law (steps : Nat) :
    NormalizedWeightsAt (run steps) :=
  every_iterate_is_a_normalized_probability_law update initial
    the_library_accepts_the_actual_refresh_update.1 both_laws_are_normalized.2 steps

theorem the_library_computes_every_finite_state_weight (steps : Nat) (state : Fin 3) :
    run steps state = target state + (4 / 5) ^ steps * (initial state - target state) := by
  have factor : (1 : Real) - 1 / 5 = 4 / 5 := by norm_num
  simpa only [run, update, factor] using every_refresh_iterate_has_the_actual_relaxation_factor
    target initial (1 / 5) (by norm_num) both_laws_are_normalized.1 both_laws_are_normalized.2 steps state

theorem the_library_derives_the_actual_distribution_limit (state : Fin 3) :
    Tendsto (fun steps => run steps state) atTop (nhds (target state)) :=
  positive_refresh_probability_gives_actual_distribution_convergence target initial (1 / 5)
    (by norm_num) both_laws_are_normalized.1 both_laws_are_normalized.2 state

theorem the_centered_observable_is_a_calculated_mode (state : Fin 3) :
    update.conditionalMean centeredObservable state = (4 / 5) * centeredObservable state := by
  simp only [update, refresh, conditionalMean, add_mul, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [centeredObservable, target, observable, Fin.sum_univ_three,
    Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

theorem the_library_transports_the_actual_observable_bias (steps : Nat) :
    observableMean (run steps) centeredObservable = -(3 / 2) * (4 / 5) ^ steps := by
  rw [run, a_calculated_mode_has_the_actual_iterated_mean _ _ _ _ the_centered_observable_is_a_calculated_mode]
  norm_num [observableMean, initial, centeredObservable, observable, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  ring

theorem five_updates_do_not_remove_the_observable_bias :
    (∀ state, Tendsto (fun steps => run steps state) atTop (nhds (target state))) ∧
      (1 : Real) / 10 < |observableMean (run 5) centeredObservable| := by
  refine ⟨the_library_derives_the_actual_distribution_limit, ?_⟩
  rw [the_library_transports_the_actual_observable_bias]
  norm_num

def fair (_state : Fin 3) : Real := 1 / 3
def first : FiniteTransitionKernel (Fin 3) where
  transition := !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1]
def second : FiniteTransitionKernel (Fin 3) where
  transition := !![1, 0, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, 1 / 2]

theorem both_local_updates_are_stochastic_and_balanced :
    first.StochasticAt ∧ second.StochasticAt ∧
      first.DetailedBalanceAt fair ∧ second.DetailedBalanceAt fair := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [first]
  · intro a; fin_cases a <;> norm_num [first, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [second]
  · intro a; fin_cases a <;> norm_num [second, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [first, fair]
  · intro a b; fin_cases a <;> fin_cases b <;> norm_num [second, fair]

theorem the_library_composes_the_actual_update_order :
    (first.followedBy second).evolve initial = second.evolve (first.evolve initial) :=
  composed_kernel_evolves_in_the_actual_update_order first second initial

theorem the_library_retains_the_common_target_under_an_ordered_sweep :
    (first.followedBy second).NonvacuousFiniteStationaryUpdateAt fair := by
  obtain ⟨firstStochastic, secondStochastic, firstBalance, secondBalance⟩ :=
    both_local_updates_are_stochastic_and_balanced
  apply normalized_stationary_updates_have_a_nonvacuous_transition
  · exact composition_preserves_stochastic_rows first second firstStochastic secondStochastic
  · constructor
    · intro state; norm_num [fair]
    · norm_num [fair, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  · exact composition_preserves_a_common_stationary_law first second fair
      (actual_detailed_balance_derives_stationarity first firstStochastic firstBalance)
      (actual_detailed_balance_derives_stationarity second secondStochastic secondBalance)

theorem detailed_balance_reverses_the_schedule (a b : Fin 3) :
    fair a * (first.followedBy second).transition a b =
      fair b * (second.followedBy first).transition b a :=
  local_detailed_balance_pairs_opposite_update_orders first second fair
    both_local_updates_are_stochastic_and_balanced.2.2.1
    both_local_updates_are_stochastic_and_balanced.2.2.2 a b

theorem the_ordered_sweep_does_not_have_same_order_detailed_balance :
    ¬(first.followedBy second).DetailedBalanceAt fair := by
  intro balance
  have mismatch := balance 0 2
  norm_num [followedBy, first, second, fair, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go] at mismatch

theorem changing_the_schedule_changes_the_actual_finite_preparation :
    (first.followedBy second).evolve initial 2 = 1 / 4 ∧
      (second.followedBy first).evolve initial 2 = 0 := by
  constructor <;> rw [composed_kernel_evolves_in_the_actual_update_order] <;>
    norm_num [evolve, initial, first, second, Fin.sum_univ_three, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

end
end PhysicsLogicConsumer.StatMech.RepeatedSampling

namespace PhysicsLogicConsumer.StatMech.SamplingJointReuse

open PhysicsLogic.Framework PhysicsLogic.Framework.FiniteTransitionKernel
open PhysicsLogicConsumer.StatMech.RepeatedSampling
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
noncomputable section

def faster : FiniteTransitionKernel (Fin 3) := refresh target (1 / 2)

theorem the_faster_update_preserves_the_same_target :
    faster.NonvacuousFiniteStationaryUpdateAt target :=
  refresh_preserves_a_normalized_target target (1 / 2) (by norm_num) both_laws_are_normalized.1

theorem the_two_actual_joint_laws_have_the_same_marginals :
    update.StationaryJointLawAt target ∧ faster.StationaryJointLawAt target :=
  ⟨a_stationary_update_has_the_actual_joint_law _ _ the_library_accepts_the_actual_refresh_update,
    a_stationary_update_has_the_actual_joint_law _ _ the_faster_update_preserves_the_same_target⟩

theorem the_actual_centered_observable_has_variance_thirteen_fourths :
    observableMean target centeredObservable = 0 ∧
      observableMean target (fun state => centeredObservable state * centeredObservable state) = 13 / 4 := by
  norm_num [observableMean, target, centeredObservable, observable, Fin.sum_univ_three,
    Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

theorem the_faster_update_has_its_computed_mode (state : Fin 3) :
    faster.conditionalMean centeredObservable state = (1 / 2) * centeredObservable state := by
  simp only [faster, refresh, conditionalMean, add_mul, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num [centeredObservable, target, observable, Fin.sum_univ_three,
    Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

theorem the_library_computes_both_actual_adjacent_correlations :
    update.laggedProductMean target centeredObservable centeredObservable = 13 / 5 ∧
      faster.laggedProductMean target centeredObservable centeredObservable = 13 / 8 := by
  constructor
  · rw [a_calculated_mode_determines_the_actual_lagged_product _ _ _ _ _
      the_centered_observable_is_a_calculated_mode,
      the_actual_centered_observable_has_variance_thirteen_fourths.2]
    norm_num
  · rw [a_calculated_mode_determines_the_actual_lagged_product _ _ _ _ _
      the_faster_update_has_its_computed_mode,
      the_actual_centered_observable_has_variance_thirteen_fourths.2]
    norm_num

theorem the_actual_joint_laws_differ_despite_identical_equilibrium_marginals :
    (update.StationaryJointLawAt target ∧ faster.StationaryJointLawAt target) ∧
      update.stepJointLaw target ≠ faster.stepJointLaw target := by
  refine ⟨the_two_actual_joint_laws_have_the_same_marginals,
    different_lagged_products_require_different_actual_joint_laws _ _ target centeredObservable centeredObservable ?_⟩
  rw [the_library_computes_both_actual_adjacent_correlations.1,
    the_library_computes_both_actual_adjacent_correlations.2]
  norm_num

theorem the_stochastic_update_is_not_a_function_of_the_retained_state :
    ¬update.DeterministicOnRetainedStates := by
  apply a_branching_row_excludes_deterministic_retained_state_evolution update 0 1 2 (by decide)
  · norm_num [update, refresh, target, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  · norm_num [update, refresh, target, Matrix.vecCons, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
    split_ifs <;> norm_num

theorem the_identity_has_the_same_equilibrium_marginals_and_is_deterministic :
    (identity (Fin 3)).StationaryJointLawAt target ∧
      (identity (Fin 3)).DeterministicOnRetainedStates := by
  constructor
  · apply a_stationary_update_has_the_actual_joint_law
    exact detailed_balance_realizes_nonvacuous_stationary_update _
      identity_update_is_stochastic both_laws_are_normalized.1
      (identity_update_obeys_detailed_balance target)
  · exact ⟨id, by intro initial final; rfl⟩

end
end PhysicsLogicConsumer.StatMech.SamplingJointReuse

namespace PhysicsLogicConsumer.StatMech.SamplingParadigmReuse

open PhysicsLogic.Framework PhysicsLogic.Framework.FiniteTransitionKernel
open PhysicsLogic.Paradigm.Dynamics
open PhysicsLogicConsumer.StatMech.RepeatedSampling
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem the_library_supplies_unique_evolution_of_actual_probability_laws :
    update.distributionStepDynamics.TotalDeterministicEvolution :=
  stochastic_evolution_is_total_deterministic_on_normalized_laws update
    the_library_accepts_the_actual_refresh_update.1

theorem the_library_supplies_actual_retained_successors :
    update.retainedStepDynamics.ForwardTotal :=
  stochastic_rows_supply_actual_retained_successors update the_library_accepts_the_actual_refresh_update.1

theorem the_populated_row_separates_ensemble_and_retained_state_dynamics :
    update.NonvacuousDistributionEvolutionWithRetainedBranchingAt target 0 := by
  apply actual_positive_branching_separates_distribution_and_state_evolution update target 0 0 1
    the_library_accepts_the_actual_refresh_update (by norm_num [target]) (by decide)
  · norm_num [update, refresh, target]
  · norm_num [update, refresh, target]

theorem the_stationary_probability_state_has_an_actual_unique_successor :
    update.distributionStepDynamics.evolves ()
        ⟨target, both_laws_are_normalized.1⟩ ⟨target, both_laws_are_normalized.1⟩ ∧
      update.distributionStepDynamics.UniqueForwardEvolutionAt () ⟨target, both_laws_are_normalized.1⟩ :=
  ⟨(funext the_library_accepts_the_actual_refresh_update.2.2.1).symm,
    total_deterministic_evolution_is_unique_everywhere update.distributionStepDynamics
      the_library_supplies_unique_evolution_of_actual_probability_laws () _⟩

theorem the_library_preserves_the_meaning_of_retained_state_determinism :
    update.DeterministicOnRetainedStates ↔ update.retainedStepDynamics.ForwardDeterministic :=
  probabilistic_and_paradigm_determinism_agree_on_finite_stochastic_updates update
    the_library_accepts_the_actual_refresh_update.1

theorem unique_probability_evolution_does_not_select_an_individual_successor :
    ¬update.retainedStepDynamics.ForwardDeterministic :=
  unique_distribution_evolution_does_not_remove_actual_retained_branching update target 0
    the_populated_row_separates_ensemble_and_retained_state_dynamics

theorem the_library_constructs_a_deterministic_larger_state_with_the_actual_joint_law :
    update.DeterministicOneStepRealizationAt target :=
  an_actual_stationary_joint_law_has_a_deterministic_one_step_realization update target
    the_library_accepts_the_actual_refresh_update

theorem the_actual_two_step_joint_has_positive_off_diagonal_mass :
    0 < (update.followedBy update).stepJointLaw target (0, 1) := by
  have selfPossible : 0 < update.transition 0 0 := by norm_num [update, refresh, target]
  have otherPossible : 0 < update.transition 0 1 := by norm_num [update, refresh, target]
  have pathBound : update.transition 0 0 * update.transition 0 1 ≤
      ∑ middle : Fin 3, update.transition 0 middle * update.transition middle 1 :=
    Finset.single_le_sum (fun middle _ => mul_nonneg
      (the_library_accepts_the_actual_refresh_update.1.1 0 middle)
      (the_library_accepts_the_actual_refresh_update.1.1 middle 1)) (Finset.mem_univ 0)
  change 0 < target 0 * ∑ middle : Fin 3, update.transition 0 middle * update.transition middle 1
  exact mul_pos (by norm_num [target]) (lt_of_lt_of_le (mul_pos selfPossible otherPossible) pathBound)

theorem a_deterministic_one_step_realization_does_not_reproduce_the_next_markov_step :
    update.DeterministicOneStepRealizationAt target ∧
      update.twoCoordinateObservedJoint target 2 ≠ (update.followedBy update).stepJointLaw target :=
  ⟨the_library_constructs_a_deterministic_larger_state_with_the_actual_joint_law,
    (matching_one_step_statistics_does_not_supply_the_second_step_law update target 0 1
      the_library_accepts_the_actual_refresh_update.1 (by decide)
      the_actual_two_step_joint_has_positive_off_diagonal_mass).2⟩

theorem the_identity_retains_paradigm_forward_uniqueness :
    (identity (Fin 3)).retainedStepDynamics.ForwardDeterministic :=
  deterministic_point_mass_updates_have_paradigm_forward_uniqueness _
    PhysicsLogicConsumer.StatMech.SamplingJointReuse.the_identity_has_the_same_equilibrium_marginals_and_is_deterministic.2

end
end PhysicsLogicConsumer.StatMech.SamplingParadigmReuse

namespace PhysicsLogicConsumer.StatMech.RealizerPrediction

open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ReductionAndOntologyPositions
open PhysicsLogicConsumer.StatMech.StateSufficiencyReuse
noncomputable section

/-!
The existing dimensionless unit-frequency oscillator rotates its first two initial coordinates;
the third coordinate is not observed. A behavior is an actual time/value pair.
Macro exhibition means that this pair is possible from at least one compatible
full initial state. Robust realization additionally requires it from every such
state. No probability law, noise approximation, or full microscopic recovery is
assumed in this diagnostic.
-/

def predictionRealization {Value : Type*} (readout : (Fin 2 → Real) → Value) :
    RealizationContext (Fin 3 → Real) Value (Real × Value) where
  realizes := fun initial present => readout (retainedState 0 initial) = present
  microSupports := fun initial behavior =>
    readout (retainedState behavior.1 initial) = behavior.2
  macroExhibits := fun present behavior =>
    ∃ initial, readout (retainedState 0 initial) = present ∧
      readout (retainedState behavior.1 initial) = behavior.2

theorem the_retained_pair_is_the_actual_full_propagator_readout
    (time : Real) (initial : Fin 3 → Real) :
    retainedState time initial =
        ![(InitialEnsembleReuse.propagator time).mulVec initial 0,
          (InitialEnsembleReuse.propagator time).mulVec initial 1] ∧
      (InitialEnsembleReuse.propagator time).mulVec initial 2 = initial 2 := by
  constructor
  · funext row
    fin_cases row <;>
      simp [retainedState, update, InitialEnsembleReuse.propagator,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [InitialEnsembleReuse.propagator, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_two]

theorem every_retained_pair_has_distinct_full_realizers {Value : Type*}
    (readout : (Fin 2 → Real) → Value) (state : Fin 2 → Real) :
    (predictionRealization readout).MultipleRealization (readout state) := by
  have present (hidden : Real) : retainedState 0 ![state 0, state 1, hidden] = state := by
    funext row
    fin_cases row <;> simp [retainedState, update]
  refine ⟨![state 0, state 1, 0], ![state 0, state 1, 1], ?_, ?_, ?_⟩
  · change readout (retainedState 0 _) = readout state
    rw [present]
  · change readout (retainedState 0 _) = readout state
    rw [present]
  · intro equal
    have hidden := congrFun equal 2
    norm_num [Matrix.cons_val_two] at hidden

theorem the_actual_projected_prediction_has_a_derivation_bridge {Value : Type*}
    (readout : (Fin 2 → Real) → Value) :
    (predictionRealization readout).DerivationBridge := by
  intro initial present behavior realizes supports
  exact ⟨initial, realizes, supports⟩

theorem selected_robust_prediction_iff_every_compatible_initial_state_agrees
    {Value : Type*} (readout : (Fin 2 → Real) → Value)
    (state : Fin 2 → Real) (time : Real) (future : Value) :
    AutonomousEmergenceAt (predictionRealization readout) (readout state) (time, future) ↔
      ∀ initial, readout (retainedState 0 initial) = readout state →
        readout (retainedState time initial) = future := by
  rw [autonomous_emergence_iff_distinct_realizers_and_supported_behavior]
  constructor
  · exact fun evidence => evidence.2.2
  · intro agreement
    have multiple := every_retained_pair_has_distinct_full_realizers readout state
    have witnesses := multiple
    obtain ⟨initial, _second, realizes, _secondRealizes, _distinct⟩ := witnesses
    exact ⟨multiple, ⟨initial, realizes, agreement initial realizes⟩, agreement⟩

theorem the_pair_prediction_is_exactly_the_computed_rotation
    (state : Fin 2 → Real) (time : Real) (future : Fin 2 → Real) :
    AutonomousEmergenceAt (predictionRealization id) state (time, future) ↔
      update time state = future := by
  have characterization :=
    selected_robust_prediction_iff_every_compatible_initial_state_agrees id state time future
  simp only [id_eq] at characterization
  rw [characterization]
  have current (initial : Fin 3 → Real) :
      retainedState time initial = update time (retainedState 0 initial) := by
    simp [retainedState, update]
  constructor
  · intro agreement
    have present : retainedState 0 ![state 0, state 1, 0] = state := by
      funext row
      fin_cases row <;> simp [retainedState, update]
    have predicted := agreement ![state 0, state 1, 0] present
    simpa only [id_eq, current, present] using predicted
  · intro computed initial present
    rw [current, present, computed]

theorem a_closed_pair_description_does_not_uniquely_recover_the_full_initial_state
    (state : Fin 2 → Real) :
    ¬(predictionRealization id).UniqueMicroRecovery state :=
  multiple_realization_excludes_unique_micro_recovery
    (predictionRealization id) state
    (every_retained_pair_has_distinct_full_realizers id state)

theorem the_pair_prediction_is_both_derivationally_reduced_and_robust
    (state : Fin 2 → Real) (time : Real) :
    DerivationalReductionAt (predictionRealization id) state (time, update time state) ∧
      AutonomousEmergenceAt (predictionRealization id) state (time, update time state) := by
  have robust := (the_pair_prediction_is_exactly_the_computed_rotation state time _).mpr rfl
  exact derivational_reduction_and_autonomous_emergence_are_compatible
    (predictionRealization id) state (time, update time state)
    ⟨the_actual_projected_prediction_has_a_derivation_bridge id, robust.2.1, robust.2.2.2⟩
    robust.1

theorem a_robust_scalar_prediction_requires_the_missing_momentum_coefficient_to_vanish
    (present time future : Real) :
    AutonomousEmergenceAt (predictionRealization (fun state => state 0)) present (time, future) ↔
      Real.sin time = 0 ∧ future = Real.cos time * present := by
  have characterization := selected_robust_prediction_iff_every_compatible_initial_state_agrees
    (fun state => state 0) (![present, 0] : Fin 2 → Real) time future
  simp only [Matrix.cons_val_zero] at characterization
  rw [characterization]
  constructor
  · intro agreement
    have zero := agreement ![present, 0, 0] (by simp [retainedState, update])
    have one := agreement ![present, 1, 0] (by simp [retainedState, update])
    simp only [retainedState, update, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one, add_zero] at zero one
    exact ⟨by linarith, zero.symm⟩
  · rintro ⟨vanishes, rfl⟩ initial same
    simp only [retainedState, update, Real.cos_zero, Real.sin_zero,
      one_mul, zero_mul, add_zero, Matrix.cons_val_zero] at same
    simp [retainedState, update, vanishes, same]

theorem one_robust_half_period_prediction_does_not_supply_closed_position_evolution
    (present : Real) :
    AutonomousEmergenceAt (predictionRealization (fun state => state 0)) present
        (Real.pi, -present) ∧
      ¬∃ predict : Real → Real, ∀ initial,
        predict (position 0 initial) = position (Real.pi / 2) initial := by
  constructor
  · rw [a_robust_scalar_prediction_requires_the_missing_momentum_coefficient_to_vanish]
    simp
  · rintro ⟨predict, predicts⟩
    have first := predicts (![present, 0, 0] : Fin 3 → Real)
    have second := predicts (![present, 1, 0] : Fin 3 → Real)
    simp [position, retainedState, update] at first second
    linarith

theorem selected_behavior_autonomy_does_not_supply_effective_state_closure
    (present : Real) :
    AutonomousEmergenceAt (predictionRealization (fun state => state 0)) present
        (Real.pi, -present) ∧
      ¬PhysicsLogic.Framework.InitialEnsemblePrediction.MeasurableStateClosureOn
        position (Set.Ici 0) := by
  have selected := one_robust_half_period_prediction_does_not_supply_closed_position_evolution present
  refine ⟨selected.1, ?_⟩
  intro closed
  obtain ⟨predict, _measurable, predicts⟩ := closed 0 (by simp) (Real.pi / 2)
    (by change 0 ≤ Real.pi / 2; positivity) (by positivity)
  exact selected.2 ⟨predict, fun initial => (predicts initial).symm⟩

end
end PhysicsLogicConsumer.StatMech.RealizerPrediction
