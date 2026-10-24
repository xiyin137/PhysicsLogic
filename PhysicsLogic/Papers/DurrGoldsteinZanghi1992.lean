import PhysicsLogic.Framework.GuidedDensityEquivariance
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import PhysicsLogic.Philosophy.ProbabilityRoles
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Dürr-Goldstein-Zanghì 1992

This module parses the central logic of *Quantum Equilibrium and the Origin
of Absolute Uncertainty*. It keeps distinct:

* the Bohmian guidance dynamics;
* equivariance of the wave-derived density;
* effective and conditional wave functions of subsystems;
* the fundamental conditional-probability formula;
* equal-time empirical distributions;
* random-system and multitime distributions;
* absolute uncertainty;
* the comparison with thermodynamic equilibrium and the paper's
  nonrelativistic scope.

Continuity-equation uniqueness, conditional-probability disintegration,
laws of large numbers, and multitime probability calculations remain named
proposition-valued hypotheses. The shared framework is used only for the
equivariance inference independently present in Bohm 1952. That inference
now transports actual Born and ensemble measures. Its configuration-flow
construction and regularity remain explicit inputs. The oscillator and
modular-record examples below are constructed tests, not extra original-paper
calculations or a universal relaxation theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.DurrGoldsteinZanghi1992

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.ProbabilityRoles

universe u

open MeasureTheory
open scoped BigOperators ENNReal

universe v

noncomputable section

/-- A finite family of empirical tests at a fixed observation time.
The conditional law is on initial configurations, not an actual-world frequency. -/
structure EmpiricalAgreementData (Configuration : Type u) (Environment : Type v)
    [MeasurableSpace Configuration] [MeasurableSpace Environment] where
  sampleCount : Nat
  testCount : Nat
  sample : Fin sampleCount -> Configuration -> Configuration
  test : Fin testCount -> Configuration -> Real
  environmentOf : Configuration -> Environment
  admissibleEnvironment : Environment -> Prop
  initialLaw : Measure Configuration
  environmentLaw : Measure Environment
  conditionedLaw : Environment -> Measure Configuration
  referenceLaw : Environment -> Measure Configuration
  tolerance : Real
  failureBudget : Environment -> Fin testCount -> Real
  totalBudget : Real

namespace EmpiricalAgreementData

variable {Configuration : Type u} {Environment : Type v}
  [MeasurableSpace Configuration] [MeasurableSpace Environment]

def empiricalMean (data : EmpiricalAgreementData Configuration Environment)
    (test : Fin data.testCount) (configuration : Configuration) : Real :=
  (∑ sample, data.test test (data.sample sample configuration)) / data.sampleCount

def referenceMean (data : EmpiricalAgreementData Configuration Environment)
    (environment : Environment) (test : Fin data.testCount) : Real :=
  ∫ configuration, data.test test configuration ∂data.referenceLaw environment

def empiricalFrequency (data : EmpiricalAgreementData Configuration Environment)
    (event : Set Configuration) (configuration : Configuration) : Real := by
  classical
  exact (∑ sample, if data.sample sample configuration ∈ event then (1 : Real) else 0) / data.sampleCount

def AgreementAt (data : EmpiricalAgreementData Configuration Environment)
    (environment : Environment) (configuration : Configuration) : Prop :=
  ∀ test, |data.empiricalMean test configuration - data.referenceMean environment test| ≤ data.tolerance

def disagreementSet (data : EmpiricalAgreementData Configuration Environment)
    (environment : Environment) : Set Configuration :=
  {configuration | ¬data.AgreementAt environment configuration}

def probeFailureSet (data : EmpiricalAgreementData Configuration Environment)
    (environment : Environment) (test : Fin data.testCount) : Set Configuration :=
  {configuration | data.tolerance < |data.empiricalMean test configuration - data.referenceMean environment test|}

def conditionalFailure (data : EmpiricalAgreementData Configuration Environment)
    (environment : Environment) : Real :=
  (data.conditionedLaw environment (data.disagreementSet environment)).toReal

def unconditionalFailure (data : EmpiricalAgreementData Configuration Environment) : Real :=
  (data.initialLaw {configuration | ¬data.AgreementAt (data.environmentOf configuration) configuration}).toReal

def SamplingDomain (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  0 < data.sampleCount ∧ 0 < data.testCount ∧ 0 < data.tolerance ∧
    (∀ sample, Measurable (data.sample sample)) ∧
    (∀ test, Measurable (data.test test)) ∧
    ∀ test, ∃ bound : Real, ∀ configuration, |data.test test configuration| ≤ bound

def ConditionedDomainAt (data : EmpiricalAgreementData Configuration Environment)
    (environment : Environment) : Prop :=
  IsProbabilityMeasure (data.conditionedLaw environment) ∧
    IsProbabilityMeasure (data.referenceLaw environment) ∧
    data.conditionedLaw environment {configuration | data.environmentOf configuration ≠ environment} = 0 ∧
    ∀ test, Integrable (data.test test) (data.referenceLaw environment)

def ProbabilityDomain (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  IsProbabilityMeasure data.initialLaw ∧ IsProbabilityMeasure data.environmentLaw ∧
    Measurable data.environmentOf ∧ data.environmentLaw = data.initialLaw.map data.environmentOf ∧
    (∀ᵐ environment ∂data.environmentLaw, data.admissibleEnvironment environment) ∧
    ∀ environment, data.admissibleEnvironment environment -> data.ConditionedDomainAt environment

def BudgetDomain (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  0 ≤ data.totalBudget ∧ data.totalBudget < 1 ∧
    ∀ environment, data.admissibleEnvironment environment ->
      (∀ test, 0 ≤ data.failureBudget environment test) ∧
        (∑ test, data.failureBudget environment test) ≤ data.totalBudget

/-- The conditional joint law of all selected subsystem coordinates. -/
def ConditionalProductLaws (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  ∀ environment, data.admissibleEnvironment environment ->
    (data.conditionedLaw environment).map
        (fun configuration sample => data.sample sample configuration) =
      Measure.pi (fun _sample : Fin data.sampleCount => data.referenceLaw environment)

/-- The imported weak-law output bounds test failures, not a selected sample. -/
def IndividualFailureBounds (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  ∀ environment, data.admissibleEnvironment environment -> ∀ test,
    0 ≤ data.failureBudget environment test ∧
      data.conditionedLaw environment (data.probeFailureSet environment test) ≤
        ENNReal.ofReal (data.failureBudget environment test)

def JointFailureBounds (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  ∀ environment, data.admissibleEnvironment environment ->
    data.conditionedLaw environment (data.disagreementSet environment) ≤
      ENNReal.ofReal (∑ test, data.failureBudget environment test)

/-- The conditioned-to-unconditioned passage retains its exact integral identity. -/
def AgreementDisintegration (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  Integrable data.conditionalFailure data.environmentLaw ∧
    data.unconditionalFailure = ∫ environment, data.conditionalFailure environment ∂data.environmentLaw

def NonvacuousConditionedAgreement (data : EmpiricalAgreementData Configuration Environment) : Prop :=
  data.SamplingDomain ∧ data.ProbabilityDomain ∧ data.BudgetDomain ∧
    (∃ environment, data.admissibleEnvironment environment) ∧ data.JointFailureBounds

theorem finite_test_failures_combine_with_the_sum_of_the_budgets
    (data : EmpiricalAgreementData Configuration Environment)
    (individual : data.IndividualFailureBounds) : data.JointFailureBounds := by
  intro environment admissible
  have union : data.disagreementSet environment = ⋃ test, data.probeFailureSet environment test := by
    ext configuration
    simp [disagreementSet, AgreementAt, probeFailureSet, not_forall, not_le]
  rw [union]
  calc
    data.conditionedLaw environment (⋃ test, data.probeFailureSet environment test) ≤
        ∑ test, data.conditionedLaw environment (data.probeFailureSet environment test) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ test, ENNReal.ofReal (data.failureBudget environment test) :=
      Finset.sum_le_sum fun test _ => (individual environment admissible test).2
    _ = ENNReal.ofReal (∑ test, data.failureBudget environment test) :=
      (ENNReal.ofReal_sum_of_nonneg fun test _ => (individual environment admissible test).1).symm

theorem the_conditional_failure_is_bounded_by_the_selected_total_budget
    (data : EmpiricalAgreementData Configuration Environment)
    (budgets : data.BudgetDomain) (joint : data.JointFailureBounds)
    (environment : Environment) (admissible : data.admissibleEnvironment environment) :
    data.conditionalFailure environment ≤ data.totalBudget := by
  exact (ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun test _ => (budgets.2.2 environment admissible).1 test)
    (joint environment admissible)).trans (budgets.2.2 environment admissible).2

theorem a_strict_failure_budget_has_an_agreeing_configuration_in_the_same_fiber
    (data : EmpiricalAgreementData Configuration Environment)
    (probability : data.ProbabilityDomain) (budgets : data.BudgetDomain)
    (joint : data.JointFailureBounds)
    (environment : Environment) (admissible : data.admissibleEnvironment environment) :
    ∃ configuration, data.environmentOf configuration = environment ∧
      data.AgreementAt environment configuration := by
  have conditioned := probability.2.2.2.2.2 environment admissible
  letI := conditioned.1
  have bound : data.conditionedLaw environment (data.disagreementSet environment) < 1 := by
    apply lt_of_le_of_lt (joint environment admissible)
    exact ENNReal.ofReal_lt_one.mpr ((budgets.2.2 environment admissible).2.trans_lt budgets.2.1)
  by_contra absent
  have fiber : ∀ᵐ configuration ∂data.conditionedLaw environment,
      data.environmentOf configuration = environment := ae_iff.mpr conditioned.2.2.1
  have allFail : data.disagreementSet environment =ᵐ[data.conditionedLaw environment] Set.univ := by
    filter_upwards [fiber] with configuration same
    exact propext ⟨fun _ => trivial, fun _ agreement => absent ⟨configuration, same, agreement⟩⟩
  rw [measure_congr allFail, measure_univ] at bound
  exact (lt_irrefl (1 : ℝ≥0∞)) bound

theorem conditional_control_and_disintegration_bound_unconditional_disagreement
    (data : EmpiricalAgreementData Configuration Environment)
    (probability : data.ProbabilityDomain) (budgets : data.BudgetDomain)
    (joint : data.JointFailureBounds) (disintegration : data.AgreementDisintegration) :
    data.unconditionalFailure ≤ data.totalBudget := by
  letI := probability.2.1
  rw [disintegration.2]
  have bound : data.conditionalFailure ≤ᵐ[data.environmentLaw] fun _ => data.totalBudget := by
    filter_upwards [probability.2.2.2.2.1] with environment admissible
    exact data.the_conditional_failure_is_bounded_by_the_selected_total_budget budgets joint environment admissible
  simpa using integral_mono_ae disintegration.1 (integrable_const data.totalBudget) bound

theorem nonvacuous_conditioned_agreement_exhibits_a_selected_test_state
    (data : EmpiricalAgreementData Configuration Environment)
    (established : data.NonvacuousConditionedAgreement) :
    ∃ configuration, data.admissibleEnvironment (data.environmentOf configuration) ∧
      data.AgreementAt (data.environmentOf configuration) configuration := by
  obtain ⟨environment, admissible⟩ := established.2.2.2.1
  obtain ⟨configuration, same, agreement⟩ :=
    data.a_strict_failure_budget_has_an_agreeing_configuration_in_the_same_fiber
      established.2.1 established.2.2.1 established.2.2.2.2 environment admissible
  exact ⟨configuration, same ▸ admissible, same ▸ agreement⟩

theorem a_nonempty_sample_has_a_normalized_empirical_frequency
    (data : EmpiricalAgreementData Configuration Environment)
    (nonempty : 0 < data.sampleCount) (event : Set Configuration) (configuration : Configuration) :
    0 ≤ data.empiricalFrequency event configuration ∧
      data.empiricalFrequency event configuration ≤ 1 := by
  classical
  have positive : (0 : Real) < data.sampleCount := Nat.cast_pos.mpr nonempty
  have bounded : (∑ sample, if data.sample sample configuration ∈ event then (1 : Real) else 0) ≤
      data.sampleCount := by
    calc
      _ ≤ ∑ _sample : Fin data.sampleCount, (1 : Real) :=
        Finset.sum_le_sum fun sample _ => by split_ifs <;> norm_num
      _ = _ := by simp
  exact ⟨div_nonneg (Finset.sum_nonneg fun sample _ => by split_ifs <;> norm_num) positive.le,
    (div_le_one positive).mpr bounded⟩

theorem an_indicator_probe_computes_the_actual_empirical_frequency
    (data : EmpiricalAgreementData Configuration Environment)
    (event : Set Configuration) (test : Fin data.testCount)
    (indicator : ∀ configuration, data.test test configuration = event.indicator (fun _ => (1 : Real)) configuration)
    (configuration : Configuration) :
    data.empiricalMean test configuration = data.empiricalFrequency event configuration := by
  classical
  simp [empiricalMean, empiricalFrequency, indicator, Set.indicator_apply]

end EmpiricalAgreementData

universe w

/-- Section 7, equation (7.17): all selected tests concern one initial
configuration law. Repeated times do not assert statistical independence. -/
structure TimeAgreementData (Configuration : Type u) (Environment : Type v)
    (Time : Type w) [MeasurableSpace Configuration] [MeasurableSpace Environment] where
  timeCount : Nat
  timeAt : Fin timeCount -> Time
  testsAt : Time -> EmpiricalAgreementData Configuration Environment
  initialLaw : Measure Configuration

namespace TimeAgreementData
variable {Configuration : Type u} {Environment : Type v} {Time : Type w}
  [MeasurableSpace Configuration] [MeasurableSpace Environment]

def disagreementAt (data : TimeAgreementData Configuration Environment Time)
    (index : Fin data.timeCount) : Set Configuration :=
  {configuration | Not ((data.testsAt (data.timeAt index)).AgreementAt
    ((data.testsAt (data.timeAt index)).environmentOf configuration) configuration)}

def CommonInitialLaw (data : TimeAgreementData Configuration Environment Time) : Prop :=
  forall index, (data.testsAt (data.timeAt index)).initialLaw = data.initialLaw

def Domain (data : TimeAgreementData Configuration Environment Time) : Prop :=
  0 < data.timeCount /\ IsProbabilityMeasure data.initialLaw /\
    data.CommonInitialLaw /\ forall index, MeasurableSet (data.disagreementAt index)

def PerTimeInputs (data : TimeAgreementData Configuration Environment Time) : Prop :=
  forall index, (data.testsAt (data.timeAt index)).NonvacuousConditionedAgreement /\
    (data.testsAt (data.timeAt index)).AgreementDisintegration

def TimewiseFailureBounds (data : TimeAgreementData Configuration Environment Time) : Prop :=
  forall index, data.initialLaw (data.disagreementAt index) <=
    ENNReal.ofReal (data.testsAt (data.timeAt index)).totalBudget

def summedBudget (data : TimeAgreementData Configuration Environment Time) : ENNReal :=
  ∑ index, ENNReal.ofReal (data.testsAt (data.timeAt index)).totalBudget

def anyDisagreement (data : TimeAgreementData Configuration Environment Time) : Set Configuration :=
  {configuration | exists index, configuration ∈ data.disagreementAt index}

def disagreementFraction (data : TimeAgreementData Configuration Environment Time)
    (configuration : Configuration) : ENNReal :=
  (∑ index, (data.disagreementAt index).indicator (fun _ => (1 : ENNReal)) configuration) /
    data.timeCount

def averageBudget (data : TimeAgreementData Configuration Environment Time) : ENNReal :=
  data.summedBudget / data.timeCount

def JointFailureBound (data : TimeAgreementData Configuration Environment Time) : Prop :=
  data.initialLaw data.anyDisagreement <= data.summedBudget

/-- The source's "most times" statement is reconstructed quantitatively:
the confidence cost is the average timewise failure divided by a tolerated
fraction of bad times, not the sum needed for agreement at every time. -/
def MostTimesFailureBounds (data : TimeAgreementData Configuration Environment Time) : Prop :=
  forall fraction : ENNReal, fraction ≠ 0 -> fraction ≠ ⊤ ->
    data.initialLaw {configuration | fraction <= data.disagreementFraction configuration} <=
      data.averageBudget / fraction

/-- The joint event uses one initial configuration for all selected times
and fails when at least one of the actual empirical probes fails. -/
theorem joint_failure_bound_iff_explicit_empirical_union
    (data : TimeAgreementData Configuration Environment Time) :
    data.JointFailureBound ↔
      data.initialLaw {configuration | ∃ index : Fin data.timeCount,
        let tests := data.testsAt (data.timeAt index)
        ∃ probe : Fin tests.testCount,
          tests.tolerance <
            |(∑ sample, tests.test probe (tests.sample sample configuration)) / tests.sampleCount -
              ∫ state, tests.test probe state ∂tests.referenceLaw (tests.environmentOf configuration)|} ≤
        ∑ index, ENNReal.ofReal (data.testsAt (data.timeAt index)).totalBudget := by
  simp only [JointFailureBound, anyDisagreement, disagreementAt, summedBudget,
    Set.mem_setOf_eq, EmpiricalAgreementData.AgreementAt,
    EmpiricalAgreementData.empiricalMean, EmpiricalAgreementData.referenceMean,
    not_forall, not_le]

/-- The tail event counts failed selected times, not failed probes, and
retains the closed threshold and the division by the number of times. -/
theorem most_times_bound_iff_explicit_empirical_fraction
    (data : TimeAgreementData Configuration Environment Time) :
    data.MostTimesFailureBounds ↔
      ∀ fraction : ENNReal, fraction ≠ 0 → fraction ≠ ⊤ →
        data.initialLaw {configuration | fraction ≤
          (∑ index : Fin data.timeCount,
            ({configuration | let tests := data.testsAt (data.timeAt index)
              ∃ probe : Fin tests.testCount,
                tests.tolerance <
                  |(∑ sample, tests.test probe (tests.sample sample configuration)) / tests.sampleCount -
                    ∫ state, tests.test probe state ∂tests.referenceLaw (tests.environmentOf configuration)|}
              : Set Configuration).indicator (fun _ => (1 : ENNReal)) configuration) / data.timeCount} ≤
          ((∑ index, ENNReal.ofReal (data.testsAt (data.timeAt index)).totalBudget) / data.timeCount) / fraction := by
  simp only [MostTimesFailureBounds, disagreementFraction, disagreementAt,
    averageBudget, summedBudget, EmpiricalAgreementData.AgreementAt,
    EmpiricalAgreementData.empiricalMean, EmpiricalAgreementData.referenceMean,
    not_forall, not_le]

theorem common_initial_law_transfers_conditioned_bounds_to_each_selected_time
    (data : TimeAgreementData Configuration Environment Time)
    (domain : data.Domain) (inputs : data.PerTimeInputs) :
    data.TimewiseFailureBounds := by
  letI : IsProbabilityMeasure data.initialLaw := domain.2.1
  intro index
  have bounded := (data.testsAt (data.timeAt index))
    |>.conditional_control_and_disintegration_bound_unconditional_disagreement
      (inputs index).1.2.1 (inputs index).1.2.2.1 (inputs index).1.2.2.2.2 (inputs index).2
  have actual : (data.initialLaw (data.disagreementAt index)).toReal <=
      (data.testsAt (data.timeAt index)).totalBudget := by
    simpa only [EmpiricalAgreementData.unconditionalFailure, domain.2.2.1 index,
      disagreementAt] using bounded
  calc
    _ = ENNReal.ofReal ((data.initialLaw (data.disagreementAt index)).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ <= _ := ENNReal.ofReal_le_ofReal actual

theorem selected_times_combine_under_one_measure_without_independence
    (data : TimeAgreementData Configuration Environment Time)
    (bounds : data.TimewiseFailureBounds) : data.JointFailureBound := by
  have union : data.anyDisagreement = ⋃ index, data.disagreementAt index := by
    ext configuration
    simp [anyDisagreement]
  unfold JointFailureBound
  rw [union]
  exact (measure_iUnion_fintype_le data.initialLaw data.disagreementAt).trans
    (Finset.sum_le_sum fun index _ => bounds index)

theorem the_fraction_of_disagreeing_times_is_measurable
    (data : TimeAgreementData Configuration Environment Time)
    (domain : data.Domain) : Measurable data.disagreementFraction := by
  exact (Finset.measurable_sum _ fun index _ =>
    measurable_const.indicator (domain.2.2.2 index)).div_const _

theorem expected_disagreement_fraction_is_bounded_by_average_failure
    (data : TimeAgreementData Configuration Environment Time)
    (domain : data.Domain) (bounds : data.TimewiseFailureBounds) :
    (∫⁻ configuration, data.disagreementFraction configuration ∂data.initialLaw) <=
      data.averageBudget := by
  unfold disagreementFraction averageBudget
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_sum _ fun index _ =>
    measurable_const.indicator (domain.2.2.2 index))]
  rw [lintegral_finset_sum _ (fun index _ =>
    measurable_const.indicator (domain.2.2.2 index))]
  simp_rw [lintegral_indicator_const (domain.2.2.2 _), one_mul]
  exact mul_le_mul_left (Finset.sum_le_sum fun index _ => bounds index) _

theorem small_average_failure_controls_most_selected_times
    (data : TimeAgreementData Configuration Environment Time)
    (domain : data.Domain) (bounds : data.TimewiseFailureBounds) :
    data.MostTimesFailureBounds := by
  intro fraction positive finite
  exact (meas_ge_le_lintegral_div
    (data.the_fraction_of_disagreeing_times_is_measurable domain).aemeasurable
    positive finite).trans
      (ENNReal.div_le_div_right
        (data.expected_disagreement_fraction_is_bounded_by_average_failure domain bounds) fraction)

theorem a_strict_joint_budget_exhibits_one_configuration_passing_every_selected_time
    (data : TimeAgreementData Configuration Environment Time)
    (domain : data.Domain) (joint : data.JointFailureBound)
    (small : data.summedBudget < 1) :
    exists configuration, forall index, configuration ∉ data.disagreementAt index := by
  letI : IsProbabilityMeasure data.initialLaw := domain.2.1
  by_contra absent
  have allFail : data.anyDisagreement = Set.univ := by
    ext configuration
    simp only [anyDisagreement, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_contra noFailure
    exact absent ⟨configuration, by simpa only [not_exists] using noFailure⟩
  have bound := joint
  change data.initialLaw data.anyDisagreement <= data.summedBudget at bound
  rw [allFail, measure_univ] at bound
  exact (not_le_of_gt small) bound

theorem a_strict_most_times_budget_exhibits_a_configuration_with_few_bad_times
    (data : TimeAgreementData Configuration Environment Time)
    (domain : data.Domain) (bounds : data.MostTimesFailureBounds)
    (fraction : ENNReal) (positive : fraction ≠ 0) (finite : fraction ≠ ⊤)
    (small : data.averageBudget / fraction < 1) :
    exists configuration, data.disagreementFraction configuration < fraction := by
  letI : IsProbabilityMeasure data.initialLaw := domain.2.1
  by_contra absent
  have allFail : {configuration | fraction <= data.disagreementFraction configuration} = Set.univ := by
    ext configuration
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_of_not_gt (fun good => absent ⟨configuration, good⟩)
  have bound := bounds fraction positive finite
  rw [allFail, measure_univ] at bound
  exact (not_le_of_gt small) bound

/-- The common initial law and every environment-relative reference law are
identified with the selected source Born measures, not arbitrary statistics. -/
def SourceDomainAt (data : TimeAgreementData Configuration Environment Time)
    (initialBorn : Measure Configuration)
    (referenceBornAt : Time -> Environment -> Measure Configuration) : Prop :=
  data.Domain /\ data.initialLaw = initialBorn /\
    forall index environment,
      (data.testsAt (data.timeAt index)).admissibleEnvironment environment ->
        (data.testsAt (data.timeAt index)).referenceLaw environment =
          referenceBornAt (data.timeAt index) environment

def SourceResultAt (data : TimeAgreementData Configuration Environment Time)
    (initialBorn : Measure Configuration)
    (referenceBornAt : Time -> Environment -> Measure Configuration) : Prop :=
  data.SourceDomainAt initialBorn referenceBornAt /\
    data.TimewiseFailureBounds /\ data.JointFailureBound /\ data.MostTimesFailureBounds

theorem common_born_measure_controls_joint_and_most_time_agreement
    (data : TimeAgreementData Configuration Environment Time)
    (initialBorn : Measure Configuration)
    (referenceBornAt : Time -> Environment -> Measure Configuration)
    (setup : data.SourceDomainAt initialBorn referenceBornAt)
    (inputs : data.PerTimeInputs) :
    data.SourceResultAt initialBorn referenceBornAt := by
  have bounds := data.common_initial_law_transfers_conditioned_bounds_to_each_selected_time setup.1 inputs
  exact ⟨setup, bounds,
    data.selected_times_combine_under_one_measure_without_independence bounds,
    data.small_average_failure_controls_most_selected_times setup.1 bounds⟩

theorem the_disagreement_fraction_is_at_most_one
    (data : TimeAgreementData Configuration Environment Time)
    (domain : data.Domain) (configuration : Configuration) :
    data.disagreementFraction configuration <= 1 := by
  classical
  have indicatorBound : forall index,
      (data.disagreementAt index).indicator (fun _ => (1 : ENNReal)) configuration <= 1 := by
    intro index
    simp only [Set.indicator_apply]
    split <;> simp
  calc
    data.disagreementFraction configuration <=
        (∑ _index : Fin data.timeCount, (1 : ENNReal)) / data.timeCount :=
      ENNReal.div_le_div_right (Finset.sum_le_sum fun index _ => indicatorBound index) _
    _ = 1 := by simp [ENNReal.div_self, ne_of_gt domain.1]

end TimeAgreementData
end

structure QuantumEquilibriumTypes where
  Wave : Type u
  Density : Type u
  Configuration : Type u
  configurationMeasurable : MeasurableSpace Configuration
  Environment : Type u
  environmentMeasurable : MeasurableSpace Environment
  Time : Type u
  System : Type u
  Ensemble : Type u
  Experiment : Type u
  Outcome : Type u
  Record : Type u
  Regime : Type u

attribute [instance] QuantumEquilibriumTypes.configurationMeasurable
attribute [instance] QuantumEquilibriumTypes.environmentMeasurable

/--
Original section 3, equations (3.8)-(3.18), at one selected configuration
coordinate. Derivatives and flux divergences are imported physical readouts;
the complex wave, guidance velocity, Born density, current, and continuity
relations themselves are retained as actual values.
-/
structure GuidanceCurrentFormulaReadout where
  planckConstantValue : Real
  particleMassValue : Real
  waveAmplitudeValue : Complex
  waveGradientValue : Complex
  guidanceVelocityValue : Real
  bornDensityValue : Real
  schrodingerCurrentValue : Real
  ensembleDensityValue : Real
  ensembleDensityTimeDerivativeValue : Real
  ensembleGuidanceFluxDivergenceValue : Real
  waveDensityTimeDerivativeValue : Real
  schrodingerCurrentDivergenceValue : Real
  waveGuidanceFluxDivergenceValue : Real

namespace GuidanceCurrentFormulaReadout

def FormulaDomainAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  0 < readout.planckConstantValue /\
    0 < readout.particleMassValue /\
      readout.waveAmplitudeValue ≠ 0

/-- The printed Bohmian velocity `v = (hbar/m) Im(grad psi / psi)`. -/
def GuidanceVelocityFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.guidanceVelocityValue =
    readout.planckConstantValue / readout.particleMassValue *
      (readout.waveGradientValue / readout.waveAmplitudeValue).im

/-- The actual positive wave-derived density is `|psi|^2`, not `|psi|`. -/
def BornDensityFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.bornDensityValue = Complex.normSq readout.waveAmplitudeValue

/-- The real-coordinate form of the printed Schroedinger probability current. -/
def CurrentImaginaryFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.schrodingerCurrentValue =
    readout.planckConstantValue / readout.particleMassValue *
      ((starRingEnd Complex) readout.waveAmplitudeValue *
        readout.waveGradientValue).im

/--
The source's unsimplified current:
`J = hbar/(2 i m) (psi* grad psi - psi grad psi*)`.
-/
def PrintedAntisymmetricCurrentFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  (readout.schrodingerCurrentValue : Complex) =
    ((readout.planckConstantValue : Complex) /
      (2 * Complex.I * (readout.particleMassValue : Complex))) *
        ((starRingEnd Complex) readout.waveAmplitudeValue *
            readout.waveGradientValue -
          readout.waveAmplitudeValue *
            (starRingEnd Complex) readout.waveGradientValue)

/-- Equation (3.15): `partial_t rho + div(rho v) = 0`. -/
def EnsembleContinuityFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.ensembleDensityTimeDerivativeValue +
    readout.ensembleGuidanceFluxDivergenceValue = 0

/-- Schroedinger continuity: `partial_t |psi|^2 + div J = 0`. -/
def WaveCurrentContinuityFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.waveDensityTimeDerivativeValue +
    readout.schrodingerCurrentDivergenceValue = 0

/-- The analytic substitution from `J = |psi|^2 v` into its divergence. -/
def CurrentFluxSubstitutionFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.schrodingerCurrentDivergenceValue =
    readout.waveGuidanceFluxDivergenceValue

def InitialDensityAgreementFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.ensembleDensityValue = readout.bornDensityValue

def CommonFluxDivergenceFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.ensembleGuidanceFluxDivergenceValue =
    readout.waveGuidanceFluxDivergenceValue

def GuidanceSourceAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\ readout.GuidanceVelocityFormulaAt

def CurrentSourceAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.BornDensityFormulaAt /\
    readout.CurrentImaginaryFormulaAt /\
      readout.PrintedAntisymmetricCurrentFormulaAt

def ContinuitySourceAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.EnsembleContinuityFormulaAt /\
    readout.WaveCurrentContinuityFormulaAt /\
      readout.CurrentFluxSubstitutionFormulaAt /\
        readout.InitialDensityAgreementFormulaAt /\
          readout.CommonFluxDivergenceFormulaAt

def SourceFormulaAt
    (readout : GuidanceCurrentFormulaReadout) : Prop :=
  readout.GuidanceSourceAt /\
    readout.CurrentSourceAt /\
      readout.ContinuitySourceAt

theorem source_born_density_is_strictly_positive
    (readout : GuidanceCurrentFormulaReadout)
    (guidance : readout.GuidanceSourceAt)
    (current : readout.CurrentSourceAt) :
    0 < readout.bornDensityValue := by
  rw [current.1]
  exact Complex.normSq_pos.mpr guidance.1.2.2

theorem born_density_and_guidance_give_printed_current_identity
    (readout : GuidanceCurrentFormulaReadout)
    (guidance : readout.GuidanceSourceAt)
    (current : readout.CurrentSourceAt) :
    readout.schrodingerCurrentValue =
      readout.bornDensityValue * readout.guidanceVelocityValue := by
  obtain ⟨domain, velocity⟩ := guidance
  obtain ⟨density, imaginaryCurrent, _antisymmetricCurrent⟩ := current
  have nonzeroNorm : Complex.normSq readout.waveAmplitudeValue ≠ 0 :=
    (Complex.normSq_pos.mpr domain.2.2).ne'
  have nonzeroMass : readout.particleMassValue ≠ 0 :=
    (ne_of_gt domain.2.1)
  rw [imaginaryCurrent, density, velocity]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_im]
  field_simp [nonzeroNorm, nonzeroMass]
  ring

theorem current_substitution_gives_wave_guidance_continuity
    (readout : GuidanceCurrentFormulaReadout)
    (wave : readout.WaveCurrentContinuityFormulaAt)
    (substitution : readout.CurrentFluxSubstitutionFormulaAt) :
    readout.waveDensityTimeDerivativeValue +
      readout.waveGuidanceFluxDivergenceValue = 0 := by
  rw [← substitution]
  exact wave

theorem equal_initial_density_and_common_flux_give_equal_density_derivatives
    (readout : GuidanceCurrentFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.ensembleDensityValue = readout.bornDensityValue /\
      readout.ensembleDensityTimeDerivativeValue =
        readout.waveDensityTimeDerivativeValue := by
  obtain ⟨_guidance, _current, ensemble, wave, substitution,
    initialAgreement, commonFlux⟩ := source
  refine ⟨initialAgreement, ?_⟩
  have waveGuidance :=
    readout.current_substitution_gives_wave_guidance_continuity
      wave substitution
  unfold EnsembleContinuityFormulaAt at ensemble
  unfold CommonFluxDivergenceFormulaAt at commonFlux
  linarith

end GuidanceCurrentFormulaReadout

/--
Original sections 5-6 at two resolved subsystem configurations and two
environment configurations. The actual environment selects the conditional
wave; effective-branch disjointness and normalized Born probabilities remain
separate source relations.
-/
structure ConditionalWaveFormulaReadout where
  universalAmplitudeValueAt : Fin 2 → Fin 2 → Complex
  effectiveAmplitudeValueAt : Fin 2 → Complex
  environmentBranchAmplitudeValueAt : Fin 2 → Complex
  discardedBranchAmplitudeValueAt : Fin 2 → Fin 2 → Complex
  actualEnvironmentValue : Fin 2
  actualSubsystemValue : Fin 2
  conditionalAmplitudeValueAt : Fin 2 → Complex
  normalizationValue : Real
  conditionalProbabilityValueAt : Fin 2 → Real
  conditionalTimeDerivativeValueAt : Fin 2 → Complex
  autonomousSchrodingerDerivativeValueAt : Fin 2 → Complex

namespace ConditionalWaveFormulaReadout

def FormulaDomainAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  0 < readout.normalizationValue /\
    readout.environmentBranchAmplitudeValueAt
        readout.actualEnvironmentValue ≠ 0 /\
      readout.conditionalAmplitudeValueAt
        readout.actualSubsystemValue ≠ 0

/-- `Psi(x,y) = psi(x) Phi(y) + Psi_perp(x,y)`. -/
def EffectiveBranchDecompositionFormulaAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  ∀ subsystem environment,
    readout.universalAmplitudeValueAt subsystem environment =
      readout.effectiveAmplitudeValueAt subsystem *
          readout.environmentBranchAmplitudeValueAt environment +
        readout.discardedBranchAmplitudeValueAt subsystem environment

/-- Occupied environment-branch support does not overlap the discarded branch. -/
def DisjointEnvironmentSupportAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  ∀ subsystem environment,
    readout.environmentBranchAmplitudeValueAt environment ≠ 0 →
      readout.discardedBranchAmplitudeValueAt subsystem environment = 0

/-- The paper's literal conditional wave `psi(x) = Psi(x,Y)`. -/
def ConditionalWaveIdentityFormulaAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  ∀ subsystem,
    readout.conditionalAmplitudeValueAt subsystem =
      readout.universalAmplitudeValueAt subsystem
        readout.actualEnvironmentValue

def BornNormalizationFormulaAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  readout.normalizationValue =
    Complex.normSq (readout.conditionalAmplitudeValueAt 0) +
      Complex.normSq (readout.conditionalAmplitudeValueAt 1)

/-- Finite two-event projection of `P(X in dx | Y) = |psi_Y(x)|^2 dx`. -/
def ConditionalBornProbabilityFormulaAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  ∀ subsystem,
    readout.conditionalProbabilityValueAt subsystem =
      Complex.normSq (readout.conditionalAmplitudeValueAt subsystem) /
        readout.normalizationValue

def SubsystemSourceAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EffectiveBranchDecompositionFormulaAt /\
      readout.DisjointEnvironmentSupportAt /\
        readout.ConditionalWaveIdentityFormulaAt

def SourceFormulaAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  readout.SubsystemSourceAt /\
    readout.BornNormalizationFormulaAt /\
      readout.ConditionalBornProbabilityFormulaAt

def AutonomousConditionalSchrodingerAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  ∀ subsystem,
    readout.conditionalTimeDerivativeValueAt subsystem =
      readout.autonomousSchrodingerDerivativeValueAt subsystem

def ActualSubsystemConfigurationAt
    (readout : ConditionalWaveFormulaReadout)
    (subsystem : Fin 2) : Prop :=
  subsystem = readout.actualSubsystemValue

def MultipleActualSubsystemConfigurationsAt
    (readout : ConditionalWaveFormulaReadout) : Prop :=
  ∃ first second,
    first ≠ second /\
      readout.ActualSubsystemConfigurationAt first /\
        readout.ActualSubsystemConfigurationAt second

theorem conditional_wave_equals_occupied_effective_branch_up_to_nonzero_factor
    (readout : ConditionalWaveFormulaReadout)
    (source : readout.SubsystemSourceAt) :
    (readout.environmentBranchAmplitudeValueAt
      readout.actualEnvironmentValue ≠ 0) /\
      ∀ subsystem,
        readout.conditionalAmplitudeValueAt subsystem =
          readout.effectiveAmplitudeValueAt subsystem *
            readout.environmentBranchAmplitudeValueAt
              readout.actualEnvironmentValue := by
  obtain ⟨domain, decomposition, disjoint, conditional⟩ := source
  refine ⟨domain.2.1, ?_⟩
  intro subsystem
  rw [conditional subsystem,
    decomposition subsystem readout.actualEnvironmentValue,
    disjoint subsystem readout.actualEnvironmentValue domain.2.1,
    add_zero]

theorem conditional_born_probabilities_are_normalized
    (readout : ConditionalWaveFormulaReadout)
    (source : readout.SourceFormulaAt) :
    readout.conditionalProbabilityValueAt 0 +
      readout.conditionalProbabilityValueAt 1 = 1 := by
  obtain ⟨⟨domain, _⟩, normalization, probability⟩ := source
  rw [probability 0, probability 1]
  calc
    Complex.normSq (readout.conditionalAmplitudeValueAt 0) /
          readout.normalizationValue +
        Complex.normSq (readout.conditionalAmplitudeValueAt 1) /
          readout.normalizationValue =
      (Complex.normSq (readout.conditionalAmplitudeValueAt 0) +
        Complex.normSq (readout.conditionalAmplitudeValueAt 1)) /
          readout.normalizationValue := by ring
    _ = readout.normalizationValue / readout.normalizationValue := by
      rw [normalization]
    _ = 1 := div_self (ne_of_gt domain.1)

theorem conditional_born_probability_is_nonnegative
    (readout : ConditionalWaveFormulaReadout)
    (source : readout.SourceFormulaAt)
    (subsystem : Fin 2) :
    0 ≤ readout.conditionalProbabilityValueAt subsystem := by
  rw [source.2.2 subsystem]
  exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt source.1.1.1)

theorem actual_subsystem_configuration_is_unique
    (readout : ConditionalWaveFormulaReadout) :
    ¬readout.MultipleActualSubsystemConfigurationsAt := by
  intro multiple
  obtain ⟨first, second, different, firstActual, secondActual⟩ := multiple
  exact different (firstActual.trans secondActual.symm)

end ConditionalWaveFormulaReadout

namespace SourceFormulaCountermodels

open GuidanceCurrentFormulaReadout

/-- A nonzero complex phase gradient gives actual Bohmian motion and current. -/
noncomputable def physicalTravelingWaveReadout :
    GuidanceCurrentFormulaReadout where
  planckConstantValue := 2
  particleMassValue := 1
  waveAmplitudeValue := 1
  waveGradientValue := 2 * Complex.I
  guidanceVelocityValue := 4
  bornDensityValue := 1
  schrodingerCurrentValue := 4
  ensembleDensityValue := 1
  ensembleDensityTimeDerivativeValue := -3
  ensembleGuidanceFluxDivergenceValue := 3
  waveDensityTimeDerivativeValue := -3
  schrodingerCurrentDivergenceValue := 3
  waveGuidanceFluxDivergenceValue := 3

noncomputable def physicalTimeReversedWaveReadout :
    GuidanceCurrentFormulaReadout :=
  { physicalTravelingWaveReadout with
    waveGradientValue := -(2 * Complex.I)
    guidanceVelocityValue := -4
    schrodingerCurrentValue := -4
    ensembleDensityTimeDerivativeValue := 0
    ensembleGuidanceFluxDivergenceValue := 0
    waveDensityTimeDerivativeValue := 0
    schrodingerCurrentDivergenceValue := 0
    waveGuidanceFluxDivergenceValue := 0 }

noncomputable def physicalStationaryRealWaveReadout :
    GuidanceCurrentFormulaReadout :=
  { physicalTravelingWaveReadout with
    waveAmplitudeValue := 2
    waveGradientValue := 3
    guidanceVelocityValue := 0
    bornDensityValue := 4
    schrodingerCurrentValue := 0
    ensembleDensityValue := 4
    ensembleDensityTimeDerivativeValue := 0
    ensembleGuidanceFluxDivergenceValue := 0
    waveDensityTimeDerivativeValue := 0
    schrodingerCurrentDivergenceValue := 0
    waveGuidanceFluxDivergenceValue := 0 }

theorem traveling_wave_realizes_printed_guidance_current_and_continuity :
    physicalTravelingWaveReadout.SourceFormulaAt /\
      physicalTravelingWaveReadout.guidanceVelocityValue = 4 /\
        physicalTravelingWaveReadout.schrodingerCurrentValue = 4 := by
  constructor
  · norm_num [SourceFormulaAt, GuidanceSourceAt, CurrentSourceAt,
      ContinuitySourceAt, FormulaDomainAt, GuidanceVelocityFormulaAt,
      BornDensityFormulaAt, CurrentImaginaryFormulaAt,
      PrintedAntisymmetricCurrentFormulaAt, EnsembleContinuityFormulaAt,
      WaveCurrentContinuityFormulaAt, CurrentFluxSubstitutionFormulaAt,
      InitialDensityAgreementFormulaAt, CommonFluxDivergenceFormulaAt,
      physicalTravelingWaveReadout, Complex.normSq_apply,
      Complex.ext_iff, Complex.div_re, Complex.div_im]
  · exact ⟨rfl, rfl⟩

theorem time_reversed_wave_reverses_guidance_velocity_and_current :
    physicalTimeReversedWaveReadout.SourceFormulaAt /\
      physicalTimeReversedWaveReadout.guidanceVelocityValue = -4 /\
        physicalTimeReversedWaveReadout.schrodingerCurrentValue = -4 := by
  constructor
  · norm_num [SourceFormulaAt, GuidanceSourceAt, CurrentSourceAt,
      ContinuitySourceAt, FormulaDomainAt, GuidanceVelocityFormulaAt,
      BornDensityFormulaAt, CurrentImaginaryFormulaAt,
      PrintedAntisymmetricCurrentFormulaAt, EnsembleContinuityFormulaAt,
      WaveCurrentContinuityFormulaAt, CurrentFluxSubstitutionFormulaAt,
      InitialDensityAgreementFormulaAt, CommonFluxDivergenceFormulaAt,
      physicalTimeReversedWaveReadout, physicalTravelingWaveReadout,
      Complex.normSq_apply, Complex.ext_iff, Complex.div_re, Complex.div_im]
    constructor <;> rfl
  · exact ⟨rfl, rfl⟩

theorem real_stationary_wave_has_nonzero_born_density_without_motion :
    physicalStationaryRealWaveReadout.SourceFormulaAt /\
      physicalStationaryRealWaveReadout.bornDensityValue = 4 /\
        physicalStationaryRealWaveReadout.guidanceVelocityValue = 0 /\
          physicalStationaryRealWaveReadout.schrodingerCurrentValue = 0 := by
  constructor
  · norm_num [SourceFormulaAt, GuidanceSourceAt, CurrentSourceAt,
      ContinuitySourceAt, FormulaDomainAt, GuidanceVelocityFormulaAt,
      BornDensityFormulaAt, CurrentImaginaryFormulaAt,
      PrintedAntisymmetricCurrentFormulaAt, EnsembleContinuityFormulaAt,
      WaveCurrentContinuityFormulaAt, CurrentFluxSubstitutionFormulaAt,
      InitialDensityAgreementFormulaAt, CommonFluxDivergenceFormulaAt,
      physicalStationaryRealWaveReadout, physicalTravelingWaveReadout,
      Complex.normSq_apply, Complex.ext_iff, Complex.div_re, Complex.div_im]
  · exact ⟨rfl, rfl, rfl⟩

noncomputable def zeroAmplitudeNodeWithTotalizedVelocity :
    GuidanceCurrentFormulaReadout :=
  { physicalStationaryRealWaveReadout with
    waveAmplitudeValue := 0
    bornDensityValue := 0
    ensembleDensityValue := 0 }

noncomputable def realGradientMistakenForBohmianVelocity :
    GuidanceCurrentFormulaReadout :=
  { physicalStationaryRealWaveReadout with
    guidanceVelocityValue := 3 }

noncomputable def wrongMassCoefficientGuidance :
    GuidanceCurrentFormulaReadout :=
  { physicalTravelingWaveReadout with
    particleMassValue := 2 }

noncomputable def wrongSignedSchrodingerCurrent :
    GuidanceCurrentFormulaReadout :=
  { physicalTravelingWaveReadout with
    schrodingerCurrentValue := -4 }

noncomputable def linearAmplitudeMistakenForBornDensity :
    GuidanceCurrentFormulaReadout :=
  { physicalStationaryRealWaveReadout with
    bornDensityValue := 2
    ensembleDensityValue := 2 }

noncomputable def currentContinuityWithoutFluxSubstitution :
    GuidanceCurrentFormulaReadout :=
  { physicalTravelingWaveReadout with
    waveGuidanceFluxDivergenceValue := 4 }

theorem zero_wave_node_does_not_define_a_physical_guidance_velocity :
    zeroAmplitudeNodeWithTotalizedVelocity.waveAmplitudeValue = 0 /\
      zeroAmplitudeNodeWithTotalizedVelocity.guidanceVelocityValue = 0 /\
        ¬zeroAmplitudeNodeWithTotalizedVelocity.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  exact source.1.1.2.2 rfl

theorem real_amplitude_gradient_does_not_supply_bohmian_velocity :
    realGradientMistakenForBohmianVelocity.waveGradientValue = 3 /\
      realGradientMistakenForBohmianVelocity.guidanceVelocityValue = 3 /\
        ¬realGradientMistakenForBohmianVelocity.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  have guidance := source.1.2
  norm_num [GuidanceVelocityFormulaAt,
    realGradientMistakenForBohmianVelocity,
    physicalStationaryRealWaveReadout, physicalTravelingWaveReadout,
    Complex.div_im] at guidance

theorem wrong_mass_coefficient_does_not_supply_printed_guidance :
    wrongMassCoefficientGuidance.particleMassValue = 2 /\
      wrongMassCoefficientGuidance.guidanceVelocityValue = 4 /\
        ¬wrongMassCoefficientGuidance.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  have guidance := source.1.2
  norm_num [GuidanceVelocityFormulaAt, wrongMassCoefficientGuidance,
    physicalTravelingWaveReadout, Complex.div_im] at guidance

theorem reversing_only_the_current_breaks_born_guidance_identity :
    wrongSignedSchrodingerCurrent.schrodingerCurrentValue = -4 /\
      ¬wrongSignedSchrodingerCurrent.SourceFormulaAt := by
  refine ⟨rfl, ?_⟩
  intro source
  have identity :=
    wrongSignedSchrodingerCurrent
      |>.born_density_and_guidance_give_printed_current_identity
        source.1 source.2.1
  norm_num [wrongSignedSchrodingerCurrent,
    physicalTravelingWaveReadout] at identity

theorem linear_amplitude_is_not_born_density :
    linearAmplitudeMistakenForBornDensity.waveAmplitudeValue = 2 /\
      linearAmplitudeMistakenForBornDensity.bornDensityValue = 2 /\
        ¬linearAmplitudeMistakenForBornDensity.SourceFormulaAt := by
  refine ⟨rfl, rfl, ?_⟩
  intro source
  have density := source.2.1.1
  norm_num [BornDensityFormulaAt, linearAmplitudeMistakenForBornDensity,
    physicalStationaryRealWaveReadout, physicalTravelingWaveReadout,
    Complex.normSq_apply] at density

theorem schrodinger_current_continuity_does_not_supply_guidance_flux_substitution :
    currentContinuityWithoutFluxSubstitution.WaveCurrentContinuityFormulaAt /\
      ¬currentContinuityWithoutFluxSubstitution.SourceFormulaAt := by
  constructor
  · norm_num [WaveCurrentContinuityFormulaAt,
      currentContinuityWithoutFluxSubstitution, physicalTravelingWaveReadout]
  · intro source
    have substitution := source.2.2.2.2.1
    norm_num [CurrentFluxSubstitutionFormulaAt,
      currentContinuityWithoutFluxSubstitution,
      physicalTravelingWaveReadout] at substitution

/--
The selected environment has conditional amplitudes `(3, 4)` and therefore
probabilities `(9 / 25, 16 / 25)`, while its actual subsystem position is `0`.
-/
noncomputable def physicalConditionalWaveReadout :
    ConditionalWaveFormulaReadout where
  universalAmplitudeValueAt := fun subsystem environment =>
    if environment = 0 then
      if subsystem = 0 then 3 else 4
    else
      if subsystem = 0 then 5 else 12
  effectiveAmplitudeValueAt := fun subsystem =>
    if subsystem = 0 then 3 else 4
  environmentBranchAmplitudeValueAt := fun environment =>
    if environment = 0 then 1 else 0
  discardedBranchAmplitudeValueAt := fun subsystem environment =>
    if environment = 0 then 0 else
      if subsystem = 0 then 5 else 12
  actualEnvironmentValue := 0
  actualSubsystemValue := 0
  conditionalAmplitudeValueAt := fun subsystem =>
    if subsystem = 0 then 3 else 4
  normalizationValue := 25
  conditionalProbabilityValueAt := fun subsystem =>
    if subsystem = 0 then 9 / 25 else 16 / 25
  conditionalTimeDerivativeValueAt := fun _ => 1
  autonomousSchrodingerDerivativeValueAt := fun _ => 0

theorem selected_environment_realizes_printed_conditional_wave_and_born_probabilities :
    physicalConditionalWaveReadout.SourceFormulaAt /\
      physicalConditionalWaveReadout.actualEnvironmentValue = 0 /\
        physicalConditionalWaveReadout.actualSubsystemValue = 0 /\
          physicalConditionalWaveReadout.conditionalProbabilityValueAt 0 =
              9 / 25 /\
            physicalConditionalWaveReadout.conditionalProbabilityValueAt 1 =
              16 / 25 := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · norm_num [ConditionalWaveFormulaReadout.FormulaDomainAt,
        physicalConditionalWaveReadout]
    · intro subsystem environment
      fin_cases subsystem <;> fin_cases environment <;>
        norm_num [physicalConditionalWaveReadout]
    · intro subsystem environment occupied
      fin_cases subsystem <;> fin_cases environment <;>
        norm_num [physicalConditionalWaveReadout] at occupied <;>
        norm_num [physicalConditionalWaveReadout]
    · intro subsystem
      fin_cases subsystem <;> norm_num [physicalConditionalWaveReadout]
    · norm_num [ConditionalWaveFormulaReadout.BornNormalizationFormulaAt,
        physicalConditionalWaveReadout, Complex.normSq_apply]
    · intro subsystem
      fin_cases subsystem <;>
        norm_num [physicalConditionalWaveReadout, Complex.normSq_apply]
  · norm_num [physicalConditionalWaveReadout]
  · norm_num [physicalConditionalWaveReadout]

theorem nontrivial_born_probabilities_coexist_with_one_actual_configuration :
    physicalConditionalWaveReadout.SourceFormulaAt /\
      0 < physicalConditionalWaveReadout.conditionalProbabilityValueAt 0 /\
        0 < physicalConditionalWaveReadout.conditionalProbabilityValueAt 1 /\
          physicalConditionalWaveReadout.ActualSubsystemConfigurationAt 0 /\
            ¬physicalConditionalWaveReadout.MultipleActualSubsystemConfigurationsAt := by
  refine ⟨selected_environment_realizes_printed_conditional_wave_and_born_probabilities.1,
    ?_, ?_, rfl,
    physicalConditionalWaveReadout.actual_subsystem_configuration_is_unique⟩
  · norm_num [physicalConditionalWaveReadout]
  · norm_num [physicalConditionalWaveReadout]

theorem conditional_wave_source_does_not_supply_autonomous_schrodinger_evolution :
    physicalConditionalWaveReadout.SourceFormulaAt /\
      ¬physicalConditionalWaveReadout.AutonomousConditionalSchrodingerAt := by
  refine ⟨selected_environment_realizes_printed_conditional_wave_and_born_probabilities.1,
    ?_⟩
  intro autonomous
  have selected := autonomous 0
  norm_num [physicalConditionalWaveReadout] at selected

noncomputable def alternativeEnvironmentConditionalWaveReadout :
    ConditionalWaveFormulaReadout :=
  { physicalConditionalWaveReadout with
    effectiveAmplitudeValueAt := fun subsystem =>
      if subsystem = 0 then 5 else 12
    environmentBranchAmplitudeValueAt := fun environment =>
      if environment = 1 then 1 else 0
    discardedBranchAmplitudeValueAt := fun subsystem environment =>
      if environment = 0 then
        if subsystem = 0 then 3 else 4
      else 0
    actualEnvironmentValue := 1
    conditionalAmplitudeValueAt := fun subsystem =>
      if subsystem = 0 then 5 else 12
    normalizationValue := 169
    conditionalProbabilityValueAt := fun subsystem =>
      if subsystem = 0 then 25 / 169 else 144 / 169 }

theorem alternative_environment_changes_selected_conditional_wave_and_probability :
    alternativeEnvironmentConditionalWaveReadout.SourceFormulaAt /\
      alternativeEnvironmentConditionalWaveReadout.actualEnvironmentValue = 1 /\
        alternativeEnvironmentConditionalWaveReadout.conditionalAmplitudeValueAt 0 = 5 /\
          alternativeEnvironmentConditionalWaveReadout.conditionalProbabilityValueAt 0 =
              25 / 169 /\
            alternativeEnvironmentConditionalWaveReadout.conditionalProbabilityValueAt 0 ≠
              physicalConditionalWaveReadout.conditionalProbabilityValueAt 0 := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · norm_num [ConditionalWaveFormulaReadout.FormulaDomainAt,
        alternativeEnvironmentConditionalWaveReadout,
        physicalConditionalWaveReadout]
    · intro subsystem environment
      fin_cases subsystem <;> fin_cases environment <;>
        norm_num [alternativeEnvironmentConditionalWaveReadout,
          physicalConditionalWaveReadout]
    · intro subsystem environment occupied
      fin_cases subsystem <;> fin_cases environment <;>
        norm_num [alternativeEnvironmentConditionalWaveReadout,
          physicalConditionalWaveReadout] at occupied <;>
        norm_num [alternativeEnvironmentConditionalWaveReadout,
          physicalConditionalWaveReadout]
    · intro subsystem
      fin_cases subsystem <;>
        norm_num [alternativeEnvironmentConditionalWaveReadout,
          physicalConditionalWaveReadout]
    · norm_num [ConditionalWaveFormulaReadout.BornNormalizationFormulaAt,
        alternativeEnvironmentConditionalWaveReadout,
        physicalConditionalWaveReadout, Complex.normSq_apply]
    · intro subsystem
      fin_cases subsystem <;>
        norm_num [alternativeEnvironmentConditionalWaveReadout,
          physicalConditionalWaveReadout, Complex.normSq_apply]
  · norm_num [alternativeEnvironmentConditionalWaveReadout,
      physicalConditionalWaveReadout]
  · norm_num [alternativeEnvironmentConditionalWaveReadout,
      physicalConditionalWaveReadout]
  · norm_num [alternativeEnvironmentConditionalWaveReadout,
      physicalConditionalWaveReadout]

noncomputable def rescaledConditionalWaveReadout :
    ConditionalWaveFormulaReadout :=
  { physicalConditionalWaveReadout with
    universalAmplitudeValueAt := fun subsystem environment =>
      if environment = 0 then
        if subsystem = 0 then 6 else 8
      else
        if subsystem = 0 then 10 else 24
    effectiveAmplitudeValueAt := fun subsystem =>
      if subsystem = 0 then 6 else 8
    discardedBranchAmplitudeValueAt := fun subsystem environment =>
      if environment = 0 then 0 else
        if subsystem = 0 then 10 else 24
    conditionalAmplitudeValueAt := fun subsystem =>
      if subsystem = 0 then 6 else 8
    normalizationValue := 100 }

theorem nonzero_wave_rescaling_preserves_normalized_conditional_probabilities :
    rescaledConditionalWaveReadout.SourceFormulaAt /\
      rescaledConditionalWaveReadout.conditionalAmplitudeValueAt 0 = 6 /\
        rescaledConditionalWaveReadout.normalizationValue = 100 /\
          ∀ subsystem,
            rescaledConditionalWaveReadout.conditionalProbabilityValueAt subsystem =
              physicalConditionalWaveReadout.conditionalProbabilityValueAt subsystem := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · norm_num [ConditionalWaveFormulaReadout.FormulaDomainAt,
        rescaledConditionalWaveReadout, physicalConditionalWaveReadout]
    · intro subsystem environment
      fin_cases subsystem <;> fin_cases environment <;>
        norm_num [rescaledConditionalWaveReadout, physicalConditionalWaveReadout]
    · intro subsystem environment occupied
      fin_cases subsystem <;> fin_cases environment <;>
        norm_num [rescaledConditionalWaveReadout,
          physicalConditionalWaveReadout] at occupied <;>
        norm_num [rescaledConditionalWaveReadout, physicalConditionalWaveReadout]
    · intro subsystem
      fin_cases subsystem <;>
        norm_num [rescaledConditionalWaveReadout, physicalConditionalWaveReadout]
    · norm_num [ConditionalWaveFormulaReadout.BornNormalizationFormulaAt,
        rescaledConditionalWaveReadout, physicalConditionalWaveReadout,
        Complex.normSq_apply]
    · intro subsystem
      fin_cases subsystem <;>
        norm_num [rescaledConditionalWaveReadout, physicalConditionalWaveReadout,
          Complex.normSq_apply]
  · norm_num [rescaledConditionalWaveReadout, physicalConditionalWaveReadout]
  · intro subsystem
    rfl

noncomputable def otherEnvironmentMistakenForActualConditionalWave :
    ConditionalWaveFormulaReadout :=
  { physicalConditionalWaveReadout with
    conditionalAmplitudeValueAt := fun subsystem =>
      if subsystem = 0 then 5 else 12
    normalizationValue := 169
    conditionalProbabilityValueAt := fun subsystem =>
      if subsystem = 0 then 25 / 169 else 144 / 169 }

noncomputable def normalizedLinearAmplitudesMistakenForBornProbabilities :
    ConditionalWaveFormulaReadout :=
  { physicalConditionalWaveReadout with
    normalizationValue := 7
    conditionalProbabilityValueAt := fun subsystem =>
      if subsystem = 0 then 3 / 7 else 4 / 7 }

theorem alternative_environment_wave_is_not_actual_conditional_wave :
    otherEnvironmentMistakenForActualConditionalWave.actualEnvironmentValue = 0 /\
      otherEnvironmentMistakenForActualConditionalWave.conditionalAmplitudeValueAt 0 = 5 /\
        ¬otherEnvironmentMistakenForActualConditionalWave.SourceFormulaAt := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [otherEnvironmentMistakenForActualConditionalWave,
      physicalConditionalWaveReadout]
  · intro source
    have conditional := source.1.2.2.2 0
    norm_num [otherEnvironmentMistakenForActualConditionalWave,
      physicalConditionalWaveReadout] at conditional

theorem normalized_linear_weights_are_not_conditional_born_probabilities :
    normalizedLinearAmplitudesMistakenForBornProbabilities.conditionalProbabilityValueAt 0 +
        normalizedLinearAmplitudesMistakenForBornProbabilities.conditionalProbabilityValueAt 1 =
          1 /\
      ¬normalizedLinearAmplitudesMistakenForBornProbabilities.SourceFormulaAt := by
  constructor
  · norm_num [normalizedLinearAmplitudesMistakenForBornProbabilities,
      physicalConditionalWaveReadout]
    rfl
  · intro source
    have normalization := source.2.1
    norm_num [ConditionalWaveFormulaReadout.BornNormalizationFormulaAt,
      normalizedLinearAmplitudesMistakenForBornProbabilities,
      physicalConditionalWaveReadout, Complex.normSq_apply] at normalization

noncomputable def overlappingEnvironmentBranchReadout :
    ConditionalWaveFormulaReadout :=
  { physicalConditionalWaveReadout with
    universalAmplitudeValueAt := fun subsystem environment =>
      if environment = 0 then
        if subsystem = 0 then 4 else 5
      else
        if subsystem = 0 then 5 else 12
    discardedBranchAmplitudeValueAt := fun subsystem environment =>
      if environment = 0 then 1 else
        if subsystem = 0 then 5 else 12
    conditionalAmplitudeValueAt := fun subsystem =>
      if subsystem = 0 then 4 else 5
    normalizationValue := 41
    conditionalProbabilityValueAt := fun subsystem =>
      if subsystem = 0 then 16 / 41 else 25 / 41 }

theorem overlapping_environment_branch_does_not_supply_effective_wave_selection :
    overlappingEnvironmentBranchReadout.EffectiveBranchDecompositionFormulaAt /\
      overlappingEnvironmentBranchReadout.ConditionalWaveIdentityFormulaAt /\
        overlappingEnvironmentBranchReadout.BornNormalizationFormulaAt /\
          overlappingEnvironmentBranchReadout.ConditionalBornProbabilityFormulaAt /\
            ¬overlappingEnvironmentBranchReadout.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro subsystem environment
    fin_cases subsystem <;> fin_cases environment <;>
      norm_num [overlappingEnvironmentBranchReadout, physicalConditionalWaveReadout]
  · intro subsystem
    fin_cases subsystem <;>
      norm_num [overlappingEnvironmentBranchReadout, physicalConditionalWaveReadout]
  · norm_num [ConditionalWaveFormulaReadout.BornNormalizationFormulaAt,
      overlappingEnvironmentBranchReadout, physicalConditionalWaveReadout,
      Complex.normSq_apply]
  · intro subsystem
    fin_cases subsystem <;>
      norm_num [overlappingEnvironmentBranchReadout,
        physicalConditionalWaveReadout, Complex.normSq_apply]
  · intro source
    have disjoint := source.1.2.2.1 0 0
    have occupied :
        overlappingEnvironmentBranchReadout.environmentBranchAmplitudeValueAt 0 ≠ 0 := by
      norm_num [overlappingEnvironmentBranchReadout,
        physicalConditionalWaveReadout]
    have discarded := disjoint occupied
    norm_num [overlappingEnvironmentBranchReadout,
      physicalConditionalWaveReadout] at discarded

end SourceFormulaCountermodels

/-!
A constructed one-dimensional oscillator control, not a calculation claimed
for the original paper's universal system. Units are hbar = 2 and mass = 1.
The wave is a translated normalized Gaussian with the corresponding phase;
its configuration transport is not identified with a stationary Born law.
-/
namespace GuidedGaussianOscillator

open MeasureTheory ProbabilityTheory

noncomputable section

def amplitude (time position : Real) : Real :=
  Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹) *
    Real.exp (-(position - Real.sin time) ^ 2 / 4)

def phase (time position : Real) : Real :=
  Real.cos time * position / 2 - Real.sin time * Real.cos time / 4 - time / 2

def phaseFactor (time position : Real) : Complex :=
  Complex.exp (Complex.I * (phase time position : Complex))

def wave (time position : Real) : Complex :=
  (amplitude time position : Complex) * phaseFactor time position

theorem the_gaussian_amplitude_is_strictly_positive (time position : Real) :
    0 < amplitude time position := by
  unfold amplitude
  positivity

theorem the_squared_amplitude_is_the_actual_gaussian_density (time position : Real) :
    amplitude time position ^ 2 = gaussianPDFReal (Real.sin time) 1 position := by
  rw [amplitude, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  congr 1
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem the_phase_factor_has_unit_modulus (time position : Real) :
    Complex.normSq (phaseFactor time position) = 1 := by
  simp [phaseFactor, Complex.normSq_eq_norm_sq, Complex.norm_exp]

theorem the_actual_wave_born_density_is_gaussian (time position : Real) :
    Complex.normSq (wave time position) = gaussianPDFReal (Real.sin time) 1 position := by
  rw [wave, Complex.normSq_mul, the_phase_factor_has_unit_modulus, mul_one]
  simpa [Complex.normSq_apply, pow_two] using
    the_squared_amplitude_is_the_actual_gaussian_density time position

theorem the_wave_is_square_integrable (time : Real) : MemLp (wave time) 2 volume := by
  have measurable : AEStronglyMeasurable (wave time) volume := by
    unfold wave phaseFactor phase amplitude
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm measurable).mpr
  have norms : (fun position => ‖wave time position‖ ^ 2) = gaussianPDFReal (Real.sin time) 1 := by
    funext position
    rw [← Complex.normSq_eq_norm_sq, the_actual_wave_born_density_is_gaussian]
  rw [norms]
  exact integrable_gaussianPDFReal _ _

theorem the_actual_born_measure_is_a_normalized_gaussian (time : Real) :
    GuidedDensityTransport.bornMeasure volume (wave time) = gaussianReal (Real.sin time) 1 := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
  unfold GuidedDensityTransport.bornMeasure
  congr 1
  funext position
  rw [the_actual_wave_born_density_is_gaussian]
  rfl

def evolve (initial later position : Real) : Real :=
  position + (Real.sin later - Real.sin initial)

theorem the_actual_configuration_maps_obey_time_composition (initial middle later position : Real) :
    evolve middle later (evolve initial middle position) = evolve initial later position := by
  simp only [evolve]
  ring

theorem the_actual_configuration_maps_are_measurable_embeddings (initial later : Real) :
    MeasurableEmbedding (evolve initial later) :=
  (Homeomorph.addRight (Real.sin later - Real.sin initial)).toMeasurableEquiv.measurableEmbedding

theorem the_actual_trajectories_have_the_common_velocity (initial later position : Real) :
    HasDerivAt (fun time => evolve initial time position) (Real.cos later) later := by
  simpa [evolve] using
    ((Real.hasDerivAt_sin later).sub_const (Real.sin initial)).const_add position

def model (offset : Real) : GuidedDensityTransport.Model Real Real where
  coordinateMeasure := volume
  wave := wave
  ensemble := fun time => gaussianReal (Real.sin time + offset) 1
  evolve := evolve

theorem the_model_born_law_uses_the_evolving_wave (offset time : Real) :
    (model offset).bornLaw time = gaussianReal (Real.sin time) 1 :=
  the_actual_born_measure_is_a_normalized_gaussian time

theorem both_actual_laws_follow_the_same_configuration_transport
    (offset initial later : Real) :
    (model offset).CommonTransportAt initial later := by
  refine ⟨(the_actual_configuration_maps_are_measurable_embeddings initial later).measurable.aemeasurable,
    (the_actual_configuration_maps_are_measurable_embeddings initial later).measurable.aemeasurable,
    ?_, ?_⟩
  · rw [the_model_born_law_uses_the_evolving_wave, the_model_born_law_uses_the_evolving_wave]
    change gaussianReal (Real.sin later) 1 =
      (gaussianReal (Real.sin initial) 1).map (fun position => position + (Real.sin later - Real.sin initial))
    rw [gaussianReal_map_add_const]
    congr 1
    ring
  · change gaussianReal (Real.sin later + offset) 1 =
      (gaussianReal (Real.sin initial + offset) 1).map
        (fun position => position + (Real.sin later - Real.sin initial))
    rw [gaussianReal_map_add_const]
    congr 1
    ring

theorem the_wave_is_a_normalized_born_state (offset time : Real) :
    (model offset).NormalizedBornStateAt time := by
  refine ⟨the_wave_is_square_integrable time, ?_⟩
  rw [the_model_born_law_uses_the_evolving_wave]
  infer_instance

theorem actual_equilibrium_is_exactly_the_zero_density_offset (offset time : Real) :
    (model offset).QuantumEquilibriumAt time ↔ offset = 0 := by
  change gaussianReal (Real.sin time + offset) 1 = (model offset).bornLaw time ↔ offset = 0
  rw [the_model_born_law_uses_the_evolving_wave]
  constructor
  · intro same
    have means := congrArg (fun law : Measure Real => ∫ position, position ∂law) same
    simp only [integral_id_gaussianReal] at means
    linarith
  · intro zero
    simp [zero]

theorem the_actual_gaussian_law_assigns_positive_mass_to_intervals
    (time lower upper : Real) (ordered : lower < upper) :
    0 < gaussianReal (Real.sin time) 1 (Set.Icc lower upper) := by
  apply bot_lt_iff_ne_bot.mpr
  intro zero
  have volumeZero := gaussianReal_absolutelyContinuous' (Real.sin time) (v := 1)
    (by norm_num) zero
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at volumeZero
  linarith

theorem the_actual_born_law_has_a_nontrivial_configuration_event (offset time : Real) :
    (model offset).NontrivialBornEventAt time := by
  refine ⟨Set.Icc 0 1, measurableSet_Icc, ?_, ?_⟩ <;>
    rw [the_model_born_law_uses_the_evolving_wave]
  · exact the_actual_gaussian_law_assigns_positive_mass_to_intervals time 0 1 (by norm_num)
  · by_contra notSmall
    have whole : gaussianReal (Real.sin time) 1 (Set.Icc (0 : Real) 1) = 1 :=
      le_antisymm prob_le_one (le_of_not_gt notSmall)
    have complementZero : gaussianReal (Real.sin time) 1 (Set.Icc (0 : Real) 1)ᶜ = 0 := by
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ, whole, tsub_self]
    have outside : Set.Icc (2 : Real) 3 ⊆ (Set.Icc (0 : Real) 1)ᶜ := by
      intro position interval inside
      linarith [interval.1, inside.2]
    have zero := measure_mono_null outside complementZero
    have nonzero := the_actual_gaussian_law_assigns_positive_mass_to_intervals time 2 3 (by norm_num)
    exact (ne_of_gt nonzero) zero

theorem the_coherent_wave_and_its_ensemble_realize_nonvacuous_equivariance :
    (model 0).NonvacuousBornEquivarianceAt 0 (Real.pi / 2) := by
  exact (model 0).an_initially_normalized_nontrivial_born_law_has_nonvacuous_equivariance
    0 (Real.pi / 2) (ne_of_lt (half_pos Real.pi_pos))
    (the_wave_is_a_normalized_born_state 0 0)
    (the_actual_born_law_has_a_nontrivial_configuration_event 0 0)
    (the_wave_is_square_integrable (Real.pi / 2)).aestronglyMeasurable
    (both_actual_laws_follow_the_same_configuration_transport 0 0 (Real.pi / 2))
    ((actual_equilibrium_is_exactly_the_zero_density_offset 0 0).mpr rfl)

theorem actual_equivariance_does_not_make_the_born_distribution_stationary :
    (model 0).NonvacuousBornEquivarianceAt 0 (Real.pi / 2) ∧
      ¬(model 0).StationaryBornLawBetween 0 (Real.pi / 2) := by
  refine ⟨the_coherent_wave_and_its_ensemble_realize_nonvacuous_equivariance, ?_⟩
  intro stationary
  have same := congrArg (fun law : Measure Real => ∫ position, position ∂law) stationary
  simp [the_model_born_law_uses_the_evolving_wave, integral_id_gaussianReal] at same

theorem the_displaced_ensemble_never_acquires_exact_born_equilibrium (time : Real) :
    (model 1).CommonTransportAt 0 time ∧ ¬(model 1).QuantumEquilibriumAt time := by
  refine ⟨both_actual_laws_follow_the_same_configuration_transport 1 0 time, ?_⟩
  apply (model 1).injective_transport_cannot_create_exact_equilibrium_from_nonequilibrium 0 time
    (both_actual_laws_follow_the_same_configuration_transport 1 0 time)
    (the_actual_configuration_maps_are_measurable_embeddings 0 time)
  rw [actual_equilibrium_is_exactly_the_zero_density_offset]
  norm_num

theorem the_amplitude_has_its_actual_spatial_derivative (time position : Real) :
    HasDerivAt (amplitude time)
      (-(position - Real.sin time) / 2 * amplitude time position) position := by
  have exponent := (((hasDerivAt_id position).sub_const (Real.sin time)).pow 2).neg.div_const 4
  convert exponent.exp.const_mul (Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹)) using 1
  simp [amplitude]
  ring

theorem the_amplitude_has_its_actual_time_derivative (time position : Real) :
    HasDerivAt (fun later => amplitude later position)
      ((position - Real.sin time) * Real.cos time / 2 * amplitude time position) time := by
  have exponent := (((Real.hasDerivAt_sin time).const_sub position).pow 2).neg.div_const 4
  convert exponent.exp.const_mul (Real.sqrt ((Real.sqrt (2 * Real.pi))⁻¹)) using 1
  simp [amplitude]
  ring

def phaseTimeRate (time position : Real) : Real :=
  -Real.sin time * position / 2 - (Real.cos time ^ 2 - Real.sin time ^ 2) / 4 - 1 / 2

theorem the_phase_has_its_actual_spatial_derivative (time position : Real) :
    HasDerivAt (phase time) (Real.cos time / 2) position := by
  have first := ((hasDerivAt_id position).const_mul (Real.cos time)).div_const 2
  simpa only [id_eq, mul_one] using
    (first.sub_const (Real.sin time * Real.cos time / 4)).sub_const (time / 2)

theorem the_phase_has_its_actual_time_derivative (time position : Real) :
    HasDerivAt (fun later => phase later position) (phaseTimeRate time position) time := by
  have first := ((Real.hasDerivAt_cos time).mul_const position).div_const 2
  have second := ((Real.hasDerivAt_sin time).mul (Real.hasDerivAt_cos time)).div_const 4
  convert (first.sub second).sub ((hasDerivAt_id time).div_const 2) using 1
  simp [phaseTimeRate]
  ring

def spaceLogDerivative (time position : Real) : Complex :=
  ((-(position - Real.sin time) / 2 : Real) : Complex) +
    Complex.I * ((Real.cos time / 2 : Real) : Complex)

def timeLogDerivative (time position : Real) : Complex :=
  (((position - Real.sin time) * Real.cos time / 2 : Real) : Complex) +
    Complex.I * (phaseTimeRate time position : Complex)

theorem the_wave_has_its_actual_spatial_derivative (time position : Real) :
    HasDerivAt (wave time) (spaceLogDerivative time position * wave time position) position := by
  have phaseDerivative := ((the_phase_has_its_actual_spatial_derivative time position).ofReal_comp.const_mul
    Complex.I).cexp
  have result := (the_amplitude_has_its_actual_spatial_derivative time position).ofReal_comp.mul phaseDerivative
  convert result using 1
  simp [wave, phaseFactor, spaceLogDerivative, Complex.ofReal_mul]
  ring

theorem the_wave_has_its_actual_time_derivative (time position : Real) :
    HasDerivAt (fun later => wave later position)
      (timeLogDerivative time position * wave time position) time := by
  have phaseDerivative := ((the_phase_has_its_actual_time_derivative time position).ofReal_comp.const_mul
    Complex.I).cexp
  have result := (the_amplitude_has_its_actual_time_derivative time position).ofReal_comp.mul phaseDerivative
  convert result using 1
  simp [wave, phaseFactor, timeLogDerivative, Complex.ofReal_mul]
  ring

theorem the_spatial_log_derivative_has_its_actual_derivative (time position : Real) :
    HasDerivAt (spaceLogDerivative time) (-(1 : Complex) / 2) position := by
  have realDerivative := (((hasDerivAt_id position).sub_const (Real.sin time)).neg).div_const 2
  convert realDerivative.ofReal_comp.add_const
    (Complex.I * ((Real.cos time / 2 : Real) : Complex)) using 1
  norm_num

theorem the_wave_has_its_actual_second_spatial_derivative (time position : Real) :
    HasDerivAt (deriv (wave time))
      ((-(1 : Complex) / 2 + spaceLogDerivative time position ^ 2) * wave time position) position := by
  have actual : deriv (wave time) = fun point => spaceLogDerivative time point * wave time point :=
    funext (fun point => (the_wave_has_its_actual_spatial_derivative time point).deriv)
  rw [actual]
  have result := (the_spatial_log_derivative_has_its_actual_derivative time position).mul
    (the_wave_has_its_actual_spatial_derivative time position)
  convert result using 1
  ring

theorem the_actual_wave_satisfies_the_harmonic_schrodinger_equation (time position : Real) :
    (2 * Complex.I) * deriv (fun later => wave later position) time =
      -2 * deriv (deriv (wave time)) position +
        ((position ^ 2 / 2 : Real) : Complex) * wave time position := by
  rw [(the_wave_has_its_actual_time_derivative time position).deriv,
    (the_wave_has_its_actual_second_spatial_derivative time position).deriv]
  simp only [timeLogDerivative, spaceLogDerivative, phaseTimeRate,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem the_actual_wave_has_no_nodes (time position : Real) : wave time position ≠ 0 := by
  intro zero
  have positive := gaussianPDFReal_pos (Real.sin time) 1 position (by norm_num)
  rw [← the_actual_wave_born_density_is_gaussian, zero] at positive
  norm_num at positive

def guidanceVelocity (time position : Real) : Real :=
  2 * (deriv (wave time) position / wave time position).im

theorem the_actual_wave_guidance_is_the_configuration_velocity (time position : Real) :
    guidanceVelocity time position = Real.cos time := by
  rw [guidanceVelocity, (the_wave_has_its_actual_spatial_derivative time position).deriv,
    mul_div_cancel_right₀ _ (the_actual_wave_has_no_nodes time position)]
  simp only [spaceLogDerivative, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

theorem the_actual_configuration_trajectories_obey_the_same_wave_guidance
    (initial later position : Real) :
    HasDerivAt (fun time => evolve initial time position)
      (guidanceVelocity later (evolve initial later position)) later := by
  rw [the_actual_wave_guidance_is_the_configuration_velocity]
  exact the_actual_trajectories_have_the_common_velocity initial later position

def probabilityCurrent (time position : Real) : Real :=
  2 * (star (wave time position) * deriv (wave time) position).im

theorem the_actual_probability_current_is_born_density_times_guidance
    (time position : Real) :
    probabilityCurrent time position =
      Complex.normSq (wave time position) * guidanceVelocity time position := by
  rw [probabilityCurrent, (the_wave_has_its_actual_spatial_derivative time position).deriv,
    the_actual_wave_guidance_is_the_configuration_velocity]
  simp only [spaceLogDerivative, Complex.normSq_apply, Complex.mul_im, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem the_actual_born_density_has_its_time_derivative (time position : Real) :
    HasDerivAt (fun later => Complex.normSq (wave later position))
      ((position - Real.sin time) * Real.cos time * Complex.normSq (wave time position)) time := by
  have squared : (fun later => Complex.normSq (wave later position)) =
      (fun later => amplitude later position ^ 2) := by
    funext later
    rw [the_actual_wave_born_density_is_gaussian, the_squared_amplitude_is_the_actual_gaussian_density]
  rw [squared]
  convert (the_amplitude_has_its_actual_time_derivative time position).pow 2 using 1
  rw [the_actual_wave_born_density_is_gaussian,
    ← the_squared_amplitude_is_the_actual_gaussian_density]
  ring

theorem the_actual_born_density_has_its_spatial_derivative (time position : Real) :
    HasDerivAt (fun point => Complex.normSq (wave time point))
      (-(position - Real.sin time) * Complex.normSq (wave time position)) position := by
  have squared : (fun point => Complex.normSq (wave time point)) =
      (fun point => amplitude time point ^ 2) := by
    funext point
    rw [the_actual_wave_born_density_is_gaussian, the_squared_amplitude_is_the_actual_gaussian_density]
  rw [squared]
  convert (the_amplitude_has_its_actual_spatial_derivative time position).pow 2 using 1
  rw [the_actual_wave_born_density_is_gaussian,
    ← the_squared_amplitude_is_the_actual_gaussian_density]
  ring

theorem the_actual_wave_and_current_satisfy_the_continuity_equation (time position : Real) :
    deriv (fun later => Complex.normSq (wave later position)) time +
      deriv (probabilityCurrent time) position = 0 := by
  have current : probabilityCurrent time = fun point =>
      Complex.normSq (wave time point) * Real.cos time := by
    funext point
    rw [the_actual_probability_current_is_born_density_times_guidance,
      the_actual_wave_guidance_is_the_configuration_velocity]
  rw [(the_actual_born_density_has_its_time_derivative time position).deriv, current,
    ((the_actual_born_density_has_its_spatial_derivative time position).mul_const (Real.cos time)).deriv]
  ring

def OscillatorDynamicsAt : Prop :=
  (∀ time position, (2 * Complex.I) * deriv (fun later => wave later position) time =
    -2 * deriv (deriv (wave time)) position +
      ((position ^ 2 / 2 : Real) : Complex) * wave time position) ∧
  ∀ initial later position, HasDerivAt (fun time => evolve initial time position)
    (guidanceVelocity later (evolve initial later position)) later

theorem the_same_wave_and_flow_realize_the_oscillator_dynamics : OscillatorDynamicsAt :=
  ⟨the_actual_wave_satisfies_the_harmonic_schrodinger_equation,
    the_actual_configuration_trajectories_obey_the_same_wave_guidance⟩

def frozenEnsembleModel : GuidedDensityTransport.Model Real Real where
  coordinateMeasure := volume
  wave := wave
  ensemble := fun _ => gaussianReal 0 1
  evolve := evolve

theorem the_untransported_ensemble_has_a_normalized_initial_wave :
    frozenEnsembleModel.NormalizedBornStateAt 0 := by
  change MemLp (wave 0) 2 volume ∧
    IsProbabilityMeasure (GuidedDensityTransport.bornMeasure volume (wave 0))
  refine ⟨the_wave_is_square_integrable 0, ?_⟩
  rw [the_actual_born_measure_is_a_normalized_gaussian]
  infer_instance

theorem the_untransported_ensemble_has_initial_born_equilibrium :
    frozenEnsembleModel.QuantumEquilibriumAt 0 := by
  change gaussianReal 0 1 = GuidedDensityTransport.bornMeasure volume (wave 0)
  rw [the_actual_born_measure_is_a_normalized_gaussian, Real.sin_zero]

theorem the_untransported_ensemble_lacks_later_born_equilibrium :
    ¬frozenEnsembleModel.QuantumEquilibriumAt (Real.pi / 2) := by
  change ¬(gaussianReal 0 1 = GuidedDensityTransport.bornMeasure volume (wave (Real.pi / 2)))
  rw [the_actual_born_measure_is_a_normalized_gaussian, Real.sin_pi_div_two]
  intro same
  have means := congrArg (fun law : Measure Real => ∫ position, position ∂law) same
  simp only [integral_id_gaussianReal] at means
  exact zero_ne_one means

theorem initial_born_agreement_does_not_preserve_an_untransported_ensemble :
    frozenEnsembleModel.NormalizedBornStateAt 0 ∧
      frozenEnsembleModel.QuantumEquilibriumAt 0 ∧
        ¬frozenEnsembleModel.QuantumEquilibriumAt (Real.pi / 2) :=
  ⟨the_untransported_ensemble_has_a_normalized_initial_wave,
    the_untransported_ensemble_has_initial_born_equilibrium,
    the_untransported_ensemble_lacks_later_born_equilibrium⟩

theorem the_frozen_ensemble_fails_the_required_common_transport :
    ¬frozenEnsembleModel.CommonTransportAt 0 (Real.pi / 2) := by
  intro transport
  have initial := initial_born_agreement_does_not_preserve_an_untransported_ensemble
  exact initial.2.2 (frozenEnsembleModel.common_configuration_transport_preserves_quantum_equilibrium
    0 (Real.pi / 2) transport initial.2.1)

def conjugateWave (time position : Real) : Complex := star (wave time position)

theorem conjugating_the_actual_wave_preserves_its_instantaneous_born_law (time : Real) :
    GuidedDensityTransport.bornMeasure volume (conjugateWave time) = (model 0).bornLaw time := by
  apply GuidedDensityTransport.pointwise_born_density_agreement_gives_the_same_measure
  intro position
  simp [conjugateWave, model, Complex.normSq_eq_norm_sq]

theorem conjugating_the_actual_wave_reverses_its_instantaneous_guidance (time position : Real) :
    2 * (deriv (conjugateWave time) position / conjugateWave time position).im =
      -guidanceVelocity time position := by
  have conjugateDerivative := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    position (the_wave_has_its_actual_spatial_derivative time position)
  rw [show deriv (conjugateWave time) position =
    star (spaceLogDerivative time position * wave time position) from conjugateDerivative.deriv]
  rw [conjugateWave, star_mul, mul_div_cancel_left₀ _ (star_ne_zero.mpr
    (the_actual_wave_has_no_nodes time position)), the_actual_wave_guidance_is_the_configuration_velocity]
  simp only [Complex.star_def, Complex.conj_im, spaceLogDerivative, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

theorem the_same_instantaneous_born_law_does_not_determine_guidance :
    (model 0).NormalizedBornStateAt 0 ∧
      GuidedDensityTransport.bornMeasure volume (conjugateWave 0) = (model 0).bornLaw 0 ∧
        guidanceVelocity 0 0 ≠
          2 * (deriv (conjugateWave 0) 0 / conjugateWave 0 0).im := by
  refine ⟨the_wave_is_a_normalized_born_state 0 0,
    conjugating_the_actual_wave_preserves_its_instantaneous_born_law 0, ?_⟩
  rw [conjugating_the_actual_wave_reverses_its_instantaneous_guidance,
    the_actual_wave_guidance_is_the_configuration_velocity]
  norm_num

def coarseRecord : Real → Real := Int.fract

theorem the_displaced_and_born_ensembles_have_the_same_modular_position_law (time : Real) :
    ((model 1).ensemble time).map coarseRecord = ((model 1).bornLaw time).map coarseRecord := by
  change (gaussianReal (Real.sin time + 1) 1).map Int.fract =
    ((model 1).bornLaw time).map Int.fract
  have translateMeasurable : Measurable (fun position : Real => position + 1) := by fun_prop
  rw [the_model_born_law_uses_the_evolving_wave, ← gaussianReal_map_add_const,
    Measure.map_map measurable_fract translateMeasurable]
  congr 1
  funext position
  exact Int.fract_add_one position

theorem the_modular_position_record_has_a_genuinely_random_event (time : Real) :
    ∃ event : Set Real, MeasurableSet event ∧
      0 < ((model 1).bornLaw time).map coarseRecord event ∧
        ((model 1).bornLaw time).map coarseRecord event < 1 := by
  let law := ((model 1).bornLaw time).map coarseRecord
  have recordMeasurable : Measurable coarseRecord := measurable_fract
  letI : IsProbabilityMeasure law := by
    haveI := (the_wave_is_a_normalized_born_state 1 time).2
    exact Measure.isProbabilityMeasure_map measurable_fract.aemeasurable
  have intervalIn (lower upper : Real) (nonnegative : 0 ≤ lower) (belowOne : upper < 1) :
      Set.Icc lower upper ⊆ coarseRecord ⁻¹' Set.Icc lower upper := by
    intro position interval
    change Int.fract position ∈ Set.Icc lower upper
    rw [Int.fract_eq_self.mpr ⟨le_trans nonnegative interval.1, lt_of_le_of_lt interval.2 belowOne⟩]
    exact interval
  have positive (lower upper : Real) (nonnegative : 0 ≤ lower)
      (ordered : lower < upper) (belowOne : upper < 1) : 0 < law (Set.Icc lower upper) := by
    change 0 < ((model 1).bornLaw time).map coarseRecord (Set.Icc lower upper)
    rw [Measure.map_apply recordMeasurable measurableSet_Icc,
      the_model_born_law_uses_the_evolving_wave]
    exact lt_of_lt_of_le (the_actual_gaussian_law_assigns_positive_mass_to_intervals
      time lower upper ordered) (measure_mono (intervalIn lower upper nonnegative belowOne))
  refine ⟨Set.Icc (0 : Real) (1 / 4), measurableSet_Icc,
    positive 0 (1 / 4) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  change law (Set.Icc (0 : Real) (1 / 4)) < 1
  by_contra notSmall
  have full : law (Set.Icc (0 : Real) (1 / 4)) = 1 :=
    le_antisymm prob_le_one (le_of_not_gt notSmall)
  have complementZero : law (Set.Icc (0 : Real) (1 / 4))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ, full, tsub_self]
  have outside : Set.Icc (1 / 2 : Real) (3 / 4) ⊆ (Set.Icc (0 : Real) (1 / 4))ᶜ := by
    intro position interval inside
    linarith [interval.1, inside.2]
  exact (ne_of_gt (positive (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)))
    (measure_mono_null outside complementZero)

theorem nontrivial_record_agreement_does_not_supply_full_born_equilibrium (time : Real) :
    (model 1).CommonTransportAt 0 time ∧
      ((model 1).ensemble time).map coarseRecord = ((model 1).bornLaw time).map coarseRecord ∧
        (∃ event : Set Real, MeasurableSet event ∧
          0 < ((model 1).bornLaw time).map coarseRecord event ∧
            ((model 1).bornLaw time).map coarseRecord event < 1) ∧
          ¬(model 1).QuantumEquilibriumAt time :=
  ⟨both_actual_laws_follow_the_same_configuration_transport 1 0 time,
    the_displaced_and_born_ensembles_have_the_same_modular_position_law time,
    the_modular_position_record_has_a_genuinely_random_event time,
    (the_displaced_ensemble_never_acquires_exact_born_equilibrium time).2⟩

end
end GuidedGaussianOscillator

/-- The paper's current-identity and continuity-equation route. -/
inductive DGZGuidedDensityEquivarianceDerivation where
  | guidanceCurrentIdentityAndContinuityEquations
deriving DecidableEq, Repr

/--
Paper-local physical vocabulary. All unresolved mathematics and physical
interpretation occur as predicates, never as proof fields.
-/
structure QuantumEquilibriumFramework (T : QuantumEquilibriumTypes) where
  universalWave : T.Wave
  subsystemWave : T.Wave
  initialTime : T.Time
  laterTime : T.Time
  universalConfiguration : T.Configuration
  subsystemConfiguration : T.Configuration
  environmentConfiguration : T.Environment
  selectedSystem : T.System
  selectedEnsemble : T.Ensemble
  selectedExperiment : T.Experiment
  selectedOutcome : T.Outcome
  selectedRecord : T.Record
  nonrelativisticRegime : T.Regime
  thermodynamicRegime : T.Regime

  guidanceCurrentFormulaReadout : GuidanceCurrentFormulaReadout
  conditionalWaveFormulaReadout : ConditionalWaveFormulaReadout
  empiricalAgreement : EmpiricalAgreementData T.Configuration T.Environment
  timeAgreement : TimeAgreementData T.Configuration T.Environment T.Time
  timeWaveAt : T.Time -> T.Environment -> T.Wave
  planckConstantValue : Real
  particleMassValueAt : T.Configuration → Real
  waveAmplitudeValueAt : T.Wave → T.Configuration → T.Time → Complex
  waveGradientValueAt : T.Wave → T.Configuration → T.Time → Complex
  guidanceVelocityValueAt : T.Wave → T.Configuration → T.Time → Real
  densityValueAt : T.Density → T.Configuration → Real
  schrodingerCurrentValueAt : T.Wave → T.Configuration → T.Time → Real
  universalBipartiteAmplitudeValueAt : T.Wave → Fin 2 → Fin 2 → Complex
  subsystemAmplitudeValueAt : T.Wave → Fin 2 → Complex
  environmentSelectionValueAt : T.Environment → Fin 2
  subsystemSelectionValueAt : T.Configuration → Fin 2
  conditionalProbabilityValueAt : T.Wave → T.Environment → Fin 2 → Real

  waveDensityAt : T.Wave → T.Time → T.Density
  ensembleDensityAt : T.Ensemble → T.Time → T.Density
  configurationMeasure : MeasureTheory.Measure T.Configuration
  guidedConfigurationMap : T.Wave → T.Time → T.Time → T.Configuration → T.Configuration
  conditionalWaveOf :
    T.Wave → T.Environment → T.Wave

  schrodingerEvolutionAt : T.Wave → T.Regime → Prop
  particlesHaveActualConfigurationAt :
    T.Configuration → T.Time → T.Regime → Prop
  configurationCompletesWaveDescription :
    T.Wave → T.Configuration → T.Regime → Prop
  homogeneityTimeReversalAndGalileanRequirements :
    T.Wave → T.Regime → Prop
  guidanceLawSelectedBySymmetry :
    T.Wave → T.Configuration → T.Regime → Prop
  firstOrderWaveAndGuidanceDetermineHistory :
    T.Wave → T.Configuration → T.Regime → Prop

  ensembleDensityObeysGuidanceContinuityAt :
    T.Wave → T.Ensemble → T.Time → T.Time → T.Regime → Prop
  waveDensityObeysSchrodingerCurrentContinuityAt :
    T.Wave → T.Time → T.Time → T.Regime → Prop
  quantumCurrentEqualsWaveDensityTimesGuidanceAt :
    T.Wave → T.Time → T.Time → T.Regime → Prop
  waveDensityObeysGuidanceContinuityAt :
    T.Wave → T.Time → T.Time → T.Regime → Prop
  commonGuidedContinuityEvolutionAt :
    T.Wave → T.Ensemble → T.Time → T.Time → T.Regime → Prop
  arbitraryNonequilibriumRelaxesToWaveDensity :
    T.Ensemble → T.Regime → Prop

  subsystemEnvironmentSplitAt :
    T.Configuration → T.Configuration → T.Environment → T.Time → Prop
  universalWaveBranchDecompositionAt :
    T.Wave → T.Wave → T.Environment → T.Time → Prop
  actualEnvironmentSelectsBranchAt :
    T.Environment → T.Wave → T.Time → Prop
  selectedBranchMacroscopicallyDisjointAt :
    T.Wave → T.Environment → T.Time → Prop
  subsystemHasEffectiveWaveAt :
    T.System → T.Wave → T.Time → Prop
  conditionalWaveIdentityAt :
    T.Wave → T.Environment → T.Wave → T.Time → Prop
  conditionalWaveGuidesSubsystemAt :
    T.Wave → T.Configuration → T.Time → Prop
  conditionalWaveObeysAutonomousSchrodingerAt :
    T.Wave → T.Time → Prop

  universalQuantumEquilibriumMeasureAt :
    T.Wave → T.Ensemble → T.Time → Prop
  subsystemConditionalProbabilityFormulaAt :
    T.Configuration → T.Environment → T.Wave → T.Density → T.Time → Prop
  subsystemAndEnvironmentConditionallyIndependentGivenWaveAt :
    T.Configuration → T.Environment → T.Wave → T.Time → Prop

  simultaneousSubsystemsHaveProductEffectiveWaveAt :
    T.Ensemble → T.Wave → T.Time → Prop
  ensembleOfUniversesSuppliesSingleWorldFrequencies :
    T.Ensemble → Prop

  randomSystemSelectionRecordedInEnvironment :
    T.Experiment → T.Environment → Prop
  randomSystemConditionalProbabilityFormulaAt :
    T.Experiment → T.Wave → T.Density → Prop
  selectedWaveIsNonrandomForExperiment :
    T.Experiment → T.Wave → Prop
  priorOutcomesRecordedBeforeLaterSelection :
    T.Experiment → T.Record → Prop
  selectedOutcomesIndependent :
    T.Experiment → Prop
  selectedOutcomeHasQuantumDistribution :
    T.Experiment → T.Outcome → Prop

  informationAboutSystemGroundedInEnvironment :
    T.System → T.Environment → Prop
  environmentInformationImprovesOnWaveDensityAt :
    T.Environment → T.Wave → T.Time → Prop
  absoluteUncertaintyAt :
    T.System → T.Wave → T.Time → Prop
  actualConfigurationDoesNotExist :
    T.System → T.Time → Prop

  quantumEquilibriumUsedAsTypicalityMeasure :
    T.Ensemble → Prop
  convergenceOrErgodicityRequiredForQuantumEquilibrium :
    T.Ensemble → Prop
  thermodynamicEquilibriumIsDistinctFromQuantumEquilibrium :
    T.Regime → T.Regime → Prop
  globalThermodynamicNonequilibriumPermitsRecords :
    T.Regime → Prop
  spinAndIndistinguishabilityExplicitlyAnalyzed : T.Regime → Prop
  relativisticGeneralizationSupplied : T.Regime → Prop

namespace QuantumEquilibriumFramework

variable {T : QuantumEquilibriumTypes}

/-- The selected source coordinate obeys the actual complex guiding law. -/
def GuidanceSourceFormulaAt
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.guidanceCurrentFormulaReadout.GuidanceSourceAt /\
    framework.guidanceCurrentFormulaReadout.planckConstantValue =
        framework.planckConstantValue /\
      framework.guidanceCurrentFormulaReadout.particleMassValue =
          framework.particleMassValueAt framework.universalConfiguration /\
        framework.guidanceCurrentFormulaReadout.waveAmplitudeValue =
            framework.waveAmplitudeValueAt framework.universalWave
              framework.universalConfiguration framework.initialTime /\
          framework.guidanceCurrentFormulaReadout.waveGradientValue =
              framework.waveGradientValueAt framework.universalWave
                framework.universalConfiguration framework.initialTime /\
            framework.guidanceCurrentFormulaReadout.guidanceVelocityValue =
              framework.guidanceVelocityValueAt framework.universalWave
                framework.universalConfiguration framework.initialTime

/-- The actual source density and both printed current formulas. -/
def CurrentSourceFormulaAt
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.guidanceCurrentFormulaReadout.CurrentSourceAt /\
    framework.guidanceCurrentFormulaReadout.bornDensityValue =
        framework.densityValueAt
          (framework.waveDensityAt framework.universalWave framework.initialTime)
          framework.universalConfiguration /\
      framework.guidanceCurrentFormulaReadout.schrodingerCurrentValue =
        framework.schrodingerCurrentValueAt framework.universalWave
          framework.universalConfiguration framework.initialTime

/-- Effective branch and conditional wave are tied to the actual environment. -/
def ConditionalWaveSourceFormulaAt
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.conditionalWaveFormulaReadout.SubsystemSourceAt /\
    framework.conditionalWaveFormulaReadout.actualEnvironmentValue =
        framework.environmentSelectionValueAt framework.environmentConfiguration /\
      framework.conditionalWaveFormulaReadout.actualSubsystemValue =
          framework.subsystemSelectionValueAt framework.subsystemConfiguration /\
        (∀ subsystem environment,
          framework.conditionalWaveFormulaReadout.universalAmplitudeValueAt
              subsystem environment =
            framework.universalBipartiteAmplitudeValueAt framework.universalWave
              subsystem environment) /\
          ∀ subsystem,
            framework.conditionalWaveFormulaReadout.conditionalAmplitudeValueAt
                subsystem =
              framework.subsystemAmplitudeValueAt framework.subsystemWave subsystem

/-- Conditional predictions are normalized squared amplitudes, not chances. -/
def ConditionalProbabilitySourceFormulaAt
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.conditionalWaveFormulaReadout.SourceFormulaAt /\
    ∀ subsystem,
      framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt
          subsystem =
        framework.conditionalProbabilityValueAt framework.subsystemWave
          framework.environmentConfiguration subsystem

def GuidedDynamicsSetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.schrodingerEvolutionAt
      framework.universalWave framework.nonrelativisticRegime ∧
    framework.particlesHaveActualConfigurationAt
      framework.universalConfiguration framework.initialTime
        framework.nonrelativisticRegime ∧
      framework.configurationCompletesWaveDescription
        framework.universalWave framework.universalConfiguration
          framework.nonrelativisticRegime ∧
        framework.homogeneityTimeReversalAndGalileanRequirements
          framework.universalWave framework.nonrelativisticRegime

/--
Section 3: symmetry selects the guidance law, while the two first-order
evolution equations determine the complete history from initial data.
-/
def GuidanceLawCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.GuidedDynamicsSetup →
    framework.guidanceLawSelectedBySymmetry
        framework.universalWave framework.universalConfiguration
          framework.nonrelativisticRegime ∧
      framework.firstOrderWaveAndGuidanceDetermineHistory
        framework.universalWave framework.universalConfiguration
          framework.nonrelativisticRegime /\
        framework.GuidanceSourceFormulaAt

def GuidedDynamicsResult
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.schrodingerEvolutionAt
      framework.universalWave framework.nonrelativisticRegime ∧
    framework.particlesHaveActualConfigurationAt
      framework.universalConfiguration framework.initialTime
        framework.nonrelativisticRegime ∧
      framework.guidanceLawSelectedBySymmetry
        framework.universalWave framework.universalConfiguration
          framework.nonrelativisticRegime ∧
        framework.firstOrderWaveAndGuidanceDetermineHistory
          framework.universalWave framework.universalConfiguration
            framework.nonrelativisticRegime /\
          framework.GuidanceSourceFormulaAt

theorem schrodinger_evolution_actual_configuration_and_symmetry_yield_guided_dynamics
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.GuidedDynamicsSetup)
    (calculation : framework.GuidanceLawCalculation) :
    framework.GuidedDynamicsResult := by
  have result := calculation setup
  exact ⟨setup.1, setup.2.1, result.1, result.2.1, result.2.2⟩

theorem guided_result_retains_actual_bohmian_velocity
    (framework : QuantumEquilibriumFramework T)
    (result : framework.GuidedDynamicsResult) :
    framework.GuidanceSourceFormulaAt :=
  result.2.2.2.2

noncomputable def actualDensityLawAt (framework : QuantumEquilibriumFramework T)
    (density : T.Density) : MeasureTheory.Measure T.Configuration :=
  framework.configurationMeasure.withDensity (fun configuration =>
    ENNReal.ofReal (framework.densityValueAt density configuration))

noncomputable def actualBornLawAt (framework : QuantumEquilibriumFramework T)
    (wave : T.Wave) (time : T.Time) : MeasureTheory.Measure T.Configuration :=
  GuidedDensityTransport.bornMeasure framework.configurationMeasure
    (fun configuration => framework.waveAmplitudeValueAt wave configuration time)

noncomputable def actualEnsembleLawAt (framework : QuantumEquilibriumFramework T)
    (ensemble : T.Ensemble) (time : T.Time) : MeasureTheory.Measure T.Configuration :=
  framework.actualDensityLawAt (framework.ensembleDensityAt ensemble time)

noncomputable def actualTransportModel (framework : QuantumEquilibriumFramework T) :
    GuidedDensityTransport.Model T.Time T.Configuration where
  coordinateMeasure := framework.configurationMeasure
  wave := fun time configuration => framework.waveAmplitudeValueAt framework.universalWave configuration time
  ensemble := framework.actualEnsembleLawAt framework.selectedEnsemble
  evolve := framework.guidedConfigurationMap framework.universalWave

def ActualDensityRealizationAt (framework : QuantumEquilibriumFramework T) (time : T.Time) : Prop :=
  (∀ configuration, 0 ≤ framework.densityValueAt
    (framework.ensembleDensityAt framework.selectedEnsemble time) configuration) ∧
    AEMeasurable (fun configuration => framework.densityValueAt
      (framework.ensembleDensityAt framework.selectedEnsemble time) configuration)
      framework.configurationMeasure ∧
    ∀ configuration, framework.densityValueAt
      (framework.waveDensityAt framework.universalWave time) configuration =
        Complex.normSq (framework.waveAmplitudeValueAt framework.universalWave configuration time)

def ActualEquivarianceInputs (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.initialTime ≠ framework.laterTime ∧
    framework.actualTransportModel.NormalizedBornStateAt framework.initialTime ∧
    framework.actualTransportModel.NontrivialBornEventAt framework.initialTime ∧
    framework.actualTransportModel.CommonTransportAt framework.initialTime framework.laterTime ∧
    MeasureTheory.AEStronglyMeasurable
      (framework.actualTransportModel.wave framework.laterTime) framework.configurationMeasure ∧
    framework.ActualDensityRealizationAt framework.initialTime ∧
    framework.ActualDensityRealizationAt framework.laterTime

def InitialQuantumEquilibriumDensitySetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.actualEnsembleLawAt
      framework.selectedEnsemble framework.initialTime =
    framework.actualBornLawAt
      framework.universalWave framework.initialTime

/-- Equation (3.15): guidance transports an ensemble by its continuity law. -/
def EnsembleGuidanceContinuityCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.GuidedDynamicsResult →
    framework.ensembleDensityObeysGuidanceContinuityAt
      framework.universalWave framework.selectedEnsemble
        framework.initialTime framework.laterTime
          framework.nonrelativisticRegime

/-- Schroedinger continuity together with equation (3.17), `J = |psi|^2 v`. -/
def WaveCurrentContinuityCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.schrodingerEvolutionAt
      framework.universalWave framework.nonrelativisticRegime →
    framework.waveDensityObeysSchrodingerCurrentContinuityAt
        framework.universalWave framework.initialTime framework.laterTime
          framework.nonrelativisticRegime ∧
      framework.quantumCurrentEqualsWaveDensityTimesGuidanceAt
        framework.universalWave framework.initialTime framework.laterTime
          framework.nonrelativisticRegime /\
        framework.CurrentSourceFormulaAt /\
          framework.guidanceCurrentFormulaReadout.WaveCurrentContinuityFormulaAt

/-- Substitution of equation (3.17) converts current continuity to guidance continuity. -/
def CurrentVelocitySubstitutionCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.waveDensityObeysSchrodingerCurrentContinuityAt
      framework.universalWave framework.initialTime framework.laterTime
        framework.nonrelativisticRegime →
    framework.quantumCurrentEqualsWaveDensityTimesGuidanceAt
        framework.universalWave framework.initialTime framework.laterTime
          framework.nonrelativisticRegime →
      framework.waveDensityObeysGuidanceContinuityAt
        framework.universalWave framework.initialTime framework.laterTime
          framework.nonrelativisticRegime /\
        framework.guidanceCurrentFormulaReadout.CurrentFluxSubstitutionFormulaAt

/-- The ensemble and wave density now obey the same selected guidance flow. -/
def CommonGuidedContinuityCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.ensembleDensityObeysGuidanceContinuityAt
      framework.universalWave framework.selectedEnsemble
        framework.initialTime framework.laterTime
          framework.nonrelativisticRegime →
    framework.waveDensityObeysGuidanceContinuityAt
        framework.universalWave framework.initialTime framework.laterTime
          framework.nonrelativisticRegime →
      framework.commonGuidedContinuityEvolutionAt
        framework.universalWave framework.selectedEnsemble
          framework.initialTime framework.laterTime
            framework.nonrelativisticRegime

def EquivarianceSetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.actualEnsembleLawAt
      framework.selectedEnsemble framework.initialTime =
      framework.actualBornLawAt
        framework.universalWave framework.initialTime ∧
    framework.commonGuidedContinuityEvolutionAt
      framework.universalWave framework.selectedEnsemble
        framework.initialTime framework.laterTime
          framework.nonrelativisticRegime

def EquivarianceCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.EquivarianceSetup →
    framework.ActualEquivarianceInputs

theorem the_actual_guided_ensemble_realizes_nonvacuous_born_equivariance
    (framework : QuantumEquilibriumFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.actualTransportModel.NonvacuousBornEquivarianceAt
      framework.initialTime framework.laterTime := by
  obtain ⟨distinct, normalized, nontrivial, transport, laterMeasurable, _initialReadout, _laterReadout⟩ :=
    calculation setup
  exact framework.actualTransportModel
    |>.an_initially_normalized_nontrivial_born_law_has_nonvacuous_equivariance
      framework.initialTime framework.laterTime distinct normalized nontrivial laterMeasurable transport setup.1

theorem actual_configuration_transport_derives_later_density_agreement
    (framework : QuantumEquilibriumFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.actualEnsembleLawAt framework.selectedEnsemble framework.laterTime =
      framework.actualBornLawAt framework.universalWave framework.laterTime :=
  (framework.the_actual_guided_ensemble_realizes_nonvacuous_born_equivariance
    setup calculation).2.2.2.2.2.1

theorem a_realized_source_density_defines_the_actual_born_measure
    (framework : QuantumEquilibriumFramework T) (time : T.Time)
    (realization : framework.ActualDensityRealizationAt time) :
    framework.actualDensityLawAt (framework.waveDensityAt framework.universalWave time) =
      framework.actualBornLawAt framework.universalWave time := by
  unfold actualDensityLawAt actualBornLawAt GuidedDensityTransport.bornMeasure
  congr 1
  funext configuration
  rw [realization.2.2 configuration]

theorem actual_equivariance_retains_the_source_density_calibration
    (framework : QuantumEquilibriumFramework T) (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.ActualDensityRealizationAt framework.initialTime ∧
      framework.ActualDensityRealizationAt framework.laterTime ∧
        framework.actualEnsembleLawAt framework.selectedEnsemble framework.laterTime =
          framework.actualDensityLawAt (framework.waveDensityAt framework.universalWave framework.laterTime) := by
  obtain ⟨_, _, _, _, _, initial, later⟩ := calculation setup
  refine ⟨initial, later, ?_⟩
  rw [framework.a_realized_source_density_defines_the_actual_born_measure framework.laterTime later]
  exact framework.actual_configuration_transport_derives_later_density_agreement setup calculation

/--
Section 3 does not obtain the common-flow setup from guided dynamics alone.
It also uses initial density agreement, both continuity calculations, the
current-velocity substitution, and the common-flow calculation.
-/
theorem guided_dynamics_and_continuity_calculations_yield_equivariance_setup
    (framework : QuantumEquilibriumFramework T)
    (guided : framework.GuidedDynamicsResult)
    (initialAgreement : framework.InitialQuantumEquilibriumDensitySetup)
    (ensembleCalculation : framework.EnsembleGuidanceContinuityCalculation)
    (waveCalculation : framework.WaveCurrentContinuityCalculation)
    (substitutionCalculation : framework.CurrentVelocitySubstitutionCalculation)
    (commonCalculation : framework.CommonGuidedContinuityCalculation) :
    framework.EquivarianceSetup := by
  have ensembleContinuity := ensembleCalculation guided
  have waveInputs := waveCalculation guided.1
  have waveGuidanceContinuity :=
    substitutionCalculation waveInputs.1 waveInputs.2.1
  have commonFlow :=
    commonCalculation ensembleContinuity waveGuidanceContinuity.1
  exact ⟨initialAgreement, commonFlow⟩

/--
Raw section 3 derivation. It retains the current identity and both continuity
equations without assuming an assembled setup or shared endpoint.
-/
def dgzGuidedDensityEquivarianceDerivationObtains
    (framework : QuantumEquilibriumFramework T) :
    DGZGuidedDensityEquivarianceDerivation → Prop
  | .guidanceCurrentIdentityAndContinuityEquations =>
      framework.GuidedDynamicsSetup ∧
        framework.GuidanceLawCalculation ∧
          framework.InitialQuantumEquilibriumDensitySetup ∧
            framework.EnsembleGuidanceContinuityCalculation ∧
              framework.WaveCurrentContinuityCalculation ∧
                framework.CurrentVelocitySubstitutionCalculation ∧
                  framework.CommonGuidedContinuityCalculation ∧
                    framework.EquivarianceCalculation

theorem source_derivation_retains_printed_guidance_current_and_continuity
    (framework : QuantumEquilibriumFramework T)
    (source : framework.dgzGuidedDensityEquivarianceDerivationObtains
      .guidanceCurrentIdentityAndContinuityEquations) :
    framework.GuidanceSourceFormulaAt /\
      framework.CurrentSourceFormulaAt /\
        framework.guidanceCurrentFormulaReadout.WaveCurrentContinuityFormulaAt /\
          framework.guidanceCurrentFormulaReadout.CurrentFluxSubstitutionFormulaAt := by
  rcases source with
    ⟨dynamicsSetup, guidanceCalculation, _initialAgreement,
      _ensembleCalculation, waveCalculation, substitutionCalculation,
      _commonCalculation, _equivarianceCalculation⟩
  have dynamics :=
    framework
      |>.schrodinger_evolution_actual_configuration_and_symmetry_yield_guided_dynamics
        dynamicsSetup guidanceCalculation
  have current := waveCalculation dynamics.1
  have substitution := substitutionCalculation current.1 current.2.1
  exact ⟨dynamics.2.2.2.2, current.2.2.1, current.2.2.2,
    substitution.2⟩

theorem source_derivation_yields_actual_born_guidance_current_identity
    (framework : QuantumEquilibriumFramework T)
    (source : framework.dgzGuidedDensityEquivarianceDerivationObtains
      .guidanceCurrentIdentityAndContinuityEquations) :
    framework.guidanceCurrentFormulaReadout.schrodingerCurrentValue =
      framework.guidanceCurrentFormulaReadout.bornDensityValue *
        framework.guidanceCurrentFormulaReadout.guidanceVelocityValue := by
  have retained :=
    framework.source_derivation_retains_printed_guidance_current_and_continuity
      source
  exact framework.guidanceCurrentFormulaReadout
    |>.born_density_and_guidance_give_printed_current_identity
      retained.1.1 retained.2.1.1

theorem source_derivation_yields_actual_wave_guidance_continuity
    (framework : QuantumEquilibriumFramework T)
    (source : framework.dgzGuidedDensityEquivarianceDerivationObtains
      .guidanceCurrentIdentityAndContinuityEquations) :
    framework.guidanceCurrentFormulaReadout.waveDensityTimeDerivativeValue +
      framework.guidanceCurrentFormulaReadout.waveGuidanceFluxDivergenceValue =
        0 := by
  have retained :=
    framework.source_derivation_retains_printed_guidance_current_and_continuity
      source
  exact framework.guidanceCurrentFormulaReadout
    |>.current_substitution_gives_wave_guidance_continuity
      retained.2.2.1 retained.2.2.2

theorem dgz_source_inputs_establish_equivariance_setup_and_calculation
    (framework : QuantumEquilibriumFramework T)
    (source : framework.dgzGuidedDensityEquivarianceDerivationObtains
      .guidanceCurrentIdentityAndContinuityEquations) :
    framework.EquivarianceSetup ∧ framework.EquivarianceCalculation := by
  rcases source with
    ⟨dynamicsSetup, guidanceCalculation, initialAgreement,
      ensembleCalculation, waveCalculation, substitutionCalculation,
      commonCalculation, equivarianceCalculation⟩
  have dynamics :=
    framework
      |>.schrodinger_evolution_actual_configuration_and_symmetry_yield_guided_dynamics
        dynamicsSetup guidanceCalculation
  have setup :=
    framework
      |>.guided_dynamics_and_continuity_calculations_yield_equivariance_setup
        dynamics initialAgreement ensembleCalculation waveCalculation
          substitutionCalculation commonCalculation
  exact ⟨setup, equivarianceCalculation⟩

noncomputable def toGuidedDensityEquivarianceContext
    (framework : QuantumEquilibriumFramework T) :
    GuidedDensityEquivarianceContext
      T.Wave T.Ensemble (MeasureTheory.Measure T.Configuration) T.Time T.Regime where
  selectedWave := framework.universalWave
  selectedEnsemble := framework.selectedEnsemble
  selectedInitialTime := framework.initialTime
  selectedLaterTime := framework.laterTime
  selectedRegime := framework.nonrelativisticRegime
  waveDensityAt := framework.actualBornLawAt
  ensembleDensityAt := framework.actualEnsembleLawAt
  commonGuidedContinuityEvolutionAt :=
    fun wave ensemble initialTime laterTime regime =>
      wave = framework.universalWave ∧
        ensemble = framework.selectedEnsemble ∧
          initialTime = framework.initialTime ∧
            laterTime = framework.laterTime ∧
              regime = framework.nonrelativisticRegime ∧
                framework.commonGuidedContinuityEvolutionAt
                  wave ensemble initialTime laterTime regime

structure QuantumEquilibriumWorld
    (T : QuantumEquilibriumTypes) where
  wave : T.Wave
  ensemble : T.Ensemble
  initialTime : T.Time
  laterTime : T.Time
  regime : T.Regime

noncomputable def sharedGuidedDensityEquivarianceModel
    (framework : QuantumEquilibriumFramework T) :
    GuidedDensityEquivarianceModel
      T.Wave T.Ensemble (MeasureTheory.Measure T.Configuration) T.Time T.Regime :=
  framework.toGuidedDensityEquivarianceContext.selectedModel

theorem guided_density_equivariance_model_retains_paper_semantics
    (framework : QuantumEquilibriumFramework T) :
    framework.toGuidedDensityEquivarianceContext
      |>.SelectedGuidedDensityEquivarianceSemanticsAt
        framework.sharedGuidedDensityEquivarianceModel :=
  rfl

def toGuidedDensityEquivarianceInterpretation
    (framework : QuantumEquilibriumFramework T) :
    GuidedDensityEquivarianceInterpretation
      (QuantumEquilibriumFramework T)
      (QuantumEquilibriumWorld T)
      T.Wave T.Ensemble (MeasureTheory.Measure T.Configuration) T.Time T.Regime where
  theoryUsesGuidedDensityModel := fun theory model =>
    theory = framework ∧
      model = framework.sharedGuidedDensityEquivarianceModel ∧
        (framework.toGuidedDensityEquivarianceContext
          |>.SelectedGuidedDensityEquivarianceSemanticsAt model)
  guidedDensityModelRepresentsWorld := fun model world =>
    model = framework.sharedGuidedDensityEquivarianceModel ∧
      world.wave = framework.universalWave ∧
        world.ensemble = framework.selectedEnsemble ∧
          world.initialTime = framework.initialTime ∧
            world.laterTime = framework.laterTime ∧
              world.regime = framework.nonrelativisticRegime ∧
                (framework.toGuidedDensityEquivarianceContext
                  |>.SelectedGuidedDensityEquivarianceSemanticsAt model)
  theoryClaim := fun _theory model claim =>
    framework.toGuidedDensityEquivarianceContext.ClaimHoldsAt model claim
  physicalClaim := fun _world model claim =>
    framework.toGuidedDensityEquivarianceContext.ClaimHoldsAt model claim

theorem paper_equivariance_setup_realizes_shared_setup
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EquivarianceSetup) :
    framework.toGuidedDensityEquivarianceContext
      |>.GuidedDensityEquivarianceSetupAt
        framework.sharedGuidedDensityEquivarianceModel :=
  ⟨framework.guided_density_equivariance_model_retains_paper_semantics,
    setup.1, rfl, rfl, rfl, rfl, rfl, setup.2⟩

theorem paper_equivariance_calculation_realizes_shared_calculation
    (framework : QuantumEquilibriumFramework T)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.EquivarianceCalculationAt
        framework.sharedGuidedDensityEquivarianceModel := by
  intro sharedSetup
  exact framework.actual_configuration_transport_derives_later_density_agreement
    ⟨sharedSetup.2.1, sharedSetup.2.2.2.2.2.2.2⟩ calculation

theorem quantum_equilibrium_inputs_make_shared_equivariance_route_applicable
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.GuidedDensityEquivarianceRouteApplicableAt
        framework.sharedGuidedDensityEquivarianceModel := by
  let shared := framework.toGuidedDensityEquivarianceContext
  exact
    shared.setup_and_calculation_make_route_applicable
      (framework.paper_equivariance_setup_realizes_shared_setup setup)
      (framework.paper_equivariance_calculation_realizes_shared_calculation
        calculation)

theorem dgz_source_inputs_make_shared_equivariance_route_applicable
    (framework : QuantumEquilibriumFramework T)
    (source : framework.dgzGuidedDensityEquivarianceDerivationObtains
      .guidanceCurrentIdentityAndContinuityEquations) :
    framework.toGuidedDensityEquivarianceContext
      |>.GuidedDensityEquivarianceRouteApplicableAt
        framework.sharedGuidedDensityEquivarianceModel := by
  have localRoute :=
    framework
      |>.dgz_source_inputs_establish_equivariance_setup_and_calculation source
  exact
    framework.quantum_equilibrium_inputs_make_shared_equivariance_route_applicable
      localRoute.1 localRoute.2

theorem dgz_source_inputs_realize_structural_guided_density_equivariance_explanation
    (framework : QuantumEquilibriumFramework T)
    (source : framework.dgzGuidedDensityEquivarianceDerivationObtains
      .guidanceCurrentIdentityAndContinuityEquations) :
    framework.toGuidedDensityEquivarianceContext
      |>.DirectStructuralGuidedDensityEquivarianceExplanationAt
        framework.sharedGuidedDensityEquivarianceModel :=
  framework.toGuidedDensityEquivarianceContext
    |>.applicable_route_realizes_structural_guided_density_equivariance_explanation
      (framework.dgz_source_inputs_make_shared_equivariance_route_applicable
        source)

theorem dgz_source_inputs_realize_source_structural_guided_density_equivariance_explanation
    (framework : QuantumEquilibriumFramework T)
    (source : framework.dgzGuidedDensityEquivarianceDerivationObtains
      .guidanceCurrentIdentityAndContinuityEquations) :
    framework.toGuidedDensityEquivarianceContext
      |>.DirectSourceStructuralGuidedDensityEquivarianceExplanationAt
        framework.sharedGuidedDensityEquivarianceModel
          .guidanceCurrentIdentityAndContinuityEquations
            framework.dgzGuidedDensityEquivarianceDerivationObtains :=
  framework.toGuidedDensityEquivarianceContext
    |>.source_derivation_and_applicable_route_realize_source_structural_guided_density_equivariance_explanation
      .guidanceCurrentIdentityAndContinuityEquations
      framework.dgzGuidedDensityEquivarianceDerivationObtains source
      (framework.dgz_source_inputs_make_shared_equivariance_route_applicable
        source)

theorem quantum_equilibrium_route_realizes_shared_guided_density_equivariance
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.EstablishedGuidedDensityEquivarianceAt
        framework.sharedGuidedDensityEquivarianceModel := by
  let shared := framework.toGuidedDensityEquivarianceContext
  exact
    shared.applicable_route_establishes_guided_density_equivariance
      (framework
        |>.quantum_equilibrium_inputs_make_shared_equivariance_route_applicable
          setup calculation)

/--
Original pp. 14-15, including equation (3.16), reach the model-native
stopping point: selected initial equilibrium, common guided continuity
evolution, and later density agreement. Typicality and absolute uncertainty
remain separate paper-local routes.
-/
theorem quantum_equilibrium_route_exhibits_nonvacuous_shared_guided_density_equivariance
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.sharedGuidedDensityEquivarianceModel
      |>.NonvacuousGuidedDensityEquivarianceAt :=
  framework.toGuidedDensityEquivarianceContext
    |>.established_equivariance_exhibits_nonvacuous_guided_density_equivariance
      (framework
        |>.quantum_equilibrium_route_realizes_shared_guided_density_equivariance
          setup calculation)

theorem established_quantum_equilibrium_realizes_every_shared_claim
    (framework : QuantumEquilibriumFramework T)
    (established :
      framework.toGuidedDensityEquivarianceContext
        |>.EstablishedGuidedDensityEquivarianceAt
          framework.sharedGuidedDensityEquivarianceModel) :
    ∀ claim,
      framework.toGuidedDensityEquivarianceContext
        |>.ClaimHoldsAt
          framework.sharedGuidedDensityEquivarianceModel
          claim :=
  framework.toGuidedDensityEquivarianceContext
    |>.established_equivariance_realizes_every_shared_claim
      established

theorem quantum_equilibrium_model_inputs_establish_theory_model_grounding
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EquivarianceSetup) :
    framework.toGuidedDensityEquivarianceContext
      |>.TheoryModelGroundingAt
        framework.toGuidedDensityEquivarianceInterpretation
        framework
        ⟨framework.universalWave, framework.selectedEnsemble,
          framework.initialTime, framework.laterTime,
          framework.nonrelativisticRegime⟩
        framework.sharedGuidedDensityEquivarianceModel := by
  apply
    framework.toGuidedDensityEquivarianceContext
      |>.theory_model_inputs_establish_grounding
        framework.toGuidedDensityEquivarianceInterpretation
  · exact framework.paper_equivariance_setup_realizes_shared_setup setup
  · exact
      ⟨rfl, rfl,
        framework.guided_density_equivariance_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        framework.guided_density_equivariance_model_retains_paper_semantics⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem quantum_equilibrium_route_establishes_theory_model_grounded_equivariance
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    framework.toGuidedDensityEquivarianceContext
      |>.TheoryModelGroundedGuidedDensityEquivarianceAt
        framework.toGuidedDensityEquivarianceInterpretation
        framework
        ⟨framework.universalWave, framework.selectedEnsemble,
          framework.initialTime, framework.laterTime,
          framework.nonrelativisticRegime⟩
        framework.sharedGuidedDensityEquivarianceModel := by
  let shared := framework.toGuidedDensityEquivarianceContext
  have established :=
    framework.quantum_equilibrium_route_realizes_shared_guided_density_equivariance
      setup calculation
  exact
    shared
      |>.established_equivariance_and_grounding_establish_grounded_equivariance
        established
        (framework
          |>.quantum_equilibrium_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_quantum_equilibrium_transfers_every_shared_claim
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EquivarianceSetup)
    (calculation : framework.EquivarianceCalculation) :
    ∀ claim,
      (framework.toGuidedDensityEquivarianceContext
        |>.toTheoryModelContext
          framework.toGuidedDensityEquivarianceInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.GuidedDensityEquivarianceContext.guidedDensityEquivarianceTheoryAt
            framework
            framework.sharedGuidedDensityEquivarianceModel)
          claim ()) ∧
        (framework.toGuidedDensityEquivarianceContext
          |>.toTheoryModelContext
            framework.toGuidedDensityEquivarianceInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.GuidedDensityEquivarianceContext.guidedDensityEquivarianceWorldAt
              (QuantumEquilibriumWorld.mk
                framework.universalWave framework.selectedEnsemble
                  framework.initialTime framework.laterTime
                    framework.nonrelativisticRegime)
              framework.sharedGuidedDensityEquivarianceModel)
            claim ()) := by
  have grounded :=
    framework
      |>.quantum_equilibrium_route_establishes_theory_model_grounded_equivariance
        setup calculation
  exact
    framework.toGuidedDensityEquivarianceContext
      |>.grounded_equivariance_transfers_all_claims_to_theory_and_world
        grounded

def SubsystemWaveSetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.subsystemEnvironmentSplitAt
      framework.universalConfiguration framework.subsystemConfiguration
        framework.environmentConfiguration framework.laterTime ∧
    framework.universalWaveBranchDecompositionAt
      framework.universalWave framework.subsystemWave
        framework.environmentConfiguration framework.laterTime ∧
      framework.selectedBranchMacroscopicallyDisjointAt
        framework.subsystemWave framework.environmentConfiguration
          framework.laterTime ∧
        framework.actualEnvironmentSelectsBranchAt
          framework.environmentConfiguration framework.subsystemWave
            framework.laterTime

def SubsystemWaveCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.SubsystemWaveSetup →
    framework.subsystemHasEffectiveWaveAt
        framework.selectedSystem framework.subsystemWave
          framework.laterTime ∧
      framework.conditionalWaveIdentityAt
        framework.universalWave framework.environmentConfiguration
          framework.subsystemWave framework.laterTime ∧
        framework.subsystemWave =
          framework.conditionalWaveOf
            framework.universalWave framework.environmentConfiguration ∧
          framework.conditionalWaveGuidesSubsystemAt
            framework.subsystemWave framework.subsystemConfiguration
              framework.laterTime /\
            framework.ConditionalWaveSourceFormulaAt

def SubsystemWaveResult
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.subsystemHasEffectiveWaveAt
      framework.selectedSystem framework.subsystemWave
        framework.laterTime ∧
    framework.conditionalWaveIdentityAt
      framework.universalWave framework.environmentConfiguration
        framework.subsystemWave framework.laterTime ∧
      framework.subsystemWave =
        framework.conditionalWaveOf
          framework.universalWave framework.environmentConfiguration ∧
        framework.conditionalWaveGuidesSubsystemAt
          framework.subsystemWave framework.subsystemConfiguration
            framework.laterTime /\
          framework.ConditionalWaveSourceFormulaAt

theorem branch_decomposition_and_actual_environment_yield_effective_and_conditional_wave
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.SubsystemWaveSetup)
    (calculation : framework.SubsystemWaveCalculation) :
    framework.SubsystemWaveResult :=
  calculation setup

theorem subsystem_result_retains_actual_environment_conditioned_wave
    (framework : QuantumEquilibriumFramework T)
    (result : framework.SubsystemWaveResult) :
    framework.ConditionalWaveSourceFormulaAt :=
  result.2.2.2.2

theorem subsystem_result_retains_nonzero_occupied_effective_branch
    (framework : QuantumEquilibriumFramework T)
    (result : framework.SubsystemWaveResult) :
    framework.conditionalWaveFormulaReadout.environmentBranchAmplitudeValueAt
          framework.conditionalWaveFormulaReadout.actualEnvironmentValue ≠ 0 /\
      ∀ subsystem,
        framework.conditionalWaveFormulaReadout.conditionalAmplitudeValueAt
            subsystem =
          framework.conditionalWaveFormulaReadout.effectiveAmplitudeValueAt
              subsystem *
            framework.conditionalWaveFormulaReadout.environmentBranchAmplitudeValueAt
              framework.conditionalWaveFormulaReadout.actualEnvironmentValue :=
  framework.conditionalWaveFormulaReadout
    |>.conditional_wave_equals_occupied_effective_branch_up_to_nonzero_factor
      (framework.subsystem_result_retains_actual_environment_conditioned_wave
        result).1

def FundamentalConditionalProbabilitySetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.universalQuantumEquilibriumMeasureAt
      framework.universalWave framework.selectedEnsemble
        framework.initialTime ∧
    framework.SubsystemWaveResult

def ConditionalProbabilityCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.FundamentalConditionalProbabilitySetup →
    framework.subsystemConditionalProbabilityFormulaAt
        framework.subsystemConfiguration framework.environmentConfiguration
          framework.subsystemWave
            (framework.waveDensityAt
              framework.subsystemWave framework.laterTime)
              framework.laterTime ∧
      framework.subsystemAndEnvironmentConditionallyIndependentGivenWaveAt
        framework.subsystemConfiguration framework.environmentConfiguration
          framework.subsystemWave framework.laterTime /\
        framework.ConditionalProbabilitySourceFormulaAt

def FundamentalConditionalProbabilityResult
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.subsystemConditionalProbabilityFormulaAt
      framework.subsystemConfiguration framework.environmentConfiguration
        framework.subsystemWave
          (framework.waveDensityAt
            framework.subsystemWave framework.laterTime)
            framework.laterTime ∧
    framework.subsystemAndEnvironmentConditionallyIndependentGivenWaveAt
      framework.subsystemConfiguration framework.environmentConfiguration
        framework.subsystemWave framework.laterTime /\
      framework.ConditionalProbabilitySourceFormulaAt

theorem universal_equivariance_and_conditional_wave_yield_fundamental_conditional_probability
    (framework : QuantumEquilibriumFramework T)
    (established :
      framework.toGuidedDensityEquivarianceContext
        |>.EstablishedGuidedDensityEquivarianceAt
          framework.sharedGuidedDensityEquivarianceModel)
    (universalMeasure :
      framework.universalQuantumEquilibriumMeasureAt
        framework.universalWave framework.selectedEnsemble
          framework.initialTime)
    (subsystemWave : framework.SubsystemWaveResult)
    (calculation : framework.ConditionalProbabilityCalculation) :
    framework.FundamentalConditionalProbabilityResult := by
  have _laterAgreement := established.2.2.2
  exact calculation ⟨universalMeasure, subsystemWave⟩

theorem conditional_result_retains_normalized_born_probability
    (framework : QuantumEquilibriumFramework T)
    (result : framework.FundamentalConditionalProbabilityResult) :
    framework.ConditionalProbabilitySourceFormulaAt :=
  result.2.2

theorem conditional_result_probabilities_sum_to_one
    (framework : QuantumEquilibriumFramework T)
    (result : framework.FundamentalConditionalProbabilityResult) :
    framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt 0 +
      framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt 1 =
        1 :=
  framework.conditionalWaveFormulaReadout
    |>.conditional_born_probabilities_are_normalized
      (framework.conditional_result_retains_normalized_born_probability result).1

theorem conditional_result_probabilities_are_nonnegative
    (framework : QuantumEquilibriumFramework T)
    (result : framework.FundamentalConditionalProbabilityResult)
    (subsystem : Fin 2) :
    0 ≤ framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt
      subsystem :=
  framework.conditionalWaveFormulaReadout
    |>.conditional_born_probability_is_nonnegative
      (framework.conditional_result_retains_normalized_born_probability result).1
      subsystem

/-- The tests use the same initial Born measure and the subsystem Born law
as the source argument. Conditional-law disintegration remains separate. -/
def EmpiricalTestSourceIdentification
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.empiricalAgreement.initialLaw =
      framework.actualBornLawAt framework.universalWave framework.initialTime ∧
    ∀ environment, framework.empiricalAgreement.admissibleEnvironment environment ->
      framework.empiricalAgreement.referenceLaw environment =
        framework.actualBornLawAt framework.subsystemWave framework.laterTime

def EmpiricalTestSetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.empiricalAgreement.SamplingDomain ∧
    framework.empiricalAgreement.ProbabilityDomain ∧
    framework.empiricalAgreement.BudgetDomain ∧
    framework.EmpiricalTestSourceIdentification ∧
    framework.empiricalAgreement.admissibleEnvironment framework.environmentConfiguration

def EqualTimeStatisticsSetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.FundamentalConditionalProbabilityResult ∧
    framework.simultaneousSubsystemsHaveProductEffectiveWaveAt
      framework.selectedEnsemble framework.subsystemWave framework.laterTime ∧
    framework.EmpiricalTestSetup

theorem conditional_probability_and_product_wave_yield_equal_time_setup
    (framework : QuantumEquilibriumFramework T)
    (conditional : framework.FundamentalConditionalProbabilityResult)
    (productWave :
      framework.simultaneousSubsystemsHaveProductEffectiveWaveAt
        framework.selectedEnsemble framework.subsystemWave framework.laterTime)
    (tests : framework.EmpiricalTestSetup) :
    framework.EqualTimeStatisticsSetup :=
  ⟨conditional, productWave, tests⟩

/-- Equation (7.2) is an equality of actual joint probability laws. -/
def EqualTimeIndependenceCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.EqualTimeStatisticsSetup →
    framework.empiricalAgreement.ConditionalProductLaws

/-- The imported weak law returns per-test failure bounds, not a claim
that one selected initial configuration passes the tests. -/
def WeakLawCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.empiricalAgreement.ConditionalProductLaws →
    framework.empiricalAgreement.IndividualFailureBounds

/-- Equations (7.6)-(7.7) combine a finite test family by a union bound. -/
def EmpiricalFrequencyCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.empiricalAgreement.IndividualFailureBounds →
    framework.empiricalAgreement.JointFailureBounds

theorem the_finite_test_union_bound_realizes_the_frequency_calculation
    (framework : QuantumEquilibriumFramework T) :
    framework.EmpiricalFrequencyCalculation :=
  framework.empiricalAgreement.finite_test_failures_combine_with_the_sum_of_the_budgets

def EqualTimeEmpiricalStatisticsResult
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.empiricalAgreement.ConditionalProductLaws ∧
    framework.empiricalAgreement.NonvacuousConditionedAgreement ∧
    framework.EmpiricalTestSourceIdentification

theorem product_effective_wave_and_conditional_formula_yield_conditioned_agreement_bounds
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.EqualTimeStatisticsSetup)
    (independence : framework.EqualTimeIndependenceCalculation)
    (weakLaw : framework.WeakLawCalculation)
    (frequency : framework.EmpiricalFrequencyCalculation) :
    framework.EqualTimeEmpiricalStatisticsResult := by
  have iid := independence setup
  have tests := setup.2.2
  exact ⟨iid,
    ⟨tests.1, tests.2.1, tests.2.2.1,
      ⟨framework.environmentConfiguration, tests.2.2.2.2⟩, frequency (weakLaw iid)⟩,
    tests.2.2.2.1⟩

/-- The actual finite-sample assertion uses Born expectations of the selected
bounded probes. It is not supplied by the weak-law statement alone. -/
def SelectedEmpiricalAgreementAt
    (framework : QuantumEquilibriumFramework T)
    (configuration : T.Configuration) : Prop :=
  ∀ test,
    |framework.empiricalAgreement.empiricalMean test configuration -
      ∫ state, framework.empiricalAgreement.test test state
        ∂framework.actualBornLawAt framework.subsystemWave framework.laterTime| ≤
      framework.empiricalAgreement.tolerance

/-- Equation (7.3) assigns an actual relative frequency to any configuration
event. Approximate agreement with a Born probability is a different claim. -/
def toEmpiricalFrequencyContext
    (framework : QuantumEquilibriumFramework T) :
    EnsembleFrequencyContext T.Configuration (Set T.Configuration) Real T.Time where
  ensembleFrequency := fun configuration event frequency time =>
    0 < framework.empiricalAgreement.sampleCount ∧ time = framework.laterTime ∧
      frequency = framework.empiricalAgreement.empiricalFrequency event configuration

def toTypicalitySelectionContext
    (framework : QuantumEquilibriumFramework T) :
    TypicalitySelectionContext T.Configuration Unit T.Ensemble where
  typical := fun ensemble configuration =>
    ensemble = framework.selectedEnsemble ∧
      framework.empiricalAgreement.admissibleEnvironment
        (framework.empiricalAgreement.environmentOf configuration) ∧
      framework.empiricalAgreement.AgreementAt
        (framework.empiricalAgreement.environmentOf configuration) configuration
  hasProperty := fun configuration _ => framework.SelectedEmpiricalAgreementAt configuration
  propertyTypicalFor := fun ensemble _ =>
    ensemble = framework.selectedEnsemble ∧
      framework.empiricalAgreement.NonvacuousConditionedAgreement ∧
      framework.EmpiricalTestSourceIdentification ∧
      framework.empiricalAgreement.unconditionalFailure ≤ framework.empiricalAgreement.totalBudget

def TypicalitySetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.universalQuantumEquilibriumMeasureAt
      framework.universalWave framework.selectedEnsemble framework.initialTime ∧
    framework.quantumEquilibriumUsedAsTypicalityMeasure framework.selectedEnsemble ∧
    framework.empiricalAgreement.environmentOf framework.universalConfiguration =
      framework.environmentConfiguration ∧
    framework.toTypicalitySelectionContext.typical
      framework.selectedEnsemble framework.universalConfiguration

/-- Equations (7.13)-(7.16) retain the integration of conditional failures.
This mathematical input does not identify the actual configuration as typical. -/
def TypicalityCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.empiricalAgreement.AgreementDisintegration

def TypicalityBridge
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.toTypicalitySelectionContext.TypicalPropertyBridge

theorem identified_born_probes_realize_the_typicality_bridge
    (framework : QuantumEquilibriumFramework T) : framework.TypicalityBridge := by
  intro ensemble _property propertyTypical configuration typical test
  have identified := propertyTypical.2.2.1.2
    (framework.empiricalAgreement.environmentOf configuration) typical.2.1
  simpa only [EmpiricalAgreementData.referenceMean, identified] using typical.2.2 test

theorem conditioned_agreement_and_disintegration_establish_the_typical_property
    (framework : QuantumEquilibriumFramework T)
    (equalTime : framework.EqualTimeEmpiricalStatisticsResult)
    (calculation : framework.TypicalityCalculation) :
    framework.toTypicalitySelectionContext.propertyTypicalFor framework.selectedEnsemble () :=
  ⟨rfl, equalTime.2.1, equalTime.2.2,
    framework.empiricalAgreement.conditional_control_and_disintegration_bound_unconditional_disagreement
      equalTime.2.1.2.1 equalTime.2.1.2.2.1 equalTime.2.1.2.2.2.2 calculation⟩

theorem the_typical_property_has_an_actual_selected_configuration
    (framework : QuantumEquilibriumFramework T)
    (equalTime : framework.EqualTimeEmpiricalStatisticsResult)
    (calculation : framework.TypicalityCalculation) :
    framework.toTypicalitySelectionContext.NonvacuousTypicalPropertyFor framework.selectedEnsemble () := by
  obtain ⟨configuration, admissible, agreement⟩ :=
    framework.empiricalAgreement.nonvacuous_conditioned_agreement_exhibits_a_selected_test_state equalTime.2.1
  exact ⟨framework.conditioned_agreement_and_disintegration_establish_the_typical_property equalTime calculation,
    ⟨configuration, rfl, admissible, agreement⟩⟩

def TypicalSingleWorldStatisticsResult
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.empiricalAgreement.environmentOf framework.universalConfiguration =
      framework.environmentConfiguration ∧
    framework.toTypicalitySelectionContext.typical
      framework.selectedEnsemble framework.universalConfiguration ∧
    framework.toTypicalitySelectionContext.hasProperty framework.universalConfiguration () ∧
    ∀ event : Set T.Configuration, ∃ frequency : Real,
      0 ≤ frequency ∧ frequency ≤ 1 ∧
        framework.toEmpiricalFrequencyContext.ensembleFrequency
          framework.universalConfiguration event frequency framework.laterTime

theorem quantum_equilibrium_typicality_places_empirical_statistics_in_one_universe
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.TypicalitySetup)
    (equalTime : framework.EqualTimeEmpiricalStatisticsResult)
    (calculation : framework.TypicalityCalculation)
    (bridge : framework.TypicalityBridge) :
    framework.TypicalSingleWorldStatisticsResult := by
  have propertyTypical :=
    framework.conditioned_agreement_and_disintegration_establish_the_typical_property equalTime calculation
  have statisticsForConfiguration :=
    typical_state_has_typical_property_through_bridge
      framework.toTypicalitySelectionContext framework.selectedEnsemble
      framework.universalConfiguration () propertyTypical setup.2.2.2 bridge
  refine ⟨setup.2.2.1, setup.2.2.2, statisticsForConfiguration, ?_⟩
  intro event
  have nonempty := equalTime.2.1.1.1
  have normalized :=
    framework.empiricalAgreement.a_nonempty_sample_has_a_normalized_empirical_frequency
      nonempty event framework.universalConfiguration
  exact ⟨framework.empiricalAgreement.empiricalFrequency event framework.universalConfiguration,
    normalized.1, normalized.2, nonempty, rfl, rfl⟩

/-- Section 7, equation (7.17): every selected time refers to the same
initial Born law, while subsystem reference waves may depend on time and
environment. These identifications are separate from the reliability inputs. -/
def TimeCollectionSetup (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.timeAgreement.SourceDomainAt
    (framework.actualBornLawAt framework.universalWave framework.initialTime)
    (fun time environment => framework.actualBornLawAt (framework.timeWaveAt time environment) time)

def PerTimeTypicalityInputs (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.timeAgreement.PerTimeInputs

def TimeCollectionResult (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.timeAgreement.SourceResultAt
    (framework.actualBornLawAt framework.universalWave framework.initialTime)
    (fun time environment => framework.actualBornLawAt (framework.timeWaveAt time environment) time)

theorem one_initial_born_measure_controls_joint_and_most_selected_times
    (framework : QuantumEquilibriumFramework T)
    (setup : framework.TimeCollectionSetup)
    (inputs : framework.PerTimeTypicalityInputs) : framework.TimeCollectionResult :=
  framework.timeAgreement.common_born_measure_controls_joint_and_most_time_agreement
    _ _ setup inputs

def RandomSystemSetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.randomSystemSelectionRecordedInEnvironment
      framework.selectedExperiment framework.environmentConfiguration ∧
    framework.FundamentalConditionalProbabilityResult

theorem conditional_probability_and_recorded_selection_yield_random_system_setup
    (framework : QuantumEquilibriumFramework T)
    (conditional : framework.FundamentalConditionalProbabilityResult)
    (selection :
      framework.randomSystemSelectionRecordedInEnvironment
        framework.selectedExperiment framework.environmentConfiguration) :
    framework.RandomSystemSetup :=
  ⟨selection, conditional⟩

def RandomSystemConditionalCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.RandomSystemSetup →
    framework.randomSystemConditionalProbabilityFormulaAt
      framework.selectedExperiment framework.subsystemWave
        (framework.waveDensityAt
          framework.subsystemWave framework.laterTime)

def MultitimeStatisticsSetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.randomSystemConditionalProbabilityFormulaAt
      framework.selectedExperiment framework.subsystemWave
        (framework.waveDensityAt
          framework.subsystemWave framework.laterTime) ∧
    framework.selectedWaveIsNonrandomForExperiment
      framework.selectedExperiment framework.subsystemWave ∧
      framework.priorOutcomesRecordedBeforeLaterSelection
        framework.selectedExperiment framework.selectedRecord

def MultitimeStatisticsCalculation
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.MultitimeStatisticsSetup →
    framework.selectedOutcomesIndependent framework.selectedExperiment ∧
      framework.selectedOutcomeHasQuantumDistribution
        framework.selectedExperiment framework.selectedOutcome

def RandomSystemMultitimeResult
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.randomSystemConditionalProbabilityFormulaAt
      framework.selectedExperiment framework.subsystemWave
        (framework.waveDensityAt
          framework.subsystemWave framework.laterTime) ∧
    framework.selectedOutcomesIndependent framework.selectedExperiment ∧
      framework.selectedOutcomeHasQuantumDistribution
        framework.selectedExperiment framework.selectedOutcome

theorem environment_recorded_selection_and_retained_records_yield_multitime_quantum_statistics
    (framework : QuantumEquilibriumFramework T)
    (randomSetup : framework.RandomSystemSetup)
    (randomCalculation : framework.RandomSystemConditionalCalculation)
    (selectedWave :
      framework.selectedWaveIsNonrandomForExperiment
        framework.selectedExperiment framework.subsystemWave)
    (records :
      framework.priorOutcomesRecordedBeforeLaterSelection
        framework.selectedExperiment framework.selectedRecord)
    (multitimeCalculation : framework.MultitimeStatisticsCalculation) :
    framework.RandomSystemMultitimeResult := by
  have randomFormula := randomCalculation randomSetup
  have multitime :=
    multitimeCalculation ⟨randomFormula, selectedWave, records⟩
  exact ⟨randomFormula, multitime.1, multitime.2⟩

def AbsoluteUncertaintySetup
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.FundamentalConditionalProbabilityResult ∧
    framework.informationAboutSystemGroundedInEnvironment
      framework.selectedSystem framework.environmentConfiguration

def AbsoluteUncertaintyBridge
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.AbsoluteUncertaintySetup →
    ¬framework.environmentInformationImprovesOnWaveDensityAt
        framework.environmentConfiguration framework.subsystemWave
          framework.laterTime ∧
      framework.absoluteUncertaintyAt
        framework.selectedSystem framework.subsystemWave
          framework.laterTime

def AbsoluteUncertaintyResult
    (framework : QuantumEquilibriumFramework T) : Prop :=
  ¬framework.environmentInformationImprovesOnWaveDensityAt
      framework.environmentConfiguration framework.subsystemWave
        framework.laterTime ∧
    framework.absoluteUncertaintyAt
      framework.selectedSystem framework.subsystemWave
        framework.laterTime ∧
      ¬framework.actualConfigurationDoesNotExist
        framework.selectedSystem framework.laterTime

theorem conditional_independence_and_environmental_grounding_yield_absolute_uncertainty
    (framework : QuantumEquilibriumFramework T)
    (conditional : framework.FundamentalConditionalProbabilityResult)
    (grounded :
      framework.informationAboutSystemGroundedInEnvironment
        framework.selectedSystem framework.environmentConfiguration)
    (bridge : framework.AbsoluteUncertaintyBridge)
    (actualConfiguration :
      ¬framework.actualConfigurationDoesNotExist
        framework.selectedSystem framework.laterTime) :
    framework.AbsoluteUncertaintyResult := by
  have uncertainty := bridge ⟨conditional, grounded⟩
  exact ⟨uncertainty.1, uncertainty.2, actualConfiguration⟩

def ScopeAssessment
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.quantumEquilibriumUsedAsTypicalityMeasure
      framework.selectedEnsemble ∧
    ¬framework.convergenceOrErgodicityRequiredForQuantumEquilibrium
      framework.selectedEnsemble ∧
      framework.thermodynamicEquilibriumIsDistinctFromQuantumEquilibrium
        framework.thermodynamicRegime framework.nonrelativisticRegime ∧
        framework.globalThermodynamicNonequilibriumPermitsRecords
          framework.thermodynamicRegime ∧
          ¬framework.spinAndIndistinguishabilityExplicitlyAnalyzed
              framework.nonrelativisticRegime ∧
            ¬framework.relativisticGeneralizationSupplied
              framework.nonrelativisticRegime

def QualifiedPaperConclusion
    (framework : QuantumEquilibriumFramework T) : Prop :=
  framework.GuidedDynamicsResult ∧
    (framework.toGuidedDensityEquivarianceContext
      |>.EstablishedGuidedDensityEquivarianceAt
        framework.sharedGuidedDensityEquivarianceModel) ∧
      framework.FundamentalConditionalProbabilityResult ∧
        framework.EqualTimeEmpiricalStatisticsResult ∧
          framework.TypicalSingleWorldStatisticsResult ∧
            framework.RandomSystemMultitimeResult ∧
              framework.AbsoluteUncertaintyResult ∧
                framework.ScopeAssessment

theorem paper_conclusion_retains_dynamics_statistics_uncertainty_and_scope
    (framework : QuantumEquilibriumFramework T)
    (dynamics : framework.GuidedDynamicsResult)
    (equivariance :
      framework.toGuidedDensityEquivarianceContext
        |>.EstablishedGuidedDensityEquivarianceAt
          framework.sharedGuidedDensityEquivarianceModel)
    (conditional : framework.FundamentalConditionalProbabilityResult)
    (equalTime : framework.EqualTimeEmpiricalStatisticsResult)
    (typicality : framework.TypicalSingleWorldStatisticsResult)
    (multitime : framework.RandomSystemMultitimeResult)
    (uncertainty : framework.AbsoluteUncertaintyResult)
    (scope : framework.ScopeAssessment) :
    framework.QualifiedPaperConclusion :=
  ⟨dynamics, equivariance, conditional, equalTime, typicality,
    multitime, uncertainty, scope⟩

theorem qualified_conclusion_retains_actual_guidance_and_conditional_probability
    (framework : QuantumEquilibriumFramework T)
    (conclusion : framework.QualifiedPaperConclusion) :
    framework.GuidanceSourceFormulaAt /\
      framework.ConditionalProbabilitySourceFormulaAt /\
        framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt 0 +
            framework.conditionalWaveFormulaReadout.conditionalProbabilityValueAt 1 =
          1 := by
  have dynamics := conclusion.1
  have conditional := conclusion.2.2.1
  exact ⟨framework.guided_result_retains_actual_bohmian_velocity dynamics,
    framework.conditional_result_retains_normalized_born_probability conditional,
    framework.conditional_result_probabilities_sum_to_one conditional⟩

namespace Countermodels

structure ReducedDGZDensityHistory where
  initialWaveDensity : Nat
  laterWaveDensity : Nat
  initialEquilibriumDensity : Nat
  laterEquilibriumDensity : Nat
  initialNonequilibriumDensity : Nat
  laterNonequilibriumDensity : Nat

def densityIsEquivariant
    (history : ReducedDGZDensityHistory) : Prop :=
  history.initialEquilibriumDensity = history.initialWaveDensity ∧
    history.laterEquilibriumDensity = history.laterWaveDensity

def nonequilibriumRelaxes
    (history : ReducedDGZDensityHistory) : Prop :=
  history.initialNonequilibriumDensity ≠ history.initialWaveDensity ∧
    history.laterNonequilibriumDensity = history.laterWaveDensity

def equivariantDensityWithoutRelaxation : ReducedDGZDensityHistory where
  initialWaveDensity := 1
  laterWaveDensity := 1
  initialEquilibriumDensity := 1
  laterEquilibriumDensity := 1
  initialNonequilibriumDensity := 2
  laterNonequilibriumDensity := 2

theorem equivariance_does_not_imply_relaxation_from_nonequilibrium :
    densityIsEquivariant equivariantDensityWithoutRelaxation ∧
      ¬nonequilibriumRelaxes equivariantDensityWithoutRelaxation := by
  simp [densityIsEquivariant, nonequilibriumRelaxes,
    equivariantDensityWithoutRelaxation]

structure ReducedDGZSubsystemWaveReadout where
  conditionalWaveLabel : Nat
  subsystemWaveLabel : Nat
  environmentConfiguration : Nat
  selectedTime : Nat
  conditionalWaveAt : Nat → Nat
  autonomousEvolutionAt : Nat → Nat → Prop

def hasConditionalWaveIdentity
    (readout : ReducedDGZSubsystemWaveReadout) : Prop :=
  readout.conditionalWaveAt readout.environmentConfiguration =
      readout.conditionalWaveLabel ∧
    readout.subsystemWaveLabel = readout.conditionalWaveLabel

def hasAutonomousSubsystemEvolution
    (readout : ReducedDGZSubsystemWaveReadout) : Prop :=
  readout.autonomousEvolutionAt
    readout.subsystemWaveLabel readout.selectedTime

def conditionalWaveWithoutAutonomousEvolution :
    ReducedDGZSubsystemWaveReadout where
  conditionalWaveLabel := 1
  subsystemWaveLabel := 1
  environmentConfiguration := 2
  selectedTime := 1
  conditionalWaveAt := fun environment => environment - 1
  autonomousEvolutionAt := fun subsystem time => subsystem + time = 3

theorem conditional_wave_identity_does_not_supply_autonomous_evolution :
    hasConditionalWaveIdentity conditionalWaveWithoutAutonomousEvolution ∧
      ¬hasAutonomousSubsystemEvolution
        conditionalWaveWithoutAutonomousEvolution := by
  simp [hasConditionalWaveIdentity, hasAutonomousSubsystemEvolution,
    conditionalWaveWithoutAutonomousEvolution]

structure ReducedDGZStatisticsReadout where
  universalMeasureNumerator : Nat
  universalMeasureDenominator : Nat
  singleWorldSuccessCount : Nat
  singleWorldTrialCount : Nat

def hasUniversalEquilibriumDistribution
    (readout : ReducedDGZStatisticsReadout) : Prop :=
  0 < readout.universalMeasureDenominator ∧
    readout.universalMeasureNumerator ≤ readout.universalMeasureDenominator

def hasSingleWorldEquilibriumFrequency
    (readout : ReducedDGZStatisticsReadout) : Prop :=
  readout.universalMeasureNumerator * readout.singleWorldTrialCount =
    readout.universalMeasureDenominator * readout.singleWorldSuccessCount

def universeDistributionWithoutSingleWorldFrequency :
    ReducedDGZStatisticsReadout where
  universalMeasureNumerator := 1
  universalMeasureDenominator := 2
  singleWorldSuccessCount := 0
  singleWorldTrialCount := 4

theorem ensemble_of_universes_does_not_supply_single_world_empirical_frequencies :
    hasUniversalEquilibriumDistribution
        universeDistributionWithoutSingleWorldFrequency ∧
      ¬hasSingleWorldEquilibriumFrequency
        universeDistributionWithoutSingleWorldFrequency := by
  simp [hasUniversalEquilibriumDistribution,
    hasSingleWorldEquilibriumFrequency,
    universeDistributionWithoutSingleWorldFrequency]

structure ReducedDGZHistoryStatisticsReadout where
  initialConfiguration : Nat
  laterConfiguration : Nat
  quantumSuccessCount : Nat
  quantumTrialCount : Nat
  onticallyRandomAt : Nat → Nat → Prop

def hasDeterminateGuidedHistory
    (readout : ReducedDGZHistoryStatisticsReadout) : Prop :=
  readout.laterConfiguration = readout.initialConfiguration + 1

def hasQuantumOutcomeStatistics
    (readout : ReducedDGZHistoryStatisticsReadout) : Prop :=
  0 < readout.quantumTrialCount ∧
    2 * readout.quantumSuccessCount = readout.quantumTrialCount

def hasOnticallyRandomHistory
    (readout : ReducedDGZHistoryStatisticsReadout) : Prop :=
  readout.onticallyRandomAt
    readout.initialConfiguration readout.laterConfiguration

def deterministicHistoryWithQuantumStatistics :
    ReducedDGZHistoryStatisticsReadout where
  initialConfiguration := 0
  laterConfiguration := 1
  quantumSuccessCount := 1
  quantumTrialCount := 2
  onticallyRandomAt := fun initial later => later = initial + 2

theorem deterministic_history_and_quantum_statistics_do_not_imply_ontic_randomness :
    hasDeterminateGuidedHistory deterministicHistoryWithQuantumStatistics ∧
      hasQuantumOutcomeStatistics deterministicHistoryWithQuantumStatistics ∧
        ¬hasOnticallyRandomHistory
          deterministicHistoryWithQuantumStatistics := by
  simp [hasDeterminateGuidedHistory, hasQuantumOutcomeStatistics,
    hasOnticallyRandomHistory, deterministicHistoryWithQuantumStatistics]

structure ReducedDGZAbsoluteUncertaintyReadout where
  actualConfiguration : Nat
  informationResolution : Nat
  irreducibleResolutionBound : Nat
  actualConfigurationExistsAt : Nat → Prop

def hasAbsoluteConfigurationUncertainty
    (readout : ReducedDGZAbsoluteUncertaintyReadout) : Prop :=
  0 < readout.irreducibleResolutionBound ∧
    readout.irreducibleResolutionBound ≤ readout.informationResolution

def hasActualConfiguration
    (readout : ReducedDGZAbsoluteUncertaintyReadout) : Prop :=
  readout.actualConfigurationExistsAt readout.actualConfiguration

def uncertainActualConfiguration : ReducedDGZAbsoluteUncertaintyReadout where
  actualConfiguration := 2
  informationResolution := 2
  irreducibleResolutionBound := 1
  actualConfigurationExistsAt := fun configuration => configuration = 2

theorem absolute_uncertainty_does_not_deny_actual_configuration :
    hasAbsoluteConfigurationUncertainty uncertainActualConfiguration ∧
      hasActualConfiguration uncertainActualConfiguration := by
  simp [hasAbsoluteConfigurationUncertainty, hasActualConfiguration,
    uncertainActualConfiguration]

end Countermodels

end QuantumEquilibriumFramework

end PhysicsLogic.Papers.DurrGoldsteinZanghi1992

/-!
Finite probability diagnostics for section 7, equations (7.3)-(7.16).
These are actual probability laws and empirical tests, not constructed
Bohmian universes. The two-coordinate product law has a genuine exceptional
configuration. The other models isolate finite-test accumulation, a rare
environment with certain failure, reference identification, and empty domains.
-/

noncomputable section

namespace PhysicsLogic.Papers.DurrGoldsteinZanghi1992.EmpiricalAgreementControls

open MeasureTheory
open scoped BigOperators ENNReal NNReal

abbrev Configuration := Fin 2 -> Bool

def bitLaw : Measure Bool := (PMF.bernoulli (1 / 3)
  (by exact_mod_cast (show (1 : Real) / 3 ≤ 1 by norm_num))).toMeasure

instance : IsProbabilityMeasure bitLaw := inferInstanceAs
  (IsProbabilityMeasure (PMF.bernoulli (1 / 3)
    (by exact_mod_cast (show (1 : Real) / 3 ≤ 1 by norm_num))).toMeasure)

def law : Measure Configuration := Measure.pi fun _ : Fin 2 => bitLaw

instance : IsProbabilityMeasure law := inferInstanceAs
  (IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => bitLaw))

def embed (bit : Bool) : Configuration := fun _ => bit

def referenceLaw : Measure Configuration := bitLaw.map embed

instance : IsProbabilityMeasure referenceLaw := by
  exact Measure.isProbabilityMeasure_map (measurable_of_countable embed).aemeasurable

abbrev data : EmpiricalAgreementData Configuration Unit where
  sampleCount := 2
  testCount := 1
  sample := fun index configuration => embed (configuration index)
  test := fun _ configuration => if configuration 0 then 1 else 0
  environmentOf := fun _ => ()
  admissibleEnvironment := fun environment => environment = ()
  initialLaw := law
  environmentLaw := Measure.dirac ()
  conditionedLaw := fun _ => law
  referenceLaw := fun _ => referenceLaw
  tolerance := 1 / 3
  failureBudget := fun _ _ => 1 / 9
  totalBudget := 1 / 9

theorem bit_weights : bitLaw {false} = 2 / 3 ∧ bitLaw {true} = 1 / 3 := by
  constructor
  · rw [bitLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.bernoulli_apply]
    have value : (1 - (1 / 3 : ℝ≥0) : ℝ≥0) = 2 / 3 := by
      apply NNReal.coe_injective
      norm_num [NNReal.coe_sub_def]
    change ((1 - (1 / 3 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = 2 / 3
    rw [value]
    norm_num
  · norm_num [bitLaw, PMF.toMeasure_apply_singleton, PMF.bernoulli_apply]

theorem the_subsystem_reference_is_the_computed_bernoulli_mean :
    data.referenceMean () (0 : Fin 1) = 1 / 3 := by
  change (∫ configuration, (if configuration 0 then (1 : Real) else 0)
    ∂bitLaw.map embed) = _
  rw [integral_map (measurable_of_countable embed).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  rw [integral_fintype _ Integrable.of_finite]
  simp [embed, bit_weights.2, measureReal_def]

theorem the_two_actual_coordinates_have_the_conditional_product_law :
    data.ConditionalProductLaws := by
  intro environment _
  exact Measure.pi_map_pi (fun _ => (measurable_of_countable embed).aemeasurable)

theorem the_empirical_probe_fails_exactly_on_the_double_excitation (configuration : Configuration) :
    data.AgreementAt () configuration ↔ configuration ≠ embed true := by
  change (∀ test : Fin 1, |data.empiricalMean test configuration - data.referenceMean () test| ≤ 1 / 3) ↔ _
  rw [Fin.forall_fin_one, the_subsystem_reference_is_the_computed_bernoulli_mean]
  cases first : configuration 0 <;> cases second : configuration 1 <;>
    simp [EmpiricalAgreementData.empiricalMean, data, embed, Fin.sum_univ_two,
      funext_iff, Fin.forall_fin_two, first, second] <;> norm_num

theorem the_disagreement_event_is_the_actual_double_excitation :
    data.disagreementSet () = {embed true} := by
  ext configuration
  simp [EmpiricalAgreementData.disagreementSet,
    the_empirical_probe_fails_exactly_on_the_double_excitation]

theorem the_double_excitation_has_positive_probability : law {embed true} = 1 / 9 := by
  rw [law, Measure.pi_singleton]
  norm_num [embed, Fin.prod_univ_two, bit_weights.2, ← ENNReal.inv_pow]

theorem the_sample_and_test_domain_is_nonempty : data.SamplingDomain := by
  refine ⟨by norm_num [data], by norm_num [data], by norm_num [data],
    fun _ => measurable_of_countable _, fun _ => measurable_of_countable _, ?_⟩
  intro test
  refine ⟨1, ?_⟩
  intro configuration
  change |if configuration 0 then (1 : Real) else 0| ≤ 1
  split <;> norm_num

theorem the_conditional_and_initial_laws_are_actual_probabilities : data.ProbabilityDomain := by
  refine ⟨inferInstance, inferInstance, measurable_const, ?_, ?_, ?_⟩
  · change Measure.dirac () = law.map (fun _ => ())
    simp
  · exact Filter.Eventually.of_forall (fun _ => rfl)
  · intro environment _
    cases environment
    exact ⟨inferInstance, inferInstance, by simp, fun _ => Integrable.of_finite⟩

theorem the_selected_budget_is_strictly_less_than_one : data.BudgetDomain := by
  norm_num [EmpiricalAgreementData.BudgetDomain, data, Fin.sum_univ_succ]

theorem the_individual_error_budget_is_computed_from_the_product_law : data.IndividualFailureBounds := by
  intro environment _ test
  cases environment
  have testZero : test = (0 : Fin 1) := Subsingleton.elim _ _
  subst test
  have failure : data.probeFailureSet () (0 : Fin 1) = data.disagreementSet () := by
    ext configuration
    simp [EmpiricalAgreementData.probeFailureSet, EmpiricalAgreementData.disagreementSet,
      EmpiricalAgreementData.AgreementAt, Fin.forall_fin_one, not_le]
  rw [failure, the_disagreement_event_is_the_actual_double_excitation]
  change 0 ≤ (1 : Real) / 9 ∧ law {embed true} ≤ ENNReal.ofReal (1 / 9)
  rw [the_double_excitation_has_positive_probability]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem the_conditional_and_unconditional_failures_are_one_ninth :
    data.conditionalFailure () = 1 / 9 ∧ data.unconditionalFailure = 1 / 9 := by
  constructor
  · change (law (data.disagreementSet ())).toReal = _
    rw [the_disagreement_event_is_the_actual_double_excitation,
      the_double_excitation_has_positive_probability]
    norm_num
  · change (law (data.disagreementSet ())).toReal = _
    rw [the_disagreement_event_is_the_actual_double_excitation,
      the_double_excitation_has_positive_probability]
    norm_num

theorem the_conditioning_identity_is_realized : data.AgreementDisintegration := by
  refine ⟨Integrable.of_finite, ?_⟩
  change data.unconditionalFailure = ∫ environment, data.conditionalFailure environment ∂Measure.dirac ()
  rw [integral_dirac, the_conditional_and_unconditional_failures_are_one_ninth.1,
    the_conditional_and_unconditional_failures_are_one_ninth.2]

theorem the_actual_product_law_realizes_nonvacuous_conditioned_agreement :
    data.ConditionalProductLaws ∧ data.NonvacuousConditionedAgreement ∧ data.AgreementDisintegration := by
  exact ⟨the_two_actual_coordinates_have_the_conditional_product_law,
    ⟨the_sample_and_test_domain_is_nonempty, the_conditional_and_initial_laws_are_actual_probabilities,
      the_selected_budget_is_strictly_less_than_one, ⟨(), rfl⟩,
      data.finite_test_failures_combine_with_the_sum_of_the_budgets
        the_individual_error_budget_is_computed_from_the_product_law⟩,
    the_conditioning_identity_is_realized⟩

theorem high_measure_agreement_does_not_make_every_configuration_agree :
    data.NonvacuousConditionedAgreement ∧ data.unconditionalFailure = 1 / 9 ∧
      law {embed true} = 1 / 9 ∧ ¬data.AgreementAt () (embed true) := by
  exact ⟨the_actual_product_law_realizes_nonvacuous_conditioned_agreement.2.1,
    the_conditional_and_unconditional_failures_are_one_ninth.2,
    the_double_excitation_has_positive_probability,
    by simp [the_empirical_probe_fails_exactly_on_the_double_excitation]⟩

def wrongReference : EmpiricalAgreementData Configuration Unit :=
  { data with referenceLaw := fun _ => Measure.dirac (embed true) }

theorem agreement_with_a_different_reference_is_not_born_probe_agreement :
    wrongReference.AgreementAt () (embed true) ∧ ¬data.AgreementAt () (embed true) := by
  refine ⟨?_, by simp [the_empirical_probe_fails_exactly_on_the_double_excitation]⟩
  change ∀ test : Fin 1, |(∑ _ : Fin 2, (1 : Real)) / 2 -
    ∫ configuration, (if configuration 0 then (1 : Real) else 0) ∂Measure.dirac (embed true)| ≤ 1 / 3
  norm_num [integral_dirac, embed]
  change |(1 : Real) - 1| ≤ (1 : Real) / 3
  norm_num

abbrev noSample : EmpiricalAgreementData Configuration Unit :=
  { data with sampleCount := 0, sample := fun index => Fin.elim0 index }

abbrev noTest : EmpiricalAgreementData Configuration Unit :=
  { data with
    testCount := 0
    test := fun index => Fin.elim0 index
    failureBudget := fun _ index => Fin.elim0 index }

theorem totalized_empty_sampling_does_not_realize_an_empirical_experiment :
    noSample.ProbabilityDomain ∧ noSample.empiricalFrequency Set.univ (embed false) = 0 ∧
      ¬noSample.SamplingDomain := by
  refine ⟨the_conditional_and_initial_laws_are_actual_probabilities, ?_, ?_⟩
  · simp [EmpiricalAgreementData.empiricalFrequency]
  · simp [EmpiricalAgreementData.SamplingDomain]

theorem empty_tests_do_not_supply_nonvacuous_agreement :
    (∀ configuration, noTest.AgreementAt () configuration) ∧
      ¬noTest.NonvacuousConditionedAgreement := by
  refine ⟨fun _ index => Fin.elim0 index, ?_⟩
  rintro ⟨domain, _⟩
  exact Nat.lt_irrefl 0 domain.2.1

namespace FiniteTests

def law : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure

instance : IsProbabilityMeasure law := inferInstanceAs
  (IsProbabilityMeasure (PMF.uniformOfFintype (Fin 3)).toMeasure)

abbrev data : EmpiricalAgreementData (Fin 3) Unit where
  sampleCount := 1
  testCount := 3
  sample := fun _ configuration => configuration
  test := fun test configuration => if configuration = test then 1 else 0
  environmentOf := fun _ => ()
  admissibleEnvironment := fun environment => environment = ()
  initialLaw := law
  environmentLaw := Measure.dirac ()
  conditionedLaw := fun _ => law
  referenceLaw := fun _ => law
  tolerance := 1 / 2
  failureBudget := fun _ _ => 1 / 3
  totalBudget := 1 / 3

theorem each_cell_has_one_third_of_the_probability (cell : Fin 3) : law {cell} = 1 / 3 := by
  norm_num [law, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply]

theorem each_reference_test_has_mean_one_third (test : Fin 3) : data.referenceMean () test = 1 / 3 := by
  change (∫ configuration, (if configuration = test then (1 : Real) else 0) ∂law) = _
  rw [integral_fintype _ Integrable.of_finite]
  simp [measureReal_def, each_cell_has_one_third_of_the_probability]

theorem each_probe_fails_on_its_own_cell (test : Fin 3) : data.probeFailureSet () test = {test} := by
  ext configuration
  simp only [EmpiricalAgreementData.probeFailureSet, Set.mem_setOf_eq,
    Set.mem_singleton_iff, each_reference_test_has_mean_one_third]
  simp only [EmpiricalAgreementData.empiricalMean, Fin.sum_univ_one]
  by_cases same : configuration = test <;> simp [same] <;> norm_num

theorem every_individual_test_has_failure_one_third : data.IndividualFailureBounds := by
  intro environment _ test
  cases environment
  rw [each_probe_fails_on_its_own_cell]
  change 0 ≤ (1 : Real) / 3 ∧ law {test} ≤ ENNReal.ofReal (1 / 3)
  rw [each_cell_has_one_third_of_the_probability]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem no_configuration_passes_all_three_tests (configuration : Fin 3) : ¬data.AgreementAt () configuration := by
  intro agreement
  have bound := agreement configuration
  rw [each_reference_test_has_mean_one_third] at bound
  norm_num [EmpiricalAgreementData.empiricalMean, Fin.sum_univ_one] at bound

theorem the_joint_failure_is_one_not_the_individual_budget :
    data.IndividualFailureBounds ∧ data.JointFailureBounds ∧ data.conditionalFailure () = 1 ∧
      ¬data.conditionalFailure () ≤ data.totalBudget := by
  have allFail : data.disagreementSet () = Set.univ := by
    ext configuration
    simp [EmpiricalAgreementData.disagreementSet, no_configuration_passes_all_three_tests]
  have failure : data.conditionalFailure () = 1 := by
    change (law (data.disagreementSet ())).toReal = 1
    rw [allFail, measure_univ, ENNReal.toReal_one]
  refine ⟨every_individual_test_has_failure_one_third,
    data.finite_test_failures_combine_with_the_sum_of_the_budgets
      every_individual_test_has_failure_one_third, failure, ?_⟩
  rw [failure]
  norm_num [data]

end FiniteTests

namespace RareEnvironment

def law : Measure Bool := (PMF.bernoulli (1 / 100)
  (by exact_mod_cast (show (1 : Real) / 100 ≤ 1 by norm_num))).toMeasure

instance : IsProbabilityMeasure law := inferInstanceAs
  (IsProbabilityMeasure (PMF.bernoulli (1 / 100)
    (by exact_mod_cast (show (1 : Real) / 100 ≤ 1 by norm_num))).toMeasure)

abbrev data : EmpiricalAgreementData Bool Bool where
  sampleCount := 1
  testCount := 1
  sample := fun _ configuration => configuration
  test := fun _ configuration => if configuration then 1 else 0
  environmentOf := id
  admissibleEnvironment := fun environment => environment = false ∨ environment = true
  initialLaw := law
  environmentLaw := law
  conditionedLaw := Measure.dirac
  referenceLaw := fun _ => Measure.dirac false
  tolerance := 1 / 4
  failureBudget := fun _ _ => 1 / 100
  totalBudget := 1 / 100

theorem the_rare_environment_has_nonzero_probability : law {true} = 1 / 100 := by
  norm_num [law, PMF.toMeasure_apply_singleton, PMF.bernoulli_apply]

theorem agreement_is_the_actual_zero_outcome (environment configuration : Bool) :
    data.AgreementAt environment configuration ↔ configuration = false := by
  cases configuration <;>
    norm_num [EmpiricalAgreementData.AgreementAt, EmpiricalAgreementData.empiricalMean,
      EmpiricalAgreementData.referenceMean, integral_dirac, Fin.sum_univ_one]

theorem the_disagreement_is_the_true_outcome (environment : Bool) :
    data.disagreementSet environment = {true} := by
  ext configuration
  cases configuration <;> simp [EmpiricalAgreementData.disagreementSet, agreement_is_the_actual_zero_outcome]

theorem the_conditioned_failure_is_an_actual_indicator (environment : Bool) :
    data.conditionalFailure environment = if environment then 1 else 0 := by
  change ((Measure.dirac environment) (data.disagreementSet environment)).toReal = _
  rw [the_disagreement_is_the_true_outcome]
  cases environment <;> simp

theorem the_initial_and_conditioned_laws_form_a_probability_setup : data.ProbabilityDomain := by
  refine ⟨inferInstance, inferInstance, measurable_id, by simp, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun environment => by cases environment <;> simp)
  · intro environment _
    exact ⟨inferInstance, inferInstance, by simp, fun _ => Integrable.of_finite⟩

theorem the_unconditional_failure_is_one_percent : data.unconditionalFailure = 1 / 100 := by
  have event : {configuration | ¬data.AgreementAt (data.environmentOf configuration) configuration} = {true} := by
    ext configuration
    cases configuration <;> simp [agreement_is_the_actual_zero_outcome]
  change (law _).toReal = _
  rw [event, the_rare_environment_has_nonzero_probability]
  norm_num

theorem the_actual_conditioned_failures_integrate_to_the_average : data.AgreementDisintegration := by
  refine ⟨Integrable.of_finite, ?_⟩
  change data.unconditionalFailure = ∫ environment, data.conditionalFailure environment ∂law
  rw [integral_fintype _ Integrable.of_finite]
  simp [the_conditioned_failure_is_an_actual_indicator, measureReal_def,
    the_rare_environment_has_nonzero_probability, the_unconditional_failure_is_one_percent]

theorem small_averaged_failure_does_not_control_every_admissible_environment :
    data.ProbabilityDomain ∧ data.AgreementDisintegration ∧
      data.unconditionalFailure = 1 / 100 ∧ law {true} = 1 / 100 ∧
        data.admissibleEnvironment true ∧ data.conditionalFailure true = 1 ∧
          ¬data.JointFailureBounds := by
  refine ⟨the_initial_and_conditioned_laws_form_a_probability_setup,
    the_actual_conditioned_failures_integrate_to_the_average,
    the_unconditional_failure_is_one_percent, the_rare_environment_has_nonzero_probability,
    Or.inr rfl, by simp [the_conditioned_failure_is_an_actual_indicator], ?_⟩
  intro bounded
  have impossible := bounded true (Or.inr rfl)
  rw [the_disagreement_is_the_true_outcome] at impossible
  norm_num [Fin.sum_univ_one, ENNReal.ofReal_div_of_pos] at impossible

end RareEnvironment

end PhysicsLogic.Papers.DurrGoldsteinZanghi1992.EmpiricalAgreementControls

namespace PhysicsLogic.Papers.DurrGoldsteinZanghi1992
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/- Constructed finite empirical tests, not an additional Bohmian model of
the original paper. Each observation tests a different cell of the same
configuration; neither independence nor reselection of the world is assumed. -/
namespace TimeAgreementControls
open EmpiricalAgreementControls.FiniteTests

def atTime (time : Fin 3) : EmpiricalAgreementData (Fin 3) Unit :=
  { data with
    testCount := 1
    test := fun _ => data.test time
    failureBudget := fun _ _ => 1 / 3 }

def collection : TimeAgreementData (Fin 3) Unit (Fin 3) where
  timeCount := 3
  timeAt := id
  testsAt := atTime
  initialLaw := law

theorem a_time_fails_exactly_on_its_selected_cell (time : Fin 3) :
    collection.disagreementAt time = {time} := by
  have old := each_probe_fails_on_its_own_cell time
  rw [← old]
  ext configuration
  change (Not (forall _ : Fin 1,
    |data.empiricalMean time configuration - data.referenceMean () time| <= data.tolerance)) ↔
      data.tolerance < |data.empiricalMean time configuration - data.referenceMean () time|
  simp only [Fin.forall_fin_one, not_le]

theorem the_collection_has_one_normalized_initial_law : collection.Domain := by
  refine ⟨by decide, show IsProbabilityMeasure law from inferInstance, ?_, ?_⟩
  · intro time
    rfl
  · intro time
    rw [a_time_fails_exactly_on_its_selected_cell]
    exact measurableSet_singleton _

theorem each_selected_time_has_failure_one_third :
    forall time, collection.initialLaw (collection.disagreementAt time) = 1 / 3 := by
  intro time
  rw [a_time_fails_exactly_on_its_selected_cell]
  exact each_cell_has_one_third_of_the_probability time

theorem timewise_bounds_are_computed_from_the_common_measure : collection.TimewiseFailureBounds := by
  intro time
  rw [each_selected_time_has_failure_one_third]
  norm_num [collection, atTime, data, ENNReal.ofReal_div_of_pos]

theorem every_configuration_fails_at_one_selected_time (configuration : Fin 3) :
    configuration ∈ collection.anyDisagreement := by
  exact ⟨configuration, by rw [a_time_fails_exactly_on_its_selected_cell]; rfl⟩

theorem the_actual_bad_time_fraction_is_one_third (configuration : Fin 3) :
    collection.disagreementFraction configuration = 1 / 3 := by
  unfold TimeAgreementData.disagreementFraction
  simp_rw [a_time_fails_exactly_on_its_selected_cell]
  simp [collection, Set.indicator_apply]

theorem the_joint_budget_and_average_budget_are_different :
    collection.summedBudget = 1 /\ collection.averageBudget = 1 / 3 := by
  norm_num [TimeAgreementData.summedBudget, TimeAgreementData.averageBudget,
    collection, atTime, data, Fin.sum_univ_succ, ENNReal.ofReal_div_of_pos,
    ENNReal.mul_inv_cancel]

theorem most_times_agreement_does_not_supply_all_times_agreement :
    collection.Domain /\ collection.TimewiseFailureBounds /\ collection.MostTimesFailureBounds /\
      (forall configuration, collection.disagreementFraction configuration < 1 / 2) /\
      Not (exists configuration, forall time, configuration ∉ collection.disagreementAt time) := by
  refine ⟨the_collection_has_one_normalized_initial_law,
    timewise_bounds_are_computed_from_the_common_measure,
    collection.small_average_failure_controls_most_selected_times
      the_collection_has_one_normalized_initial_law timewise_bounds_are_computed_from_the_common_measure,
    ?_, ?_⟩
  · intro configuration
    rw [the_actual_bad_time_fraction_is_one_third]
    norm_num
  · rintro ⟨configuration, allTimes⟩
    exact allTimes configuration (by rw [a_time_fails_exactly_on_its_selected_cell]; rfl)

def movingLaw (time : Fin 3) : Measure (Fin 3) := Measure.dirac (time + 1)

theorem changing_the_measure_can_make_each_failure_zero (time : Fin 3) :
    movingLaw time (collection.disagreementAt time) = 0 := by
  rw [a_time_fails_exactly_on_its_selected_cell]
  fin_cases time <;> norm_num [movingLaw, Measure.dirac_apply, Set.indicator_apply]

theorem time_dependent_zero_failures_do_not_give_a_common_zero_failure :
    (forall time, IsProbabilityMeasure (movingLaw time)) /\
      (forall time, movingLaw time (collection.disagreementAt time) = 0) /\
      collection.initialLaw collection.anyDisagreement = 1 /\
      Not (forall time, movingLaw time = collection.initialLaw) := by
  have union : collection.anyDisagreement = Set.univ := by
    ext configuration
    simp only [Set.mem_univ, iff_true]
    exact every_configuration_fails_at_one_selected_time configuration
  refine ⟨?_, changing_the_measure_can_make_each_failure_zero, ?_, ?_⟩
  · intro time
    change IsProbabilityMeasure (Measure.dirac (time + 1))
    infer_instance
  · rw [union]
    exact measure_univ (μ := law)
  · intro same
    have zero := changing_the_measure_can_make_each_failure_zero 0
    rw [same 0, each_selected_time_has_failure_one_third] at zero
    norm_num at zero

theorem the_per_time_empirical_inputs_are_realized : collection.PerTimeInputs := by
  intro time
  have sampling : (atTime time).SamplingDomain := by
    refine ⟨by norm_num [atTime, data], by norm_num [atTime, data], by norm_num [atTime, data],
      fun _ => measurable_of_countable _, fun _ => measurable_of_countable _, ?_⟩
    intro test
    refine ⟨1, ?_⟩
    intro configuration
    change |if configuration = time then (1 : Real) else 0| <= 1
    split <;> norm_num
  have probability : (atTime time).ProbabilityDomain := by
    dsimp only [EmpiricalAgreementData.ProbabilityDomain,
      EmpiricalAgreementData.ConditionedDomainAt, atTime, data]
    refine ⟨inferInstance, inferInstance, measurable_const, ?_, ?_, ?_⟩
    · change Measure.dirac () = law.map (fun _ => ())
      simp
    · exact Filter.Eventually.of_forall (fun _ => rfl)
    · intro environment _
      cases environment
      exact ⟨inferInstance, inferInstance, by simp, fun _ => Integrable.of_finite⟩
  have budget : (atTime time).BudgetDomain := by
    change 0 <= (1 : Real) / 3 ∧ (1 : Real) / 3 < 1 ∧
      forall environment : Unit, environment = () ->
        (forall _test : Fin 1, 0 <= (1 : Real) / 3) ∧
          (∑ _test : Fin 1, (1 : Real) / 3) <= 1 / 3
    norm_num [Fin.sum_univ_one]
  have joint : (atTime time).JointFailureBounds := by
    intro environment _
    cases environment
    change law (collection.disagreementAt time) <=
      ENNReal.ofReal (∑ _test : Fin 1, (1 : Real) / 3)
    rw [a_time_fails_exactly_on_its_selected_cell, each_cell_has_one_third_of_the_probability]
    norm_num [Fin.sum_univ_one, ENNReal.ofReal_div_of_pos]
  refine ⟨⟨sampling, probability, budget, ⟨(), rfl⟩, joint⟩, ?_⟩
  unfold EmpiricalAgreementData.AgreementDisintegration
  refine ⟨show Integrable (atTime time).conditionalFailure (Measure.dirac ()) from
    Integrable.of_finite, ?_⟩
  change (atTime time).unconditionalFailure =
    ∫ environment, (atTime time).conditionalFailure environment ∂Measure.dirac ()
  rw [integral_dirac]
  rfl

theorem the_complete_time_typicality_route_has_inhabited_inputs :
    collection.SourceResultAt law (fun _ _ => law) :=
  collection.common_born_measure_controls_joint_and_most_time_agreement law (fun _ _ => law)
    ⟨the_collection_has_one_normalized_initial_law, rfl, fun _ _ _ => rfl⟩
    the_per_time_empirical_inputs_are_realized

def emptyCollection : TimeAgreementData (Fin 3) Unit (Fin 3) :=
  { collection with timeCount := 0, timeAt := Fin.elim0 }

theorem empty_time_selection_does_not_realize_the_empirical_domain :
    IsProbabilityMeasure emptyCollection.initialLaw /\ emptyCollection.CommonInitialLaw /\
      emptyCollection.disagreementFraction 0 = 0 /\ Not emptyCollection.Domain := by
  refine ⟨show IsProbabilityMeasure law from inferInstance, ?_, ?_, ?_⟩
  · intro index
    exact Fin.elim0 index
  · simp [TimeAgreementData.disagreementFraction, emptyCollection]
  · intro domain
    exact (Nat.lt_irrefl 0) domain.1

end TimeAgreementControls

end
end PhysicsLogic.Papers.DurrGoldsteinZanghi1992

end
