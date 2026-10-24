import PhysicsLogic.Framework.LoopAreaConfinement
import PhysicsLogic.Framework.EquilibriumSampling
import PhysicsLogic.Framework.FiniteRegulatorGaugeInvariance
import PhysicsLogic.Framework.ValidatedNumericalPrediction
import PhysicsLogic.Paradigm.ComputationalEvidence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Creutz 1980

This module parses the logic of Michael Creutz's Monte Carlo study of
four-dimensional pure SU(2) lattice gauge theory. It keeps the regulated
gauge construction, equilibrium-sampling argument, Wilson-loop extraction of
string tension, perturbative renormalization-group comparison, numerical
evidence, and continuum interpretation logically distinct.

The group integrations, Monte Carlo estimates, and perturbative
renormalization calculation occur as named proposition-valued hypotheses with
their exact outputs. The displayed loop-area and square-loop-fit equations
are retained as value-level propositions. Lean checks deductions from those
outputs without claiming to reproduce the numerical calculation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Creutz1980

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ComputationalEvidence

universe u

structure CreutzTypes where
  Description : Type u
  Regime : Type u
  Coupling : Type u
  LatticeSpacing : Type u
  Link : Type u
  Plaquette : Type u
  Loop : Type u
  GaugeConfiguration : Type u
  PhysicalConfiguration : Type u
  GaugeTransformation : Type u
  GaugeQuantity : Type u
  GaugeValue : Type u
  Surface : Type u
  SourceConfiguration : Type u
  StringTension : Type u
  Algorithm : Type u
  Ensemble : Type u
  InitialCondition : Type u
  Fit : Type u

/-- Typed name for Creutz's conditional single-link heat-bath route. -/
inductive CreutzEquilibriumSamplingDerivation where
  | fullGroupSingleLinkHeatBathAndDetailedBalance
deriving DecidableEq, Repr

/-- Typed identity of Creutz's finite-cutoff loop-fit confinement route. -/
inductive CreutzLoopAreaConfinementDerivation where
  | finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation
deriving DecidableEq, Repr

/-- Typed identity of Creutz's validated finite-loop prediction route. -/
inductive CreutzValidatedNumericalPredictionDerivation where
  | equilibriumCheckedFiniteSizeWilsonLoopFit
deriving DecidableEq, Repr

/--
Typed identity of Creutz's regulated pure-`SU(2)` gauge-invariance route.
-/
inductive CreutzFiniteRegulatorGaugeDerivation where
  | pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence
deriving DecidableEq, Repr

/-- Creutz's regulated pure-SU(2) to validated finite-loop fitting route. -/
inductive CreutzFiniteGaugeLoopAreaHandoffDerivation where
  | pureSU2EquilibratedFiniteSizeSquareLoopAreaPerimeterFitAndStaticPotential
deriving DecidableEq, Repr

inductive CreutzConfinementTheory where
  | regulatedPureSU2GaugeTheory

inductive CreutzConfinementWorld where
  | selectedFiniteCutoffStaticSources

inductive CreutzFiniteGaugeTheory where
  | regulatedPureSU2GaugeTheory

inductive CreutzFiniteGaugeWorld where
  | selectedRegulatedGaugeConstruction

inductive CreutzValidatedNumericalTheory where
  | finiteCutoffMonteCarloGaugeTheory

inductive CreutzValidatedNumericalWorld where
  | selectedFiniteCutoffLoopMeasurement

structure MonteCarloGaugeFramework (T : CreutzTypes) where
  latticeDescription : T.Description
  continuumDescription : T.Description
  finiteCutoffRegime : T.Regime
  continuumRegime : T.Regime
  strongCouplingRegime : T.Regime
  weakCouplingRegime : T.Regime
  selectedCoupling : T.Coupling
  selectedSpacing : T.LatticeSpacing
  selectedLink : T.Link
  selectedPlaquette : T.Plaquette
  selectedLoop : T.Loop
  selectedGaugeActionQuantity : T.GaugeQuantity
  selectedClosedLoopQuantity : T.GaugeQuantity
  selectedSurface : T.Surface
  selectedSources : T.SourceConfiguration
  selectedStringTension : T.StringTension
  selectedAlgorithm : T.Algorithm
  selectedEnsemble : T.Ensemble
  orderedStart : T.InitialCondition
  randomStart : T.InitialCondition
  selectedFit : T.Fit

  pureSU2GaugeFields : T.Description → Prop
  fourDimensionalPeriodicHypercubicLattice : T.Description → Prop
  finiteLatticeSpacing :
    T.Description → T.LatticeSpacing → Prop
  linkCarriesSU2Element : T.Description → T.Link → Prop
  reversedLinkCarriesInverse : T.Description → T.Link → Prop
  wilsonPlaquetteAction :
    T.Description → T.Plaquette → Prop
  plaquetteDefinesGaugeActionQuantity :
    T.Description → T.Plaquette → T.GaugeQuantity → Prop
  closedLoopDefinesGaugeObservable :
    T.Description → T.Loop → T.GaugeQuantity → Prop
  represents :
    T.GaugeConfiguration → T.PhysicalConfiguration → Prop
  relatedByGaugeTransformation :
    T.GaugeTransformation →
      T.GaugeConfiguration → T.GaugeConfiguration → Prop
  gaugeQuantityValue :
    T.GaugeQuantity → T.GaugeConfiguration → T.GaugeValue
  compactInvariantGroupIntegration : T.Description → Prop
  exactLocalGaugeSymmetry : T.Description → Prop
  pathIntegralDefinesRegulatedQuantumTheory : T.Description → Prop
  gaugeFixingUsed : T.Description → Prop
  gaugeInvariantCorrelationsUnaffectedByGaugeFixing :
    T.Description → Prop

  heatBathUpdateAlgorithm :
    T.Description → T.Algorithm → Prop
  singleLinkUpdateHasBoltzmannWeight :
    T.Algorithm → T.Link → Prop
  equilibriumTarget :
    T.Description → T.Ensemble → Prop
  singleLinkUpdateSatisfiesDetailedBalance :
    T.Algorithm → T.Link → T.Ensemble → Prop
  heatBathConfigurationSpaceAccessible : T.Algorithm → Prop
  repeatedHeatBathUpdatesConvergeTo :
    T.Algorithm → T.Ensemble → Prop
  ensembleSimulatesEquilibrium :
    T.Algorithm → T.Ensemble → Prop
  selectedFiniteRunConverged :
    T.Algorithm → T.Ensemble → Prop
  runInitializedFrom :
    T.Algorithm → T.InitialCondition → Prop
  multipleLatticeSizesSimulated : T.Description → Prop

  classicalYangMillsLimitRecovered :
    T.Description → T.Description → Prop
  bareCouplingRelatedToLatticeParameter :
    T.Coupling → Prop
  perturbativeBetaFunctionCalculated :
    T.Description → Prop
  nonzeroFixedPointAvoided : T.Coupling → Prop
  asymptoticFreedomCutoffScalingPredicted :
    T.Coupling → T.LatticeSpacing → Prop

  calculationValidAt : T.Description → T.Regime → Prop
  largeStaticSourceLoop :
    T.SourceConfiguration → T.Loop → Prop
  surfaceSpansLoop : T.Surface → T.Loop → Prop
  positiveStringTension : T.StringTension → Prop
  wilsonLoopMeasured :
    T.Description → T.Loop → Prop
  loopExpectationValueAt :
    T.Description → T.Loop → Real
  minimumAreaValueAt : T.Surface → Real
  minimumPlaquetteCountAt : T.Surface → Nat
  loopPerimeterValueAt : T.Loop → Real
  areaLawRemainderValueAt : T.Loop → Real
  remainderIsOrderOfPerimeterAt : Real → Real → Prop
  latticeSpacingValueAt : T.LatticeSpacing → Real
  stringTensionValueAt : T.StringTension → Real
  loopSideLengthValueAt : T.Loop → Real
  fitConstantValueAt : T.Fit → Real
  fitPerimeterCoefficientValueAt : T.Fit → Real
  fitAreaCoefficientValueAt : T.Fit → Real
  loopExpectationHasAreaLaw :
    T.Description → T.Regime → T.Loop → T.Surface →
      T.StringTension → Prop
  linearlyRisingStaticPotential :
    T.Description → T.Regime → T.SourceConfiguration →
      T.StringTension → Prop
  staticSourcesConfined :
    T.Description → T.Regime → T.SourceConfiguration → Prop

  independentStartsAgree :
    T.InitialCondition → T.InitialCondition → Prop
  finiteSizeStabilityEstablished : T.Loop → Prop
  fitAppliedToLoopData : T.Fit → T.Loop → Prop
  fitExtractsDimensionlessStringTension :
    T.Fit → T.StringTension → Prop
  fitStatisticalUncertaintyAssessed : T.Fit → Prop
  areaTermSubdominantAtWeakCoupling : T.Fit → Prop
  accurateWeakCouplingTensionDetermination : T.Fit → Prop

  strongCouplingTensionPrediction :
    T.Coupling → T.StringTension → Prop
  perturbativeTensionScalingPrediction :
    T.Coupling → T.LatticeSpacing → T.StringTension → Prop
  stringTensionHeldFixed :
    T.StringTension → T.LatticeSpacing → Prop
  cutoffReduced : T.LatticeSpacing → Prop
  bareCouplingDecreasesLogarithmically : T.Coupling → Prop
  decreaseRateMatchesPerturbativePrediction : T.Coupling → Prop
  crossoverOutOfStrongCouplingObserved : T.Coupling → Prop
  finiteCouplingPhaseTransitionObserved : T.Description → Prop

  evidenceSupports : Prop → Prop
  confinementAndAsymptoticFreedomCoexist :
    T.Description → Prop
  paperEstablishesContinuumConfinement : T.Description → Prop
  paperProvesCoexistence : T.Description → Prop

/--
The regulated physical heat-bath process represented by the selected
equilibrium-sampling model.
-/
structure CreutzHeatBathSamplingProcess
    (T : CreutzTypes) where
  description : T.Description
  regime : T.Regime
  algorithm : T.Algorithm
  ensemble : T.Ensemble

namespace FiniteConditionalRun

open Filter PhysicsLogic.Framework.FiniteTransitionKernel
open scoped BigOperators Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
abbrev Configuration := Bool × Bool

/-- A finite conditional-Gibbs diagnostic, not an SU(2) lattice simulation. -/
def conditionalWeight (epsilon : Real) (spin neighbor : Bool) : Real :=
  if spin = neighbor then 1 - epsilon else epsilon
def target (epsilon : Real) (state : Configuration) : Real :=
  conditionalWeight epsilon state.1 state.2 / 2
def energy (epsilon : Real) (state : Configuration) : Real :=
  -Real.log (conditionalWeight epsilon state.1 state.2)

def firstUpdate (epsilon : Real) : FiniteTransitionKernel Configuration where
  transition before after := if after.2 = before.2 then conditionalWeight epsilon after.1 before.2 else 0
def secondUpdate (epsilon : Real) : FiniteTransitionKernel Configuration where
  transition before after := if after.1 = before.1 then conditionalWeight epsilon after.2 before.1 else 0
def sweep (epsilon : Real) := (firstUpdate epsilon).followedBy (secondUpdate epsilon)

def sign (spin : Bool) : Real := if spin then 1 else -1
def lastSpin (state : Configuration) : Real := sign state.2
def preparation (spin : Bool) (state : Configuration) : Real := if state = (spin, spin) then 1 else 0
def law (epsilon : Real) (spin : Bool) (steps : Nat) : Configuration -> Real :=
  (sweep epsilon).evolveSteps steps (preparation spin)
def rate (epsilon : Real) : Real := (1 - 2 * epsilon) ^ 2
def rowCoefficient (epsilon : Real) (state : Configuration) : Real :=
  (1 - 2 * epsilon) * sign state.1 * conditionalWeight epsilon state.2 state.1 / 2

theorem conditional_weights_are_positive (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2)
    (spin neighbor : Bool) : 0 < conditionalWeight epsilon spin neighbor := by
  unfold conditionalWeight
  split_ifs <;> linarith

theorem target_is_the_actual_gibbs_law (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2)
    (state : Configuration) :
    target epsilon state = Real.exp (-energy epsilon state) /
      ∑ state : Configuration, Real.exp (-energy epsilon state) := by
  have boltzmann (state : Configuration) :
      Real.exp (-energy epsilon state) = conditionalWeight epsilon state.1 state.2 := by
    simp [energy, Real.exp_log (conditional_weights_are_positive epsilon domain state.1 state.2)]
  simp_rw [boltzmann]
  rcases state with ⟨a, b⟩
  cases a <;> cases b <;> simp [target, conditionalWeight, Fintype.sum_prod_type] <;> ring

theorem target_is_normalized (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    NormalizedWeightsAt (target epsilon) := by
  constructor
  · intro state
    exact (div_pos (conditional_weights_are_positive epsilon domain state.1 state.2) (by norm_num)).le
  · simp [target, conditionalWeight, Fintype.sum_prod_type]
    ring

theorem both_preparations_are_normalized (spin : Bool) :
    NormalizedWeightsAt (preparation spin) := by
  constructor
  · intro state; unfold preparation; split_ifs <;> norm_num
  · cases spin <;> norm_num [preparation, Fintype.sum_prod_type]

theorem each_replacement_is_the_actual_conditional_gibbs_law (epsilon : Real) (before after : Configuration) :
    (firstUpdate epsilon).transition before after =
      if after.2 = before.2 then target epsilon after / ∑ spin : Bool, target epsilon (spin, before.2) else 0 := by
  rcases before with ⟨a, b⟩
  rcases after with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [firstUpdate, target, conditionalWeight] <;> ring

theorem the_second_replacement_is_the_actual_conditional_gibbs_law (epsilon : Real) (before after : Configuration) :
    (secondUpdate epsilon).transition before after =
      if after.1 = before.1 then target epsilon after / ∑ spin : Bool, target epsilon (before.1, spin) else 0 := by
  rcases before with ⟨a, b⟩
  rcases after with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [secondUpdate, target, conditionalWeight] <;> ring

theorem each_local_kernel_is_stochastic (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    (firstUpdate epsilon).StochasticAt ∧ (secondUpdate epsilon).StochasticAt := by
  constructor <;> constructor
  · intro before after
    change 0 ≤ if after.2 = before.2 then conditionalWeight epsilon after.1 before.2 else 0
    split_ifs
    · exact (conditional_weights_are_positive epsilon domain _ _).le
    · rfl
  · intro before
    rcases before with ⟨a, b⟩
    cases a <;> cases b <;> simp [firstUpdate, conditionalWeight, Fintype.sum_prod_type]
  · intro before after
    change 0 ≤ if after.1 = before.1 then conditionalWeight epsilon after.2 before.1 else 0
    split_ifs
    · exact (conditional_weights_are_positive epsilon domain _ _).le
    · rfl
  · intro before
    rcases before with ⟨a, b⟩
    cases a <;> cases b <;> simp [secondUpdate, conditionalWeight, Fintype.sum_prod_type]

theorem each_local_kernel_obeys_detailed_balance (epsilon : Real) :
    (firstUpdate epsilon).DetailedBalanceAt (target epsilon) ∧
      (secondUpdate epsilon).DetailedBalanceAt (target epsilon) := by
  constructor <;> intro before after
  all_goals
    rcases before with ⟨a, b⟩
    rcases after with ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [firstUpdate, secondUpdate, target, conditionalWeight] <;> ring

theorem the_sweep_has_the_actual_two_conditional_factors
    (epsilon : Real) (before after : Configuration) :
    (sweep epsilon).transition before after =
      conditionalWeight epsilon after.1 before.2 * conditionalWeight epsilon after.2 after.1 := by
  rcases before with ⟨a, b⟩
  rcases after with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [sweep, followedBy, firstUpdate, secondUpdate, conditionalWeight,
      Fintype.sum_prod_type]

theorem actual_conditional_sweep_has_positive_transition_probabilities
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) (before after : Configuration) :
    0 < (sweep epsilon).transition before after := by
  rw [the_sweep_has_the_actual_two_conditional_factors]
  exact mul_pos (conditional_weights_are_positive epsilon domain _ _)
    (conditional_weights_are_positive epsilon domain _ _)

theorem actual_conditional_sweep_is_a_nonvacuous_stationary_update
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    (sweep epsilon).NonvacuousFiniteStationaryUpdateAt (target epsilon) := by
  have stochastic := each_local_kernel_is_stochastic epsilon domain
  have balance := each_local_kernel_obeys_detailed_balance epsilon
  exact (sweep epsilon).normalized_stationary_updates_have_a_nonvacuous_transition
    (composition_preserves_stochastic_rows _ _ stochastic.1 stochastic.2)
    (target_is_normalized epsilon domain)
    (composition_preserves_a_common_stationary_law _ _ _
      (actual_detailed_balance_derives_stationarity _ stochastic.1 balance.1)
      (actual_detailed_balance_derives_stationarity _ stochastic.2 balance.2))

theorem detailed_balance_of_each_local_update_does_not_make_the_ordered_sweep_reversible :
    ((firstUpdate (1 / 4)).DetailedBalanceAt (target (1 / 4)) ∧
      (secondUpdate (1 / 4)).DetailedBalanceAt (target (1 / 4)) ∧
      (sweep (1 / 4)).NonvacuousFiniteStationaryUpdateAt (target (1 / 4))) ∧
    ¬(sweep (1 / 4)).DetailedBalanceAt (target (1 / 4)) := by
  refine ⟨⟨(each_local_kernel_obeys_detailed_balance _).1,
    (each_local_kernel_obeys_detailed_balance _).2,
    actual_conditional_sweep_is_a_nonvacuous_stationary_update _ (by norm_num)⟩, ?_⟩
  intro balance
  have mismatch := balance (true, true) (true, false)
  norm_num [the_sweep_has_the_actual_two_conditional_factors, target, conditionalWeight] at mismatch

theorem the_last_spin_is_an_actual_relaxation_mode (epsilon : Real) (state : Configuration) :
    (sweep epsilon).conditionalMean lastSpin state = rate epsilon * lastSpin state := by
  rcases state with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [conditionalMean, the_sweep_has_the_actual_two_conditional_factors,
      lastSpin, sign, conditionalWeight, rate, Fintype.sum_prod_type] <;> ring

theorem the_prepared_last_spin_mean (spin : Bool) :
    observableMean (preparation spin) lastSpin = sign spin := by
  cases spin <;> norm_num [observableMean, preparation, lastSpin, sign,
    Fintype.sum_prod_type]

theorem the_gibbs_last_spin_mean_is_zero (epsilon : Real) :
    observableMean (target epsilon) lastSpin = 0 := by
  simp [observableMean, target, conditionalWeight, lastSpin, sign,
    Fintype.sum_prod_type]

theorem the_actual_run_has_the_computed_last_spin_mean (epsilon : Real) (spin : Bool) (steps : Nat) :
    observableMean (law epsilon spin steps) lastSpin = rate epsilon ^ steps * sign spin := by
  rw [law, a_calculated_mode_has_the_actual_iterated_mean _ _ _ _ (the_last_spin_is_an_actual_relaxation_mode epsilon),
    the_prepared_last_spin_mean]

theorem physical_conditional_weights_give_a_strictly_contracting_mode
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    0 ≤ rate epsilon ∧ rate epsilon < 1 := by
  unfold rate
  constructor
  · positivity
  · nlinarith [sq_nonneg (1 - 2 * epsilon)]

theorem the_same_rows_determine_the_complete_distribution
    (epsilon : Real) (before after : Configuration) :
    (sweep epsilon).transition before after =
      target epsilon after + lastSpin before * rowCoefficient epsilon after := by
  rw [the_sweep_has_the_actual_two_conditional_factors]
  rcases before with ⟨a, b⟩
  rcases after with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [target, lastSpin, sign, rowCoefficient, conditionalWeight] <;> ring

theorem an_actual_step_uses_the_preceding_last_spin_mean
    (epsilon : Real) (weight : Configuration -> Real) (normalized : NormalizedWeightsAt weight)
    (state : Configuration) :
    (sweep epsilon).evolve weight state =
      target epsilon state + observableMean weight lastSpin * rowCoefficient epsilon state := by
  simp only [evolve, the_same_rows_determine_the_complete_distribution, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul, normalized.2, one_mul, observableMean]

theorem the_full_run_distribution_has_its_computed_relaxation_factor
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) (spin : Bool) (steps : Nat)
    (state : Configuration) :
    law epsilon spin (steps + 1) state =
      target epsilon state + rate epsilon ^ steps * sign spin * rowCoefficient epsilon state := by
  change (sweep epsilon).evolve (law epsilon spin steps) state = _
  have normalized : NormalizedWeightsAt (law epsilon spin steps) :=
    every_iterate_is_a_normalized_probability_law _ _
      (actual_conditional_sweep_is_a_nonvacuous_stationary_update epsilon domain).1
      (both_preparations_are_normalized spin) steps
  rw [an_actual_step_uses_the_preceding_last_spin_mean epsilon (law epsilon spin steps) normalized,
    the_actual_run_has_the_computed_last_spin_mean]

theorem the_actual_full_heat_bath_distribution_converges
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) (spin : Bool) (state : Configuration) :
    Tendsto (fun steps => law epsilon spin steps state) atTop (nhds (target epsilon state)) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  simp_rw [the_full_run_distribution_has_its_computed_relaxation_factor epsilon domain spin]
  have bounds := physical_conditional_weights_give_a_strictly_contracting_mode epsilon domain
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one bounds.1 bounds.2
  simpa using tendsto_const_nhds.add ((decay.mul_const (sign spin)).mul_const (rowCoefficient epsilon state))

def slowConditionalWeight (steps : Nat) : Real := 1 / (8 * ((steps : Real) + 1))

theorem slow_conditional_weight_is_physical (steps : Nat) :
    0 < slowConditionalWeight steps ∧ slowConditionalWeight steps < 1 / 2 := by
  have positive : 0 < slowConditionalWeight steps := by unfold slowConditionalWeight; positivity
  have upper : slowConditionalWeight steps ≤ 1 / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((steps : Real) + 1))).2
    have nonnegative := Nat.cast_nonneg (α := Real) steps
    nlinarith
  exact ⟨positive, by linarith⟩

theorem every_fixed_run_length_can_retain_an_actual_preparation_discrepancy (steps : Nat) :
    1 ≤ |observableMean (law (slowConditionalWeight steps) true steps) lastSpin -
      observableMean (law (slowConditionalWeight steps) false steps) lastSpin| := by
  have domain := slow_conditional_weight_is_physical steps
  have lower : (1 : Real) / 2 ≤ rate (slowConditionalWeight steps) ^ steps := by
    have bernoulli := one_add_mul_le_pow
      (show -2 ≤ -(2 * slowConditionalWeight steps) by linarith) (2 * steps)
    have product : 4 * (steps : Real) * slowConditionalWeight steps ≤ 1 / 2 := by
      unfold slowConditionalWeight
      rw [← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (by positivity : 0 < 8 * ((steps : Real) + 1))).2
      nlinarith
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_neg, ← sub_eq_add_neg] at bernoulli
    rw [rate, ← pow_mul]
    nlinarith
  rw [the_actual_run_has_the_computed_last_spin_mean, the_actual_run_has_the_computed_last_spin_mean]
  simp only [sign, Bool.false_eq_true, if_true, if_false, mul_one, mul_neg_one, sub_neg_eq_add]
  rw [abs_of_nonneg (by positivity)]
  linarith

/-- A full independent Gibbs draw is a comparison sampler, not the source local algorithm. -/
def independentReplacement (epsilon : Real) : FiniteTransitionKernel Configuration :=
  refresh (target epsilon) 1

theorem the_independent_replacement_has_the_same_gibbs_target
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    (independentReplacement epsilon).NonvacuousFiniteStationaryUpdateAt (target epsilon) :=
  refresh_preserves_a_normalized_target (target epsilon) 1 (by norm_num) (target_is_normalized epsilon domain)

theorem both_sampling_algorithms_have_the_same_actual_gibbs_marginals
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    (sweep epsilon).StationaryJointLawAt (target epsilon) ∧
      (independentReplacement epsilon).StationaryJointLawAt (target epsilon) :=
  ⟨a_stationary_update_has_the_actual_joint_law _ _
      (actual_conditional_sweep_is_a_nonvacuous_stationary_update epsilon domain),
    a_stationary_update_has_the_actual_joint_law _ _
      (the_independent_replacement_has_the_same_gibbs_target epsilon domain)⟩

theorem the_independent_replacement_actually_converges
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) (spin : Bool) (state : Configuration) :
    Tendsto (fun steps => (independentReplacement epsilon).evolveSteps steps (preparation spin) state)
      atTop (nhds (target epsilon state)) :=
  positive_refresh_probability_gives_actual_distribution_convergence _ _ 1 (by norm_num)
    (target_is_normalized epsilon domain) (both_preparations_are_normalized spin) state

theorem the_within_configuration_spin_correlation (epsilon : Real) :
    observableMean (target epsilon) (fun state => sign state.1 * sign state.2) = 1 - 2 * epsilon := by
  simp [observableMean, target, conditionalWeight, sign, Fintype.sum_prod_type]
  ring

theorem the_last_spin_has_unit_equilibrium_second_moment (epsilon : Real) :
    observableMean (target epsilon) (fun state => lastSpin state * lastSpin state) = 1 := by
  simp [observableMean, target, conditionalWeight, lastSpin, sign, Fintype.sum_prod_type]
  ring

theorem the_conditional_sweep_has_its_actual_adjacent_spin_correlation (epsilon : Real) :
    (sweep epsilon).laggedProductMean (target epsilon) lastSpin lastSpin = rate epsilon := by
  rw [a_calculated_mode_determines_the_actual_lagged_product _ _ _ _ _
    (the_last_spin_is_an_actual_relaxation_mode epsilon),
    the_last_spin_has_unit_equilibrium_second_moment, mul_one]

theorem the_independent_draw_has_zero_conditional_last_spin_mean (epsilon : Real) (state : Configuration) :
    (independentReplacement epsilon).conditionalMean lastSpin state = 0 * lastSpin state := by
  simp [independentReplacement, refresh, conditionalMean, target,
    conditionalWeight, lastSpin, sign, Fintype.sum_prod_type]

theorem the_independent_draw_has_zero_adjacent_spin_correlation (epsilon : Real) :
    (independentReplacement epsilon).laggedProductMean (target epsilon) lastSpin lastSpin = 0 := by
  rw [a_calculated_mode_determines_the_actual_lagged_product _ _ _ _ _
    (the_independent_draw_has_zero_conditional_last_spin_mean epsilon), zero_mul]

def EquilibratingGibbsComparison (epsilon : Real) : Prop :=
  (sweep epsilon).NonvacuousFiniteStationaryUpdateAt (target epsilon) ∧
    (independentReplacement epsilon).NonvacuousFiniteStationaryUpdateAt (target epsilon) ∧
      (sweep epsilon).StationaryJointLawAt (target epsilon) ∧
        (independentReplacement epsilon).StationaryJointLawAt (target epsilon) ∧
          ∀ spin state,
            Tendsto (fun steps => law epsilon spin steps state) atTop (nhds (target epsilon state)) ∧
              Tendsto (fun steps => (independentReplacement epsilon).evolveSteps steps (preparation spin) state)
                atTop (nhds (target epsilon state))

theorem actual_local_and_independent_samplers_realize_the_gibbs_comparison
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    EquilibratingGibbsComparison epsilon := by
  have joint := both_sampling_algorithms_have_the_same_actual_gibbs_marginals epsilon domain
  refine ⟨actual_conditional_sweep_is_a_nonvacuous_stationary_update epsilon domain,
    the_independent_replacement_has_the_same_gibbs_target epsilon domain, joint.1, joint.2, ?_⟩
  intro spin state
  exact ⟨the_actual_full_heat_bath_distribution_converges epsilon domain spin state,
    the_independent_replacement_actually_converges epsilon domain spin state⟩

theorem identical_gibbs_marginals_do_not_determine_update_index_correlations :
    EquilibratingGibbsComparison (1 / 4) ∧
      (sweep (1 / 4)).laggedProductMean (target (1 / 4)) lastSpin lastSpin ≠
        (independentReplacement (1 / 4)).laggedProductMean (target (1 / 4)) lastSpin lastSpin := by
  refine ⟨actual_local_and_independent_samplers_realize_the_gibbs_comparison _ (by norm_num), ?_⟩
  rw [the_conditional_sweep_has_its_actual_adjacent_spin_correlation,
    the_independent_draw_has_zero_adjacent_spin_correlation]
  norm_num [rate]

theorem within_configuration_correlations_are_not_update_index_correlations :
    observableMean (target (1 / 4)) (fun state => sign state.1 * sign state.2) = 1 / 2 ∧
      (sweep (1 / 4)).laggedProductMean (target (1 / 4)) lastSpin lastSpin = 1 / 4 ∧
      (independentReplacement (1 / 4)).laggedProductMean (target (1 / 4)) lastSpin lastSpin = 0 := by
  rw [the_within_configuration_spin_correlation,
    the_conditional_sweep_has_its_actual_adjacent_spin_correlation,
    the_independent_draw_has_zero_adjacent_spin_correlation]
  norm_num [rate]

theorem an_actual_heat_bath_sweep_is_not_deterministic_on_retained_link_states
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    ¬(sweep epsilon).DeterministicOnRetainedStates :=
  a_branching_row_excludes_deterministic_retained_state_evolution _ (true, true) (true, true) (false, false)
    (by decide) (actual_conditional_sweep_has_positive_transition_probabilities epsilon domain _ _)
    (actual_conditional_sweep_has_positive_transition_probabilities epsilon domain _ _)

theorem actual_heat_bath_update_separates_distribution_and_state_levels
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    (sweep epsilon).NonvacuousDistributionEvolutionWithRetainedBranchingAt (target epsilon) (true, true) :=
  actual_positive_branching_separates_distribution_and_state_evolution _ _ (true, true) (true, true) (false, false)
    (actual_conditional_sweep_is_a_nonvacuous_stationary_update epsilon domain)
    (by change 0 < (1 - epsilon) / 2; linarith [domain.2]) (by decide)
    (actual_conditional_sweep_has_positive_transition_probabilities epsilon domain _ _)
    (actual_conditional_sweep_has_positive_transition_probabilities epsilon domain _ _)

theorem heat_bath_branching_has_a_deterministic_larger_state_realization
    (epsilon : Real) (domain : 0 < epsilon ∧ epsilon < 1 / 2) :
    (EquilibratingGibbsComparison epsilon ∧
      (sweep epsilon).NonvacuousDistributionEvolutionWithRetainedBranchingAt (target epsilon) (true, true) ∧
      (sweep epsilon).DeterministicOneStepRealizationAt (target epsilon)) ∧
      ¬(sweep epsilon).retainedStepDynamics.ForwardDeterministic := by
  have active := actual_heat_bath_update_separates_distribution_and_state_levels epsilon domain
  exact ⟨⟨actual_local_and_independent_samplers_realize_the_gibbs_comparison epsilon domain,
    active, an_actual_stationary_joint_law_has_a_deterministic_one_step_realization
    _ _ active.1⟩, unique_distribution_evolution_does_not_remove_actual_retained_branching _ _ _ active⟩

theorem the_actual_second_sweep_has_nonzero_gibbs_transition_mass :
    ((sweep (1 / 4)).followedBy (sweep (1 / 4))).stepJointLaw (target (1 / 4))
      ((true, true), (false, false)) = 63 / 512 := by
  norm_num [stepJointLaw, followedBy, the_sweep_has_the_actual_two_conditional_factors,
    target, conditionalWeight, Fintype.sum_prod_type]

theorem one_step_realization_does_not_supply_the_next_gibbs_joint_law :
    (EquilibratingGibbsComparison (1 / 4) ∧
      (sweep (1 / 4)).DeterministicOneStepRealizationAt (target (1 / 4))) ∧
      (sweep (1 / 4)).twoCoordinateObservedJoint (target (1 / 4)) 2 ≠
        ((sweep (1 / 4)).followedBy (sweep (1 / 4))).stepJointLaw (target (1 / 4)) := by
  have active := actual_conditional_sweep_is_a_nonvacuous_stationary_update (1 / 4) (by norm_num)
  refine ⟨⟨actual_local_and_independent_samplers_realize_the_gibbs_comparison _ (by norm_num),
    an_actual_stationary_joint_law_has_a_deterministic_one_step_realization _ _ active⟩, ?_⟩
  exact (matching_one_step_statistics_does_not_supply_the_second_step_law _ _ (true, true) (false, false) active.1
    (by decide) (by rw [the_actual_second_sweep_has_nonzero_gibbs_transition_mass]; norm_num)).2

end
end FiniteConditionalRun

namespace MonteCarloGaugeFramework

variable {T : CreutzTypes}

def toGaugeRepresentationContext
    (framework : MonteCarloGaugeFramework T) :
    PhysicsLogic.Philosophy.SymmetryAndGauge.RepresentationContext
      T.GaugeConfiguration T.PhysicalConfiguration
        T.GaugeQuantity T.GaugeValue where
  represents := framework.represents
  relatedByRedundancy := fun first second =>
    ∃ transformation,
      framework.relatedByGaugeTransformation
        transformation first second
  valueAt := framework.gaugeQuantityValue

def toFiniteRegulatorGaugeInvarianceContext
    (framework : MonteCarloGaugeFramework T) :
    PhysicsLogic.Framework.FiniteRegulatorGaugeInvarianceContext
      T.Description T.LatticeSpacing T.GaugeConfiguration
        T.PhysicalConfiguration T.GaugeQuantity T.GaugeValue where
  representation := framework.toGaugeRepresentationContext
  selectedDescription := framework.latticeDescription
  selectedRegulator := framework.selectedSpacing
  selectedAction := framework.selectedGaugeActionQuantity
  selectedObservable := framework.selectedClosedLoopQuantity
  descriptionAt := fun _ => framework.latticeDescription
  finiteRegulatorAt := framework.finiteLatticeSpacing
  gaugeActionQuantityAt := fun description quantity =>
    framework.plaquetteDefinesGaugeActionQuantity
      description framework.selectedPlaquette quantity
  closedGaugeObservableAt := fun description quantity =>
    framework.closedLoopDefinesGaugeObservable
      description framework.selectedLoop quantity
  compactGaugeIntegrationAt :=
    framework.compactInvariantGroupIntegration
  gaugeFixingUnnecessaryAt := fun description =>
    ¬framework.gaugeFixingUsed description ∧
      framework.gaugeInvariantCorrelationsUnaffectedByGaugeFixing
        description

/--
Creutz's exact proof-free regulated `SU(2)` gauge model.

Primary-source anchors: journal pp. 2308-2311, especially Eqs. (2.1)-(2.11)
and (3.18), for the finite lattice, Wilson action, invariant group measure,
exact local gauge symmetry, and closed Wilson-loop quantity.
-/
def regulatedSU2GaugeModel
    (framework : MonteCarloGaugeFramework T) :
    FiniteRegulatorGaugeCalculationModel
      T.Description T.LatticeSpacing T.GaugeConfiguration
        T.PhysicalConfiguration T.GaugeQuantity T.GaugeValue :=
  framework.toFiniteRegulatorGaugeInvarianceContext.selectedCalculation

theorem regulated_su2_gauge_model_retains_paper_semantics
    (framework : MonteCarloGaugeFramework T) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.SelectedFiniteRegulatorGaugeDataAt
        framework.regulatedSU2GaugeModel :=
  rfl

/--
Creutz's finite-cutoff interpretation distinguishes the regulated pure
`SU(2)` theory, its action-and-Wilson-loop calculation, and the simulated
finite lattice construction.

Primary-source anchors: journal pp. 2308-2311 for the periodic four-
dimensional `SU(2)` lattice, Wilson action, invariant group integration,
exact local gauge symmetry, regulated path integral, and gauge-fixing
independence of gauge-invariant correlations.
-/
def toFiniteRegulatorGaugeInterpretation
    (framework : MonteCarloGaugeFramework T) :
    FiniteRegulatorGaugeInterpretation
      CreutzFiniteGaugeTheory CreutzFiniteGaugeWorld
        T.Description T.LatticeSpacing T.GaugeConfiguration
          T.PhysicalConfiguration T.GaugeQuantity T.GaugeValue where
  theoryUsesFiniteGaugeModel :=
    fun theory calculation =>
      theory = .regulatedPureSU2GaugeTheory ∧
        calculation = framework.regulatedSU2GaugeModel
  finiteGaugeModelRepresentsWorld :=
    fun calculation world =>
      world = .selectedRegulatedGaugeConstruction ∧
        calculation = framework.regulatedSU2GaugeModel
  theoryClaim := fun _ calculation claim =>
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeClaimHoldsAt calculation claim

def LatticeMonteCarloSetup
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.pureSU2GaugeFields framework.latticeDescription ∧
    framework.fourDimensionalPeriodicHypercubicLattice
        framework.latticeDescription ∧
      framework.finiteLatticeSpacing
          framework.latticeDescription framework.selectedSpacing ∧
        framework.linkCarriesSU2Element
            framework.latticeDescription framework.selectedLink ∧
          framework.reversedLinkCarriesInverse
              framework.latticeDescription framework.selectedLink ∧
            framework.wilsonPlaquetteAction
                framework.latticeDescription framework.selectedPlaquette ∧
              framework.plaquetteDefinesGaugeActionQuantity
                  framework.latticeDescription framework.selectedPlaquette
                    framework.selectedGaugeActionQuantity ∧
                framework.closedLoopDefinesGaugeObservable
                    framework.latticeDescription framework.selectedLoop
                      framework.selectedClosedLoopQuantity ∧
                  framework.compactInvariantGroupIntegration
                    framework.latticeDescription

def RegulatedGaugeCalculation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.LatticeMonteCarloSetup →
    framework.toGaugeRepresentationContext.InvariantQuantity
        framework.selectedGaugeActionQuantity ∧
      framework.toGaugeRepresentationContext.InvariantQuantity
          framework.selectedClosedLoopQuantity ∧
        framework.exactLocalGaugeSymmetry framework.latticeDescription ∧
          framework.pathIntegralDefinesRegulatedQuantumTheory
              framework.latticeDescription ∧
            (framework.toGaugeRepresentationContext.InvariantQuantity
                framework.selectedGaugeActionQuantity →
              framework.toGaugeRepresentationContext.InvariantQuantity
                framework.selectedClosedLoopQuantity →
                ¬framework.gaugeFixingUsed framework.latticeDescription ∧
                  framework.gaugeInvariantCorrelationsUnaffectedByGaugeFixing
                    framework.latticeDescription)

def RegulatedGaugeResult
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.toGaugeRepresentationContext.InvariantQuantity
      framework.selectedGaugeActionQuantity ∧
    framework.toGaugeRepresentationContext.InvariantQuantity
        framework.selectedClosedLoopQuantity ∧
      framework.exactLocalGaugeSymmetry framework.latticeDescription ∧
        framework.pathIntegralDefinesRegulatedQuantumTheory
            framework.latticeDescription ∧
          ¬framework.gaugeFixingUsed framework.latticeDescription ∧
            framework.gaugeInvariantCorrelationsUnaffectedByGaugeFixing
              framework.latticeDescription

theorem regulated_su2_path_integral_retains_exact_local_gauge_symmetry
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.RegulatedGaugeResult :=
  by
    have result := calculation setup
    have gaugeFixing :=
      result.2.2.2.2 result.1 result.2.1
    exact
      ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
        gaugeFixing⟩

theorem lattice_setup_realizes_shared_finite_regulator_setup
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.SelectedFiniteRegulatorGaugeSetupAt
        framework.regulatedSU2GaugeModel := by
  rcases setup with
    ⟨_pure, _lattice, finite, _link, _inverse, _action,
      actionQuantity, loopQuantity, compact⟩
  exact
    ⟨framework.regulated_su2_gauge_model_retains_paper_semantics,
      rfl, finite, actionQuantity, loopQuantity, compact⟩

theorem regulated_calculation_realizes_shared_quantity_invariance
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.GaugeInvarianceCalculationAt
        framework.latticeDescription framework.selectedSpacing
          framework.selectedGaugeActionQuantity
            framework.selectedClosedLoopQuantity := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨_descriptionAt, finite, actionQuantity, loopQuantity, compact⟩
  rcases setup with
    ⟨pure, lattice, _cachedFinite, link, inverse, action,
      _cachedActionQuantity, _cachedLoopQuantity, _cachedCompact⟩
  have localSetup : framework.LatticeMonteCarloSetup :=
    ⟨pure, lattice, finite, link, inverse, action, actionQuantity,
      loopQuantity, compact⟩
  have result := calculation localSetup
  exact ⟨result.1, result.2.1⟩

theorem invariant_group_integration_realizes_shared_gauge_fixing_bridge
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.GaugeFixingInterpretationBridgeAt
        framework.latticeDescription framework.selectedSpacing
          framework.selectedGaugeActionQuantity
            framework.selectedClosedLoopQuantity := by
  intro sharedSetup actionInvariant observableInvariant
  rcases sharedSetup with
    ⟨_descriptionAt, finite, actionQuantity, loopQuantity, compact⟩
  rcases setup with
    ⟨pure, lattice, _cachedFinite, link, inverse, action,
      _cachedActionQuantity, _cachedLoopQuantity, _cachedCompact⟩
  have localSetup : framework.LatticeMonteCarloSetup :=
    ⟨pure, lattice, finite, link, inverse, action, actionQuantity,
      loopQuantity, compact⟩
  have result := calculation localSetup
  exact result.2.2.2.2 actionInvariant observableInvariant

theorem regulated_su2_inputs_make_shared_gauge_invariance_route_applicable
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeRouteApplicableAt
        framework.latticeDescription framework.selectedSpacing
          framework.selectedGaugeActionQuantity
            framework.selectedClosedLoopQuantity := by
  let shared := framework.toFiniteRegulatorGaugeInvarianceContext
  exact
    shared.setup_calculation_and_bridge_make_route_applicable
      framework.regulated_su2_gauge_model_retains_paper_semantics
      (framework.lattice_setup_realizes_shared_finite_regulator_setup setup).2
      (framework.regulated_calculation_realizes_shared_quantity_invariance
        setup calculation)
      (framework
        |>.invariant_group_integration_realizes_shared_gauge_fixing_bridge
          setup calculation)

theorem regulated_su2_construction_realizes_shared_gauge_invariance
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.EstablishedFiniteRegulatorGaugeInvarianceAt
        framework.latticeDescription framework.selectedSpacing
          framework.selectedGaugeActionQuantity
            framework.selectedClosedLoopQuantity := by
  let shared := framework.toFiniteRegulatorGaugeInvarianceContext
  exact
    shared.applicable_route_establishes_finite_regulator_gauge_invariance
      (framework
        |>.regulated_su2_inputs_make_shared_gauge_invariance_route_applicable
          setup calculation)

/--
Primary-source anchor: journal p. 2309. The regulated `SU(2)` path integral
uses invariant group measure, its action has exact local gauge symmetry, and
gauge-invariant correlations are unchanged by gauge fixing while the cutoff
theory is defined without choosing a gauge. This theorem exposes that realized
finite-cutoff route directly.
-/
theorem regulated_su2_construction_exhibits_nonvacuous_shared_gauge_invariance
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.regulatedSU2GaugeModel
      |>.NonvacuousFiniteRegulatorGaugeInvarianceAt := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.established_invariance_exhibits_nonvacuous_finite_regulator_route
        (framework
          |>.regulated_su2_construction_realizes_shared_gauge_invariance
            setup calculation)

/--
The raw regulated-`SU(2)` route structurally explains the selected shared
action-and-loop phenomenon without consuming the established endpoint.
-/
theorem
    regulated_su2_inputs_realize_structural_finite_regulator_gauge_invariance_explanation
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        framework.regulatedSU2GaugeModel := by
  simpa [regulatedSU2GaugeModel,
    FiniteRegulatorGaugeInvarianceContext.selectedCalculation]
    using
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.applicable_route_realizes_structural_finite_regulator_gauge_invariance_explanation
          (framework
            |>.regulated_su2_inputs_make_shared_gauge_invariance_route_applicable
              setup calculation))

/-!
Creutz's source-sensitive relation preserves the route on journal
pp. 2308-2310: pure `SU(2)` links with inverse reversed links, the Wilson
plaquette action, invariant group measure, exact local gauge symmetry, the
regulated path integral, and the statement that gauge-invariant correlations
are unchanged by gauge fixing while the cutoff theory needs no chosen gauge.
The paper-local setup and calculation propositions retain those inputs and
outputs without storing a shared established endpoint.
-/
def creutzFiniteRegulatorGaugeDerivationObtains
    (framework : MonteCarloGaugeFramework T) :
    CreutzFiniteRegulatorGaugeDerivation → Prop
  | .pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence =>
      framework.LatticeMonteCarloSetup ∧
        framework.RegulatedGaugeCalculation

/--
Creutz's typed source derivation reconstructs the raw shared finite-regulator
route rather than storing an established gauge-invariance endpoint.
-/
theorem
    creutz_finite_regulator_gauge_source_derivation_makes_shared_route_applicable
    (framework : MonteCarloGaugeFramework T)
    (source :
      framework.creutzFiniteRegulatorGaugeDerivationObtains
        .pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.FiniteRegulatorGaugeRouteApplicableAt
        framework.latticeDescription framework.selectedSpacing
          framework.selectedGaugeActionQuantity
            framework.selectedClosedLoopQuantity := by
  rcases source with ⟨setup, calculation⟩
  exact
    framework.regulated_su2_inputs_make_shared_gauge_invariance_route_applicable
      setup calculation

/--
The original pure-`SU(2)`, invariant-measure, exact-symmetry, and
gauge-fixing-independence route realizes the source-sensitive shared
explanation without consuming the ordinary explanation or established shared
endpoint.
-/
theorem
    pure_su2_wilson_action_invariant_measure_and_gauge_fixing_independence_realize_source_structural_finite_regulator_gauge_invariance_explanation
    (framework : MonteCarloGaugeFramework T)
    (source :
      framework.creutzFiniteRegulatorGaugeDerivationObtains
        .pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        framework.regulatedSU2GaugeModel
        CreutzFiniteRegulatorGaugeDerivation.pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence
        framework.creutzFiniteRegulatorGaugeDerivationObtains := by
  have route :=
    framework
      |>.creutz_finite_regulator_gauge_source_derivation_makes_shared_route_applicable
        source
  simpa [regulatedSU2GaugeModel,
    FiniteRegulatorGaugeInvarianceContext.selectedCalculation]
    using
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.source_derivation_and_applicable_route_realize_source_structural_finite_regulator_gauge_invariance_explanation
          .pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence
          framework.creutzFiniteRegulatorGaugeDerivationObtains source route)

theorem regulated_su2_construction_realizes_every_regulated_gauge_claim
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    ∀ claim,
      FiniteRegulatorGaugeInvarianceContext.FiniteRegulatorGaugeRouteEstablishesClaim
          claim →
        (framework.toFiniteRegulatorGaugeInvarianceContext
          |>.FiniteRegulatorGaugeClaimHoldsAt
            framework.regulatedSU2GaugeModel claim) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.established_invariance_realizes_every_regulated_claim
        (framework
          |>.regulated_su2_construction_realizes_shared_gauge_invariance
            setup calculation)

/--
The exact regulated `SU(2)` model supplies theory/model and model/world
grounding independently of exact-symmetry, invariance, and gauge-fixing route
completion.
-/
theorem regulated_su2_gauge_model_inputs_establish_theory_model_grounding
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.TheoryModelGroundingAt
        framework.toFiniteRegulatorGaugeInterpretation
        .regulatedPureSU2GaugeTheory
        .selectedRegulatedGaugeConstruction
        framework.latticeDescription framework.selectedSpacing
        framework.selectedGaugeActionQuantity
        framework.selectedClosedLoopQuantity := by
  apply
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.theory_model_inputs_establish_grounding
        framework.toFiniteRegulatorGaugeInterpretation
  · exact framework.lattice_setup_realizes_shared_finite_regulator_setup setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim conclusion
    exact conclusion
  · intro _claim conclusion
    exact conclusion

theorem regulated_su2_construction_establishes_theory_model_grounded_gauge_invariance
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.TheoryModelGroundedFiniteRegulatorGaugeInvarianceAt
        framework.toFiniteRegulatorGaugeInterpretation
        .regulatedPureSU2GaugeTheory
        .selectedRegulatedGaugeConstruction
        framework.latticeDescription framework.selectedSpacing
        framework.selectedGaugeActionQuantity
        framework.selectedClosedLoopQuantity := by
  have established :=
    framework.regulated_su2_construction_realizes_shared_gauge_invariance
      setup calculation
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.established_invariance_and_grounding_establish_theory_model_grounded_invariance
        framework.toFiniteRegulatorGaugeInterpretation
        established
        (framework
          |>.regulated_su2_gauge_model_inputs_establish_theory_model_grounding
            setup)

theorem regulated_su2_construction_transfers_every_regulated_gauge_claim
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation) :
    ∀ claim,
      FiniteRegulatorGaugeInvarianceContext.FiniteRegulatorGaugeRouteEstablishesClaim
          claim →
        (framework.toFiniteRegulatorGaugeInvarianceContext
          |>.toTheoryModelContext
            framework.toFiniteRegulatorGaugeInterpretation
          |>.theoryEntails
            (finiteRegulatorGaugeTheoryAt
              CreutzFiniteGaugeTheory.regulatedPureSU2GaugeTheory
              framework.regulatedSU2GaugeModel)
            claim ()) ∧
          (framework.toFiniteRegulatorGaugeInvarianceContext
            |>.toTheoryModelContext
              framework.toFiniteRegulatorGaugeInterpretation
            |>.trueIn
              (finiteRegulatorGaugeWorldAt
                CreutzFiniteGaugeWorld.selectedRegulatedGaugeConstruction
                framework.regulatedSU2GaugeModel)
              claim ()) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.grounded_invariance_transfers_every_regulated_claim_to_theory_and_world
        (framework
          |>.regulated_su2_construction_establishes_theory_model_grounded_gauge_invariance
            setup calculation)

theorem regulated_su2_construction_and_orbit_completeness_establish_physical_gauge_values
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation)
    (represented :
      framework.toGaugeRepresentationContext.HasRepresentation)
    (oneOrbit :
      framework.toGaugeRepresentationContext
        |>.RepresentativesShareRedundancyOrbit) :
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.TheoryModelGroundedPhysicalGaugeValuesAt
        framework.toFiniteRegulatorGaugeInterpretation
        .regulatedPureSU2GaugeTheory
        .selectedRegulatedGaugeConstruction
        framework.latticeDescription framework.selectedSpacing
        framework.selectedGaugeActionQuantity
        framework.selectedClosedLoopQuantity := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.grounded_invariance_and_orbit_completeness_establish_physical_values
        (framework
          |>.regulated_su2_construction_establishes_theory_model_grounded_gauge_invariance
            setup calculation)
        represented
        oneOrbit

theorem regulated_su2_construction_and_orbit_completeness_realizes_every_shared_gauge_claim
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation)
    (represented :
      framework.toGaugeRepresentationContext.HasRepresentation)
    (oneOrbit :
      framework.toGaugeRepresentationContext
        |>.RepresentativesShareRedundancyOrbit) :
    ∀ claim,
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.FiniteRegulatorGaugeClaimHoldsAt
          framework.regulatedSU2GaugeModel claim) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.orbit_complete_physical_values_realize_every_shared_claim
        (framework
          |>.regulated_su2_construction_and_orbit_completeness_establish_physical_gauge_values
            setup calculation represented oneOrbit).1

theorem regulated_su2_construction_and_orbit_completeness_transfers_every_shared_gauge_claim
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LatticeMonteCarloSetup)
    (calculation : framework.RegulatedGaugeCalculation)
    (represented :
      framework.toGaugeRepresentationContext.HasRepresentation)
    (oneOrbit :
      framework.toGaugeRepresentationContext
        |>.RepresentativesShareRedundancyOrbit) :
    ∀ claim,
      (framework.toFiniteRegulatorGaugeInvarianceContext
        |>.toTheoryModelContext
          framework.toFiniteRegulatorGaugeInterpretation
        |>.theoryEntails
          (finiteRegulatorGaugeTheoryAt
            CreutzFiniteGaugeTheory.regulatedPureSU2GaugeTheory
            framework.regulatedSU2GaugeModel)
          claim ()) ∧
        (framework.toFiniteRegulatorGaugeInvarianceContext
          |>.toTheoryModelContext
            framework.toFiniteRegulatorGaugeInterpretation
          |>.trueIn
            (finiteRegulatorGaugeWorldAt
              CreutzFiniteGaugeWorld.selectedRegulatedGaugeConstruction
              framework.regulatedSU2GaugeModel)
            claim ()) := by
  exact
    framework.toFiniteRegulatorGaugeInvarianceContext
      |>.grounded_physical_values_transfer_every_shared_claim_to_theory_and_world
        (framework
          |>.regulated_su2_construction_and_orbit_completeness_establish_physical_gauge_values
            setup calculation represented oneOrbit)

/-- The condition belongs to every local replacement. Composition preserves
the target law, but does not in general preserve same-order detailed balance. -/
def heatBathUpdateSatisfiesDetailedBalance (framework : MonteCarloGaugeFramework T)
    (algorithm : T.Algorithm) (ensemble : T.Ensemble) : Prop :=
  ∀ link, framework.singleLinkUpdateSatisfiesDetailedBalance algorithm link ensemble

def HeatBathSetup
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.heatBathUpdateAlgorithm
      framework.latticeDescription framework.selectedAlgorithm ∧
    (∀ link, framework.singleLinkUpdateHasBoltzmannWeight
        framework.selectedAlgorithm link) ∧
      framework.equilibriumTarget
          framework.latticeDescription framework.selectedEnsemble ∧
        framework.heatBathUpdateSatisfiesDetailedBalance
          framework.selectedAlgorithm framework.selectedEnsemble ∧
          framework.heatBathConfigurationSpaceAccessible
            framework.selectedAlgorithm

theorem heat_bath_setup_retains_every_local_update
    (framework : MonteCarloGaugeFramework T) (setup : framework.HeatBathSetup) (link : T.Link) :
    framework.singleLinkUpdateHasBoltzmannWeight framework.selectedAlgorithm link ∧
      framework.singleLinkUpdateSatisfiesDetailedBalance
        framework.selectedAlgorithm link framework.selectedEnsemble :=
  ⟨setup.2.1 link, setup.2.2.2.1 link⟩

def HeatBathEquilibrationCalculation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.RegulatedGaugeResult →
    framework.HeatBathSetup →
      framework.repeatedHeatBathUpdatesConvergeTo
        framework.selectedAlgorithm framework.selectedEnsemble

def HeatBathEquilibriumInterpretation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.HeatBathSetup →
    framework.repeatedHeatBathUpdatesConvergeTo
        framework.selectedAlgorithm framework.selectedEnsemble →
      framework.ensembleSimulatesEquilibrium
        framework.selectedAlgorithm framework.selectedEnsemble

/--
Creutz's p. 2309 argument has two logically distinct imported pieces: the
full-support detailed-balance heat bath converges under repeated updates, and
that limiting ensemble is interpreted as the equilibrium ensemble used for
measurements. The latter is not stored as a sibling output that can bypass
the convergence premise.
-/
def HeatBathCalculation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.HeatBathEquilibrationCalculation ∧
    framework.HeatBathEquilibriumInterpretation

def EquilibriumSamplingResult
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.equilibriumTarget
      framework.latticeDescription framework.selectedEnsemble ∧
    framework.heatBathUpdateSatisfiesDetailedBalance
        framework.selectedAlgorithm framework.selectedEnsemble ∧
      framework.heatBathConfigurationSpaceAccessible
          framework.selectedAlgorithm ∧
        framework.repeatedHeatBathUpdatesConvergeTo
            framework.selectedAlgorithm framework.selectedEnsemble ∧
          framework.ensembleSimulatesEquilibrium
            framework.selectedAlgorithm framework.selectedEnsemble

theorem heat_bath_update_supplies_equilibrium_ensemble
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (calculation : framework.HeatBathCalculation) :
    framework.EquilibriumSamplingResult := by
  have convergence := calculation.1 gaugeResult setup
  exact
    ⟨setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2,
      convergence, calculation.2 setup convergence⟩

/-- The imported heat-bath argument retains its convergence calculation and
the later equilibrium interpretation as separate logical roles. -/
theorem heat_bath_route_retains_convergence_and_interpretation_roles
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (calculation : framework.HeatBathCalculation) :
    framework.repeatedHeatBathUpdatesConvergeTo
        framework.selectedAlgorithm framework.selectedEnsemble ∧
      (framework.HeatBathSetup →
        framework.repeatedHeatBathUpdatesConvergeTo
            framework.selectedAlgorithm framework.selectedEnsemble →
          framework.ensembleSimulatesEquilibrium
            framework.selectedAlgorithm framework.selectedEnsemble) :=
  ⟨calculation.1 gaugeResult setup, calculation.2⟩

def toEquilibriumSamplingContext
    (framework : MonteCarloGaugeFramework T) :
    EquilibriumSamplingContext
      T.Description T.Regime T.Algorithm T.Ensemble where
  selectedDescription := framework.latticeDescription
  selectedRegime := framework.finiteCutoffRegime
  selectedUpdate := framework.selectedAlgorithm
  selectedEnsemble := framework.selectedEnsemble
  validity := { validAt := framework.calculationValidAt }
  equilibriumTarget := framework.equilibriumTarget
  detailedBalance := framework.heatBathUpdateSatisfiesDetailedBalance
  targetSpaceAccessibleBy := fun algorithm _ =>
    framework.heatBathConfigurationSpaceAccessible algorithm
  repeatedUpdatesConvergeTo :=
    framework.repeatedHeatBathUpdatesConvergeTo
  updateProducesEquilibriumEnsemble := fun _ _ algorithm ensemble =>
    framework.ensembleSimulatesEquilibrium algorithm ensemble
  selectedFiniteRunConverged := framework.selectedFiniteRunConverged

/-- The exact proof-free shared model selected by Creutz's heat-bath route. -/
def heatBathEquilibriumSamplingModel
    (framework : MonteCarloGaugeFramework T) :
    EquilibriumSamplingModel
      T.Description T.Regime T.Algorithm T.Ensemble :=
  framework.toEquilibriumSamplingContext.selectedModel

theorem heat_bath_equilibrium_sampling_model_retains_paper_semantics
    (framework : MonteCarloGaugeFramework T) :
    framework.toEquilibriumSamplingContext
      |>.SelectedEquilibriumSamplingSemanticsAt
        framework.heatBathEquilibriumSamplingModel :=
  rfl

/--
Paper-local theory and world meanings of every shared equilibrium-sampling
claim. Representation retains the heat-bath construction and its single-link
Boltzmann weight, which are not consequences of the shared route.
-/
def toEquilibriumSamplingInterpretation
    (framework : MonteCarloGaugeFramework T) :
    EquilibriumSamplingInterpretation
      (MonteCarloGaugeFramework T)
      (CreutzHeatBathSamplingProcess T)
      T.Description T.Regime T.Algorithm T.Ensemble where
  theoryUsesEquilibriumSamplingModel := fun theory model =>
    theory = framework ∧
      model = framework.heatBathEquilibriumSamplingModel
  equilibriumSamplingModelRepresentsWorld := fun model world =>
    model = framework.heatBathEquilibriumSamplingModel ∧
      model.description = world.description ∧
        model.regime = world.regime ∧
          model.update = world.algorithm ∧
            model.ensemble = world.ensemble ∧
              framework.heatBathUpdateAlgorithm
                  model.description model.update ∧
                (∀ link, framework.singleLinkUpdateHasBoltzmannWeight
                    model.update link) ∧
                  (framework.toEquilibriumSamplingContext
                    |>.EquilibriumSamplingSetupAt model)
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      model = framework.heatBathEquilibriumSamplingModel ∧
        (framework.toEquilibriumSamplingContext
          |>.claimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    model = framework.heatBathEquilibriumSamplingModel ∧
      model.description = world.description ∧
        model.regime = world.regime ∧
          model.update = world.algorithm ∧
            model.ensemble = world.ensemble ∧
              framework.heatBathUpdateAlgorithm
                  model.description model.update ∧
                (∀ link, framework.singleLinkUpdateHasBoltzmannWeight
                    model.update link) ∧
                  (framework.toEquilibriumSamplingContext
                    |>.claimHoldsAt model claim)

theorem heat_bath_calculation_realizes_shared_equilibration
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (calculation : framework.HeatBathCalculation) :
    framework.toEquilibriumSamplingContext
      |>.EquilibrationCalculationAt
        framework.heatBathEquilibriumSamplingModel := by
  intro _
  exact calculation.1 gaugeResult setup

theorem heat_bath_interpretation_realizes_shared_equilibrium_bridge
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.HeatBathSetup)
    (calculation : framework.HeatBathCalculation) :
    framework.toEquilibriumSamplingContext
      |>.EquilibriumInterpretationBridgeAt
        framework.heatBathEquilibriumSamplingModel := by
  intro _ convergence
  exact calculation.2 setup convergence

theorem heat_bath_inputs_make_shared_equilibrium_sampling_route_applicable
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (calculation : framework.HeatBathCalculation) :
    framework.toEquilibriumSamplingContext
      |>.EquilibriumSamplingRouteApplicableAt
        framework.heatBathEquilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  have result :=
    framework.heat_bath_update_supplies_equilibrium_ensemble
      gaugeResult setup calculation
  have sharedSetup :
      shared.EquilibriumSamplingSetupAt
        framework.heatBathEquilibriumSamplingModel :=
    ⟨valid, result.1, result.2.1, result.2.2.1⟩
  have selected :=
    framework.heat_bath_equilibrium_sampling_model_retains_paper_semantics
  have sharedCalculation :=
    framework.heat_bath_calculation_realizes_shared_equilibration
      gaugeResult setup calculation
  have sharedBridge :=
    framework.heat_bath_interpretation_realizes_shared_equilibrium_bridge
      setup calculation
  exact
    shared.setup_calculation_and_bridge_make_route_applicable
      selected sharedSetup sharedCalculation sharedBridge

/--
The regulated heat-bath setup and paper-local calculation directly realize
the shared structural explanation without using the established or
nonvacuous shared endpoint.
-/
theorem heat_bath_inputs_realize_structural_equilibrium_sampling_explanation
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (calculation : framework.HeatBathCalculation) :
    framework.toEquilibriumSamplingContext
      |>.RouteStructuralEquilibriumSamplingExplanationAt
        framework.heatBathEquilibriumSamplingModel :=
  framework.toEquilibriumSamplingContext
    |>.applicable_route_realizes_structural_equilibrium_sampling_explanation
      (framework
        |>.heat_bath_inputs_make_shared_equilibrium_sampling_route_applicable
          gaugeResult setup valid calculation)

/--
Creutz's full-group single-link heat-bath setup, asymptotic equilibration
calculation, and later equilibrium interpretation retain separate logical
roles in the structural explanation. No finite-iteration certificate or
physical-time interpretation is added.

Primary-source anchor: p. 2309, Eq. (2.6) and the immediately following
detailed-balance and eventual-equilibration discussion.
-/
theorem heat_bath_components_realize_structural_equilibrium_sampling_explanation
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (equilibration : framework.HeatBathEquilibrationCalculation)
    (interpretation : framework.HeatBathEquilibriumInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.RouteStructuralEquilibriumSamplingExplanationAt
        framework.heatBathEquilibriumSamplingModel :=
  framework
    |>.heat_bath_inputs_realize_structural_equilibrium_sampling_explanation
      gaugeResult setup valid ⟨equilibration, interpretation⟩

/-!
Creutz's source relation preserves the p. 2309 route: the regulated SU(2)
lattice model, full-group conditional Boltzmann replacement of one link at a
time, detailed balance and target-space accessibility, repeated-update
equilibration, and the later equilibrium-ensemble interpretation.
-/
def creutzEquilibriumSamplingDerivationObtains
    (framework : MonteCarloGaugeFramework T) :
    CreutzEquilibriumSamplingDerivation -> Prop
  | .fullGroupSingleLinkHeatBathAndDetailedBalance =>
      framework.RegulatedGaugeResult ∧
        framework.HeatBathSetup ∧
          framework.calculationValidAt
              framework.latticeDescription framework.finiteCutoffRegime ∧
            framework.HeatBathEquilibrationCalculation ∧
              framework.HeatBathEquilibriumInterpretation

/-!
The conditional single-link heat bath realizes Creutz's source-sensitive
sampling explanation. It consumes neither the established shared endpoint
nor the source-neutral structural explanation.
-/
theorem
    full_group_single_link_heat_bath_realizes_source_structural_equilibrium_sampling_explanation
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (equilibration : framework.HeatBathEquilibrationCalculation)
    (interpretation : framework.HeatBathEquilibriumInterpretation) :
    framework.toEquilibriumSamplingContext
      |>.RouteSourceStructuralEquilibriumSamplingExplanationAt
        framework.heatBathEquilibriumSamplingModel
          .fullGroupSingleLinkHeatBathAndDetailedBalance
            framework.creutzEquilibriumSamplingDerivationObtains := by
  exact
    framework.toEquilibriumSamplingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_equilibrium_sampling_explanation
        .fullGroupSingleLinkHeatBathAndDetailedBalance
          framework.creutzEquilibriumSamplingDerivationObtains
            ⟨gaugeResult, setup, valid, equilibration, interpretation⟩
            (framework
              |>.heat_bath_inputs_make_shared_equilibrium_sampling_route_applicable
                gaugeResult setup valid ⟨equilibration, interpretation⟩)

theorem heat_bath_route_realizes_shared_equilibrium_sampling
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (calculation : framework.HeatBathCalculation) :
    framework.toEquilibriumSamplingContext
      |>.EstablishedEquilibriumSamplingAt
        framework.heatBathEquilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  exact
    shared.applicable_route_establishes_equilibrium_sampling
      (framework
        |>.heat_bath_inputs_make_shared_equilibrium_sampling_route_applicable
          gaugeResult setup valid calculation)

/--
Original paper p. 2309: successive entire-group heat-bath replacements,
Boltzmann weighting, detailed balance, target-space access, eventual
equilibration, and equilibrium interpretation exhibit one direct shared
equilibrium-sampling model. The theorem remains asymptotic and does not assert
that a selected finite simulation has converged.
-/
theorem heat_bath_route_exhibits_nonvacuous_shared_equilibrium_sampling
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (calculation : framework.HeatBathCalculation) :
    framework.heatBathEquilibriumSamplingModel
      |>.NonvacuousEquilibriumSamplingAt :=
  framework.toEquilibriumSamplingContext
    |>.established_sampling_exhibits_nonvacuous_equilibrium_sampling
      (framework.heat_bath_route_realizes_shared_equilibrium_sampling
        gaugeResult setup valid calculation)

/-- The heat bath solves only its selected asymptotic equilibrium-target problem. -/
theorem heat_bath_route_realizes_scoped_asymptotic_sampling_solution
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (calculation : framework.HeatBathCalculation) :
    framework.heatBathEquilibriumSamplingModel
      |>.toAsymptoticSamplingSolutionContext.SolvesAt
        framework.heatBathEquilibriumSamplingModel.update
          framework.heatBathEquilibriumSamplingModel ()
            (fun ensemble =>
              ensemble = framework.heatBathEquilibriumSamplingModel.ensemble) :=
  framework.heatBathEquilibriumSamplingModel
    |>.nonvacuous_equilibrium_sampling_realizes_scoped_mechanistic_success
      (framework
        |>.heat_bath_route_exhibits_nonvacuous_shared_equilibrium_sampling
          gaugeResult setup valid calculation)

/--
The regulated heat-bath construction and selected sampling setup ground the
model independently of repeated-update convergence.
-/
theorem heat_bath_model_inputs_establish_theory_model_grounding
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime) :
    framework.toEquilibriumSamplingContext
      |>.TheoryModelGroundingAt
        framework.toEquilibriumSamplingInterpretation
        framework
        ⟨framework.latticeDescription, framework.finiteCutoffRegime,
          framework.selectedAlgorithm, framework.selectedEnsemble⟩
        framework.heatBathEquilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  have sharedSetup :
      shared.EquilibriumSamplingSetupAt
        framework.heatBathEquilibriumSamplingModel :=
    ⟨valid, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2⟩
  have theoryUse :
      framework.toEquilibriumSamplingInterpretation
        |>.theoryUsesEquilibriumSamplingModel
          framework framework.heatBathEquilibriumSamplingModel :=
    ⟨rfl, rfl⟩
  have represents :
      framework.toEquilibriumSamplingInterpretation
        |>.equilibriumSamplingModelRepresentsWorld
          framework.heatBathEquilibriumSamplingModel
          ⟨framework.latticeDescription, framework.finiteCutoffRegime,
            framework.selectedAlgorithm, framework.selectedEnsemble⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, setup.1, setup.2.1, sharedSetup⟩
  apply
    shared.theory_model_inputs_establish_grounding
      framework.toEquilibriumSamplingInterpretation
  · exact
      ⟨framework
          |>.heat_bath_equilibrium_sampling_model_retains_paper_semantics,
        sharedSetup⟩
  · exact theoryUse
  · exact represents
  · intro _claim modelConclusion
    exact ⟨rfl, rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact
      ⟨rfl, rfl, rfl, rfl, rfl,
        setup.1, setup.2.1, modelConclusion⟩

theorem heat_bath_route_establishes_theory_model_grounded_equilibrium_sampling
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (calculation : framework.HeatBathCalculation) :
    framework.toEquilibriumSamplingContext
      |>.TheoryModelGroundedEquilibriumSamplingAt
        framework.toEquilibriumSamplingInterpretation
        framework
        ⟨framework.latticeDescription, framework.finiteCutoffRegime,
          framework.selectedAlgorithm, framework.selectedEnsemble⟩
        framework.heatBathEquilibriumSamplingModel := by
  let shared := framework.toEquilibriumSamplingContext
  have established :=
    framework.heat_bath_route_realizes_shared_equilibrium_sampling
      gaugeResult setup valid calculation
  exact
    shared
      |>.established_sampling_and_grounding_establish_theory_model_grounded_equilibrium_sampling
        framework.toEquilibriumSamplingInterpretation
        established
        (framework
          |>.heat_bath_model_inputs_establish_theory_model_grounding
            setup valid)

/--
The complete Creutz heat-bath route transfers every shared
equilibrium-sampling claim to both the regulated gauge theory and the
represented heat-bath sampling process.
-/
theorem heat_bath_route_transfers_every_shared_equilibrium_sampling_claim
    (framework : MonteCarloGaugeFramework T)
    (gaugeResult : framework.RegulatedGaugeResult)
    (setup : framework.HeatBathSetup)
    (valid :
      framework.calculationValidAt
        framework.latticeDescription framework.finiteCutoffRegime)
    (calculation : framework.HeatBathCalculation)
    (claim : EquilibriumSamplingClaim) :
    (framework.toEquilibriumSamplingContext.toTheoryModelContext
      framework.toEquilibriumSamplingInterpretation).theoryEntails
        (equilibriumSamplingTheoryAt
          framework framework.heatBathEquilibriumSamplingModel)
        claim () ∧
      (framework.toEquilibriumSamplingContext.toTheoryModelContext
        framework.toEquilibriumSamplingInterpretation).trueIn
          (equilibriumSamplingWorldAt
            ⟨framework.latticeDescription, framework.finiteCutoffRegime,
              framework.selectedAlgorithm, framework.selectedEnsemble⟩
            framework.heatBathEquilibriumSamplingModel)
          claim () := by
  have grounded :=
    framework.heat_bath_route_establishes_theory_model_grounded_equilibrium_sampling
      gaugeResult setup valid calculation
  exact
    framework.toEquilibriumSamplingContext
      |>.grounded_sampling_transfers_every_shared_claim grounded claim

def PerturbativeScalingSetup
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.classicalYangMillsLimitRecovered
      framework.latticeDescription framework.continuumDescription ∧
    framework.bareCouplingRelatedToLatticeParameter
      framework.selectedCoupling ∧
    framework.perturbativeBetaFunctionCalculated
      framework.continuumDescription ∧
    framework.nonzeroFixedPointAvoided framework.selectedCoupling

def PerturbativeScalingCalculation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.PerturbativeScalingSetup →
    framework.asymptoticFreedomCutoffScalingPredicted
      framework.selectedCoupling framework.selectedSpacing

theorem perturbative_rg_predicts_cutoff_dependence_conditionally
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.PerturbativeScalingSetup)
    (calculation : framework.PerturbativeScalingCalculation) :
    framework.asymptoticFreedomCutoffScalingPredicted
      framework.selectedCoupling framework.selectedSpacing :=
  calculation setup

def LoopTensionSetup
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.calculationValidAt
      framework.latticeDescription framework.finiteCutoffRegime ∧
    framework.largeStaticSourceLoop
      framework.selectedSources framework.selectedLoop ∧
    framework.surfaceSpansLoop
      framework.selectedSurface framework.selectedLoop ∧
    framework.positiveStringTension framework.selectedStringTension ∧
    framework.wilsonLoopMeasured
      framework.latticeDescription framework.selectedLoop

def ReliableLoopData
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.independentStartsAgree
      framework.orderedStart framework.randomStart ∧
    framework.finiteSizeStabilityEstablished framework.selectedLoop

/--
Journal p. 2312, equation (3.20): for the selected large contour, the
logarithm of the Wilson-loop expectation has leading term minus string
tension times minimum area, with a remainder explicitly imported as order of
the contour perimeter.
-/
def EquationThreeTwentyAreaLawFormulaAt
    (framework : MonteCarloGaugeFramework T) : Prop :=
  let expectation :=
    framework.loopExpectationValueAt
      framework.latticeDescription framework.selectedLoop
  let tension :=
    framework.stringTensionValueAt framework.selectedStringTension
  let area := framework.minimumAreaValueAt framework.selectedSurface
  let perimeter := framework.loopPerimeterValueAt framework.selectedLoop
  let remainder :=
    framework.areaLawRemainderValueAt framework.selectedLoop
  0 < expectation ∧
    0 < tension ∧
      0 ≤ area ∧
        0 ≤ perimeter ∧
          framework.remainderIsOrderOfPerimeterAt remainder perimeter ∧
            Real.log expectation = -(tension * area) + remainder

/--
Journal p. 2312, equation (3.21): the same area-law asymptotic in lattice
units, where the minimum physical area is a^2 times the minimum number of
plaquettes spanning the selected contour.
-/
def EquationThreeTwentyOneLatticeAreaFormulaAt
    (framework : MonteCarloGaugeFramework T) : Prop :=
  let expectation :=
    framework.loopExpectationValueAt
      framework.latticeDescription framework.selectedLoop
  let spacing :=
    framework.latticeSpacingValueAt framework.selectedSpacing
  let tension :=
    framework.stringTensionValueAt framework.selectedStringTension
  let plaquettes :=
    framework.minimumPlaquetteCountAt framework.selectedSurface
  let perimeter := framework.loopPerimeterValueAt framework.selectedLoop
  let remainder :=
    framework.areaLawRemainderValueAt framework.selectedLoop
  0 < spacing ∧
    framework.minimumAreaValueAt framework.selectedSurface =
      spacing ^ 2 * (plaquettes : Real) ∧
      framework.remainderIsOrderOfPerimeterAt remainder perimeter ∧
        Real.log expectation =
          -((spacing ^ 2 * tension) * (plaquettes : Real)) + remainder

/--
Journal p. 2313, equation (4.3): the selected square-loop fit keeps its
constant, perimeter, and area coefficients explicit rather than hiding the
fit behind a named predicate.
-/
def EquationFourThreeSquareLoopFitFormulaAt
    (framework : MonteCarloGaugeFramework T) : Prop :=
  let expectation :=
    framework.loopExpectationValueAt
      framework.latticeDescription framework.selectedLoop
  let side := framework.loopSideLengthValueAt framework.selectedLoop
  let constant := framework.fitConstantValueAt framework.selectedFit
  let perimeterCoefficient :=
    framework.fitPerimeterCoefficientValueAt framework.selectedFit
  let areaCoefficient :=
    framework.fitAreaCoefficientValueAt framework.selectedFit
  0 ≤ side ∧
    expectation =
      Real.exp
        (-(constant + perimeterCoefficient * side +
          areaCoefficient * side ^ 2))

/--
Journal p. 2314, equation (4.4): the fitted square-loop area coefficient is
identified with the dimensionless lattice string tension a^2 K.
-/
def EquationFourFourAreaCoefficientFormulaAt
    (framework : MonteCarloGaugeFramework T) : Prop :=
  let spacing :=
    framework.latticeSpacingValueAt framework.selectedSpacing
  let tension :=
    framework.stringTensionValueAt framework.selectedStringTension
  let areaCoefficient :=
    framework.fitAreaCoefficientValueAt framework.selectedFit
  0 < spacing ∧
    0 < tension ∧
      areaCoefficient = spacing ^ 2 * tension

def LoopFitCalculation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.LoopTensionSetup →
    framework.ReliableLoopData →
      framework.fitAppliedToLoopData
          framework.selectedFit framework.selectedLoop ∧
        framework.fitExtractsDimensionlessStringTension
            framework.selectedFit framework.selectedStringTension ∧
          framework.fitStatisticalUncertaintyAssessed framework.selectedFit ∧
            framework.loopExpectationHasAreaLaw
              framework.latticeDescription framework.finiteCutoffRegime
                framework.selectedLoop framework.selectedSurface
                  framework.selectedStringTension ∧
              framework.EquationThreeTwentyAreaLawFormulaAt ∧
                framework.EquationThreeTwentyOneLatticeAreaFormulaAt ∧
                  framework.EquationFourThreeSquareLoopFitFormulaAt ∧
                    framework.EquationFourFourAreaCoefficientFormulaAt

def LinearPotentialInterpretation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.loopExpectationHasAreaLaw
      framework.latticeDescription framework.finiteCutoffRegime
        framework.selectedLoop framework.selectedSurface
          framework.selectedStringTension →
    framework.linearlyRisingStaticPotential
      framework.latticeDescription framework.finiteCutoffRegime
        framework.selectedSources framework.selectedStringTension

def ConfinementInterpretation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.linearlyRisingStaticPotential
      framework.latticeDescription framework.finiteCutoffRegime
        framework.selectedSources framework.selectedStringTension →
    framework.staticSourcesConfined
      framework.latticeDescription framework.finiteCutoffRegime
        framework.selectedSources

def RegulatedConfinementResult
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.fitExtractsDimensionlessStringTension
      framework.selectedFit framework.selectedStringTension ∧
    framework.loopExpectationHasAreaLaw
        framework.latticeDescription framework.finiteCutoffRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedStringTension ∧
      framework.EquationThreeTwentyAreaLawFormulaAt ∧
        framework.EquationThreeTwentyOneLatticeAreaFormulaAt ∧
          framework.EquationFourThreeSquareLoopFitFormulaAt ∧
            framework.EquationFourFourAreaCoefficientFormulaAt ∧
              framework.linearlyRisingStaticPotential
                  framework.latticeDescription framework.finiteCutoffRegime
                    framework.selectedSources framework.selectedStringTension ∧
                framework.staticSourcesConfined
                  framework.latticeDescription framework.finiteCutoffRegime
                    framework.selectedSources

theorem fitted_loop_area_law_yields_confining_static_potential
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.RegulatedConfinementResult := by
  rcases calculation setup reliability with
    ⟨_fit, tension, _uncertainty, areaLaw, equationThreeTwenty,
      equationThreeTwentyOne, equationFourThree, equationFourFour⟩
  have linear := potentialBridge areaLaw
  exact
    ⟨tension, areaLaw, equationThreeTwenty, equationThreeTwentyOne,
      equationFourThree, equationFourFour, linear,
      confinementBridge linear⟩

/-- The finite-cutoff confinement result retains the displayed p. 2311
large-loop area-law formula rather than only a named area-law predicate. -/
theorem
    regulated_confinement_result_retains_equation_three_twenty_area_law
    (framework : MonteCarloGaugeFramework T)
    (result : framework.RegulatedConfinementResult) :
    framework.EquationThreeTwentyAreaLawFormulaAt := by
  rcases result with
    ⟨_tension, _areaLaw, formula, _latticeFormula, _fitFormula,
      _coefficientFormula, _linear, _confined⟩
  exact formula

/-- The finite-cutoff confinement result retains Creutz's lattice-unit
rewrite of the large-loop area law. -/
theorem
    regulated_confinement_result_retains_equation_three_twenty_one_lattice_area_law
    (framework : MonteCarloGaugeFramework T)
    (result : framework.RegulatedConfinementResult) :
    framework.EquationThreeTwentyOneLatticeAreaFormulaAt := by
  rcases result with
    ⟨_tension, _areaLaw, _areaFormula, formula, _fitFormula,
      _coefficientFormula, _linear, _confined⟩
  exact formula

/-- The finite-cutoff confinement result retains the square-loop fit used to
extract its area coefficient. -/
theorem
    regulated_confinement_result_retains_equation_four_three_square_loop_fit
    (framework : MonteCarloGaugeFramework T)
    (result : framework.RegulatedConfinementResult) :
    framework.EquationFourThreeSquareLoopFitFormulaAt := by
  rcases result with
    ⟨_tension, _areaLaw, _areaFormula, _latticeFormula, formula,
      _coefficientFormula, _linear, _confined⟩
  exact formula

/-- The finite-cutoff confinement result retains the identification of the
fit's area coefficient with a^2 K. -/
theorem
    regulated_confinement_result_retains_equation_four_four_area_coefficient
    (framework : MonteCarloGaugeFramework T)
    (result : framework.RegulatedConfinementResult) :
    framework.EquationFourFourAreaCoefficientFormulaAt := by
  rcases result with
    ⟨_tension, _areaLaw, _areaFormula, _latticeFormula, _fitFormula,
      formula, _linear, _confined⟩
  exact formula

def toLoopAreaConfinementContext
    (framework : MonteCarloGaugeFramework T) :
    LoopAreaConfinementContext
      T.Description T.Regime T.Loop T.Surface
        T.SourceConfiguration T.StringTension where
  selectedDescription := framework.latticeDescription
  selectedRegime := framework.finiteCutoffRegime
  selectedLoop := framework.selectedLoop
  selectedSurface := framework.selectedSurface
  selectedSources := framework.selectedSources
  selectedTension := framework.selectedStringTension
  validity := { validAt := framework.calculationValidAt }
  largeStaticSourceLoop := framework.largeStaticSourceLoop
  surfaceSpansLoop := framework.surfaceSpansLoop
  positiveStringTension := framework.positiveStringTension
  loopExpectationHasAreaLaw := framework.loopExpectationHasAreaLaw
  linearlyRisingStaticPotential :=
    framework.linearlyRisingStaticPotential
  staticSourcesConfined := framework.staticSourcesConfined

/-- Creutz's exact proof-free finite-cutoff loop-area model. -/
def finiteCutoffLoopAreaModel
    (framework : MonteCarloGaugeFramework T) :
    LoopAreaConfinementCalculationModel
      T.Description T.Regime T.Loop T.Surface
        T.SourceConfiguration T.StringTension :=
  framework.toLoopAreaConfinementContext.selectedCalculation

theorem finite_cutoff_loop_area_model_retains_paper_semantics
    (framework : MonteCarloGaugeFramework T) :
    framework.toLoopAreaConfinementContext
      |>.SelectedLoopAreaConfinementDataAt
        framework.finiteCutoffLoopAreaModel :=
  rfl

/--
Creutz's paper-local interpretation distinguishes the regulated pure SU(2)
theory, the measured finite-cutoff loop model, and the represented static
source configuration.

Primary-source anchors: journal p. 2312 and Eqs. (3.20)-(3.21) for the
loop-area/static-potential relation, and pp. 2313-2314 for the finite-cutoff
fit, positive string tension, and qualified confinement interpretation.
-/
def toLoopAreaConfinementInterpretation
    (framework : MonteCarloGaugeFramework T) :
    LoopAreaConfinementInterpretation
      CreutzConfinementTheory CreutzConfinementWorld
        T.Description T.Regime T.Loop T.Surface
          T.SourceConfiguration T.StringTension where
  theoryUsesLoopAreaModel :=
    fun theory calculation =>
      theory = .regulatedPureSU2GaugeTheory ∧
        calculation = framework.finiteCutoffLoopAreaModel
  loopAreaModelRepresentsWorld :=
    fun calculation world =>
      calculation = framework.finiteCutoffLoopAreaModel ∧
        world = .selectedFiniteCutoffStaticSources
  theoryClaim := fun _ calculation claim =>
    framework.toLoopAreaConfinementContext
      |>.LoopAreaConfinementClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toLoopAreaConfinementContext
      |>.LoopAreaConfinementClaimHoldsAt calculation claim

theorem loop_tension_setup_realizes_shared_loop_area_setup
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LoopTensionSetup) :
    framework.toLoopAreaConfinementContext
      |>.LoopAreaSetupAt
        framework.latticeDescription framework.finiteCutoffRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedSources framework.selectedStringTension :=
  ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1⟩

theorem loop_tension_setup_realizes_shared_selected_loop_area_setup
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LoopTensionSetup) :
    framework.toLoopAreaConfinementContext
      |>.SelectedLoopAreaConfinementSetupAt
        framework.finiteCutoffLoopAreaModel :=
  ⟨framework.finite_cutoff_loop_area_model_retains_paper_semantics,
    framework.loop_tension_setup_realizes_shared_loop_area_setup setup⟩

theorem loop_fit_realizes_shared_area_law_calculation
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation) :
    framework.toLoopAreaConfinementContext
      |>.AreaLawCalculationAt
        framework.latticeDescription framework.finiteCutoffRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedSources framework.selectedStringTension := by
  intro _
  exact (calculation setup reliability).2.2.2.1

theorem paper_interpretation_realizes_shared_linear_potential
    (framework : MonteCarloGaugeFramework T)
    (bridge : framework.LinearPotentialInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.LinearPotentialInterpretationBridgeAt
        framework.latticeDescription framework.finiteCutoffRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedSources framework.selectedStringTension := by
  intro _ areaLaw
  exact bridge areaLaw

theorem paper_interpretation_realizes_shared_confinement
    (framework : MonteCarloGaugeFramework T)
    (bridge : framework.ConfinementInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.ConfinementInterpretationBridgeAt
        framework.latticeDescription framework.finiteCutoffRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedSources framework.selectedStringTension := by
  intro _ _ linearPotential
  exact bridge linearPotential

/--
Creutz's regulated pure-`SU(2)` construction is the finite-cutoff
description used by the loop fit. Numerical validity remains an independent
paper-local premise rather than a consequence of exact gauge invariance.
-/
theorem regulated_gauge_construction_is_admissible_for_finite_cutoff_loop_regime
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LoopTensionSetup) :
    framework.toLoopAreaConfinementContext
      |>.FiniteGaugeConstructionAdmissibleForLoopRegimeAt
        framework.toFiniteRegulatorGaugeInvarianceContext
        framework.latticeDescription framework.selectedSpacing
        framework.selectedGaugeActionQuantity
        framework.selectedClosedLoopQuantity
        framework.finiteCutoffRegime := by
  intro _gaugeSetup _actionInvariant _observableInvariant _gaugeFixingFree
  exact setup.1

theorem loop_fit_inputs_make_shared_loop_area_route_applicable
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.LoopAreaConfinementRouteApplicableAt
        framework.latticeDescription framework.finiteCutoffRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedSources framework.selectedStringTension := by
  have establishedGauge :=
    framework.regulated_su2_construction_realizes_shared_gauge_invariance
      latticeSetup regulatedCalculation
  exact
    framework.toLoopAreaConfinementContext
      |>.compatible_finite_gauge_and_loop_calculations_make_route_applicable
      framework.toFiniteRegulatorGaugeInvarianceContext
      framework.finite_cutoff_loop_area_model_retains_paper_semantics
      establishedGauge
      (framework
        |>.regulated_gauge_construction_is_admissible_for_finite_cutoff_loop_regime
          setup)
      setup.2.1 setup.2.2.1 setup.2.2.2.1
      (framework.loop_fit_realizes_shared_area_law_calculation
        setup reliability calculation)
      (framework.paper_interpretation_realizes_shared_linear_potential
        potentialBridge)
      (framework.paper_interpretation_realizes_shared_confinement
        confinementBridge)

theorem monte_carlo_route_realizes_shared_loop_area_confinement
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.EstablishedLoopAreaConfinementAt
        framework.latticeDescription framework.finiteCutoffRegime
          framework.selectedLoop framework.selectedSurface
            framework.selectedSources framework.selectedStringTension := by
  let shared := framework.toLoopAreaConfinementContext
  exact
    shared.applicable_route_establishes_loop_area_confinement
      (framework.loop_fit_inputs_make_shared_loop_area_route_applicable
        latticeSetup regulatedCalculation setup reliability calculation
          potentialBridge confinementBridge)

/--
Creutz's finite-cutoff Monte Carlo route directly realizes the selected
loop-area physics: the Wilson-loop falloff supplies the string-tension area
law, and the paper-local interpretations turn that same selected datum into a
linear static-source potential and qualified confinement claim.

Primary-source anchors: journal p. 2312, Eqs. (3.18)-(3.24), for large
contours, minimum area, string tension, and the strong-coupling comparison;
journal pp. 2313-2314 for the measured loop fit and its qualified
confinement interpretation.
-/
theorem monte_carlo_route_exhibits_nonvacuous_shared_loop_area_confinement
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.finiteCutoffLoopAreaModel
      |>.NonvacuousLoopAreaConfinementAt := by
  simpa [finiteCutoffLoopAreaModel,
    LoopAreaConfinementContext.selectedCalculation]
    using
      (framework.toLoopAreaConfinementContext
        |>.established_confinement_exhibits_nonvacuous_loop_area_route
          (framework.monte_carlo_route_realizes_shared_loop_area_confinement
            latticeSetup regulatedCalculation setup reliability calculation
              potentialBridge confinementBridge))

/--
Creutz's fitted Wilson-loop area law and separate potential and confinement
interpretations realize the shared structural explanation at the selected
finite-cutoff static-source datum.
-/
theorem monte_carlo_route_realizes_structural_confinement_explanation
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.DirectStructuralLoopAreaConfinementExplanationAt
        framework.finiteCutoffLoopAreaModel := by
  simpa [finiteCutoffLoopAreaModel,
    LoopAreaConfinementContext.selectedCalculation]
    using
      (framework.toLoopAreaConfinementContext
        |>.applicable_route_realizes_structural_loop_area_confinement_explanation
          (framework.loop_fit_inputs_make_shared_loop_area_route_applicable
            latticeSetup regulatedCalculation setup reliability calculation
              potentialBridge confinementBridge))

/--
Creutz's source-order route retains the regulated pure-SU(2) construction as
direct content of the finite-cutoff confinement endpoint.
-/
theorem
    monte_carlo_route_exhibits_nonvacuous_finite_gauge_supported_loop_area_confinement
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt
        framework.toFiniteRegulatorGaugeInvarianceContext
        framework.latticeDescription framework.selectedSpacing
        framework.selectedGaugeActionQuantity
        framework.selectedClosedLoopQuantity
        framework.finiteCutoffRegime framework.selectedLoop
        framework.selectedSurface framework.selectedSources
        framework.selectedStringTension := by
  have establishedGauge :=
    framework.regulated_su2_construction_realizes_shared_gauge_invariance
      latticeSetup regulatedCalculation
  exact
    framework.toLoopAreaConfinementContext
      |>.compatible_finite_gauge_and_loop_calculations_exhibit_nonvacuous_finite_gauge_supported_confinement
        framework.toFiniteRegulatorGaugeInvarianceContext
        framework.finite_cutoff_loop_area_model_retains_paper_semantics
        establishedGauge
        (framework
          |>.regulated_gauge_construction_is_admissible_for_finite_cutoff_loop_regime
            setup)
        setup.2.1 setup.2.2.1 setup.2.2.2.1
        (framework.loop_fit_realizes_shared_area_law_calculation
          setup reliability calculation)
        (framework.paper_interpretation_realizes_shared_linear_potential
          potentialBridge)
        (framework.paper_interpretation_realizes_shared_confinement
          confinementBridge)

theorem monte_carlo_route_realizes_every_shared_loop_area_claim
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    ∀ claim,
      framework.toLoopAreaConfinementContext
        |>.LoopAreaConfinementClaimHoldsAt
          (loopAreaConfinementCalculationModelAt
            framework.toLoopAreaConfinementContext
              framework.latticeDescription framework.finiteCutoffRegime
              framework.selectedLoop framework.selectedSurface
                framework.selectedSources framework.selectedStringTension)
          claim :=
  framework.toLoopAreaConfinementContext
    |>.established_confinement_realizes_every_finite_regime_claim
      (framework.monte_carlo_route_realizes_shared_loop_area_confinement
        latticeSetup regulatedCalculation setup reliability calculation
          potentialBridge confinementBridge)

/--
Creutz's exact finite-cutoff model, theory-use bridge, world-representation
bridge, and conditional claim transfers establish grounding independently of
the numerical fit and confinement route.
-/
theorem finite_cutoff_loop_area_model_inputs_establish_theory_model_grounding
    (framework : MonteCarloGaugeFramework T)
    (setup : framework.LoopTensionSetup) :
    framework.toLoopAreaConfinementContext
      |>.TheoryModelGroundingAt
        framework.toLoopAreaConfinementInterpretation
        .regulatedPureSU2GaugeTheory
        .selectedFiniteCutoffStaticSources
        framework.latticeDescription framework.finiteCutoffRegime
        framework.selectedLoop framework.selectedSurface
        framework.selectedSources framework.selectedStringTension := by
  apply
    framework.toLoopAreaConfinementContext
      |>.theory_model_inputs_establish_grounding
        framework.toLoopAreaConfinementInterpretation
  · exact
      framework.loop_tension_setup_realizes_shared_selected_loop_area_setup
        setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

/--
Creutz's regulated gauge construction, reliable loop fit, and paper-local
interpretation establish a theory/model/world grounded finite-cutoff
confinement result. The theorem does not promote the result to the continuum.
-/
theorem monte_carlo_route_establishes_theory_model_grounded_confinement
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.TheoryModelGroundedLoopAreaConfinementAt
        framework.toLoopAreaConfinementInterpretation
        .regulatedPureSU2GaugeTheory
        .selectedFiniteCutoffStaticSources
        framework.latticeDescription framework.finiteCutoffRegime
        framework.selectedLoop framework.selectedSurface
        framework.selectedSources framework.selectedStringTension := by
  have established :=
    framework.monte_carlo_route_realizes_shared_loop_area_confinement
      latticeSetup regulatedCalculation setup reliability calculation
        potentialBridge confinementBridge
  exact
    framework.toLoopAreaConfinementContext
      |>.established_confinement_and_grounding_establish_theory_model_grounded_confinement
        framework.toLoopAreaConfinementInterpretation
        established
        (framework
          |>.finite_cutoff_loop_area_model_inputs_establish_theory_model_grounding
            setup)

theorem monte_carlo_route_transfers_every_shared_loop_area_claim
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (setup : framework.LoopTensionSetup)
    (reliability : framework.ReliableLoopData)
    (calculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    ∀ claim,
      (framework.toLoopAreaConfinementContext
        |>.toTheoryModelContext framework.toLoopAreaConfinementInterpretation
        |>.theoryEntails
          (loopAreaConfinementTheoryAt
            CreutzConfinementTheory.regulatedPureSU2GaugeTheory
            framework.finiteCutoffLoopAreaModel)
          claim ()) ∧
        (framework.toLoopAreaConfinementContext
          |>.toTheoryModelContext
            framework.toLoopAreaConfinementInterpretation
          |>.trueIn
            (loopAreaConfinementWorldAt
              CreutzConfinementWorld.selectedFiniteCutoffStaticSources
              framework.finiteCutoffLoopAreaModel)
            claim ()) :=
  framework.toLoopAreaConfinementContext
    |>.grounded_confinement_transfers_all_finite_regime_claims_to_theory_and_world
      (framework
        |>.monte_carlo_route_establishes_theory_model_grounded_confinement
          latticeSetup regulatedCalculation setup reliability calculation
            potentialBridge confinementBridge)

def NumericalReliabilitySetup
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.runInitializedFrom
      framework.selectedAlgorithm framework.orderedStart ∧
    framework.runInitializedFrom
        framework.selectedAlgorithm framework.randomStart ∧
      framework.multipleLatticeSizesSimulated
        framework.latticeDescription

def NumericalReliabilityCalculation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.EquilibriumSamplingResult →
    framework.NumericalReliabilitySetup →
      framework.ReliableLoopData

/-!
The source relation retains Creutz's equilibrium output, ordered/random-start
comparison, finite-size study, selected finite-cutoff loop observable, fit,
statistical-error assessment, and extracted string tension on pp. 2312-2314.
It contains no shared numerical route, established endpoint, or explanation.
-/
def creutzValidatedNumericalPredictionDerivationObtains
    (framework : MonteCarloGaugeFramework T) :
    CreutzValidatedNumericalPredictionDerivation → Prop
  | .equilibriumCheckedFiniteSizeWilsonLoopFit =>
      framework.EquilibriumSamplingResult ∧
        framework.NumericalReliabilitySetup ∧
          framework.NumericalReliabilityCalculation ∧
            framework.LoopTensionSetup ∧
              framework.LoopFitCalculation

def toValidatedNumericalPredictionContext
    (framework : MonteCarloGaugeFramework T) :
    ValidatedNumericalPredictionContext
      T.Description T.Algorithm T.Regime T.Loop T.StringTension where
  selectedSystem := framework.latticeDescription
  selectedRun := framework.selectedAlgorithm
  selectedRegime := framework.finiteCutoffRegime
  selectedObservable := framework.selectedLoop
  selectedReportedValue := framework.selectedStringTension
  predictions :=
    { observableIn := fun loop regime =>
        loop = framework.selectedLoop ∧
          regime = framework.finiteCutoffRegime
      predicts := fun descriptionAndRun loop tension =>
        descriptionAndRun.1 = framework.latticeDescription ∧
          descriptionAndRun.2 = framework.selectedAlgorithm ∧
            loop = framework.selectedLoop ∧
              framework.loopExpectationHasAreaLaw
                framework.latticeDescription framework.finiteCutoffRegime
                  framework.selectedLoop framework.selectedSurface tension }
  validity :=
    { validAt := fun descriptionAndRun regime =>
        descriptionAndRun.1 = framework.latticeDescription ∧
          descriptionAndRun.2 = framework.selectedAlgorithm ∧
            regime = framework.finiteCutoffRegime ∧
              framework.calculationValidAt
                framework.latticeDescription
                  framework.finiteCutoffRegime }
  observableSelectedAt := fun loop description algorithm regime =>
    description = framework.latticeDescription ∧
      algorithm = framework.selectedAlgorithm ∧
        loop = framework.selectedLoop ∧
          regime = framework.finiteCutoffRegime ∧
            framework.wilsonLoopMeasured
              framework.latticeDescription framework.selectedLoop
  numericalProtocolAt := fun description algorithm regime =>
    description = framework.latticeDescription ∧
      algorithm = framework.selectedAlgorithm ∧
        regime = framework.finiteCutoffRegime ∧
          framework.NumericalReliabilitySetup
  validationChecksPassAt := fun description algorithm regime =>
    description = framework.latticeDescription ∧
      algorithm = framework.selectedAlgorithm ∧
        regime = framework.finiteCutoffRegime ∧
          framework.ReliableLoopData
  reliableForObservableAt := fun description algorithm loop regime =>
    description = framework.latticeDescription ∧
      algorithm = framework.selectedAlgorithm ∧
        loop = framework.selectedLoop ∧
          regime = framework.finiteCutoffRegime ∧
            framework.ReliableLoopData
  numericalCalculationAt :=
    fun description algorithm loop tension regime =>
      description = framework.latticeDescription ∧
        algorithm = framework.selectedAlgorithm ∧
          loop = framework.selectedLoop ∧
            tension = framework.selectedStringTension ∧
              regime = framework.finiteCutoffRegime ∧
                framework.fitAppliedToLoopData
                    framework.selectedFit framework.selectedLoop ∧
                  framework.fitExtractsDimensionlessStringTension
                      framework.selectedFit
                        framework.selectedStringTension ∧
                    framework.fitStatisticalUncertaintyAssessed
                        framework.selectedFit ∧
                      framework.loopExpectationHasAreaLaw
                        framework.latticeDescription
                          framework.finiteCutoffRegime
                            framework.selectedLoop
                              framework.selectedSurface tension
  numericalResultRepresentsPredictionAt :=
    fun description algorithm loop tension regime =>
      description = framework.latticeDescription ∧
        algorithm = framework.selectedAlgorithm ∧
          loop = framework.selectedLoop ∧
            tension = framework.selectedStringTension ∧
              regime = framework.finiteCutoffRegime ∧
                framework.loopExpectationHasAreaLaw
                  framework.latticeDescription
                    framework.finiteCutoffRegime
                      framework.selectedLoop framework.selectedSurface
                        tension

def validatedNumericalModel
    (framework : MonteCarloGaugeFramework T) :
    ValidatedNumericalCalculationModel
      T.Description T.Algorithm T.Regime T.Loop T.StringTension :=
  framework.toValidatedNumericalPredictionContext.selectedModel

theorem validated_numerical_model_retains_paper_semantics
    (framework : MonteCarloGaugeFramework T) :
    framework.toValidatedNumericalPredictionContext
      |>.SelectedValidatedNumericalSemanticsAt
        framework.validatedNumericalModel :=
  rfl

def toValidatedNumericalInterpretation
    (framework : MonteCarloGaugeFramework T) :
    ValidatedNumericalInterpretation
      CreutzValidatedNumericalTheory CreutzValidatedNumericalWorld
      T.Description T.Algorithm T.Regime T.Loop T.StringTension where
  theoryUsesValidatedNumericalModel := fun theory calculation =>
    theory = .finiteCutoffMonteCarloGaugeTheory ∧
      calculation = framework.validatedNumericalModel ∧
        framework.LoopTensionSetup
  validatedNumericalModelRepresentsWorld := fun calculation world =>
    calculation = framework.validatedNumericalModel ∧
      world = .selectedFiniteCutoffLoopMeasurement ∧
        framework.LoopTensionSetup
  theoryClaim := fun _ calculation claim =>
    framework.toValidatedNumericalPredictionContext
      |>.ValidatedNumericalClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toValidatedNumericalPredictionContext
      |>.ValidatedNumericalClaimHoldsAt calculation claim

theorem independent_starts_and_size_stability_support_selected_loop_data
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (setup : framework.NumericalReliabilitySetup)
    (calculation : framework.NumericalReliabilityCalculation) :
    framework.ReliableLoopData :=
  calculation equilibrium setup

/--
Raw source premises for Creutz 1980, journal pp. 2312-2314. The regulated
Monte Carlo construction, equilibrium-backed finite-run checks, selected
loop/surface/tension setup, finite-loop fit, and separate potential and
confinement interpretations remain explicit. No established shared loop-area
endpoint or continuum-confinement claim is stored.
-/
def CreutzLoopAreaConfinementDerivationObtains
    (framework : MonteCarloGaugeFramework T) :
    CreutzLoopAreaConfinementDerivation → Prop
  | .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation =>
      framework.LatticeMonteCarloSetup ∧
        framework.RegulatedGaugeCalculation ∧
          framework.EquilibriumSamplingResult ∧
            framework.NumericalReliabilitySetup ∧
              framework.NumericalReliabilityCalculation ∧
                framework.LoopTensionSetup ∧
                  framework.LoopFitCalculation ∧
                    framework.LinearPotentialInterpretation ∧
                      framework.ConfinementInterpretation

/--
Creutz's equilibrium-backed numerical loop fit realizes a source-sensitive
explanation of the selected finite-cutoff confinement result. Reliability is
derived from the ordered/random-start and finite-size checks before the
shared route is assembled.
-/
theorem
    loop_fit_source_inputs_realize_source_structural_loop_area_confinement_explanation
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation : framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.SourceStructuralLoopAreaConfinementExplanationAt
        framework.finiteCutoffLoopAreaModel
        .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation
        framework.CreutzLoopAreaConfinementDerivationObtains := by
  have reliability :=
    framework.independent_starts_and_size_stability_support_selected_loop_data
      equilibrium reliabilitySetup reliabilityCalculation
  have sourceRealized :
      framework.CreutzLoopAreaConfinementDerivationObtains
        .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation :=
    ⟨latticeSetup, regulatedCalculation, equilibrium, reliabilitySetup,
      reliabilityCalculation, loopSetup, fitCalculation, potentialBridge,
        confinementBridge⟩
  simpa [finiteCutoffLoopAreaModel,
    LoopAreaConfinementContext.selectedCalculation]
    using
      (framework.toLoopAreaConfinementContext
        |>.source_derivation_and_applicable_route_realize_source_structural_loop_area_confinement_explanation
          .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation
          framework.CreutzLoopAreaConfinementDerivationObtains sourceRealized
          (framework.loop_fit_inputs_make_shared_loop_area_route_applicable
            latticeSetup regulatedCalculation loopSetup reliability
              fitCalculation potentialBridge confinementBridge))

/--
Creutz's finite-cutoff source route retains both source-sensitive stages: the
pure-SU(2) regulated gauge construction and the later equilibrium-backed loop
fit explanation. This keeps the finite-cutoff gauge provenance visible
without promoting gauge invariance or numerical reliability alone into a
confinement result.
-/
theorem
    loop_fit_source_inputs_realize_source_gauge_and_loop_area_explanations
    (framework : MonteCarloGaugeFramework T)
    (latticeSetup : framework.LatticeMonteCarloSetup)
    (regulatedCalculation : framework.RegulatedGaugeCalculation)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation : framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation)
    (potentialBridge : framework.LinearPotentialInterpretation)
    (confinementBridge : framework.ConfinementInterpretation) :
    (framework.toFiniteRegulatorGaugeInvarianceContext
      |>.DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt
        framework.regulatedSU2GaugeModel
        CreutzFiniteRegulatorGaugeDerivation.pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence
        framework.creutzFiniteRegulatorGaugeDerivationObtains) ∧
      (framework.toLoopAreaConfinementContext
        |>.SourceStructuralLoopAreaConfinementExplanationAt
          framework.finiteCutoffLoopAreaModel
          .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation
          framework.CreutzLoopAreaConfinementDerivationObtains) :=
  ⟨framework
      |>.pure_su2_wilson_action_invariant_measure_and_gauge_fixing_independence_realize_source_structural_finite_regulator_gauge_invariance_explanation
        ⟨latticeSetup, regulatedCalculation⟩,
    framework
      |>.loop_fit_source_inputs_realize_source_structural_loop_area_confinement_explanation
        latticeSetup regulatedCalculation equilibrium reliabilitySetup
          reliabilityCalculation loopSetup fitCalculation potentialBridge
            confinementBridge⟩

/--
Creutz's joining source retains pure SU(2), exact regulated gauge symmetry,
detailed-balance equilibrium, independent-start and finite-size checks, and
the printed area-law and constant/perimeter/area square-loop fit equations.
-/
def creutzFiniteGaugeLoopAreaHandoffDerivationObtains
    (framework : MonteCarloGaugeFramework T) :
    CreutzFiniteGaugeLoopAreaHandoffDerivation -> Prop
  | .pureSU2EquilibratedFiniteSizeSquareLoopAreaPerimeterFitAndStaticPotential =>
      framework.creutzFiniteRegulatorGaugeDerivationObtains
          .pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence ∧
        framework.CreutzLoopAreaConfinementDerivationObtains
            .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation ∧
          framework.pureSU2GaugeFields framework.latticeDescription ∧
            framework.RegulatedGaugeResult ∧
              framework.EquilibriumSamplingResult ∧
                framework.NumericalReliabilitySetup ∧
                  framework.ReliableLoopData ∧
                    framework.fitStatisticalUncertaintyAssessed
                        framework.selectedFit ∧
                      framework.EquationThreeTwentyAreaLawFormulaAt ∧
                        framework.EquationThreeTwentyOneLatticeAreaFormulaAt ∧
                          framework.EquationFourThreeSquareLoopFitFormulaAt ∧
                            framework.EquationFourFourAreaCoefficientFormulaAt ∧
                              framework.RegulatedConfinementResult

/--
Creutz's pure-SU(2) regulated gauge construction is connected to confinement
through an equilibrium-backed finite-size-controlled numerical fit, not
Wilson's analytic strong-coupling spanning-surface calculation.
-/
theorem
    pure_su2_equilibrium_and_finite_square_loop_fit_realize_source_sensitive_loop_confinement
    (framework : MonteCarloGaugeFramework T)
    (source :
      framework.CreutzLoopAreaConfinementDerivationObtains
        .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation) :
    framework.toLoopAreaConfinementContext
      |>.SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt
        framework.toFiniteRegulatorGaugeInvarianceContext
          framework.regulatedSU2GaugeModel
          framework.finiteCutoffLoopAreaModel
          .pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence
          framework.creutzFiniteRegulatorGaugeDerivationObtains
          .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation
          framework.CreutzLoopAreaConfinementDerivationObtains
          .pureSU2EquilibratedFiniteSizeSquareLoopAreaPerimeterFitAndStaticPotential
          framework.creutzFiniteGaugeLoopAreaHandoffDerivationObtains := by
  rcases source with
    ⟨latticeSetup, regulatedCalculation, equilibrium,
      reliabilitySetup, reliabilityCalculation, loopSetup,
      fitCalculation, potentialBridge, confinementBridge⟩
  have loopSource :
      framework.CreutzLoopAreaConfinementDerivationObtains
        .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation :=
    ⟨latticeSetup, regulatedCalculation, equilibrium,
      reliabilitySetup, reliabilityCalculation, loopSetup,
      fitCalculation, potentialBridge, confinementBridge⟩
  have reliability :=
    framework.independent_starts_and_size_stability_support_selected_loop_data
      equilibrium reliabilitySetup reliabilityCalculation
  have sourceExplanations :=
    framework.loop_fit_source_inputs_realize_source_gauge_and_loop_area_explanations
      latticeSetup regulatedCalculation equilibrium reliabilitySetup
        reliabilityCalculation loopSetup fitCalculation potentialBridge
          confinementBridge
  have supported :=
    framework
      |>.monte_carlo_route_exhibits_nonvacuous_finite_gauge_supported_loop_area_confinement
        latticeSetup regulatedCalculation loopSetup reliability fitCalculation
          potentialBridge confinementBridge
  have gaugeResult :=
    framework.regulated_su2_path_integral_retains_exact_local_gauge_symmetry
      latticeSetup regulatedCalculation
  have fit := fitCalculation loopSetup reliability
  have confinement :=
    framework.fitted_loop_area_law_yields_confining_static_potential
      loopSetup reliability fitCalculation potentialBridge confinementBridge
  have handoff :
      framework.creutzFiniteGaugeLoopAreaHandoffDerivationObtains
        .pureSU2EquilibratedFiniteSizeSquareLoopAreaPerimeterFitAndStaticPotential :=
    ⟨⟨latticeSetup, regulatedCalculation⟩, loopSource,
      latticeSetup.1, gaugeResult, equilibrium, reliabilitySetup,
      reliability, fit.2.2.1, fit.2.2.2.2.1, fit.2.2.2.2.2.1,
      fit.2.2.2.2.2.2.1, fit.2.2.2.2.2.2.2, confinement⟩
  exact
    framework.toLoopAreaConfinementContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_finite_gauge_loop_confinement
        framework.toFiniteRegulatorGaugeInvarianceContext
          .pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence
          framework.creutzFiniteRegulatorGaugeDerivationObtains
          .finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation
          framework.CreutzLoopAreaConfinementDerivationObtains
          .pureSU2EquilibratedFiniteSizeSquareLoopAreaPerimeterFitAndStaticPotential
          framework.creutzFiniteGaugeLoopAreaHandoffDerivationObtains
          framework.regulated_su2_gauge_model_retains_paper_semantics
          framework.finite_cutoff_loop_area_model_retains_paper_semantics
          rfl supported sourceExplanations.1 sourceExplanations.2 handoff

theorem loop_fit_inputs_make_shared_validated_numerical_prediction_route_applicable
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.RouteApplicableAt
        framework.validatedNumericalModel := by
  let shared := framework.toValidatedNumericalPredictionContext
  let numericalModel := framework.validatedNumericalModel
  have selected :
      shared.SelectedValidatedNumericalSemanticsAt numericalModel :=
    framework.validated_numerical_model_retains_paper_semantics
  have setup :
      numericalModel.NumericalPredictionSetup :=
    ⟨⟨rfl, rfl, rfl, loopSetup.1⟩,
      ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, loopSetup.2.2.2.2⟩⟩
  have protocol :
      numericalModel.numericalProtocolAt
        numericalModel.system numericalModel.run numericalModel.regime :=
    ⟨rfl, rfl, rfl, reliabilitySetup⟩
  have validation :
      numericalModel.ValidationCalculation := by
    intro actualProtocol
    exact
      ⟨actualProtocol.1, actualProtocol.2.1,
        actualProtocol.2.2.1,
        reliabilityCalculation equilibrium actualProtocol.2.2.2⟩
  have validationBridge :
      numericalModel.ValidationInterpretationBridge := by
    intro actualProtocol checks
    exact
      ⟨actualProtocol.1, actualProtocol.2.1, rfl,
        actualProtocol.2.2.1, checks.2.2.2⟩
  have predictionCalculation :
      numericalModel.PredictionCalculation := by
    intro reliable
    have result := fitCalculation loopSetup reliable.2.2.2.2
    constructor
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, result.1, result.2.1,
          result.2.2.1, result.2.2.2.1⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, result.2.2.2.1⟩
  have predictionBridge :
      numericalModel.PredictionInterpretationBridge := by
    intro _calculation representation
    exact
      ⟨representation.1, representation.2.1,
        representation.2.2.1, representation.2.2.2.2.2⟩
  exact
    shared.setup_calculations_and_bridges_make_route_applicable
      selected setup protocol validation validationBridge
        predictionCalculation predictionBridge

theorem loop_fit_route_realizes_validated_numerical_prediction
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.EstablishedValidatedNumericalPredictionAt
        framework.validatedNumericalModel :=
  framework.toValidatedNumericalPredictionContext
    |>.applicable_route_establishes_validated_numerical_prediction
      (framework
        |>.loop_fit_inputs_make_shared_validated_numerical_prediction_route_applicable
          equilibrium reliabilitySetup reliabilityCalculation loopSetup
            fitCalculation)

/--
Creutz's equilibrium and finite-size source contract reconstructs the shared
validated numerical-prediction route rather than storing that route.
-/
theorem
    creutz_validated_numerical_prediction_source_derivation_makes_shared_route_applicable
    (framework : MonteCarloGaugeFramework T)
    (source :
      framework.creutzValidatedNumericalPredictionDerivationObtains
        .equilibriumCheckedFiniteSizeWilsonLoopFit) :
    framework.toValidatedNumericalPredictionContext
      |>.RouteApplicableAt framework.validatedNumericalModel := by
  rcases source with
    ⟨equilibrium, reliabilitySetup, reliabilityCalculation, loopSetup,
      fitCalculation⟩
  exact
    framework
      |>.loop_fit_inputs_make_shared_validated_numerical_prediction_route_applicable
        equilibrium reliabilitySetup reliabilityCalculation loopSetup
          fitCalculation

/--
The equilibrated finite-size Wilson-loop fit realizes the source-sensitive
shared prediction explanation without consuming the established prediction
or finite-cutoff confinement explanation.
-/
theorem
    loop_fit_source_inputs_realize_source_structural_validated_numerical_prediction_explanation
    (framework : MonteCarloGaugeFramework T)
    (source :
      framework.creutzValidatedNumericalPredictionDerivationObtains
        .equilibriumCheckedFiniteSizeWilsonLoopFit) :
    framework.toValidatedNumericalPredictionContext
      |>.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
        framework.validatedNumericalModel
        CreutzValidatedNumericalPredictionDerivation.equilibriumCheckedFiniteSizeWilsonLoopFit
        framework.creutzValidatedNumericalPredictionDerivationObtains :=
  framework.toValidatedNumericalPredictionContext
    |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_prediction_explanation
      .equilibriumCheckedFiniteSizeWilsonLoopFit
      framework.creutzValidatedNumericalPredictionDerivationObtains source
      (framework
        |>.creutz_validated_numerical_prediction_source_derivation_makes_shared_route_applicable
          source)

theorem loop_fit_realizes_selected_validated_numerical_result
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.SelectedNumericalResultAt
        framework.validatedNumericalModel := by
  have reliable := reliabilityCalculation equilibrium reliabilitySetup
  have result := fitCalculation loopSetup reliable
  exact
    ⟨rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, result.1, result.2.1,
        result.2.2.1, result.2.2.2.1⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, result.2.2.2.1⟩,
      ⟨rfl, rfl, rfl, result.2.2.2.1⟩⟩

/--
Creutz's independent ordered/random starts and lattice-size checks on p. 2312
together with the selected Wilson-loop fit on p. 2313 realize every direct
relation in the shared validated numerical-prediction model at the fitted
string tension.
-/
theorem loop_fit_route_exhibits_nonvacuous_shared_validated_numerical_prediction
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation) :
    framework.validatedNumericalModel
      |>.NonvacuousValidatedNumericalPredictionAt :=
  framework.toValidatedNumericalPredictionContext
    |>.established_prediction_exhibits_nonvacuous_route
      (framework.loop_fit_route_realizes_validated_numerical_prediction
        equilibrium reliabilitySetup reliabilityCalculation loopSetup
          fitCalculation)

theorem loop_fit_route_realizes_scoped_computational_evidence
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation) :
    (framework.toValidatedNumericalPredictionContext
      |>.toComputationalEvidenceContext
      |>.ScopedComputationalEvidenceAt
        ValidatedNumericalPredictionContext.selectedValidatedNumericalCheck
          framework.validatedNumericalModel.run
            framework.validatedNumericalModel
              framework.validatedNumericalModel.reportedValue
                framework.validatedNumericalModel.reportedValue
                  framework.validatedNumericalModel.regime) :=
  framework.toValidatedNumericalPredictionContext
    |>.established_prediction_realizes_scoped_computational_evidence
      (framework.loop_fit_route_realizes_validated_numerical_prediction
        equilibrium reliabilitySetup reliabilityCalculation loopSetup
          fitCalculation)

theorem loop_fit_route_realizes_every_shared_validated_numerical_claim
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation) :
    ∀ claim,
      framework.toValidatedNumericalPredictionContext
        |>.ValidatedNumericalClaimHoldsAt
          framework.validatedNumericalModel
          claim := by
  have established :=
    framework.loop_fit_route_realizes_validated_numerical_prediction
      equilibrium reliabilitySetup reliabilityCalculation loopSetup
        fitCalculation
  exact
    framework.toValidatedNumericalPredictionContext
      |>.established_prediction_realizes_every_shared_claim established

theorem creutz_numerical_model_inputs_establish_theory_model_grounding
    (framework : MonteCarloGaugeFramework T)
    (loopSetup : framework.LoopTensionSetup) :
    framework.toValidatedNumericalPredictionContext
      |>.TheoryModelGroundingAt
        framework.toValidatedNumericalInterpretation
        .finiteCutoffMonteCarloGaugeTheory
        .selectedFiniteCutoffLoopMeasurement
        framework.validatedNumericalModel := by
  let numericalModel := framework.validatedNumericalModel
  have theoryUse :
      framework.toValidatedNumericalInterpretation
        |>.theoryUsesValidatedNumericalModel
          .finiteCutoffMonteCarloGaugeTheory numericalModel :=
    ⟨rfl, rfl, loopSetup⟩
  have represents :
      framework.toValidatedNumericalInterpretation
        |>.validatedNumericalModelRepresentsWorld
          numericalModel .selectedFiniteCutoffLoopMeasurement :=
    ⟨rfl, rfl, loopSetup⟩
  apply
    framework.toValidatedNumericalPredictionContext
      |>.theory_model_inputs_establish_grounding
        framework.toValidatedNumericalInterpretation
          .finiteCutoffMonteCarloGaugeTheory
            .selectedFiniteCutoffLoopMeasurement numericalModel
  · exact
      ⟨rfl,
        ⟨⟨rfl, rfl, rfl, loopSetup.1⟩, ⟨rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, loopSetup.2.2.2.2⟩⟩⟩
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem loop_fit_route_establishes_theory_model_grounded_numerical_prediction
    (framework : MonteCarloGaugeFramework T)
    (equilibrium : framework.EquilibriumSamplingResult)
    (reliabilitySetup : framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      framework.NumericalReliabilityCalculation)
    (loopSetup : framework.LoopTensionSetup)
    (fitCalculation : framework.LoopFitCalculation) :
    framework.toValidatedNumericalPredictionContext
      |>.TheoryModelGroundedValidatedNumericalPredictionAt
        framework.toValidatedNumericalInterpretation
        .finiteCutoffMonteCarloGaugeTheory
        .selectedFiniteCutoffLoopMeasurement
        framework.validatedNumericalModel := by
  have established :=
    framework.loop_fit_route_realizes_validated_numerical_prediction
      equilibrium reliabilitySetup reliabilityCalculation loopSetup
        fitCalculation
  exact
    framework.toValidatedNumericalPredictionContext
      |>.established_prediction_and_grounding_establish_grounded_prediction
        framework.toValidatedNumericalInterpretation
        established
        (framework
          |>.creutz_numerical_model_inputs_establish_theory_model_grounding
            loopSetup)

theorem grounded_loop_fit_route_transfers_every_shared_validated_numerical_claim
    (framework : MonteCarloGaugeFramework T)
    (grounded :
      framework.toValidatedNumericalPredictionContext
        |>.TheoryModelGroundedValidatedNumericalPredictionAt
          framework.toValidatedNumericalInterpretation
          .finiteCutoffMonteCarloGaugeTheory
          .selectedFiniteCutoffLoopMeasurement
          framework.validatedNumericalModel) :
    ∀ claim,
      (framework.toValidatedNumericalPredictionContext
        |>.toTheoryModelContext framework.toValidatedNumericalInterpretation
        |>.theoryEntails
          (validatedNumericalTheoryAt
            CreutzValidatedNumericalTheory.finiteCutoffMonteCarloGaugeTheory
            framework.validatedNumericalModel)
          claim ()) ∧
        (framework.toValidatedNumericalPredictionContext
          |>.toTheoryModelContext
            framework.toValidatedNumericalInterpretation
          |>.trueIn
            (validatedNumericalWorldAt
              CreutzValidatedNumericalWorld.selectedFiniteCutoffLoopMeasurement
              framework.validatedNumericalModel)
            claim ()) :=
  framework.toValidatedNumericalPredictionContext
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world
      grounded

def ScalingComparisonSetup
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.stringTensionHeldFixed
      framework.selectedStringTension framework.selectedSpacing ∧
    framework.cutoffReduced framework.selectedSpacing

def ScalingComparisonCalculation
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.RegulatedConfinementResult →
    framework.asymptoticFreedomCutoffScalingPredicted
      framework.selectedCoupling framework.selectedSpacing →
    framework.ScalingComparisonSetup →
      framework.bareCouplingDecreasesLogarithmically
          framework.selectedCoupling ∧
        framework.decreaseRateMatchesPerturbativePrediction
          framework.selectedCoupling ∧
        framework.crossoverOutOfStrongCouplingObserved
          framework.selectedCoupling

def CoexistenceEvidenceBridge
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.ScalingComparisonSetup →
    framework.bareCouplingDecreasesLogarithmically
        framework.selectedCoupling →
    framework.decreaseRateMatchesPerturbativePrediction
        framework.selectedCoupling →
      framework.evidenceSupports
        (framework.confinementAndAsymptoticFreedomCoexist
          framework.continuumDescription)

def CoexistenceEvidenceResult
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.staticSourcesConfined
      framework.latticeDescription framework.finiteCutoffRegime
        framework.selectedSources ∧
    framework.bareCouplingDecreasesLogarithmically
        framework.selectedCoupling ∧
      framework.decreaseRateMatchesPerturbativePrediction
          framework.selectedCoupling ∧
        framework.evidenceSupports
          (framework.confinementAndAsymptoticFreedomCoexist
            framework.continuumDescription)

theorem confinement_based_scale_setting_supports_coexistence
    (framework : MonteCarloGaugeFramework T)
    (confinement : framework.RegulatedConfinementResult)
    (scaling :
      framework.asymptoticFreedomCutoffScalingPredicted
        framework.selectedCoupling framework.selectedSpacing)
    (setup : framework.ScalingComparisonSetup)
    (calculation : framework.ScalingComparisonCalculation)
    (evidenceBridge : framework.CoexistenceEvidenceBridge) :
    framework.CoexistenceEvidenceResult := by
  have result := calculation confinement scaling setup
  rcases confinement with
    ⟨_tension, _areaLaw, _areaFormula, _latticeFormula, _fitFormula,
      _coefficientFormula, _linear, confined⟩
  exact
    ⟨confined, result.1, result.2.1,
      evidenceBridge setup result.1 result.2.1⟩

def ScopeAssessment
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.areaTermSubdominantAtWeakCoupling framework.selectedFit ∧
    ¬framework.accurateWeakCouplingTensionDetermination
        framework.selectedFit ∧
    ¬framework.finiteCouplingPhaseTransitionObserved
        framework.latticeDescription ∧
    ¬framework.paperEstablishesContinuumConfinement
        framework.continuumDescription ∧
    ¬framework.paperProvesCoexistence framework.continuumDescription

def QualifiedConclusion
    (framework : MonteCarloGaugeFramework T) : Prop :=
  framework.evidenceSupports
      (framework.confinementAndAsymptoticFreedomCoexist
        framework.continuumDescription) ∧
    framework.ScopeAssessment

theorem numerical_conclusion_retains_fit_and_continuum_qualifications
    (framework : MonteCarloGaugeFramework T)
    (evidence :
      framework.evidenceSupports
        (framework.confinementAndAsymptoticFreedomCoexist
          framework.continuumDescription))
    (scope : framework.ScopeAssessment) :
    framework.QualifiedConclusion :=
  ⟨evidence, scope⟩

namespace Countermodels

structure ReducedAreaLawReadout where
  expectationValue : Real
  stringTensionValue : Real
  minimumAreaValue : Real
  perimeterValue : Real
  perimeterRemainderValue : Real
  latticeSpacingValue : Real
  minimumPlaquetteCountValue : Nat

def candidateHasNamedAreaLaw (readout : ReducedAreaLawReadout) : Prop :=
  0 < readout.expectationValue /\
    0 < readout.stringTensionValue /\
      0 < readout.minimumAreaValue /\
        0 <= readout.perimeterValue /\
          0 < readout.latticeSpacingValue

def candidateRetainsEquationsThreeTwentyAndTwentyOne
    (readout : ReducedAreaLawReadout) : Prop :=
  Real.log readout.expectationValue =
      -(readout.stringTensionValue * readout.minimumAreaValue) +
        readout.perimeterRemainderValue /\
    readout.minimumAreaValue =
      readout.latticeSpacingValue ^ 2 *
        (readout.minimumPlaquetteCountValue : Real)

def namedAreaLawWithoutPrintedEquations : ReducedAreaLawReadout where
  expectationValue := 1
  stringTensionValue := 1
  minimumAreaValue := 1
  perimeterValue := 4
  perimeterRemainderValue := 0
  latticeSpacingValue := 1
  minimumPlaquetteCountValue := 1

theorem
    named_loop_area_law_does_not_supply_equations_three_twenty_and_three_twenty_one :
    candidateHasNamedAreaLaw namedAreaLawWithoutPrintedEquations /\
      Not (candidateRetainsEquationsThreeTwentyAndTwentyOne
        namedAreaLawWithoutPrintedEquations) := by
  norm_num [candidateHasNamedAreaLaw,
    candidateRetainsEquationsThreeTwentyAndTwentyOne,
      namedAreaLawWithoutPrintedEquations]

structure ReducedSquareLoopFitReadout where
  expectationValue : Real
  loopSideValue : Real
  fitConstantValue : Real
  fitPerimeterCoefficientValue : Real
  fitAreaCoefficientValue : Real
  latticeSpacingValue : Real
  stringTensionValue : Real

def candidateHasNamedLoopFit (readout : ReducedSquareLoopFitReadout) : Prop :=
  0 < readout.expectationValue /\
    0 < readout.loopSideValue /\
      0 < readout.fitAreaCoefficientValue /\
        0 < readout.latticeSpacingValue /\
          0 < readout.stringTensionValue

def candidateRetainsEquationsFourThreeAndFourFour
    (readout : ReducedSquareLoopFitReadout) : Prop :=
  readout.expectationValue =
      Real.exp (-(readout.fitConstantValue +
        readout.fitPerimeterCoefficientValue * readout.loopSideValue +
          readout.fitAreaCoefficientValue * readout.loopSideValue ^ 2)) /\
    readout.fitAreaCoefficientValue =
      readout.latticeSpacingValue ^ 2 * readout.stringTensionValue

def namedLoopFitWithoutPrintedEquations : ReducedSquareLoopFitReadout where
  expectationValue := 1
  loopSideValue := 1
  fitConstantValue := 0
  fitPerimeterCoefficientValue := 0
  fitAreaCoefficientValue := 1
  latticeSpacingValue := 1
  stringTensionValue := 2

theorem
    named_loop_fit_does_not_supply_equations_four_three_and_four_four :
    candidateHasNamedLoopFit namedLoopFitWithoutPrintedEquations /\
      Not (candidateRetainsEquationsFourThreeAndFourFour
        namedLoopFitWithoutPrintedEquations) := by
  norm_num [candidateHasNamedLoopFit,
    candidateRetainsEquationsFourThreeAndFourFour,
      namedLoopFitWithoutPrintedEquations]

/-- Actual finite conditional-Gibbs dynamics tests the sampling inference.
This is not an SU(2) lattice or a reproduction of Figure 1's observations. -/
structure ReducedHeatBathRunReadout where
  conditionalMismatchProbability : Real
  completedSweepCountValue : Nat
  finiteRunToleranceValue : Real
  representedEquilibriumWeight : FiniteConditionalRun.Configuration -> Real

def equilibriumUpdateRule (readout : ReducedHeatBathRunReadout) : Prop :=
  (0 < readout.conditionalMismatchProbability ∧ readout.conditionalMismatchProbability < 1 / 2) ∧
    (FiniteConditionalRun.firstUpdate readout.conditionalMismatchProbability).StochasticAt ∧
    (FiniteConditionalRun.secondUpdate readout.conditionalMismatchProbability).StochasticAt ∧
    (FiniteConditionalRun.firstUpdate readout.conditionalMismatchProbability).DetailedBalanceAt
      (FiniteConditionalRun.target readout.conditionalMismatchProbability) ∧
    (FiniteConditionalRun.secondUpdate readout.conditionalMismatchProbability).DetailedBalanceAt
      (FiniteConditionalRun.target readout.conditionalMismatchProbability) ∧
    (FiniteConditionalRun.sweep readout.conditionalMismatchProbability).NonvacuousFiniteStationaryUpdateAt
      (FiniteConditionalRun.target readout.conditionalMismatchProbability)

def finiteRunConvergence (readout : ReducedHeatBathRunReadout) : Prop :=
  0 < readout.completedSweepCountValue ∧ 0 < readout.finiteRunToleranceValue ∧
    |FiniteTransitionKernel.observableMean
        (FiniteConditionalRun.law readout.conditionalMismatchProbability true readout.completedSweepCountValue)
        FiniteConditionalRun.lastSpin -
      FiniteTransitionKernel.observableMean
        (FiniteConditionalRun.law readout.conditionalMismatchProbability false readout.completedSweepCountValue)
        FiniteConditionalRun.lastSpin| ≤ readout.finiteRunToleranceValue

def asymptoticHeatBathConvergence (readout : ReducedHeatBathRunReadout) : Prop :=
  ∀ spin state, Filter.Tendsto
    (fun steps => FiniteConditionalRun.law readout.conditionalMismatchProbability spin steps state)
    Filter.atTop (nhds (FiniteConditionalRun.target readout.conditionalMismatchProbability state))

def simulatesPhysicalEquilibrium (readout : ReducedHeatBathRunReadout) : Prop :=
  FiniteConditionalRun.target readout.conditionalMismatchProbability = readout.representedEquilibriumWeight

noncomputable def heatBathWithoutFiniteConvergence : ReducedHeatBathRunReadout where
  conditionalMismatchProbability := FiniteConditionalRun.slowConditionalWeight 30
  completedSweepCountValue := 30
  finiteRunToleranceValue := 1 / 20
  representedEquilibriumWeight := fun _ => 1 / 4

theorem diagnostic_heat_bath_uses_actual_conditional_updates :
    equilibriumUpdateRule heatBathWithoutFiniteConvergence := by
  have domain := FiniteConditionalRun.slow_conditional_weight_is_physical 30
  have stochastic := FiniteConditionalRun.each_local_kernel_is_stochastic _ domain
  have balance := FiniteConditionalRun.each_local_kernel_obeys_detailed_balance
    (FiniteConditionalRun.slowConditionalWeight 30)
  exact ⟨domain, stochastic.1, stochastic.2, balance.1, balance.2,
    FiniteConditionalRun.actual_conditional_sweep_is_a_nonvacuous_stationary_update _ domain⟩

theorem equilibrium_update_rule_does_not_establish_finite_run_convergence :
    equilibriumUpdateRule heatBathWithoutFiniteConvergence ∧
      ¬finiteRunConvergence heatBathWithoutFiniteConvergence := by
  refine ⟨diagnostic_heat_bath_uses_actual_conditional_updates, ?_⟩
  intro claimed
  have bound := FiniteConditionalRun.every_fixed_run_length_can_retain_an_actual_preparation_discrepancy 30
  have alleged := claimed.2.2
  change |FiniteTransitionKernel.observableMean
      (FiniteConditionalRun.law (FiniteConditionalRun.slowConditionalWeight 30) true 30) FiniteConditionalRun.lastSpin -
    FiniteTransitionKernel.observableMean
      (FiniteConditionalRun.law (FiniteConditionalRun.slowConditionalWeight 30) false 30) FiniteConditionalRun.lastSpin| ≤
        1 / 20 at alleged
  linarith

theorem heat_bath_setup_and_convergence_do_not_supply_equilibrium_interpretation :
    equilibriumUpdateRule heatBathWithoutFiniteConvergence ∧
      asymptoticHeatBathConvergence heatBathWithoutFiniteConvergence ∧
      FiniteTransitionKernel.NormalizedWeightsAt heatBathWithoutFiniteConvergence.representedEquilibriumWeight ∧
      ¬simulatesPhysicalEquilibrium heatBathWithoutFiniteConvergence := by
  refine ⟨diagnostic_heat_bath_uses_actual_conditional_updates,
    FiniteConditionalRun.the_actual_full_heat_bath_distribution_converges _
      (FiniteConditionalRun.slow_conditional_weight_is_physical 30), ?_, ?_⟩
  · constructor
    · intro state; norm_num [heatBathWithoutFiniteConvergence]
    · norm_num [heatBathWithoutFiniteConvergence, Fintype.sum_prod_type]
      rfl
  · intro alleged
    have mismatch := congrArg (fun weight => weight (true, true)) alleged
    norm_num [heatBathWithoutFiniteConvergence, FiniteConditionalRun.target,
      FiniteConditionalRun.conditionalWeight, FiniteConditionalRun.slowConditionalWeight] at mismatch

structure ReducedFiniteLoopFitReadout where
  expectationValue : Real
  loopSideValue : Real
  fitConstantValue : Real
  fitPerimeterCoefficientValue : Real
  fitAreaCoefficientValue : Real
  asymptoticAreaLawResidualValue : Real

def fittedSelectedLoop (readout : ReducedFiniteLoopFitReadout) : Prop :=
  0 < readout.expectationValue /\
    0 < readout.loopSideValue /\
      readout.expectationValue =
        Real.exp (-(readout.fitConstantValue +
          readout.fitPerimeterCoefficientValue * readout.loopSideValue +
            readout.fitAreaCoefficientValue * readout.loopSideValue ^ 2))

def asymptoticAreaLawEstablished
    (readout : ReducedFiniteLoopFitReadout) : Prop :=
  readout.asymptoticAreaLawResidualValue = 0

def fittedLoopWithoutAsymptoticAreaLaw : ReducedFiniteLoopFitReadout where
  expectationValue := 1
  loopSideValue := 1
  fitConstantValue := 0
  fitPerimeterCoefficientValue := 0
  fitAreaCoefficientValue := 0
  asymptoticAreaLawResidualValue := 1

theorem loop_fit_does_not_by_itself_establish_asymptotic_area_law :
    fittedSelectedLoop fittedLoopWithoutAsymptoticAreaLaw /\
      Not (asymptoticAreaLawEstablished
        fittedLoopWithoutAsymptoticAreaLaw) := by
  norm_num [fittedSelectedLoop, asymptoticAreaLawEstablished,
    fittedLoopWithoutAsymptoticAreaLaw]

structure ReducedContinuumScalingReadout where
  latticeSpacingValue : Real
  bareCouplingValue : Real
  fittedStringTensionValue : Real
  perturbativeScalingResidualValue : Real
  continuumAreaLawResidualValue : Real
  continuumMassGapResidualValue : Real

def perturbativeScalingAgreement
    (readout : ReducedContinuumScalingReadout) : Prop :=
  0 < readout.latticeSpacingValue /\
    0 < readout.bareCouplingValue /\
      0 < readout.fittedStringTensionValue /\
        readout.perturbativeScalingResidualValue = 0

def continuumConfinement
    (readout : ReducedContinuumScalingReadout) : Prop :=
  readout.continuumAreaLawResidualValue = 0 /\
    readout.continuumMassGapResidualValue = 0

def scalingAgreementWithoutContinuumConfinement :
    ReducedContinuumScalingReadout where
  latticeSpacingValue := 1
  bareCouplingValue := 1
  fittedStringTensionValue := 1
  perturbativeScalingResidualValue := 0
  continuumAreaLawResidualValue := 1
  continuumMassGapResidualValue := 1

theorem perturbative_scaling_agreement_does_not_prove_continuum_confinement :
    perturbativeScalingAgreement
        scalingAgreementWithoutContinuumConfinement /\
      Not (continuumConfinement
        scalingAgreementWithoutContinuumConfinement) := by
  norm_num [perturbativeScalingAgreement, continuumConfinement,
    scalingAgreementWithoutContinuumConfinement]

structure ReducedTransitionSearchReadout where
  inverseTemperatureLowerValue : Real
  inverseTemperatureUpperValue : Real
  sampledPointCountValue : Nat
  observedJumpValue : Real
  observationNoiseValue : Real
  transitionLocationValue : Real
  latentHeatValue : Real

def noTransitionObserved (readout : ReducedTransitionSearchReadout) : Prop :=
  readout.inverseTemperatureLowerValue <
      readout.inverseTemperatureUpperValue /\
    0 < readout.sampledPointCountValue /\
      0 < readout.observationNoiseValue /\
        abs readout.observedJumpValue <= readout.observationNoiseValue

def transitionExists (readout : ReducedTransitionSearchReadout) : Prop :=
  readout.inverseTemperatureLowerValue <
      readout.transitionLocationValue /\
    readout.transitionLocationValue <
      readout.inverseTemperatureUpperValue /\
      0 < readout.latentHeatValue

noncomputable def unresolvedTransitionSearch :
    ReducedTransitionSearchReadout where
  inverseTemperatureLowerValue := 1
  inverseTemperatureUpperValue := 4
  sampledPointCountValue := 8
  observedJumpValue := 0
  observationNoiseValue := 1 / 10
  transitionLocationValue := 2
  latentHeatValue := 1 / 20

theorem absence_of_observed_transition_does_not_prove_no_transition :
    noTransitionObserved unresolvedTransitionSearch /\
      transitionExists unresolvedTransitionSearch := by
  norm_num [noTransitionObserved, transitionExists,
    unresolvedTransitionSearch]

structure ReducedCoexistenceEvidenceReadout where
  latticeSpacingValue : Real
  fittedStringTensionValue : Real
  scalingResidualValue : Real
  scalingUncertaintyValue : Real
  continuumConfinementResidualValue : Real
  asymptoticFreedomResidualValue : Real

def evidenceSupportsCoexistence
    (readout : ReducedCoexistenceEvidenceReadout) : Prop :=
  0 < readout.latticeSpacingValue /\
    0 < readout.fittedStringTensionValue /\
      0 < readout.scalingUncertaintyValue /\
        abs readout.scalingResidualValue <=
          readout.scalingUncertaintyValue

def confinementAndAsymptoticFreedomCoexist
    (readout : ReducedCoexistenceEvidenceReadout) : Prop :=
  readout.continuumConfinementResidualValue = 0 /\
    readout.asymptoticFreedomResidualValue = 0

noncomputable def finiteCutoffEvidenceWithoutCoexistenceProof :
    ReducedCoexistenceEvidenceReadout where
  latticeSpacingValue := 1
  fittedStringTensionValue := 1
  scalingResidualValue := 1 / 100
  scalingUncertaintyValue := 1 / 10
  continuumConfinementResidualValue := 1
  asymptoticFreedomResidualValue := 1

theorem evidence_for_coexistence_is_not_a_proof_of_coexistence :
    evidenceSupportsCoexistence
        finiteCutoffEvidenceWithoutCoexistenceProof /\
      Not (confinementAndAsymptoticFreedomCoexist
        finiteCutoffEvidenceWithoutCoexistenceProof) := by
  norm_num [evidenceSupportsCoexistence,
    confinementAndAsymptoticFreedomCoexist,
      finiteCutoffEvidenceWithoutCoexistenceProof]

end Countermodels

end MonteCarloGaugeFramework

end PhysicsLogic.Papers.Creutz1980
