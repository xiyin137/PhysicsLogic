import PhysicsLogic.Framework.FinitePrecisionTrajectoryPredictability
import PhysicsLogic.Framework.CanonicalGeneratorBracketClosure
import PhysicsLogic.Framework.StochasticStatePrediction
import PhysicsLogic.Paradigm.EntropyAndIrreversibility
import PhysicsLogic.Philosophy.Symmetry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
Lorenz 1963, journal p. 133, separates unique evolution from prediction
using imperfect initial data. The explicit system here is the unstable
linear mode dx/dt = rate*x. It inhabits that inference, not Lorenz's
bounded nonperiodic-flow theorem or an atmospheric forecast horizon.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogicConsumer.ClassicalDynamics

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.Dynamics

def flow (rate time initial : Real) : Real := Real.exp (rate * time) * initial

theorem flow_solves_growth_equation (rate initial time : Real) :
    HasDerivAt (fun t => flow rate t initial) (rate * flow rate time initial) time := by
  simpa [flow, mul_assoc, mul_left_comm, mul_comm] using
    (((hasDerivAt_id time).const_mul rate).exp.mul_const initial)

def dynamics (rate : Real) : Dynamics Real Real where
  evolves := fun time initial final => final = flow rate time initial

theorem total_deterministic (rate : Real) : (dynamics rate).TotalDeterministicEvolution := by
  refine ⟨?_, ?_⟩
  · intro time initial
    exact ⟨flow rate time initial, rfl⟩
  · intro time initial first second firstEvolution secondEvolution
    exact firstEvolution.trans secondEvolution.symm

def reliable (rate initial time inputResolution outputResolution : Real)
    (regime : Set Real) : Prop :=
  ∀ candidate, candidate ∈ regime -> |candidate - initial| ≤ inputResolution ->
    |flow rate time candidate - flow rate time initial| ≤ outputResolution

def selectedModel : FinitePrecisionTrajectoryModel Real Real Real Real (Set Real) where
  system := 1
  referenceInitialState := 0
  comparisonInitialState := 1 / 4
  selectedTime := Real.log 4
  inputResolution := 1 / 4
  predictionResolution := 1 / 2
  regime := Set.Icc (-1) 1
  validAt := fun rate regime => 0 < rate ∧ (0 : Real) ∈ regime
  deterministicEvolutionAt := fun rate _ => (dynamics rate).TotalDeterministicEvolution
  admissibleInitialStateAt := fun _ state regime => state ∈ regime
  finiteResolutionSpecificationAt := fun _ resolution _ => 0 < resolution
  initialStatesCompatibleAt := fun first second resolution _ => |first - second| ≤ resolution
  trajectoryAt := fun rate initial time final _ => final = flow rate time initial
  statesSeparatedBeyondAt := fun first second resolution _ => resolution < |first - second|
  pointPredictionReliableAt := reliable

theorem nearby_setup : selectedModel.NearbyInitialTrajectorySetup := by
  refine ⟨?_, total_deterministic 1, ?_, ?_, ?_, ?_⟩ <;> norm_num [selectedModel]

theorem determinism_realized : selectedModel.TrajectoryDeterminismRealization := by
  intro totalDeterministic
  exact forward_determinism_is_forward_determinism_at
    (dynamics 1) totalDeterministic.2 (Real.log 4) 0

theorem separated_trajectories : selectedModel.SelectedTimeTrajectoryDivergence := by
  refine ⟨0, 1, ?_, ?_, ?_⟩
  · norm_num [selectedModel, flow]
  · change (1 : Real) = Real.exp (1 * Real.log 4) * (1 / 4)
    rw [one_mul, Real.exp_log (by norm_num : (0 : Real) < 4)]
    norm_num
  · norm_num [selectedModel]

theorem reliability_excludes_separation :
    selectedModel.ReliablePointPredictionExcludesDivergence := by
  intro _setup prediction divergence
  rcases divergence with ⟨referenceFinal, comparisonFinal, reference, comparison, separated⟩
  have bound := prediction (1 / 4) (by norm_num [selectedModel]) (by norm_num [selectedModel])
  change referenceFinal = flow 1 (Real.log 4) 0 at reference
  change comparisonFinal = flow 1 (Real.log 4) (1 / 4) at comparison
  change (1 : Real) / 2 < |referenceFinal - comparisonFinal| at separated
  rw [reference, comparison, abs_sub_comm] at separated
  exact (not_lt_of_ge bound) separated

theorem deterministic_prediction_limit : selectedModel.DeterministicButNotPointPredictable := by
  exact selectedModel.structural_prediction_failure_explanation_exposes_deterministic_limit
    (selectedModel.finite_resolution_divergence_realizes_structural_prediction_failure
      nearby_setup determinism_realized separated_trajectories reliability_excludes_separation)

theorem unstable_mode_is_nonvacuous_without_ontic_branching :
    selectedModel.NonvacuousFinitePrecisionPredictabilityAt ∧
      ¬selectedModel.SelectedTrajectoryDynamics.ForwardBranchingAt (Real.log 4) 0 := by
  exact ⟨⟨nearby_setup, separated_trajectories, deterministic_prediction_limit⟩,
    unique_forward_evolution_excludes_branching_at
      selectedModel.SelectedTrajectoryDynamics (Real.log 4) 0 deterministic_prediction_limit.1⟩

namespace ForecastFromIntervals

open FiniteInformation

def compatible (information : Set Real) (initial : Real) : Prop := initial ∈ information

theorem selected_time_flow (initial : Real) : flow 1 (Real.log 4) initial = 4 * initial := by
  rw [flow, one_mul, Real.exp_log (by norm_num : (0 : Real) < 4)]

/-- Two compatible initial states have different unique futures; neither
ontic branching nor failure of just one nominal forecast supplies this result. -/
theorem unique_evolution_can_exclude_every_uniform_half_unit_forecast :
    (dynamics 1).UniqueForwardEvolutionAt (Real.log 4) 0 ∧
      ¬HasUniformForecastAt (dynamics 1) compatible
        (fun forecast actual => dist forecast actual ≤ (1 / 2 : Real))
        (Set.Icc (-(1 / 4 : Real)) (1 / 4)) (Real.log 4) := by
  refine ⟨total_deterministic_evolution_is_unique_everywhere (dynamics 1) (total_deterministic 1)
    (Real.log 4) 0, ?_⟩
  apply UniformPointForecast.separated_compatible_outcomes_exclude_uniform_forecasting
    (dynamics 1) compatible (Set.Icc (-(1 / 4 : Real)) (1 / 4)) (Real.log 4) (-1) 1 (1 / 2)
  · refine ⟨-(1 / 4), by norm_num [compatible], ?_⟩
    change (-1 : Real) = flow 1 (Real.log 4) (-(1 / 4))
    rw [selected_time_flow]
    norm_num
  · refine ⟨1 / 4, by norm_num [compatible], ?_⟩
    change (1 : Real) = flow 1 (Real.log 4) (1 / 4)
    rw [selected_time_flow]
    norm_num
  · norm_num [Real.dist_eq]
    exact one_lt_two

theorem a_shifted_forecast_covers_the_asymmetric_information_interval :
    UniformForecastAt (dynamics 1) compatible
      (fun forecast actual => dist forecast actual ≤ (1 / 2 : Real))
      (Set.Icc 0 (1 / 4)) (Real.log 4) (1 / 2) := by
  refine ⟨⟨0, 0, by norm_num [compatible], by simp [dynamics, flow]⟩, ?_⟩
  rintro final ⟨initial, consistent, evolution⟩
  change 0 ≤ initial ∧ initial ≤ (1 / 4 : Real) at consistent
  change final = flow 1 (Real.log 4) initial at evolution
  rw [evolution, selected_time_flow, Real.dist_eq, abs_le]
  constructor <;> linarith [consistent.1, consistent.2]

/-- At pair separation exactly twice the allowed error, a common midpoint
forecast exists even though the nominal trajectory forecast fails. -/
theorem nominal_failure_does_not_exclude_another_accurate_forecast :
    ¬reliable 1 0 (Real.log 4) (1 / 4) (1 / 2) (Set.Icc 0 (1 / 4)) ∧
      HasUniformForecastAt (dynamics 1) compatible
        (fun forecast actual => dist forecast actual ≤ (1 / 2 : Real))
        (Set.Icc 0 (1 / 4)) (Real.log 4) ∧
      dist (flow 1 (Real.log 4) 0) (flow 1 (Real.log 4) (1 / 4)) = 2 * (1 / 2 : Real) := by
  refine ⟨?_, ⟨1 / 2, a_shifted_forecast_covers_the_asymmetric_information_interval⟩, ?_⟩
  · intro nominal
    have bound := nominal (1 / 4) (by norm_num) (by norm_num)
    rw [selected_time_flow, selected_time_flow] at bound
    norm_num at bound
  · rw [selected_time_flow, selected_time_flow]
    norm_num [Real.dist_eq]
    exact le_of_lt Real.zero_lt_one

theorem empty_information_does_not_count_as_a_successful_forecast :
    ¬HasUniformForecastAt (dynamics 1) compatible
      (fun forecast actual => dist forecast actual ≤ (1 / 2 : Real))
      (∅ : Set Real) (Real.log 4) := by
  apply no_compatible_evolution_excludes_a_uniform_forecast
  rintro ⟨initial, _final, consistent, _evolution⟩
  exact consistent

theorem exact_initial_information_allows_an_exact_forecast :
    HasUniformForecastAt (dynamics 1) compatible Eq ({0} : Set Real) (Real.log 4) :=
  exact_initial_information_and_unique_evolution_admit_an_exact_forecast
    (dynamics 1) compatible {0} (Real.log 4) 0 (fun _ => Iff.rfl)
    (total_deterministic_evolution_is_unique_everywhere (dynamics 1) (total_deterministic 1) (Real.log 4) 0)

/-- Exponential sensitivity does not destroy continuity at any fixed finite time. -/
theorem continuous_dependence_at_each_fixed_time (rate time : Real) :
    Continuous (flow rate time) :=
  continuous_const.mul continuous_id

/-- A fixed initial-data radius cannot control every future time, even for this continuous flow. -/
theorem no_initial_radius_controls_all_future_times :
    ∀ delta : Real, 0 < delta → ∃ time initial : Real,
      0 ≤ time ∧ |initial| < delta ∧ 1 < |flow 1 time initial - flow 1 time 0| := by
  intro delta positive
  have ratio : 0 < 2 / delta := div_pos (by norm_num) positive
  have argument : 0 < 1 + 2 / delta := by linarith
  refine ⟨Real.log (1 + 2 / delta), delta / 2,
    le_of_lt (Real.log_pos (by linarith)), ?_, ?_⟩
  · rw [abs_of_pos (by linarith : 0 < delta / 2)]
    linarith
  · have output : (1 + 2 / delta) * (delta / 2) = delta / 2 + 1 := by
      field_simp
    simp only [flow, one_mul, Real.exp_log argument, mul_zero, sub_zero, output]
    rw [abs_of_pos (by linarith : 0 < delta / 2 + 1)]
    linarith

/- This discontinuous discrete-time map tests the definition, not Lorenz's
smooth differential equations or Miller's gravitational dynamics. -/
def thresholdStep (initial : Real) : Real := if initial = 0 then 0 else 1

def thresholdDynamics : Dynamics Real Nat where
  evolves steps initial final := final = thresholdStep^[steps] initial

theorem unique_threshold_evolution_does_not_supply_continuous_dependence :
    thresholdDynamics.TotalDeterministicEvolution ∧
      (∀ delta : Real, 0 < delta → ∃ initial : Real,
        dist initial 0 < delta ∧ dist (thresholdStep initial) (thresholdStep 0) = 1) ∧
      ¬ContinuousAt thresholdStep 0 := by
  have jumps : ∀ delta : Real, 0 < delta → ∃ initial : Real,
      dist initial 0 < delta ∧ dist (thresholdStep initial) (thresholdStep 0) = 1 := by
    intro delta positive
    refine ⟨delta / 2, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < delta / 2)]
      linarith
    · simp [thresholdStep, ne_of_gt (by linarith : 0 < delta / 2), Real.dist_eq]
  refine ⟨⟨fun steps initial => ⟨thresholdStep^[steps] initial, rfl⟩,
    fun _ _ _ _ first second => first.trans second.symm⟩, jumps, ?_⟩
  intro continuous
  obtain ⟨delta, positive, close⟩ := Metric.continuousAt_iff.mp continuous (1 / 2) (by norm_num)
  obtain ⟨initial, near, jump⟩ := jumps delta positive
  have impossible := close near
  rw [jump] at impossible
  norm_num at impossible

end ForecastFromIntervals

/-!
An independent canonical system has the regular constraint p=2 and two
first-class generators p-2 and q(p-2). Local constraint completeness is
derived from actual derivatives on that surface, not supplied as a flag.
This tests Dirac's equation-(43) inference and Anderson-Bergmann's quadratic
extension ambiguity. It does not identify distinct phase points as one
physical state or construct a covariant field theory.
-/

namespace CanonicalReuse

open PhysicsLogic.Framework.CanonicalConstraintAction
open PhysicsLogic.Framework.CanonicalConstraintAction.CanonicalPair

def primary : Observable := momentum - MvPolynomial.C 2
def dilation : Observable := position * primary

def model : Data PhasePoint Observable :=
  data Set.univ (fun constraint => constraint = primary)

def point : PhasePoint := fun coordinate => if coordinate then 2 else 3
def offSurface : PhasePoint := fun coordinate => if coordinate then 3 else 3

theorem surface_iff (state : PhasePoint) :
    model.SurfaceAt state ↔ state true = 2 := by
  simp [model, data, Data.SurfaceAt, evaluate, primary, momentum, sub_eq_zero]

theorem selected_point_is_on_surface : model.SurfaceAt point :=
  (surface_iff point).2 rfl

theorem actual_partial_derivative_vanishes_along_the_constraint_surface
    {observable : Observable} (vanishes : model.WeakZeroAt observable)
    {state : PhasePoint} (surface : model.SurfaceAt state) :
    evaluate (MvPolynomial.pderiv false observable) state = 0 := by
  have identicallyZero :
      (fun value => MvPolynomial.eval (Function.update state false value) observable) = fun _ => 0 := by
    funext value
    apply vanishes
    exact (surface_iff _).2 (by simpa using (surface_iff state).1 surface)
  have derivative := (polynomial_partial_is_actual_derivative observable false state).deriv
  change evaluate (MvPolynomial.pderiv false observable) state = 0
  change MvPolynomial.eval state (MvPolynomial.pderiv false observable) = 0
  rw [← derivative, identicallyZero, deriv_const]

theorem actual_surface_has_local_first_order_constraint_representatives :
    model.ConstraintCompletenessAt := by
  intro observable vanishes state surface
  have positionPartial :=
    actual_partial_derivative_vanishes_along_the_constraint_surface vanishes surface
  have momentumValue := (surface_iff state).1 surface
  have value : evaluate observable state = 0 := vanishes state surface
  refine ⟨1, fun _ => primary,
    fun _ => MvPolynomial.C (evaluate (MvPolynomial.pderiv true observable) state),
    fun _ => rfl, ?_⟩
  simp only [Fin.sum_univ_one]
  apply (first_order_equality_is_value_and_partials _ _ observable _ state).2
  refine ⟨?_, ?_, ?_⟩
  · simpa [evaluate, primary, momentum, momentumValue] using value
  · simpa [evaluate, primary, momentum, MvPolynomial.pderiv_X] using positionPartial
  · simp [evaluate, primary, momentum, MvPolynomial.pderiv_X]

theorem translation_generator_is_first_class : model.FirstClassAt primary := by
  constructor
  · intro state surface
    simp [model, data, evaluate, primary, momentum, (surface_iff state).1 surface]
  · intro constraint selected state surface
    change constraint = primary at selected
    subst constraint
    simp [model, data, evaluate, bracket, primary, momentum, MvPolynomial.pderiv_X]

theorem dilation_generator_is_first_class : model.FirstClassAt dilation := by
  constructor
  · intro state surface
    simp [model, data, evaluate, dilation, primary, momentum, position, (surface_iff state).1 surface]
  · intro constraint selected state surface
    change constraint = primary at selected
    subst constraint
    simp [model, data, evaluate, bracket, dilation, primary, momentum, position,
      MvPolynomial.pderiv_X, (surface_iff state).1 surface]

theorem actual_generator_bracket : bracket primary dilation = -primary := by
  simp [bracket, primary, dilation, position, momentum, MvPolynomial.pderiv_X]

theorem library_derives_first_class_bracket_closure :
    model.FirstClassAt (bracket primary dilation) :=
  model.complete_constraints_close_first_class_brackets (bracket_laws _ _)
    actual_surface_has_local_first_order_constraint_representatives
    translation_generator_is_first_class dilation_generator_is_first_class

theorem library_retains_nonzero_canonical_generator_action :
    model.NonvacuousCanonicalActionClosureAt model.FirstClassAt point primary position := by
  apply model.complete_first_class_constraints_realize_physical_closure
    (bracket_laws _ _) actual_surface_has_local_first_order_constraint_representatives
    selected_point_is_on_surface translation_generator_is_first_class
  norm_num [model, data, evaluate, bracket, primary, position, momentum, MvPolynomial.pderiv_X]

theorem library_bracket_action_is_the_transformation_commutator :
    model.action (bracket primary dilation) = model.commutatorAction primary dilation :=
  model.poisson_action_of_bracket_is_commutator (bracket_laws _ _) primary dilation

theorem the_computed_action_commutator_is_nonzero :
    model.commutatorAction primary dilation position ⟨point, selected_point_is_on_surface⟩ = -1 := by
  rw [← library_bracket_action_is_the_transformation_commutator, actual_generator_bracket]
  norm_num [Data.action, model, data, evaluate, bracket, primary, position, momentum, MvPolynomial.pderiv_X]

def alternativeGenerator : Observable := primary + primary * primary

theorem alternative_is_a_quadratic_constraint_extension :
    model.QuadraticConstraintDifferenceAt alternativeGenerator primary := by
  refine ⟨1, fun _ => primary, fun _ => primary, fun _ => 1, fun _ => ⟨rfl, rfl⟩, ?_⟩
  simp [alternativeGenerator]

theorem library_quadratic_extension_preserves_the_same_canonical_action :
    model.FirstOrderEquivalentAt alternativeGenerator primary :=
  model.quadratic_constraint_terms_preserve_first_order_action (bracket_laws _ _)
    alternative_is_a_quadratic_constraint_extension

theorem equal_surface_actions_need_not_be_equal_generators :
    model.FirstOrderEquivalentAt alternativeGenerator primary ∧
      evaluate alternativeGenerator offSurface ≠ evaluate primary offSurface := by
  refine ⟨library_quadratic_extension_preserves_the_same_canonical_action, ?_⟩
  change (MvPolynomial.eval offSurface) alternativeGenerator ≠ (MvPolynomial.eval offSurface) primary
  norm_num [alternativeGenerator, primary, momentum, offSurface]
  change (1 : Real) ≠ 0
  norm_num

theorem equal_surface_actions_do_not_allow_unrestricted_bracket_substitution :
    model.FirstOrderEquivalentAt alternativeGenerator primary ∧
      ¬model.FirstOrderEquivalentAt
        (bracket alternativeGenerator position) (bracket primary position) := by
  refine ⟨library_quadratic_extension_preserves_the_same_canonical_action, ?_⟩
  intro substitution
  have equal := (substitution point selected_point_is_on_surface).2 position
  change evaluate (bracket position (bracket alternativeGenerator position)) point =
    evaluate (bracket position (bracket primary position)) point at equal
  norm_num [bracket, alternativeGenerator, primary, position, momentum,
    MvPolynomial.pderiv_X, evaluate, point] at equal

def translate (time : Real) (initial : PhasePoint) : PhasePoint :=
  fun coordinate => if coordinate then initial true else initial false + time

theorem selected_hamiltonian_generates_actual_translation (initial : PhasePoint) (time : Real) :
    HasDerivAt (fun t => translate t initial false)
        (evaluate (bracket position primary) (translate time initial)) time ∧
      HasDerivAt (fun t => translate t initial true)
        (evaluate (bracket momentum primary) (translate time initial)) time := by
  constructor
  · simpa [translate, bracket, primary, position, momentum, evaluate, MvPolynomial.pderiv_X] using
      (hasDerivAt_id time).const_add (initial false)
  · simpa [translate, bracket, primary, position, momentum, evaluate, MvPolynomial.pderiv_X] using
      hasDerivAt_const time (initial true)

theorem actual_translation_preserves_every_weak_constraint
    (time : Real) {initial : PhasePoint} (surface : model.SurfaceAt initial) :
    model.SurfaceAt (translate time initial) ∧
      ∀ observable, model.WeakZeroAt observable -> evaluate observable (translate time initial) = 0 := by
  have finalSurface : model.SurfaceAt (translate time initial) :=
    (surface_iff _).2 ((surface_iff initial).1 surface)
  exact ⟨finalSurface, fun observable vanishes => vanishes _ finalSurface⟩

theorem canonical_closure_and_preservation_do_not_identify_position_records :
    model.NonvacuousCanonicalActionClosureAt model.FirstClassAt point primary position ∧
      model.SurfaceAt (translate 1 point) ∧
      evaluate position point ≠ evaluate position (translate 1 point) := by
  refine ⟨library_retains_nonzero_canonical_generator_action,
    (actual_translation_preserves_every_weak_constraint 1 selected_point_is_on_surface).1, ?_⟩
  norm_num [evaluate, position, translate, point]

theorem library_canonical_bracket_is_an_actual_coordinate_formula :
    evaluate (bracket primary dilation) point =
      deriv (fun value => evaluate primary (Function.update point false value)) (point false) *
          deriv (fun value => evaluate dilation (Function.update point true value)) (point true) -
        deriv (fun value => evaluate primary (Function.update point true value)) (point true) *
          deriv (fun value => evaluate dilation (Function.update point false value)) (point false) :=
  bracket_is_actual_canonical_coordinate_formula primary dilation point

end CanonicalReuse

/-!
Independent observable-return test motivated by FPU 1955 pp. 981 and 986.
This oscillator has frequency two, initial momentum three, and a half-percent
energy tolerance. It is not an FPU trajectory or a numerical-validation log.
-/
namespace ModalReturn

open PhysicsLogic.Paradigm.EntropyAndIrreversibility

abbrev State := Real × Real

def energy (state : State) : Real := state.2 ^ 2 / 2 + 2 * state.1 ^ 2

def motion (time : Real) (state : State) : State :=
  (state.1 * Real.cos (2 * time) + (state.2 / 2) * Real.sin (2 * time),
    state.2 * Real.cos (2 * time) - 2 * state.1 * Real.sin (2 * time))

def initial : State := (0, 3)

def energyNear (source target : State) : Prop :=
  |energy target - energy source| ≤ (1 / 200 : Real) * |energy source|

def returns : EvolutionReturnContext State Real where
  evolves := fun time source target => target = motion time source
  positiveTime := fun time => 0 < time

theorem the_motion_obeys_the_selected_hamiltonian_equations (state : State) (time : Real) :
    HasDerivAt (fun value => (motion value state).1) (motion time state).2 time ∧
      HasDerivAt (fun value => (motion value state).2) (-4 * (motion time state).1) time := by
  have cosine := (Real.hasDerivAt_cos (2 * time)).comp time ((hasDerivAt_id time).const_mul 2)
  have sine := (Real.hasDerivAt_sin (2 * time)).comp time ((hasDerivAt_id time).const_mul 2)
  constructor
  · convert (cosine.const_mul state.1).add (sine.const_mul (state.2 / 2)) using 1
    dsimp [motion]
    ring
  · convert (cosine.const_mul state.2).sub (sine.const_mul (2 * state.1)) using 1
    dsimp [motion]
    ring

theorem the_motion_preserves_the_actual_energy (state : State) (time : Real) :
    energy (motion time state) = energy state := by
  dsimp [energy, motion]
  calc
    _ = (state.2 ^ 2 / 2 + 2 * state.1 ^ 2) *
        (Real.sin (2 * time) ^ 2 + Real.cos (2 * time) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

theorem the_independent_initial_state_has_positive_energy : energy initial = 9 / 2 := by
  norm_num [energy, initial]

theorem the_energy_neighborhood_is_actually_reflexive : ∀ state : State, energyNear state state := by
  intro state
  simp only [energyNear, sub_self, abs_zero]
  positivity

theorem the_computed_half_period_reverses_momentum : motion (Real.pi / 2) initial = (0, -3) := by
  have angle : 2 * (Real.pi / 2) = Real.pi := by ring
  simp [motion, initial, angle]

theorem the_half_period_retains_energy_return_but_rejects_phase_space_return :
    returns.NearRecursAt energyNear (Real.pi / 2) initial ∧
      ¬returns.RecursAt (Real.pi / 2) initial := by
  constructor
  · refine ⟨by change (0 : Real) < Real.pi / 2; positivity,
      motion (Real.pi / 2) initial, rfl, ?_⟩
    unfold energyNear
    rw [the_motion_preserves_the_actual_energy]
    simp [the_independent_initial_state_has_positive_energy]
  · intro returned
    have same := returned.2
    change initial = motion (Real.pi / 2) initial at same
    rw [the_computed_half_period_reverses_momentum] at same
    norm_num [initial] at same

theorem the_full_period_really_returns_the_phase_space_state : returns.RecursAt Real.pi initial := by
  refine ⟨Real.pi_pos, ?_⟩
  change initial = motion Real.pi initial
  simp [motion, initial]

theorem the_library_transfers_the_actual_full_state_return_to_the_energy_observable :
    returns.NearRecursAt energyNear Real.pi initial :=
  returns.exact_recurrence_is_near_recurrence_for_reflexive_neighborhood
    energyNear the_energy_neighborhood_is_actually_reflexive Real.pi initial
    the_full_period_really_returns_the_phase_space_state

def energyInRescaledUnits (state : State) : Real := 7 * energy state

def rescaledEnergyNear (source target : State) : Prop :=
  |energyInRescaledUnits target - energyInRescaledUnits source| ≤
    (1 / 200 : Real) * |energyInRescaledUnits source|

theorem the_relative_neighborhood_is_unchanged_by_the_common_energy_conversion
    (source target : State) : rescaledEnergyNear source target ↔ energyNear source target := by
  unfold rescaledEnergyNear energyInRescaledUnits energyNear
  rw [← mul_sub, abs_mul, abs_mul]
  norm_num
  constructor <;> intro bound <;> nlinarith

theorem the_actual_initial_energies_have_the_declared_conversion :
    energy initial = 9 / 2 ∧ energyInRescaledUnits initial = 63 / 2 := by
  rw [energyInRescaledUnits, the_independent_initial_state_has_positive_energy]
  norm_num

theorem the_library_certifies_full_return_in_rescaled_energy_units :
    returns.NearRecursAt rescaledEnergyNear Real.pi initial := by
  apply returns.exact_recurrence_is_near_recurrence_for_reflexive_neighborhood
    rescaledEnergyNear _ Real.pi initial the_full_period_really_returns_the_phase_space_state
  intro state
  exact (the_relative_neighborhood_is_unchanged_by_the_common_energy_conversion state state).mpr
    (the_energy_neighborhood_is_actually_reflexive state)

theorem an_unconverted_absolute_bound_fails_for_the_same_physical_state :
    energy initial < 10 ∧ ¬energyInRescaledUnits initial < 10 := by
  rw [the_actual_initial_energies_have_the_declared_conversion.1,
    the_actual_initial_energies_have_the_declared_conversion.2]
  norm_num

end ModalReturn

namespace QuadraticDirections

/-! A separate planar quadratic map tests the public deterministic-evolution
interface used by the FPU p. 987 iteration proposal. This dissipative map is
not an FPU integrator. A nonzero vertical orbit has fixed direction while
its actual vector tends to zero; neither fact is an assigned readout. -/

abbrev State := Fin 2 → Real

def step (state : State) : State :=
  ![(3 / 4) * state 0, (3 / 4) * state 1 + state 0 ^ 2 / 32]

def dynamics : Dynamics State Nat where
  evolves cycles initial final := final = step^[cycles] initial

def direction (state : State) : State :=
  fun coordinate => state coordinate / (|state 0| + |state 1|)

theorem the_selected_map_is_genuinely_quadratic :
    step ![2, 0] ≠ step ![1, 0] + step ![1, 0] := by
  intro equal
  have second := congrFun equal 1
  norm_num [step] at second

theorem the_actual_quadratic_iterates_are_total_deterministic : dynamics.TotalDeterministicEvolution :=
  ⟨fun cycles initial => ⟨step^[cycles] initial, rfl⟩,
    fun _ _ _ _ first second => first.trans second.symm⟩

theorem the_library_supplies_unique_quadratic_evolution (cycles : Nat) (initial : State) :
    dynamics.UniqueForwardEvolutionAt cycles initial :=
  total_deterministic_evolution_is_unique_everywhere dynamics
    the_actual_quadratic_iterates_are_total_deterministic cycles initial

theorem the_library_excludes_branching_of_this_nonlinear_orbit (cycles : Nat) (initial : State) :
    ¬dynamics.ForwardBranchingAt cycles initial :=
  unique_forward_evolution_excludes_branching_at dynamics cycles initial
    (the_library_supplies_unique_quadratic_evolution cycles initial)

theorem the_vertical_quadratic_iterates_are_computed (amplitude : Real) (cycles : Nat) :
    step^[cycles] ![0, amplitude] = ![0, (3 / 4 : Real) ^ cycles * amplitude] := by
  induction cycles with
  | zero => simp
  | succ cycles previous =>
      rw [Function.iterate_succ_apply', previous]
      ext coordinate
      fin_cases coordinate <;> simp [step, pow_succ]
      ring

theorem the_vertical_orbits_never_reach_the_zero_vector
    (amplitude : Real) (positive : 0 < amplitude) (cycles : Nat) : step^[cycles] ![0, amplitude] ≠ 0 := by
  intro zero
  have second := congrFun zero 1
  rw [the_vertical_quadratic_iterates_are_computed] at second
  change (3 / 4 : Real) ^ cycles * amplitude = 0 at second
  exact (mul_pos (by positivity) positive).ne' second

theorem the_vertical_direction_is_constant
    (amplitude : Real) (positive : 0 < amplitude) (cycles : Nat) :
    direction (step^[cycles] ![0, amplitude]) = ![0, 1] := by
  rw [the_vertical_quadratic_iterates_are_computed]
  have weight : 0 < (3 / 4 : Real) ^ cycles * amplitude := mul_pos (by positivity) positive
  ext coordinate
  fin_cases coordinate <;> simp [direction, abs_of_pos weight, weight.ne']

theorem the_actual_vertical_vectors_converge_to_zero (amplitude : Real) :
    Filter.Tendsto (fun cycles => step^[cycles] ![0, amplitude]) Filter.atTop (nhds (0 : State)) := by
  apply tendsto_pi_nhds.mpr
  intro coordinate
  simp only [the_vertical_quadratic_iterates_are_computed]
  fin_cases coordinate
  · exact tendsto_const_nhds
  · simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : Real) ≤ 3 / 4)
        (by norm_num : (3 / 4 : Real) < 1)).mul_const amplitude)

theorem a_fixed_normalized_direction_is_not_a_nonzero_raw_vector_limit :
    (∀ cycles, direction (step^[cycles] ![0, 2]) = ![0, 1]) ∧
      (∀ cycles, step^[cycles] ![0, 2] ≠ 0) ∧
      ¬Filter.Tendsto (fun cycles => step^[cycles] ![0, 2]) Filter.atTop (nhds (![0, 1] : State)) := by
  refine ⟨the_vertical_direction_is_constant 2 (by norm_num),
    the_vertical_orbits_never_reach_the_zero_vector 2 (by norm_num), ?_⟩
  intro purported
  have equal := tendsto_nhds_unique (the_actual_vertical_vectors_converge_to_zero 2) purported
  have second := congrFun equal 1
  norm_num at second

end QuadraticDirections

namespace SymmetryRoleReuse

open PhysicsLogic.Philosophy.Symmetry

/-! Unit-mass motion q'' = -gamma*q' is spatially translation covariant,
including when mechanical momentum decays. An invariant kinetic function
does not identify its Euler-Lagrange equation with that physical motion.
A time-weighted kinetic function instead supplies a different canonical
momentum. These are explicit differential-equation controls, not a claim
that damped mechanics admits no action or no conserved quantity. They test
one-time-variable first integrals, not the paper's separate multidimensional
conservation interpretation. -/

abbrev State := Real × Real

def translate (shift : Real) (state : State) : State := (state.1 + shift, state.2)

def vectorField (gamma : Real) (state : State) : State := (state.2, -gamma * state.2)

def physical (gamma : Real) : PhysicalSymmetryContext Real Unit State Unit Real Unit where
  lawInvariantUnder := fun _ shift => ∀ state, vectorField gamma (translate shift state) = vectorField gamma state
  stateTransformsTo := fun shift initial final => final = translate shift initial
  physicallyAdmissible := fun _ _ => 0 ≤ gamma
  observableValue := fun _ state => state.2
  physicalTransformation := fun shift => shift ≠ 0

def Evolution (gamma : Real) (position velocity : Real -> Real) : Prop :=
  ∀ time, HasDerivAt position (velocity time) time ∧ HasDerivAt velocity (-gamma * velocity time) time

def kineticLagrangian (_position velocity : Real) : Real := velocity ^ 2 / 2

def kineticMomentum (position velocity : Real) : Real := deriv (kineticLagrangian position) velocity

def kineticForce (position velocity : Real) : Real := deriv (fun q => kineticLagrangian q velocity) position

def EulerLagrangeRealization (gamma : Real) : Prop :=
  ∀ position velocity, Evolution gamma position velocity -> ∀ time,
    HasDerivAt (fun t => kineticMomentum (position t) (velocity t))
      (kineticForce (position time) (velocity time)) time

def kineticVariational (gamma : Real) : VariationalSymmetryContext Unit Unit where
  variationalSymmetry := fun _ _ => ∀ shift position velocity,
    kineticLagrangian (position + shift) velocity = kineticLagrangian position velocity
  conservationLaw := fun _ _ => ∀ position velocity, Evolution gamma position velocity ->
    ∀ first second, kineticMomentum (position first) (velocity first) =
      kineticMomentum (position second) (velocity second)

theorem every_nonzero_translation_is_an_actual_physical_law_symmetry
    (gamma shift : Real) (nonnegative : 0 ≤ gamma) (nonzero : shift ≠ 0) (state : State) :
    (physical gamma).PhysicalSymmetry () shift ∧
      (physical gamma).physicallyAdmissible state () ∧
      (physical gamma).stateTransformsTo shift state (translate shift state) ∧
      translate shift state ≠ state := by
  refine ⟨⟨nonzero, fun _ => rfl⟩, nonnegative, rfl, ?_⟩
  intro equal
  have position := congrArg Prod.fst equal
  change state.1 + shift = state.1 at position
  exact nonzero (by linarith)

theorem translating_an_actual_solution_preserves_the_physical_equations
    (gamma shift : Real) (position velocity : Real -> Real)
    (solution : Evolution gamma position velocity) :
    Evolution gamma (fun time => position time + shift) velocity := by
  intro time
  exact ⟨by simpa using (solution time).1.add_const shift, (solution time).2⟩

theorem the_kinetic_momentum_is_the_actual_velocity (position velocity : Real) :
    kineticMomentum position velocity = velocity := by
  have derivative : HasDerivAt (kineticLagrangian position) velocity velocity := by
    convert ((hasDerivAt_id velocity).pow 2).div_const 2 using 1
    dsimp [kineticLagrangian]
    ring
  exact derivative.deriv

theorem the_kinetic_force_is_zero (position velocity : Real) : kineticForce position velocity = 0 := by
  exact (hasDerivAt_const position (velocity ^ 2 / 2)).deriv

theorem the_kinetic_function_is_variationally_translation_invariant (gamma : Real) :
    (kineticVariational gamma).variationalSymmetry () () := by
  intro shift position velocity
  rfl

theorem actual_euler_lagrange_realization_supplies_the_variational_bridge
    (gamma : Real) (realization : EulerLagrangeRealization gamma) :
    (kineticVariational gamma).NoetherBridge := by
  intro _law _transformation _invariant position velocity solution first second
  have derivative (time : Real) :
      HasDerivAt (fun t => kineticMomentum (position t) (velocity t)) 0 time := by
    simpa only [the_kinetic_force_is_zero] using realization position velocity solution time
  exact is_const_of_deriv_eq_zero (fun time => (derivative time).differentiableAt)
    (fun time => (derivative time).deriv) first second

theorem the_free_physical_equations_realize_the_kinetic_euler_lagrange_equation :
    EulerLagrangeRealization 0 := by
  intro position velocity solution time
  simpa only [the_kinetic_momentum_is_the_actual_velocity, the_kinetic_force_is_zero,
    neg_zero, zero_mul] using (solution time).2

theorem the_library_derives_mechanical_momentum_conservation_for_free_motion :
    (kineticVariational 0).conservationLaw () () :=
  variational_symmetry_yields_conservation_only_through_bridge (kineticVariational 0) () ()
    (the_kinetic_function_is_variationally_translation_invariant 0)
    (actual_euler_lagrange_realization_supplies_the_variational_bridge 0
      the_free_physical_equations_realize_the_kinetic_euler_lagrange_equation)

def freePosition (time : Real) : Real := time
def freeVelocity (_time : Real) : Real := 1
def dampedVelocity (time : Real) : Real := Real.exp (-time)
def dampedPosition (time : Real) : Real := 1 - Real.exp (-time)

theorem the_free_path_is_an_actual_solution : Evolution 0 freePosition freeVelocity := by
  intro time
  exact ⟨hasDerivAt_id time, by simpa only [neg_zero, zero_mul] using hasDerivAt_const time (1 : Real)⟩

theorem the_actual_free_trajectory_retains_nonzero_conserved_momentum :
    Evolution 0 freePosition freeVelocity ∧
      kineticMomentum (freePosition 0) (freeVelocity 0) = 1 ∧
      kineticMomentum (freePosition 2) (freeVelocity 2) = 1 := by
  have initial : kineticMomentum (freePosition 0) (freeVelocity 0) = 1 := by
    simp [the_kinetic_momentum_is_the_actual_velocity, freeVelocity]
  have conserved := the_library_derives_mechanical_momentum_conservation_for_free_motion
    freePosition freeVelocity the_free_path_is_an_actual_solution 0 2
  exact ⟨the_free_path_is_an_actual_solution, initial, conserved.symm.trans initial⟩

theorem the_damped_path_is_an_actual_solution : Evolution 1 dampedPosition dampedVelocity := by
  intro time
  have velocity := (hasDerivAt_id time).neg.exp
  refine ⟨?_, ?_⟩
  · simpa [dampedPosition, dampedVelocity] using (hasDerivAt_const time (1 : Real)).sub velocity
  · simpa [dampedVelocity] using velocity

theorem the_actual_damped_mechanical_momentum_changes :
    kineticMomentum (dampedPosition 0) (dampedVelocity 0) = 1 ∧
      kineticMomentum (dampedPosition (Real.log 2)) (dampedVelocity (Real.log 2)) = 1 / 2 := by
  simp [the_kinetic_momentum_is_the_actual_velocity, dampedVelocity, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : Real) < 2)]

theorem translation_covariance_and_an_invariant_kinetic_function_do_not_supply_the_bridge :
    (physical 1).PhysicalSymmetry () 1 ∧
      (kineticVariational 1).variationalSymmetry () () ∧
      ¬(kineticVariational 1).NoetherBridge ∧ ¬EulerLagrangeRealization 1 := by
  have notBridge : ¬(kineticVariational 1).NoetherBridge := by
    intro bridge
    have conserved := bridge () () (the_kinetic_function_is_variationally_translation_invariant 1)
      dampedPosition dampedVelocity the_damped_path_is_an_actual_solution 0 (Real.log 2)
    rw [the_actual_damped_mechanical_momentum_changes.1,
      the_actual_damped_mechanical_momentum_changes.2] at conserved
    norm_num at conserved
  refine ⟨(every_nonzero_translation_is_an_actual_physical_law_symmetry 1 1
    (by norm_num) (by norm_num) (0, 1)).1,
    the_kinetic_function_is_variationally_translation_invariant 1, notBridge, ?_⟩
  exact fun realization => notBridge (actual_euler_lagrange_realization_supplies_the_variational_bridge 1 realization)

def weightedLagrangian (gamma time position velocity : Real) : Real :=
  Real.exp (gamma * time) * kineticLagrangian position velocity

def weightedMomentum (gamma time position velocity : Real) : Real :=
  deriv (weightedLagrangian gamma time position) velocity

def weightedVariational (gamma : Real) : VariationalSymmetryContext Unit Unit where
  variationalSymmetry := fun _ _ => ∀ time shift position velocity,
    weightedLagrangian gamma time (position + shift) velocity = weightedLagrangian gamma time position velocity
  conservationLaw := fun _ _ => ∀ position velocity, Evolution gamma position velocity -> ∀ first second,
    weightedMomentum gamma first (position first) (velocity first) =
      weightedMomentum gamma second (position second) (velocity second)

theorem the_weighted_canonical_momentum_is_computed (gamma time position velocity : Real) :
    weightedMomentum gamma time position velocity = Real.exp (gamma * time) * velocity := by
  have derivative : HasDerivAt (kineticLagrangian position) velocity velocity := by
    convert ((hasDerivAt_id velocity).pow 2).div_const 2 using 1
    dsimp [kineticLagrangian]
    ring
  exact (derivative.const_mul (Real.exp (gamma * time))).deriv

theorem the_weighted_function_retains_variational_translation_invariance (gamma : Real) :
    (weightedVariational gamma).variationalSymmetry () () := by
  intro time shift position velocity
  rfl

theorem the_weighted_momentum_has_zero_derivative_on_the_physical_dynamics
    (gamma : Real) (position velocity : Real -> Real) (solution : Evolution gamma position velocity) (time : Real) :
    HasDerivAt (fun t => weightedMomentum gamma t (position t) (velocity t)) 0 time := by
  have derivative := ((hasDerivAt_id time).const_mul gamma).exp.mul (solution time).2
  simp only [the_weighted_canonical_momentum_is_computed]
  convert derivative using 1
  ring

theorem the_weighted_variational_bridge_is_realized_by_the_physical_dynamics (gamma : Real) :
    (weightedVariational gamma).NoetherBridge := by
  intro _law _transformation _invariant position velocity solution first second
  have derivative := the_weighted_momentum_has_zero_derivative_on_the_physical_dynamics gamma position velocity solution
  exact is_const_of_deriv_eq_zero (fun time => (derivative time).differentiableAt)
    (fun time => (derivative time).deriv) first second

theorem the_library_derives_the_weighted_conservation_law_for_damped_motion :
    (weightedVariational 1).conservationLaw () () :=
  variational_symmetry_yields_conservation_only_through_bridge (weightedVariational 1) () ()
    (the_weighted_function_retains_variational_translation_invariance 1)
    (the_weighted_variational_bridge_is_realized_by_the_physical_dynamics 1)

theorem the_conserved_weighted_momentum_is_not_mechanical_momentum :
    weightedMomentum 1 0 (dampedPosition 0) (dampedVelocity 0) = 1 ∧
      weightedMomentum 1 (Real.log 2) (dampedPosition (Real.log 2)) (dampedVelocity (Real.log 2)) = 1 ∧
      kineticMomentum (dampedPosition (Real.log 2)) (dampedVelocity (Real.log 2)) = 1 / 2 := by
  have initial : weightedMomentum 1 0 (dampedPosition 0) (dampedVelocity 0) = 1 := by
    simp [the_weighted_canonical_momentum_is_computed, dampedVelocity]
  have conserved := the_library_derives_the_weighted_conservation_law_for_damped_motion
    dampedPosition dampedVelocity the_damped_path_is_an_actual_solution 0 (Real.log 2)
  exact ⟨initial, conserved.symm.trans initial, the_actual_damped_mechanical_momentum_changes.2⟩

-- Interface checks: omitted roles cannot be asserted or denied by projection.
example (_context : PhysicalSymmetryContext Real Unit State Unit Real Unit) : True := by
  fail_if_success have _ := _context.selectedStateForLaw () (0, 1) ()
  fail_if_success have _ := _context.descriptiveReexpression 1
  fail_if_success have _ := _context.variationalSymmetry () 1
  fail_if_success have _ := _context.conservationLaw () 1
  trivial

example (_context : VariationalSymmetryContext Unit Unit) : True := by
  fail_if_success have _ := _context.physicalTransformation ()
  fail_if_success have _ := _context.stateTransformsTo
  fail_if_success have _ := _context.physicallyAdmissible
  fail_if_success have _ := _context.observableValue
  trivial

end SymmetryRoleReuse

/-!
The free-particle diagnostic below tests the initial-coordinate/initial-rate
distinction in Hamilton 1834, p. 250. It also tests the pointwise closure
boundary used in Mori 1965, pp. 437-438, without interpreting a most-probable
path as every microscopic path. No probability law or Markov conclusion is
inferred from the observed branching relation.
-/

namespace ObservedHistoryReuse

open PhysicsLogic.Framework.InitialEnsemblePrediction

abbrev Initial := Real × Real

def phase (time : Real) (initial : Initial) : Initial :=
  (initial.1 + time * initial.2, initial.2)

def position (time : Real) (initial : Initial) : Real := (phase time initial).1
def velocity (time : Real) (initial : Initial) : Real := (phase time initial).2

def allowed (current future : Real) (_initial : Initial) : Prop :=
  current ∈ Set.Ici 0 ∧ future ∈ Set.Ici 0 ∧ current ≤ future

def fixedVelocity (current future : Real) (initial : Initial) : Prop :=
  allowed current future initial ∧ initial.2 = 2

theorem the_same_phase_trajectory_solves_free_motion (time : Real) (initial : Initial) :
    HasDerivAt (fun t => position t initial) (velocity time initial) time ∧
      HasDerivAt (fun t => velocity t initial) 0 time := by
  constructor
  · simpa [position, velocity, phase] using
      (((hasDerivAt_id time).mul_const initial.2).const_add initial.1)
  · exact hasDerivAt_const time initial.2

theorem the_full_phase_observation_has_actual_measurable_closure :
    MeasurableStateClosureOn phase (Set.Ici 0) := by
  intro current _currentInside future _futureInside _before
  refine ⟨fun state => (state.1 + (future - current) * state.2, state.2), by fun_prop, ?_⟩
  intro initial
  apply Prod.ext
  · dsimp [phase]
    ring
  · rfl

theorem the_framework_derives_paradigm_determinism_of_full_phase_data (current : Real) :
    (ObservedHistory.dynamics phase allowed current).ForwardDeterministic :=
  measurable_closure_has_paradigm_observed_forward_uniqueness
    phase (Set.Ici 0) the_full_phase_observation_has_actual_measurable_closure current

theorem the_library_supplies_an_actual_unique_phase_successor :
    (ObservedHistory.dynamics phase allowed 0).UniqueForwardEvolutionAt 1 (0, 1) := by
  simpa only [phase, zero_mul, add_zero] using
    ObservedHistory.determination_and_an_admitted_history_give_unique_observed_evolution
      phase allowed 0 1 (0, 1) (by norm_num [allowed])
      ((ObservedHistory.determined_future_iff_observed_forward_uniqueness phase allowed 0 1).mpr
        (the_framework_derives_paradigm_determinism_of_full_phase_data 0 1))

theorem equal_positions_hide_actual_distinct_future_positions :
    position 0 (0, 1) = position 0 (0, 3) ∧
      position 1 (0, 1) = 1 ∧ position 1 (0, 3) = 3 := by
  norm_num [position, phase]

theorem the_library_detects_position_branching_without_phase_branching :
    (ObservedHistory.dynamics position allowed 0).ForwardBranchingAt 1 0 ∧
      ¬(ObservedHistory.dynamics phase allowed 0).ForwardBranchingAt 1 (0, 1) := by
  constructor
  · simpa only [position, phase, zero_mul, add_zero] using
      ObservedHistory.equal_present_and_distinct_futures_give_observed_branching
      position allowed 0 1 (0, 1) (0, 3) (by norm_num [allowed]) (by norm_num [allowed])
      (by norm_num [position, phase]) (by norm_num [position, phase])
  · exact unique_forward_evolution_excludes_branching_at
      (ObservedHistory.dynamics phase allowed 0) 1 (0, 1)
      the_library_supplies_an_actual_unique_phase_successor

theorem the_fixed_velocity_sector_has_pointwise_position_closure (current future : Real) :
    ObservedHistory.FutureDeterminedAt position fixedVelocity current future := by
  intro first second firstAllowed secondAllowed same
  dsimp [position, phase] at same ⊢
  rw [firstAllowed.2, secondAllowed.2] at same ⊢
  linarith

theorem the_library_restores_unique_position_evolution_only_in_the_selected_sector :
    (ObservedHistory.dynamics position fixedVelocity 0).UniqueForwardEvolutionAt 1 0 := by
  simpa only [position, phase, zero_mul, add_zero] using
    ObservedHistory.determination_and_an_admitted_history_give_unique_observed_evolution
      position fixedVelocity 0 1 (0, 2) (by norm_num [fixedVelocity, allowed])
      (the_fixed_velocity_sector_has_pointwise_position_closure 0 1)

theorem velocity_is_closed_without_recovering_the_initial_position (current future : Real) :
    ObservedHistory.FutureDeterminedAt velocity allowed current future := by
  intro _first _second _firstAllowed _secondAllowed same
  exact same

theorem the_library_allows_unique_reduced_evolution_without_full_state_recovery :
    phase 0 (0, 1) ≠ phase 0 (3, 1) ∧ velocity 0 (0, 1) = velocity 0 (3, 1) ∧
      (ObservedHistory.dynamics velocity allowed 0).UniqueForwardEvolutionAt 1 1 := by
  refine ⟨by norm_num [phase], rfl, ?_⟩
  exact ObservedHistory.determination_and_an_admitted_history_give_unique_observed_evolution
    velocity allowed 0 1 (0, 1) (by norm_num [allowed])
    (velocity_is_closed_without_recovering_the_initial_position 0 1)

theorem the_library_preserves_closure_under_a_genuine_sector_restriction :
    ObservedHistory.FutureDeterminedAt velocity fixedVelocity 0 1 :=
  ObservedHistory.determination_restricts_to_admitted_histories
    velocity allowed fixedVelocity 0 1 (fun _ admitted => admitted.1)
    (velocity_is_closed_without_recovering_the_initial_position 0 1)

theorem the_library_rejects_existence_for_an_unrealized_selected_velocity :
    (ObservedHistory.dynamics velocity fixedVelocity 0).UniqueForwardEvolutionAt 1 2 ∧
      ¬(ObservedHistory.dynamics velocity fixedVelocity 0).HasForwardEvolutionAt 1 3 := by
  constructor
  · exact ObservedHistory.determination_and_an_admitted_history_give_unique_observed_evolution
      velocity fixedVelocity 0 1 (0, 2) (by norm_num [fixedVelocity, allowed])
      the_library_preserves_closure_under_a_genuine_sector_restriction
  · apply ObservedHistory.no_admitted_present_history_excludes_observed_evolution
    rintro ⟨initial, admitted, observed⟩
    change initial.2 = 3 at observed
    linarith [admitted.2]

end ObservedHistoryReuse

end PhysicsLogicConsumer.ClassicalDynamics
