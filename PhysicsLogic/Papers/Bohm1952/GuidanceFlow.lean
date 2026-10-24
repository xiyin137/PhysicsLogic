import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import PhysicsLogic.Paradigm.Dynamics
import Mathlib.Tactic

/-!
# Configuration Histories and the Guidance Equation

Part I, pp. 170-171: a transported configuration must integrate the guidance
velocity, not merely give the right endpoint probability law. These are
local regular-interval conditions. They do not prove existence, uniqueness,
global avoidance of nodes, or transport of a measure by a continuity PDE.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohm1952.GuidanceFlow

structure History (n : Nat) (Configuration : Type*) where
  position : ℝ → Configuration
  coordinates : Configuration → (Fin n → ℝ)
  fromCoordinates : (Fin n → ℝ) → Configuration
  velocity : ℝ → Configuration → Fin n → ℝ
  admissible : ℝ → Configuration → Prop

namespace History

variable {n : Nat} {Configuration : Type*}

def withPosition (history : History n Configuration) (position : ℝ → Configuration) : History n Configuration :=
  { history with position := position }

def coordinateVelocity (history : History n Configuration) (time : ℝ) (position : Fin n → ℝ) : Fin n → ℝ :=
  history.velocity time (history.fromCoordinates position)

def coordinateDomain (history : History n Configuration) (time : ℝ) : Set (Fin n → ℝ) :=
  {position | history.admissible time (history.fromCoordinates position)}

/-- A uniform spatial Lipschitz bound on the selected time interval and chart. -/
def LipschitzVelocityOn (history : History n Configuration) (start finish : ℝ) : Prop :=
  ∃ bound : NNReal, ∀ time ∈ Set.uIcc start finish,
    LipschitzOnWith bound (history.coordinateVelocity time) (history.coordinateDomain time)

/-- The coordinate decoder is required only along the actual history. -/
def SolvesOn (history : History n Configuration) (initial : Configuration)
    (start finish : ℝ) : Prop :=
  0 < n ∧ start ≠ finish ∧ history.position start = initial ∧
    ∀ time ∈ Set.uIcc start finish,
      history.admissible time (history.position time) ∧
      history.fromCoordinates (history.coordinates (history.position time)) = history.position time ∧
      ∀ axis, HasDerivAt (fun value => history.coordinates (history.position value) axis)
        (history.velocity time (history.position time) axis) time

theorem guidance_is_the_actual_trajectory_derivative (history : History n Configuration)
    {initial : Configuration} {start finish : ℝ} (solution : history.SolvesOn initial start finish)
    (time : ℝ) (inside : time ∈ Set.uIcc start finish) (axis : Fin n) :
    deriv (fun value => history.coordinates (history.position value) axis) time =
      history.velocity time (history.position time) axis :=
  ((solution.2.2.2 time inside).2.2 axis).deriv

theorem actual_coordinate_history_is_continuous (history : History n Configuration)
    {initial : Configuration} {start finish : ℝ} (solution : history.SolvesOn initial start finish) :
    ContinuousOn (fun time => history.coordinates (history.position time)) (Set.uIcc start finish) := by
  intro time inside
  exact (hasDerivAt_pi.mpr (solution.2.2.2 time inside).2.2).continuousAt.continuousWithinAt

theorem actual_coordinate_history_solves_the_same_vector_field (history : History n Configuration)
    {initial : Configuration} {start finish : ℝ} (solution : history.SolvesOn initial start finish)
    (time : ℝ) (inside : time ∈ Set.uIcc start finish) :
    HasDerivAt (fun value => history.coordinates (history.position value))
      (history.coordinateVelocity time (history.coordinates (history.position time))) time ∧
      history.coordinates (history.position time) ∈ history.coordinateDomain time := by
  have atTime := solution.2.2.2 time inside
  unfold coordinateVelocity coordinateDomain
  rw [atTime.2.1]
  refine ⟨hasDerivAt_pi.mpr atTime.2.2, ?_⟩
  change history.admissible time (history.fromCoordinates (history.coordinates (history.position time)))
  rw [atTime.2.1]
  exact atTime.1

theorem lipschitz_guidance_has_one_actual_history (history : History n Configuration)
    {initial : Configuration} {start finish : ℝ}
    (solution : history.SolvesOn initial start finish)
    (regularity : history.LipschitzVelocityOn start finish)
    (candidate : ℝ → Configuration)
    (alternative : (history.withPosition candidate).SolvesOn initial start finish) :
    Set.EqOn candidate history.position (Set.uIcc start finish) := by
  obtain ⟨bound, lipschitz⟩ := regularity
  have candidateContinuous := (history.withPosition candidate).actual_coordinate_history_is_continuous alternative
  have actualContinuous := history.actual_coordinate_history_is_continuous solution
  have candidateODE := (history.withPosition candidate).actual_coordinate_history_solves_the_same_vector_field alternative
  have actualODE := history.actual_coordinate_history_solves_the_same_vector_field solution
  have initialEquality : history.coordinates (candidate start) = history.coordinates (history.position start) := by
    rw [solution.2.2.1]
    exact congrArg history.coordinates alternative.2.2.1
  have sameCoordinates : Set.EqOn (fun time => history.coordinates (candidate time))
      (fun time => history.coordinates (history.position time)) (Set.uIcc start finish) := by
    rcases le_total start finish with forward | backward
    · rw [Set.uIcc_of_le forward] at lipschitz candidateContinuous actualContinuous candidateODE actualODE ⊢
      exact ODE_solution_unique_of_mem_Icc_right
        (fun time inside => lipschitz time (Set.mem_Icc_of_Ico inside))
        candidateContinuous
        (fun time inside => (candidateODE time (Set.mem_Icc_of_Ico inside)).1.hasDerivWithinAt)
        (fun time inside => (candidateODE time (Set.mem_Icc_of_Ico inside)).2)
        actualContinuous
        (fun time inside => (actualODE time (Set.mem_Icc_of_Ico inside)).1.hasDerivWithinAt)
        (fun time inside => (actualODE time (Set.mem_Icc_of_Ico inside)).2)
        initialEquality
    · rw [Set.uIcc_of_ge backward] at lipschitz candidateContinuous actualContinuous candidateODE actualODE ⊢
      exact ODE_solution_unique_of_mem_Icc_left
        (fun time inside => lipschitz time (Set.mem_Icc_of_Ioc inside))
        candidateContinuous
        (fun time inside => (candidateODE time (Set.mem_Icc_of_Ioc inside)).1.hasDerivWithinAt)
        (fun time inside => (candidateODE time (Set.mem_Icc_of_Ioc inside)).2)
        actualContinuous
        (fun time inside => (actualODE time (Set.mem_Icc_of_Ioc inside)).1.hasDerivWithinAt)
        (fun time inside => (actualODE time (Set.mem_Icc_of_Ioc inside)).2)
        initialEquality
  intro time inside
  have decoded := congrArg history.fromCoordinates (sameCoordinates inside)
  exact (alternative.2.2.2 time inside).2.1.symm.trans
    (decoded.trans (solution.2.2.2 time inside).2.1)

theorem zero_guidance_keeps_the_actual_configuration_fixed (history : History n Configuration)
    {initial : Configuration} {start finish : ℝ} (solution : history.SolvesOn initial start finish)
    (zero : ∀ time ∈ Set.uIcc start finish, ∀ axis,
      history.velocity time (history.position time) axis = 0) :
    ∀ time ∈ Set.uIcc start finish, history.position time = initial := by
  intro time inside
  have coordinateEquality : history.coordinates (history.position time) =
      history.coordinates (history.position start) := by
    funext axis
    have constant := constant_of_has_deriv_right_zero
      (f := fun value => history.coordinates (history.position value) axis)
      (a := min start finish) (b := max start finish)
      (fun value member => ((solution.2.2.2 value member).2.2 axis).continuousAt.continuousWithinAt)
      (fun value member => by
        have derivative := (solution.2.2.2 value (Set.mem_Icc_of_Ico member)).2.2 axis
        rw [zero value (Set.mem_Icc_of_Ico member) axis] at derivative
        exact derivative.hasDerivWithinAt)
    exact (constant time inside).trans (constant start (Set.left_mem_uIcc)).symm
  rw [← (solution.2.2.2 time inside).2.1, coordinateEquality,
    (solution.2.2.2 start Set.left_mem_uIcc).2.1, solution.2.2.1]

end History

namespace Countermodels

/-- A differentiable phase with continuous but non-Lipschitz guidance at zero. -/
noncomputable def nonLipschitzPhase (position : ℝ) : ℝ :=
  ∫ value in (0 : ℝ)..position, 2 * Real.sqrt |value|

theorem non_lipschitz_phase_has_its_actual_gradient (position : ℝ) :
    deriv nonLipschitzPhase position = 2 * Real.sqrt |position| := by
  have continuous : Continuous (fun value : ℝ => 2 * Real.sqrt |value|) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable 0 position)
    continuous.stronglyMeasurable.stronglyMeasurableAtFilter (continuous.continuousAt)).deriv

noncomputable def squareRootHistory (path : ℝ → ℝ) : History 1 ℝ where
  position := path
  coordinates := fun position _ => position
  fromCoordinates := fun coordinates => coordinates 0
  velocity := fun _ position _ => deriv nonLipschitzPhase position
  admissible := fun _ position => 0 ≤ position

theorem stationary_square_root_history_solves_guidance :
    (squareRootHistory (fun _ => 0)).SolvesOn 0 0 1 := by
  refine ⟨by norm_num, by norm_num, rfl, ?_⟩
  intro time _inside
  refine ⟨le_rfl, rfl, ?_⟩
  intro axis
  change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv nonLipschitzPhase 0) time
  rw [non_lipschitz_phase_has_its_actual_gradient]
  simpa using hasDerivAt_const time (0 : ℝ)

theorem moving_square_root_history_solves_guidance :
    (squareRootHistory (fun time => time ^ 2)).SolvesOn 0 0 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num [squareRootHistory], ?_⟩
  intro time inside
  have nonnegative : 0 ≤ time := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ inside).1
  refine ⟨sq_nonneg time, rfl, ?_⟩
  intro axis
  change HasDerivAt (fun value : ℝ => value ^ 2) (deriv nonLipschitzPhase (time ^ 2)) time
  rw [non_lipschitz_phase_has_its_actual_gradient, abs_of_nonneg (sq_nonneg time), Real.sqrt_sq nonnegative]
  simpa using (hasDerivAt_id time).pow 2

theorem actual_guidance_existence_does_not_establish_uniqueness :
    (squareRootHistory (fun _ => 0)).SolvesOn 0 0 1 ∧
    (squareRootHistory (fun time => time ^ 2)).SolvesOn 0 0 1 ∧
    ¬Set.EqOn (fun _ : ℝ => (0 : ℝ)) (fun time => time ^ 2) (Set.uIcc (0 : ℝ) 1) ∧
    ¬(squareRootHistory (fun _ => 0)).LipschitzVelocityOn 0 1 := by
  refine ⟨stationary_square_root_history_solves_guidance, moving_square_root_history_solves_guidance, ?_, ?_⟩
  · intro same
    have impossible := same Set.right_mem_uIcc
    norm_num at impossible
  · intro regularity
    have unique := (squareRootHistory (fun _ => 0)).lipschitz_guidance_has_one_actual_history
      stationary_square_root_history_solves_guidance regularity (fun time => time ^ 2)
      moving_square_root_history_solves_guidance Set.right_mem_uIcc
    norm_num [squareRootHistory] at unique

def squaredState (position : ℝ) : ℝ := position ^ 2

def stateDynamics : PhysicsLogic.Paradigm.Dynamics.Dynamics ℝ ℝ where
  evolves := fun _ initial final => final = initial

theorem unique_encoded_state_does_not_recover_a_unique_configuration :
    stateDynamics.UniqueForwardEvolutionAt 1 (squaredState 1) ∧
    squaredState 1 = squaredState (-1) ∧ (1 : ℝ) ≠ -1 ∧
    ¬∃ decode : ℝ → ℝ, Function.LeftInverse decode squaredState := by
  refine ⟨⟨squaredState 1, rfl, fun _ evolution => evolution⟩, by norm_num [squaredState]; rfl, by norm_num, ?_⟩
  rintro ⟨decode, inverse⟩
  have impossible : (1 : ℝ) = -1 := inverse.injective (by norm_num [squaredState]; rfl)
  norm_num at impossible

def closedExcursion (initial : ℝ) : History 1 ℝ where
  position := fun time => initial + time * (1 - time)
  coordinates := fun position _ => position
  fromCoordinates := fun coordinates => coordinates 0
  velocity := fun _ _ _ => 0
  admissible := fun time _ => time ∈ Set.Icc (0 : ℝ) 1

theorem correct_endpoints_do_not_establish_guidance (initial : ℝ) :
    (closedExcursion initial).position 0 = initial ∧
    (closedExcursion initial).position 1 = initial ∧
    ¬(closedExcursion initial).SolvesOn initial 0 1 := by
  refine ⟨by simp [closedExcursion], by simp [closedExcursion], ?_⟩
  intro solution
  have constant := (closedExcursion initial).zero_guidance_keeps_the_actual_configuration_fixed
    solution (by intros; rfl) (1 / 2) (by norm_num [Set.uIcc])
  change initial + (1 / 2 : ℝ) * (1 - 1 / 2) = initial at constant
  linarith

end Countermodels

end PhysicsLogic.Papers.Bohm1952.GuidanceFlow
