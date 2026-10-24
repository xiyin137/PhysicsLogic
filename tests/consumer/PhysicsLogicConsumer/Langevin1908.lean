import PhysicsLogic.Framework.RandomDisplacementDiffusion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

/-!
Held-out use of the frozen public library for Langevin 1908, section II,
original pp. 531-532. All moments are actual measure integrals; the source
chain requires normalized probability data and genuine differentiability.
The force-position and initial-position/displacement closures are separate
inputs. Symmetric forcing is not identified with either closure. Averaging
and solution of the moment ODE remain explicitly named mathematical inputs.
The finite transient is retained before the source's late-time specialization.
No white-noise process, microscopic fluid, or experimental fit is constructed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.Langevin1908

open MeasureTheory PhysicsLogic.Framework.StochasticDisplacement

structure Ensemble (Sample : Type) [MeasurableSpace Sample] where
  law : Measure Sample
  position : Real -> Sample -> Real
  force : Real -> Sample -> Real
  mass : Real
  viscosity : Real
  radius : Real
  thermalEnergy : Real

namespace Ensemble

variable {Sample : Type} [MeasurableSpace Sample]

def drag (data : Ensemble Sample) : Real := 6 * Real.pi * data.viscosity * data.radius
def diffusion (data : Ensemble Sample) : Real := data.thermalEnergy / data.drag
def relaxationTime (data : Ensemble Sample) : Real := data.mass / data.drag

def PhysicalParameters (data : Ensemble Sample) : Prop :=
  0 < data.mass ∧ 0 < data.viscosity ∧ 0 < data.radius ∧ 0 < data.thermalEnergy

def velocity (data : Ensemble Sample) (time : Real) (sample : Sample) : Real :=
  deriv (fun t => data.position t sample) time

def positionSquare (data : Ensemble Sample) (time : Real) : Real :=
  ∫ sample, data.position time sample ^ 2 ∂data.law

def velocitySquare (data : Ensemble Sample) (time : Real) : Real :=
  ∫ sample, data.velocity time sample ^ 2 ∂data.law

def positionForce (data : Ensemble Sample) (time : Real) : Real :=
  ∫ sample, data.position time sample * data.force time sample ∂data.law

def displacementSquare (data : Ensemble Sample) (time : Real) : Real :=
  ∫ sample, (data.position time sample - data.position 0 sample) ^ 2 ∂data.law

def initialDisplacement (data : Ensemble Sample) (time : Real) : Real :=
  ∫ sample, data.position 0 sample * (data.position time sample - data.position 0 sample) ∂data.law

/-- The two random variables are an initial position and a later displacement,
not two independent collision increments. -/
def positionIncrementPair (data : Ensemble Sample) (time : Real) : Process Sample 1 where
  law := data.law
  increment := fun step sample _ =>
    if step = 0 then data.position 0 sample else data.position time sample - data.position 0 sample

def NewtonEquationAt (data : Ensemble Sample) (time : Real) : Prop :=
  ∀ sample, DifferentiableAt Real (fun t => data.position t sample) time ∧
    DifferentiableAt Real (fun t => data.velocity t sample) time ∧
    data.mass * deriv (fun t => data.velocity t sample) time =
      -data.drag * data.velocity time sample + data.force time sample

def EquipartitionAt (data : Ensemble Sample) (time : Real) : Prop :=
  data.mass * data.velocitySquare time = data.thermalEnergy

/-- Averaging equation (4), including interchange with actual derivatives. -/
def AveragedNewtonAt (data : Ensemble Sample) (time : Real) : Prop :=
  DifferentiableAt Real data.positionSquare time ∧
    DifferentiableAt Real (deriv data.positionSquare) time ∧
    data.mass / 2 * deriv (deriv data.positionSquare) time - data.mass * data.velocitySquare time =
      -data.drag / 2 * deriv data.positionSquare time + data.positionForce time

def MomentODEAt (data : Ensemble Sample) (time : Real) : Prop :=
  DifferentiableAt Real data.positionSquare time ∧
    DifferentiableAt Real (deriv data.positionSquare) time ∧
    data.mass / 2 * deriv (deriv data.positionSquare) time +
      data.drag / 2 * deriv data.positionSquare time = data.thermalEnergy

theorem force_closure_and_equipartition_give_the_moment_ode (data : Ensemble Sample)
    (time : Real) (averaged : data.AveragedNewtonAt time)
    (thermal : data.EquipartitionAt time) (forceClosure : data.positionForce time = 0) :
    data.MomentODEAt time := by
  unfold AveragedNewtonAt at averaged
  rcases averaged with ⟨firstDerivative, secondDerivative, averaged⟩
  unfold EquipartitionAt at thermal
  unfold MomentODEAt
  refine ⟨firstDerivative, secondDerivative, ?_⟩
  rw [thermal, forceClosure] at averaged
  linarith

theorem the_library_retains_the_initial_displacement_cross_term (data : Ensemble Sample)
    (time : Real) (moments : SquareIntegrableStepsAt (data.positionIncrementPair time) 2) :
    data.displacementSquare time = data.positionSquare time - data.positionSquare 0 -
      2 * data.initialDisplacement time := by
  have finalPosition : prefixDisplacement (data.positionIncrementPair time) 2 =
      fun sample _ => data.position time sample := by
    funext sample axis
    simp [prefixDisplacement, positionIncrementPair, Finset.sum_range_succ]
  have initialPosition : prefixDisplacement (data.positionIncrementPair time) 1 =
      fun sample _ => data.position 0 sample := by
    funext sample axis
    simp [prefixDisplacement, positionIncrementPair]
  have balance := mean_square_successor_retains_cross_moments
    (data.positionIncrementPair time) 1 moments
  simp only [Nat.reduceAdd, meanSquareDisplacement, finalPosition, initialPosition] at balance
  simp only [squaredLength, stepCrossMoment, PhysicsLogic.Framework.StochasticDisplacement.dotProduct,
    Fin.sum_univ_one, Finset.sum_range_one, positionIncrementPair,
    ite_true, ite_false, Nat.one_ne_zero, ← pow_two] at balance
  change data.positionSquare time = data.positionSquare 0 + data.displacementSquare time +
    2 * data.initialDisplacement time at balance
  linarith

theorem independence_supplies_a_distinct_sufficient_closure (data : Ensemble Sample)
    (time : Real) (physical : ProbabilityMomentDataAt (data.positionIncrementPair time) 2)
    (centered : CenteredStepsAt (data.positionIncrementPair time) 2)
    (independent : PairwiseIndependentStepsAt (data.positionIncrementPair time) 2) :
    data.initialDisplacement time = 0 := by
  simpa [stepCrossMoment, PhysicsLogic.Framework.StochasticDisplacement.dotProduct,
    positionIncrementPair, initialDisplacement] using
    independent_centered_steps_have_zero_cross_moment (data.positionIncrementPair time) 2
      physical centered independent 0 1 (by decide) (by decide) (by decide)

def relaxedRate (data : Ensemble Sample) (constant time : Real) : Real :=
  2 * data.diffusion + constant * Real.exp (-time / data.relaxationTime)

def transient (data : Ensemble Sample) (constant time : Real) : Real :=
  constant * data.relaxationTime * (1 - Real.exp (-time / data.relaxationTime))

theorem physical_parameters_give_positive_diffusion_and_relaxation (data : Ensemble Sample)
    (physical : data.PhysicalParameters) : 0 < data.diffusion ∧ 0 < data.relaxationTime := by
  rcases physical with ⟨mass, viscosity, radius, thermal⟩
  have positiveDrag : 0 < data.drag := by unfold drag; positivity
  exact ⟨div_pos thermal positiveDrag, div_pos mass positiveDrag⟩

theorem the_exponential_relaxation_integrates_to_the_position_moment_change
    (data : Ensemble Sample) (physical : data.PhysicalParameters) (constant time : Real)
    (nonnegative : 0 ≤ time)
    (solution : ∀ t, 0 ≤ t -> HasDerivAt data.positionSquare (data.relaxedRate constant t) t) :
    data.positionSquare time - data.positionSquare 0 =
      2 * data.diffusion * time + data.transient constant time := by
  have tauNonzero := ne_of_gt (data.physical_parameters_give_positive_diffusion_and_relaxation physical).2
  let primitive := fun t : Real => 2 * data.diffusion * t -
    constant * data.relaxationTime * Real.exp (-t / data.relaxationTime)
  have primitiveDerivative (t : Real) : HasDerivAt primitive (data.relaxedRate constant t) t := by
    convert ((hasDerivAt_id t).const_mul (2 * data.diffusion)).sub
      ((((hasDerivAt_id t).neg.div_const data.relaxationTime).exp).const_mul
        (constant * data.relaxationTime)) using 1
    dsimp [primitive, relaxedRate]
    field_simp
    ring
  have continuous : Continuous (data.relaxedRate constant) := by unfold relaxedRate; fun_prop
  have integral : IntervalIntegrable (data.relaxedRate constant) volume 0 time :=
    continuous.intervalIntegrable _ _
  have first := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t member => solution t ((Set.uIcc_of_le nonnegative ▸ member).1)) integral
  have second := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitiveDerivative t) integral
  calc
    _ = _ := first.symm.trans second
    _ = _ := by dsimp [primitive, transient]; simp; ring

theorem the_library_derives_the_displacement_law_with_both_corrections
    (data : Ensemble Sample) (physical : data.PhysicalParameters) (constant time : Real)
    (nonnegative : 0 ≤ time)
    (moments : SquareIntegrableStepsAt (data.positionIncrementPair time) 2)
    (solution : ∀ t, 0 ≤ t -> HasDerivAt data.positionSquare (data.relaxedRate constant t) t) :
    data.displacementSquare time = 2 * data.diffusion * time +
      data.transient constant time - 2 * data.initialDisplacement time := by
  rw [data.the_library_retains_the_initial_displacement_cross_term time moments,
    data.the_exponential_relaxation_integrates_to_the_position_moment_change physical constant time nonnegative solution]

/-- The source chain is conditional on both moment closures and imported
averaging/ODE analysis, not on a ready-made displacement conclusion. -/
theorem newton_averaging_and_two_closures_give_the_source_law
    (data : Ensemble Sample) (physical : data.PhysicalParameters) (constant time : Real)
    (nonnegative : 0 ≤ time)
    (moments : ProbabilityMomentDataAt (data.positionIncrementPair time) 2)
    (newton : ∀ t, 0 ≤ t -> data.NewtonEquationAt t)
    (averaging : ∀ t, 0 ≤ t -> data.NewtonEquationAt t -> data.AveragedNewtonAt t)
    (thermal : ∀ t, 0 ≤ t -> data.EquipartitionAt t)
    (forceClosure : ∀ t, 0 ≤ t -> data.positionForce t = 0)
    (odeSolution : (∀ t, 0 ≤ t -> data.MomentODEAt t) ->
      ∀ t, 0 ≤ t -> HasDerivAt data.positionSquare (data.relaxedRate constant t) t)
    (displacementClosure : data.initialDisplacement time = 0) :
    data.displacementSquare time = 2 * data.diffusion * time + data.transient constant time := by
  have ode := fun t ht => data.force_closure_and_equipartition_give_the_moment_ode t
    (averaging t ht (newton t ht)) (thermal t ht) (forceClosure t ht)
  simpa [displacementClosure] using
    data.the_library_derives_the_displacement_law_with_both_corrections
      physical constant time nonnegative moments.2 (odeSolution ode)

theorem a_nonzero_relaxation_mode_never_vanishes_at_a_finite_time
    (data : Ensemble Sample) (constant time : Real) (nonzero : constant ≠ 0) :
    data.relaxedRate constant time ≠ 2 * data.diffusion := by
  unfold relaxedRate
  exact fun equality => (mul_ne_zero nonzero (Real.exp_ne_zero _)) (by linarith)

theorem late_time_replacement_has_an_explicit_two_term_error
    (data : Ensemble Sample) (physical : data.PhysicalParameters) (constant time : Real)
    (nonnegative : 0 ≤ time)
    (moments : SquareIntegrableStepsAt (data.positionIncrementPair time) 2)
    (solution : ∀ t, 0 ≤ t -> HasDerivAt data.positionSquare (data.relaxedRate constant t) t) :
    |data.displacementSquare time - 2 * data.diffusion * time| ≤
      |constant| * data.relaxationTime + 2 * |data.initialDisplacement time| := by
  have tau := (data.physical_parameters_give_positive_diffusion_and_relaxation physical).2
  have decay : Real.exp (-time / data.relaxationTime) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonnegative) (le_of_lt tau))
  have transientBound : |data.transient constant time| ≤ |constant| * data.relaxationTime := by
    unfold transient
    rw [abs_mul, abs_mul, abs_of_pos tau, abs_of_nonneg (sub_nonneg.mpr decay)]
    nlinarith [Real.exp_pos (-time / data.relaxationTime), abs_nonneg constant,
      mul_nonneg (abs_nonneg constant) (le_of_lt tau)]
  rw [data.the_library_derives_the_displacement_law_with_both_corrections physical constant time nonnegative moments solution]
  have cancel : 2 * data.diffusion * time + data.transient constant time -
      2 * data.initialDisplacement time - 2 * data.diffusion * time =
      data.transient constant time - 2 * data.initialDisplacement time := by ring
  rw [cancel]
  calc
    _ ≤ |data.transient constant time| + |2 * data.initialDisplacement time| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; norm_num; linarith

def displacementObservation (data : Ensemble Sample) (time : Real) : Observation Sample 1 where
  law := data.law
  displacement := fun sample _ => data.position time sample - data.position 0 sample

theorem stationary_rate_and_zero_cross_moment_give_nonvacuous_source_spreading
    (data : Ensemble Sample) (physical : data.PhysicalParameters) (time : Real)
    (positive : 0 < time)
    (moments : ProbabilityMomentDataAt (data.positionIncrementPair time) 2)
    (stationary : ∀ t, 0 ≤ t -> HasDerivAt data.positionSquare (data.relaxedRate 0 t) t)
    (closure : data.initialDisplacement time = 0) :
    data.displacementSquare time = data.thermalEnergy / (3 * Real.pi * data.viscosity * data.radius) * time ∧
      (data.displacementObservation time).NonvacuousSpreadingAt := by
  have spread : data.displacementSquare time = 2 * data.diffusion * time := by
    simpa [transient, closure] using
      data.the_library_derives_the_displacement_law_with_both_corrections physical 0 time
        (le_of_lt positive) moments.2 stationary
  have coefficient : 2 * data.diffusion =
      data.thermalEnergy / (3 * Real.pi * data.viscosity * data.radius) := by
    unfold diffusion drag
    ring
  refine ⟨by rw [spread, coefficient], ?_⟩
  apply Observation.physical_positive_moment_realizes_nonvacuous_spreading
  · refine ⟨moments.1, ?_⟩
    intro axis
    simpa [displacementObservation, positionIncrementPair] using
      moments.2 1 (by decide) axis
  · change 0 < ∫ sample, ∑ _axis : Fin 1,
      (data.position time sample - data.position 0 sample) ^ 2 ∂data.law
    simp only [Fin.sum_univ_one]
    change 0 < data.displacementSquare time
    rw [spread]
    exact mul_pos (mul_pos (by norm_num)
      (data.physical_parameters_give_positive_diffusion_and_relaxation physical).1) positive

end Ensemble

namespace DynamicalDiagnostic

def law : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

instance law_is_probability : IsProbabilityMeasure law := by
  constructor
  norm_num [law, ENNReal.inv_two_add_inv_two]

theorem actual_two_atom_integral (f : Bool -> Real) :
    (∫ sample, f sample ∂law) = (f false + f true) / 2 := by
  have left : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    (integrable_dirac (by finiteness)).smul_measure (by norm_num)
  have right : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    (integrable_dirac (by finiteness)).smul_measure (by norm_num)
  rw [law, integral_add_measure left right]
  simp [integral_smul_measure]
  ring

def sign (sample : Bool) : Real := if sample then 1 else -1

/-- A symmetric ballistic ensemble: the correlated force exactly compensates
Stokes drag and maintains kinetic energy. It is not a model of molecular noise. -/
def ballistic : Ensemble Bool where
  law := law
  position := fun time sample => (1 + time) * sign sample
  force := fun _ sample => 6 * Real.pi * sign sample
  mass := 1
  viscosity := 1
  radius := 1
  thermalEnergy := 1

theorem the_velocity_is_an_actual_derivative (time : Real) (sample : Bool) :
    ballistic.velocity time sample = sign sample := by
  unfold Ensemble.velocity
  change deriv (fun t : Real => (1 + t) * sign sample) time = _
  simpa using (((hasDerivAt_id time).const_add 1).mul_const (sign sample)).deriv

theorem the_acceleration_is_an_actual_derivative (time : Real) (sample : Bool) :
    deriv (fun t => ballistic.velocity t sample) time = 0 := by
  simp_rw [the_velocity_is_an_actual_derivative]
  simp

theorem the_ensemble_satisfies_newtons_equation (time : Real) : ballistic.NewtonEquationAt time := by
  intro sample
  refine ⟨?_, ?_, ?_⟩
  · exact (((hasDerivAt_id time).const_add 1).mul_const (sign sample)).differentiableAt
  · simp_rw [the_velocity_is_an_actual_derivative]
    exact differentiableAt_const _
  · rw [the_acceleration_is_an_actual_derivative, the_velocity_is_an_actual_derivative]
    dsimp [ballistic, Ensemble.drag]
    ring

theorem the_actual_position_second_moment (time : Real) : ballistic.positionSquare time = (1 + time) ^ 2 := by
  unfold Ensemble.positionSquare
  change (∫ sample, ((1 + time) * sign sample) ^ 2 ∂law) = _
  rw [actual_two_atom_integral]
  simp [sign]
  ring

theorem the_actual_velocity_second_moment (time : Real) : ballistic.velocitySquare time = 1 := by
  unfold Ensemble.velocitySquare
  simp_rw [the_velocity_is_an_actual_derivative]
  change (∫ sample, sign sample ^ 2 ∂law) = _
  rw [actual_two_atom_integral]
  norm_num [sign]

theorem the_actual_position_force_correlation (time : Real) :
    ballistic.positionForce time = 6 * Real.pi * (1 + time) := by
  unfold Ensemble.positionForce
  change (∫ sample, ((1 + time) * sign sample) * (6 * Real.pi * sign sample) ∂law) = _
  rw [actual_two_atom_integral]
  simp [sign]
  ring

theorem the_actual_displacement_and_cross_moment (time : Real) :
    ballistic.displacementSquare time = time ^ 2 ∧ ballistic.initialDisplacement time = time := by
  constructor
  · unfold Ensemble.displacementSquare
    change (∫ sample, ((1 + time) * sign sample - (1 + 0) * sign sample) ^ 2 ∂law) = _
    rw [actual_two_atom_integral]
    simp [sign]
  · unfold Ensemble.initialDisplacement
    change (∫ sample, ((1 + 0) * sign sample) *
      ((1 + time) * sign sample - (1 + 0) * sign sample) ∂law) = _
    rw [actual_two_atom_integral]
    simp [sign]

theorem the_position_moment_has_actual_derivative (time : Real) :
    deriv ballistic.positionSquare time = 2 * (1 + time) := by
  have identity : ballistic.positionSquare = fun t => (1 + t) ^ 2 :=
    funext the_actual_position_second_moment
  rw [identity]
  simpa using (((hasDerivAt_id time).const_add 1).pow 2).deriv

theorem the_position_moment_has_actual_second_derivative (time : Real) :
    deriv (deriv ballistic.positionSquare) time = 2 := by
  have identity : deriv ballistic.positionSquare = fun t => 2 * (1 + t) :=
    funext the_position_moment_has_actual_derivative
  rw [identity]
  simpa using (((hasDerivAt_id time).const_add 1).const_mul 2).deriv

theorem the_averaged_equation_and_equipartition_are_actually_satisfied (time : Real) :
    ballistic.AveragedNewtonAt time ∧ ballistic.EquipartitionAt time := by
  constructor
  · unfold Ensemble.AveragedNewtonAt
    refine ⟨?_, ?_, ?_⟩
    · have identity : ballistic.positionSquare = fun t => (1 + t) ^ 2 :=
        funext the_actual_position_second_moment
      rw [identity]
      fun_prop
    · have identity : deriv ballistic.positionSquare = fun t => 2 * (1 + t) :=
        funext the_position_moment_has_actual_derivative
      rw [identity]
      fun_prop
    · rw [the_position_moment_has_actual_second_derivative, the_actual_velocity_second_moment,
        the_position_moment_has_actual_derivative, the_actual_position_force_correlation]
      dsimp [ballistic, Ensemble.drag]
      ring
  · unfold Ensemble.EquipartitionAt
    rw [the_actual_velocity_second_moment]
    norm_num [ballistic]

theorem the_force_is_symmetric_and_has_zero_mean (time : Real) :
    law {false} = law {true} ∧
      ballistic.force time true = -ballistic.force time false ∧
      (∫ sample, ballistic.force time sample ∂law) = 0 := by
  refine ⟨by norm_num [law], ?_, ?_⟩
  · simp [ballistic, sign]
  · rw [actual_two_atom_integral]
    simp [ballistic, sign]

theorem physical_newton_motion_with_symmetric_forcing_does_not_supply_force_closure :
    (ballistic.PhysicalParameters ∧ IsProbabilityMeasure ballistic.law ∧
      ballistic.NewtonEquationAt 0 ∧ ballistic.AveragedNewtonAt 0 ∧
      ballistic.EquipartitionAt 0 ∧
      ballistic.force 0 true = -ballistic.force 0 false ∧
      (∫ sample, ballistic.force 0 sample ∂ballistic.law) = 0) ∧
      ¬ballistic.positionForce 0 = 0 := by
  refine ⟨⟨by norm_num [Ensemble.PhysicalParameters, ballistic], law_is_probability,
    the_ensemble_satisfies_newtons_equation 0,
    (the_averaged_equation_and_equipartition_are_actually_satisfied 0).1,
    (the_averaged_equation_and_equipartition_are_actually_satisfied 0).2,
    (the_force_is_symmetric_and_has_zero_mean 0).2.1,
    (the_force_is_symmetric_and_has_zero_mean 0).2.2⟩, ?_⟩
  rw [the_actual_position_force_correlation]
  exact ne_of_gt (by positivity)

theorem every_two_atom_readout_has_finite_second_moment (f : Bool -> Real) : MemLp f 2 law := by
  apply MemLp.of_bound (by fun_prop) (|f false| + |f true|)
  apply Filter.Eventually.of_forall
  intro sample
  simp only [Real.norm_eq_abs]
  cases sample
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem the_position_displacement_pair_has_genuine_moments (time : Real) :
    ProbabilityMomentDataAt (ballistic.positionIncrementPair time) 2 := by
  refine ⟨law_is_probability, ?_⟩
  intro step member axis
  exact every_two_atom_readout_has_finite_second_moment _

theorem symmetric_displacement_does_not_remove_the_initial_position_cross_term :
    (law {false} = law {true} ∧
      ballistic.position 1 true - ballistic.position 0 true =
        -(ballistic.position 1 false - ballistic.position 0 false) ∧
      (∫ sample, ballistic.position 1 sample - ballistic.position 0 sample ∂law) = 0) ∧
      ballistic.displacementSquare 1 = 1 ∧
      ballistic.positionSquare 1 - ballistic.positionSquare 0 = 3 ∧
      ballistic.initialDisplacement 1 ≠ 0 := by
  have identity := ballistic.the_library_retains_the_initial_displacement_cross_term 1
    (the_position_displacement_pair_has_genuine_moments 1).2
  have moments := the_actual_displacement_and_cross_moment 1
  refine ⟨⟨by norm_num [law], by norm_num [ballistic, sign], ?_⟩,
    by simpa using moments.1, ?_, by rw [moments.2]; norm_num⟩
  · rw [actual_two_atom_integral]
    norm_num [ballistic, sign]
  · rw [moments.1, moments.2] at identity
    linarith

end DynamicalDiagnostic

end PhysicsLogicConsumer.Langevin1908

end
