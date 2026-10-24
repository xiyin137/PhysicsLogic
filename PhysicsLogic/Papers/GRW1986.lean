import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PhysicsLogic.Philosophy.ProbabilityRoles
import PhysicsLogic.Paradigm.ClassicalQuantum
import PhysicsLogic.Paradigm.CoherenceAndDecoherence
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.QuantumInterpretiveCommitments
import PhysicsLogic.Framework.MacroscopicCoherenceSuppression

/-!
# Formal Logic of Ghirardi-Rimini-Weber 1986

This module parses the central logic of Ghirardi, Rimini, and Weber,
*Unified Dynamics for Microscopic and Macroscopic Systems*.

The paper's primary formal object is a density-operator evolution obtained
from randomly timed localization processes.  The ensemble evolution and the
underlying individual stochastic process are therefore represented
separately.  Detailed operator calculations, free-particle solutions,
constituent-rate summation, rigid-body approximations, numerical parameter
estimates, and phase-space diffusion calculations remain explicit
proposition-valued hypotheses.

The paper states a measurement consequence for rapid triggering of the
macroscopic apparatus, but explicitly defers an exhaustive measurement
analysis.  The formalization preserves that qualification.

The source-sensitive shared suppression adapter retains the universal random
localization postulate, constituent-wise application, selected macroscopic
branch pair, and amplified decorrelation calculation. It stops before the
separate rapid-triggering reduction and definite-pointer route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GRW1986

open PhysicsLogic.Philosophy
open PhysicsLogic.Philosophy.ProbabilityRoles
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.CoherenceAndDecoherence
open PhysicsLogic.Paradigm.Dynamics
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.QuantumInterpretiveCommitments

universe u

/-- Coordinate kernels used in the original one-dimensional localization map. -/
abbrev CoordinateKernel := Real -> Real -> Complex

namespace CoordinateKernel

open MeasureTheory

/-- The coordinate trace; its operator interpretation requires trace regularity. -/
noncomputable def traceValue (kernel : CoordinateKernel) : Complex :=
  MeasureTheory.integral MeasureTheory.volume (fun position => kernel position position)

noncomputable def weightValue (kernel : CoordinateKernel) : Real :=
  kernel.traceValue.re

/-- A subensemble must have real trace before its weight is a probability. -/
def RealTraceAt (kernel : CoordinateKernel) : Prop :=
  MeasureTheory.Integrable (fun position => kernel position position) ∧
    kernel.traceValue.im = 0

/-- Trace normalization alone does not assert positivity or a realized outcome. -/
def UnitTraceAt (kernel : CoordinateKernel) : Prop :=
  MeasureTheory.Integrable (fun position => kernel position position) ∧
    kernel.traceValue = 1

/-- This total formula represents conditioning only at strictly positive weight. -/
noncomputable def conditioned (kernel : CoordinateKernel) : CoordinateKernel :=
  fun first second => kernel first second / (kernel.weightValue : Complex)

set_option backward.isDefEq.respectTransparency false in
theorem positive_real_trace_normalizes_conditioning
    (kernel : CoordinateKernel) (regular : kernel.RealTraceAt)
    (positive : 0 < kernel.weightValue) :
    kernel.conditioned.UnitTraceAt := by
  have realTrace : kernel.traceValue = (kernel.weightValue : Complex) := by
    apply Complex.ext
    · rfl
    · simpa using regular.2
  refine ⟨regular.1.div_const _, ?_⟩
  change (∫ position, kernel position position / (kernel.weightValue : Complex)) = 1
  rw [MeasureTheory.integral_div (μ := MeasureTheory.volume) (kernel.weightValue : Complex)
    (fun position => kernel position position)]
  change kernel.traceValue / (kernel.weightValue : Complex) = 1
  rw [realTrace]
  exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt positive))

theorem positive_weight_recovers_the_weighted_subensemble
    (kernel : CoordinateKernel) (positive : 0 < kernel.weightValue)
    (first second : Real) :
    (kernel.weightValue : Complex) * kernel.conditioned first second =
      kernel first second := by
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt positive))

theorem zero_weight_cannot_produce_unit_trace
    (kernel : CoordinateKernel) (zero : kernel.weightValue = 0) :
    ¬kernel.conditioned.UnitTraceAt := by
  intro normalized
  have trace := normalized.2
  simp [traceValue, conditioned, zero] at trace

theorem subunit_weight_is_not_a_normalized_state
    (kernel : CoordinateKernel) (subunit : kernel.weightValue < 1) :
    ¬kernel.UnitTraceAt := by
  intro normalized
  have weight : kernel.weightValue = 1 := by
    unfold weightValue
    rw [normalized.2]
    rfl
  linarith

theorem conditioning_changes_a_positive_subunit_subensemble
    (kernel : CoordinateKernel) (regular : kernel.RealTraceAt)
    (positive : 0 < kernel.weightValue) (subunit : kernel.weightValue < 1) :
    kernel.conditioned.UnitTraceAt ∧ kernel.conditioned ≠ kernel := by
  have normalized := kernel.positive_real_trace_normalizes_conditioning regular positive
  refine ⟨normalized, ?_⟩
  intro equality
  rw [equality] at normalized
  exact kernel.subunit_weight_is_not_a_normalized_state subunit normalized


noncomputable def gaussianLocalizationIntegrand (kernel : CoordinateKernel)
    (accuracy first second center : Real) : Complex :=
  Complex.ofReal (Real.sqrt (accuracy / Real.pi)) *
    Complex.ofReal (Real.exp (-(accuracy / 2) * (first - center) ^ 2)) *
      kernel first second *
        Complex.ofReal (Real.exp (-(accuracy / 2) * (second - center) ^ 2))

noncomputable def selectiveLocalization (kernel : CoordinateKernel)
    (accuracy : Real) (region : Set Real) : CoordinateKernel :=
  fun first second => MeasureTheory.integral (MeasureTheory.volume.restrict region)
    (kernel.gaussianLocalizationIntegrand accuracy first second)

set_option backward.isDefEq.respectTransparency false in
theorem real_trace_weight_is_the_integral_of_the_diagonal
    (kernel : CoordinateKernel) (regular : kernel.RealTraceAt) :
    kernel.weightValue = ∫ position, (kernel position position).re := by
  exact (integral_re regular.1).symm

end CoordinateKernel

/-- A selected, generally subnormalized ensemble, distinct from the nonselective state. -/
structure SelectiveTrajectoryData where
  accuracy : Real
  rate : Real
  hbar : Real
  kernelAt : Real -> CoordinateKernel
  hamiltonianCommutatorAt : Real -> CoordinateKernel
  lowerEndpointAt : Real -> Real
  upperEndpointAt : Real -> Real
  maximumWidth : Real
  observationTime : Real
  resolutionMargin : Real
  minimumExpectedTestCount : Real

namespace SelectiveTrajectoryData

open MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def regionAt (data : SelectiveTrajectoryData) (time : Real) : Set Real :=
  Set.Icc (data.lowerEndpointAt time) (data.upperEndpointAt time)

noncomputable def massAt (data : SelectiveTrajectoryData) (time : Real) : Real :=
  (data.kernelAt time).weightValue

noncomputable def acceptedKernelAt (data : SelectiveTrajectoryData) (time : Real) : CoordinateKernel :=
  (data.kernelAt time).selectiveLocalization data.accuracy (data.regionAt time)

noncomputable def acceptedWeightAt (data : SelectiveTrajectoryData) (time : Real) : Real :=
  (data.acceptedKernelAt time).weightValue

noncomputable def acceptanceAt (data : SelectiveTrajectoryData) (time position : Real) : Real :=
  Real.sqrt (data.accuracy / Real.pi) *
    ∫ center in data.regionAt time, Real.exp (-data.accuracy * (position - center) ^ 2)

/-- The centered Gaussian integral in (5.3); it is not a fitted loss parameter. -/
noncomputable def acceptanceCeiling (data : SelectiveTrajectoryData) : Real :=
  Real.sqrt (data.accuracy / Real.pi) *
    ∫ center in Set.Icc (-data.maximumWidth / 2) (data.maximumWidth / 2),
      Real.exp (-data.accuracy * center ^ 2)

/-- The error function for the nonnegative arguments used in (5.3). -/
noncomputable def nonnegativeErrorFunction (argument : Real) : Real :=
  2 / Real.sqrt Real.pi *
    ∫ position in Set.Icc 0 argument, Real.exp (-(position ^ 2))

noncomputable def leakFraction (data : SelectiveTrajectoryData) : Real :=
  1 - data.acceptanceCeiling

def WindowDomainAt (data : SelectiveTrajectoryData) : Prop :=
  0 < data.accuracy ∧ 0 < data.rate ∧ 0 < data.hbar ∧ 0 < data.maximumWidth ∧
    ∀ time, 0 ≤ time →
      data.lowerEndpointAt time < data.upperEndpointAt time ∧
        data.upperEndpointAt time - data.lowerEndpointAt time ≤ data.maximumWidth

def TraceStateDomainAt (data : SelectiveTrajectoryData) : Prop :=
  data.massAt 0 = 1 ∧
    ∀ time, 0 ≤ time →
      (data.kernelAt time).RealTraceAt ∧
        ∀ position, 0 ≤ (data.kernelAt time position position).re

/--
The chosen resolution and expected-test-count margins remain explicit. Their
sufficiency for practical trajectory accuracy is a separate physics input.
An expected count does not guarantee that many events in every history.
-/
def ChosenResolutionAt (data : SelectiveTrajectoryData) : Prop :=
  0 < data.observationTime ∧ 1 < data.resolutionMargin ∧ 1 < data.minimumExpectedTestCount ∧
    data.minimumExpectedTestCount ≤ data.rate * data.observationTime ∧
      ∀ time ∈ Set.Icc 0 data.observationTime,
        data.resolutionMargin / Real.sqrt data.accuracy ≤
          data.upperEndpointAt time - data.lowerEndpointAt time

/-- Original journal p.477, (5.1): the unnormalized selected evolution. -/
def EquationFiveOneAt (data : SelectiveTrajectoryData) : Prop :=
  ∀ time, 0 ≤ time → ∀ first second,
    HasDerivWithinAt (fun parameter => data.kernelAt parameter first second)
      (-(Complex.I / (data.hbar : Complex)) *
          data.hamiltonianCommutatorAt time first second -
        (data.rate : Complex) * data.kernelAt time first second +
        (data.rate : Complex) * data.acceptedKernelAt time first second) (Set.Ici 0) time

/-- The selected Hamiltonian commutator has an actual vanishing trace. -/
def HamiltonianTraceFreeAt (data : SelectiveTrajectoryData) : Prop :=
  ∀ time, 0 ≤ time →
    MeasureTheory.Integrable (fun position => data.hamiltonianCommutatorAt time position position) ∧
      (data.hamiltonianCommutatorAt time).traceValue = 0

/--
The trace/interchange calculation behind (5.2), including the diagonal
Gaussian expression for the trace of the actual selected map.
-/
def TraceCalculationAt (data : SelectiveTrajectoryData) : Prop :=
  data.EquationFiveOneAt → data.TraceStateDomainAt → data.HamiltonianTraceFreeAt →
    ∀ time, 0 ≤ time →
      HasDerivWithinAt data.massAt
          (-data.rate * data.massAt time + data.rate * data.acceptedWeightAt time) (Set.Ici 0) time ∧
        data.acceptedWeightAt time =
          (∫ position, (data.kernelAt time position position).re * data.acceptanceAt time position) ∧
        MeasureTheory.Integrable
          (fun position => (data.kernelAt time position position).re * data.acceptanceAt time position) ∧
        (data.acceptedKernelAt time).RealTraceAt

/-- The finite-window Gaussian estimate in (5.3) remains imported mathematics. -/
def GaussianWindowCalculationAt (data : SelectiveTrajectoryData) : Prop :=
  data.WindowDomainAt →
    (0 ≤ data.acceptanceCeiling ∧ data.acceptanceCeiling < 1) ∧
      data.acceptanceCeiling =
        nonnegativeErrorFunction (data.maximumWidth * Real.sqrt data.accuracy / 2) ∧
      ∀ time, 0 ≤ time → ∀ position,
        data.acceptanceAt time position ≤ data.acceptanceCeiling

def SetupAt (data : SelectiveTrajectoryData) : Prop :=
  data.WindowDomainAt ∧ data.TraceStateDomainAt ∧ data.EquationFiveOneAt ∧
    data.HamiltonianTraceFreeAt

def SurvivalResultAt (data : SelectiveTrajectoryData) : Prop :=
  data.massAt 0 = 1 ∧
    0 < data.leakFraction ∧
    data.leakFraction =
      1 - nonnegativeErrorFunction (data.maximumWidth * Real.sqrt data.accuracy / 2) ∧
    (∀ time, 0 ≤ time →
      0 ≤ data.massAt time ∧ data.massAt time ≤ Real.exp (-data.rate * data.leakFraction * time)) ∧
    Filter.Tendsto data.massAt Filter.atTop (nhds 0) ∧
    (∀ time, 0 < time → ¬(data.kernelAt time).UnitTraceAt)

theorem the_selected_mass_is_nonnegative
    (data : SelectiveTrajectoryData) (states : data.TraceStateDomainAt)
    (time : Real) (nonnegativeTime : 0 ≤ time) :
    0 ≤ data.massAt time := by
  rw [massAt, CoordinateKernel.real_trace_weight_is_the_integral_of_the_diagonal _
    (states.2 time nonnegativeTime).1]
  exact MeasureTheory.integral_nonneg (states.2 time nonnegativeTime).2

theorem the_gaussian_window_bounds_the_actual_accepted_trace
    (data : SelectiveTrajectoryData) (setup : data.SetupAt)
    (traceCalculation : data.TraceCalculationAt)
    (windowCalculation : data.GaussianWindowCalculationAt)
    (time : Real) (nonnegativeTime : 0 ≤ time) :
    data.acceptedWeightAt time ≤ data.acceptanceCeiling * data.massAt time := by
  have trace := traceCalculation setup.2.2.1 setup.2.1 setup.2.2.2 time nonnegativeTime
  have window := windowCalculation setup.1
  have states := setup.2.1.2 time nonnegativeTime
  rw [trace.2.1, massAt,
    CoordinateKernel.real_trace_weight_is_the_integral_of_the_diagonal _ states.1]
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono trace.2.2.1 (states.1.1.re.const_mul _)
  intro position
  calc
    (data.kernelAt time position position).re * data.acceptanceAt time position ≤
        (data.kernelAt time position position).re * data.acceptanceCeiling :=
      mul_le_mul_of_nonneg_left (window.2.2 time nonnegativeTime position) (states.2 position)
    _ = _ := mul_comm _ _


/-- Finite Gaussian tails reject some weight even when the position support lies in the tube. -/
theorem a_finite_window_loses_weight_from_every_positive_mass
    (data : SelectiveTrajectoryData) (setup : data.SetupAt)
    (traceCalculation : data.TraceCalculationAt)
    (windowCalculation : data.GaussianWindowCalculationAt)
    (time : Real) (nonnegativeTime : 0 ≤ time)
    (positiveMass : 0 < data.massAt time) :
    0 ≤ data.acceptedWeightAt time ∧ data.acceptedWeightAt time < data.massAt time := by
  have trace := traceCalculation setup.2.2.1 setup.2.1 setup.2.2.2 time nonnegativeTime
  have window := windowCalculation setup.1
  constructor
  · rw [trace.2.1]
    apply MeasureTheory.integral_nonneg
    intro position
    apply mul_nonneg ((setup.2.1.2 time nonnegativeTime).2 position)
    unfold acceptanceAt
    exact mul_nonneg (Real.sqrt_nonneg _)
      (MeasureTheory.integral_nonneg (fun _ => le_of_lt (Real.exp_pos _)))
  · have accepted := data.the_gaussian_window_bounds_the_actual_accepted_trace
      setup traceCalculation windowCalculation time nonnegativeTime
    have strict := mul_lt_mul_of_pos_right window.1.2 positiveMass
    exact lt_of_le_of_lt accepted (by simpa using strict)


/-- The differential inequality (5.4) is derived, not supplied as a data field. -/
theorem the_trace_equation_implies_the_survival_differential_inequality
    (data : SelectiveTrajectoryData) (setup : data.SetupAt)
    (traceCalculation : data.TraceCalculationAt)
    (windowCalculation : data.GaussianWindowCalculationAt)
    (time : Real) (nonnegativeTime : 0 ≤ time) :
    HasDerivWithinAt data.massAt
        (-data.rate * data.massAt time + data.rate * data.acceptedWeightAt time) (Set.Ici 0) time ∧
      -data.rate * data.massAt time + data.rate * data.acceptedWeightAt time ≤
        (-data.rate * data.leakFraction) * data.massAt time := by
  have accepted := data.the_gaussian_window_bounds_the_actual_accepted_trace
    setup traceCalculation windowCalculation time nonnegativeTime
  refine ⟨(traceCalculation setup.2.2.1 setup.2.1 setup.2.2.2 time nonnegativeTime).1, ?_⟩
  have ratePositive := setup.1.2.1
  have scaled := mul_le_mul_of_nonneg_left accepted (le_of_lt ratePositive)
  unfold leakFraction
  nlinarith

/-- The paper's (5.5), via mathlib's comparison theorem. -/
theorem the_selected_trace_obeys_the_exponential_survival_bound
    (data : SelectiveTrajectoryData) (setup : data.SetupAt)
    (traceCalculation : data.TraceCalculationAt)
    (windowCalculation : data.GaussianWindowCalculationAt)
    (time : Real) (nonnegativeTime : 0 ≤ time) :
    data.massAt time ≤ Real.exp (-data.rate * data.leakFraction * time) := by
  have derivatives := fun parameter nonnegative =>
    data.the_trace_equation_implies_the_survival_differential_inequality
      setup traceCalculation windowCalculation parameter nonnegative
  have continuous : ContinuousOn data.massAt (Set.Icc 0 time) := by
    intro parameter belongs
    exact (derivatives parameter belongs.1).1.continuousWithinAt.mono
      (fun _ member => member.1)
  have bound := le_gronwallBound_of_liminf_deriv_right_le
    (f := data.massAt)
    (f' := fun parameter => -data.rate * data.massAt parameter +
      data.rate * data.acceptedWeightAt parameter)
    (δ := 1) (K := -data.rate * data.leakFraction) (ε := 0)
    continuous
    (fun parameter belongs value above =>
      ((derivatives parameter belongs.1).1.mono
        (Set.Ici_subset_Ici.mpr belongs.1)).liminf_right_slope_le above)
    (le_of_eq setup.2.1.1)
    (fun parameter belongs => by simpa using (derivatives parameter belongs.1).2)
    time ⟨nonnegativeTime, le_rfl⟩
  simpa [gronwallBound_ε0] using bound

theorem the_finite_width_selected_ensemble_has_vanishing_survival
    (data : SelectiveTrajectoryData) (setup : data.SetupAt)
    (traceCalculation : data.TraceCalculationAt)
    (windowCalculation : data.GaussianWindowCalculationAt) :
    data.SurvivalResultAt := by
  have window := windowCalculation setup.1
  have leakPositive : 0 < data.leakFraction := by
    unfold leakFraction
    linarith [window.1.2]
  have ratePositive := setup.1.2.1
  have coefficientPositive : 0 < data.rate * data.leakFraction := mul_pos ratePositive leakPositive
  have decay : Filter.Tendsto
      (fun time : Real => Real.exp (-data.rate * data.leakFraction * time))
      Filter.atTop (nhds 0) := by
    have diverges : Filter.Tendsto
        (fun time : Real => (data.rate * data.leakFraction) * time)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop coefficientPositive Filter.tendsto_id
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp diverges
  have survival : Filter.Tendsto data.massAt Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
    · filter_upwards [Filter.eventually_ge_atTop (0 : Real)] with time nonnegative
      exact data.the_selected_mass_is_nonnegative setup.2.1 time nonnegative
    · filter_upwards [Filter.eventually_ge_atTop (0 : Real)] with time nonnegative
      exact data.the_selected_trace_obeys_the_exponential_survival_bound
        setup traceCalculation windowCalculation time nonnegative
  refine ⟨setup.2.1.1, leakPositive, ?_, ?_, survival, ?_⟩
  · unfold leakFraction
    rw [window.2.1]
  · intro time nonnegative
    exact ⟨data.the_selected_mass_is_nonnegative setup.2.1 time nonnegative,
      data.the_selected_trace_obeys_the_exponential_survival_bound
        setup traceCalculation windowCalculation time nonnegative⟩
  · intro time positive
    have bound := data.the_selected_trace_obeys_the_exponential_survival_bound
      setup traceCalculation windowCalculation time (le_of_lt positive)
    have strict : Real.exp (-data.rate * data.leakFraction * time) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      nlinarith [mul_pos coefficientPositive positive]
    exact CoordinateKernel.subunit_weight_is_not_a_normalized_state _ (lt_of_le_of_lt bound strict)


/-- The joint limit in Sec.V holds the diffusion product and the finite width fixed. -/
def FixedDiffusionScalingAt
    (family : Real -> SelectiveTrajectoryData) (diffusion width : Real) : Prop :=
  0 < diffusion ∧ 0 < width ∧ ∀ frequency, 1 ≤ frequency →
    (family frequency).rate = frequency ∧
    (family frequency).accuracy = diffusion / frequency ∧
    (family frequency).maximumWidth = width

/-- The Gaussian asymptotic calculation is an explicit mathematical input. -/
def HighFrequencyGaussianCalculationAt (family : Real -> SelectiveTrajectoryData) : Prop :=
  ∀ diffusion width, FixedDiffusionScalingAt family diffusion width →
    Filter.Tendsto
      (fun frequency => (family frequency).rate * (family frequency).leakFraction)
      Filter.atTop Filter.atTop

theorem the_fixed_diffusion_infinite_frequency_limit_has_zero_survival
    (family : Real -> SelectiveTrajectoryData) (diffusion width time : Real)
    (scaling : FixedDiffusionScalingAt family diffusion width)
    (setups : ∀ frequency, 1 ≤ frequency → (family frequency).SetupAt)
    (traceCalculations : ∀ frequency, 1 ≤ frequency → (family frequency).TraceCalculationAt)
    (windowCalculations : ∀ frequency, 1 ≤ frequency → (family frequency).GaussianWindowCalculationAt)
    (limitCalculation : HighFrequencyGaussianCalculationAt family)
    (positiveTime : 0 < time) :
    Filter.Tendsto (fun frequency => (family frequency).massAt time)
      Filter.atTop (nhds 0) := by
  have diverges := limitCalculation diffusion width scaling
  have scaled := Filter.Tendsto.const_mul_atTop positiveTime diverges
  have decay : Filter.Tendsto
      (fun frequency => Real.exp (-(family frequency).rate * (family frequency).leakFraction * time))
      Filter.atTop (nhds 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp scaled using 1
    ext frequency
    congr 1
    dsimp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
  · filter_upwards [Filter.eventually_ge_atTop (1 : Real)] with frequency large
    exact (family frequency).the_selected_mass_is_nonnegative (setups frequency large).2.1
      time (le_of_lt positiveTime)
  · filter_upwards [Filter.eventually_ge_atTop (1 : Real)] with frequency large
    exact (family frequency).the_selected_trace_obeys_the_exponential_survival_bound
      (setups frequency large) (traceCalculations frequency large)
      (windowCalculations frequency large) time (le_of_lt positiveTime)


end SelectiveTrajectoryData

namespace CoordinateKernel
open MeasureTheory

noncomputable def purityValue (kernel : CoordinateKernel) : Real :=
  ∫ pair : Real × Real, Complex.normSq (kernel pair.1 pair.2)

/-- A mathematical density decomposition, not an actual selection of a member. -/
def DensityExpansionAt (kernel : CoordinateKernel) : Prop :=
  ∃ weights : Nat -> Real, ∃ waves : Nat -> Real -> Complex,
    (∀ index, 0 ≤ weights index) ∧ Summable weights ∧ (∑' index, weights index) = 1 ∧
    (∀ index, 0 < weights index →
      AEStronglyMeasurable (waves index) ∧
      Integrable (fun position => Complex.normSq (waves index position)) ∧
        (∫ position, Complex.normSq (waves index position)) = 1) ∧
    ∀ first second, kernel first second =
      ∑' index, (weights index : Complex) * waves index first * star (waves index second)

/-- Coordinate regularity and a positive normalized density representation. -/
def StatisticalAt (kernel : CoordinateKernel) : Prop :=
  kernel.UnitTraceAt ∧ kernel.DensityExpansionAt ∧
    (∀ first second, kernel first second = star (kernel second first)) ∧
    Integrable (fun pair : Real × Real => Complex.normSq (kernel pair.1 pair.2)) ∧
    0 < kernel.purityValue

def PureAt (kernel : CoordinateKernel) : Prop :=
  kernel.StatisticalAt ∧ kernel.purityValue = 1

def MixedAt (kernel : CoordinateKernel) : Prop :=
  kernel.StatisticalAt ∧ kernel.purityValue < 1

noncomputable def gaussianDamping (accuracy first second : Real) : Real :=
  Real.exp (-(accuracy / 4) * (first - second) ^ 2)

noncomputable def purityLossIntegrand (kernel : CoordinateKernel) (accuracy : Real)
    (pair : Real × Real) : Real :=
  (1 - gaussianDamping accuracy pair.1 pair.2) * Complex.normSq (kernel pair.1 pair.2)

noncomputable def purityLossValue (kernel : CoordinateKernel) (accuracy : Real) : Real :=
  ∫ pair : Real × Real, kernel.purityLossIntegrand accuracy pair

theorem purity_loss_integrand_is_nonnegative
    (kernel : CoordinateKernel) (accuracy : Real) (positive : 0 < accuracy)
    (pair : Real × Real) :
    0 ≤ kernel.purityLossIntegrand accuracy pair := by
  apply mul_nonneg _ (Complex.normSq_nonneg _)
  apply sub_nonneg.mpr
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem purity_loss_integrand_is_positive_off_diagonal
    (kernel : CoordinateKernel) (accuracy : Real) (positive : 0 < accuracy)
    (pair : Real × Real) (distinct : pair.1 ≠ pair.2)
    (nonzero : kernel pair.1 pair.2 ≠ 0) :
    0 < kernel.purityLossIntegrand accuracy pair := by
  apply mul_pos _ (Complex.normSq_pos.mpr nonzero)
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr distinct))

theorem coordinate_diagonal_has_zero_pair_volume :
    volume {pair : Real × Real | pair.1 = pair.2} = 0 := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  simp

theorem statistical_kernel_has_nonzero_off_diagonal_support
    (kernel : CoordinateKernel) (statistical : kernel.StatisticalAt) :
    0 < volume {pair : Real × Real | pair.1 ≠ pair.2 ∧ kernel pair.1 pair.2 ≠ 0} := by
  have supportPositive : 0 < volume (Function.support
      (fun pair : Real × Real => Complex.normSq (kernel pair.1 pair.2))) :=
    (integral_pos_iff_support_of_nonneg (fun _ => Complex.normSq_nonneg _)
      statistical.2.2.2.1).mp statistical.2.2.2.2
  have supportIdentity :
      {pair : Real × Real | pair.1 ≠ pair.2 ∧ kernel pair.1 pair.2 ≠ 0} =
      Function.support (fun pair : Real × Real => Complex.normSq (kernel pair.1 pair.2)) \
        {pair : Real × Real | pair.1 = pair.2} := by
    ext pair
    simp [Function.support, and_comm]
  rw [supportIdentity, measure_diff_null coordinate_diagonal_has_zero_pair_volume]
  exact supportPositive

theorem actual_statistical_kernel_has_strict_purity_loss
    (kernel : CoordinateKernel) (statistical : kernel.StatisticalAt)
    (accuracy : Real) (positive : 0 < accuracy)
    (integrable : Integrable (kernel.purityLossIntegrand accuracy)) :
    0 < kernel.purityLossValue accuracy := by
  apply (integral_pos_iff_support_of_nonneg
    (kernel.purity_loss_integrand_is_nonnegative accuracy positive) integrable).mpr
  apply lt_of_lt_of_le (kernel.statistical_kernel_has_nonzero_off_diagonal_support statistical)
  apply measure_mono
  intro pair member
  exact ne_of_gt (kernel.purity_loss_integrand_is_positive_off_diagonal accuracy positive
    pair member.1 member.2)

theorem purity_below_one_is_not_a_pure_statistical_state
    (kernel : CoordinateKernel) (mixed : kernel.MixedAt) :
    ¬kernel.PureAt := by
  intro pure
  exact (ne_of_lt mixed.2) pure.2

end CoordinateKernel

structure NonselectivePurityData where
  accuracy : Real
  rate : Real
  hbar : Real
  kernelAt : Real -> CoordinateKernel
  hamiltonianCommutatorAt : Real -> CoordinateKernel

namespace NonselectivePurityData
open MeasureTheory
open scoped Topology

noncomputable def purityAt (data : NonselectivePurityData) (time : Real) : Real :=
  (data.kernelAt time).purityValue

noncomputable def lossAt (data : NonselectivePurityData) (time : Real) : Real :=
  (data.kernelAt time).purityLossValue data.accuracy

noncomputable def localizedKernelAt (data : NonselectivePurityData) (time : Real) : CoordinateKernel :=
  fun first second =>
    (CoordinateKernel.gaussianDamping data.accuracy first second : Complex) *
      data.kernelAt time first second

noncomputable def hamiltonianPurityIntegrand (data : NonselectivePurityData)
    (time : Real) (pair : Real × Real) : Complex :=
  star (data.kernelAt time pair.1 pair.2) *
    (-(Complex.I / (data.hbar : Complex)) * data.hamiltonianCommutatorAt time pair.1 pair.2)

noncomputable def hamiltonianPurityRateAt (data : NonselectivePurityData) (time : Real) : Real :=
  2 * (∫ pair : Real × Real, data.hamiltonianPurityIntegrand time pair).re

def HamiltonianTraceCyclicityAt (data : NonselectivePurityData) : Prop :=
  ∀ time, 0 ≤ time →
    Integrable (data.hamiltonianPurityIntegrand time) ∧
      data.hamiltonianPurityRateAt time = 0

def DomainAt (data : NonselectivePurityData) : Prop :=
  0 < data.accuracy ∧ 0 < data.rate ∧ 0 < data.hbar ∧
    ∀ time, 0 ≤ time → (data.kernelAt time).StatisticalAt

def EquationThreeOneAt (data : NonselectivePurityData) : Prop :=
  ∀ time, 0 ≤ time → ∀ first second,
    HasDerivWithinAt (fun parameter => data.kernelAt parameter first second)
      (-(Complex.I / (data.hbar : Complex)) * data.hamiltonianCommutatorAt time first second -
        (data.rate : Complex) * (data.kernelAt time first second -
          data.localizedKernelAt time first second)) (Set.Ici 0) time

/-- Trace cyclicity and differentiation under the trace-square integral remain mathematics. -/
def TraceSquareCalculationAt (data : NonselectivePurityData) : Prop :=
  data.DomainAt → data.EquationThreeOneAt →
    ∀ time, 0 ≤ time →
      Integrable ((data.kernelAt time).purityLossIntegrand data.accuracy) ∧
      HasDerivWithinAt data.purityAt
        (data.hamiltonianPurityRateAt time - 2 * data.rate * data.lossAt time) (Set.Ici 0) time

theorem equation_three_three_has_strictly_negative_purity_derivative
    (data : NonselectivePurityData) (domain : data.DomainAt)
    (evolution : data.EquationThreeOneAt)
    (calculation : data.TraceSquareCalculationAt)
    (cyclicity : data.HamiltonianTraceCyclicityAt)
    (time : Real) (nonnegative : 0 ≤ time) :
    HasDerivWithinAt data.purityAt (-2 * data.rate * data.lossAt time) (Set.Ici 0) time ∧
      -2 * data.rate * data.lossAt time < 0 := by
  have trace := calculation domain evolution time nonnegative
  have loss := (data.kernelAt time).actual_statistical_kernel_has_strict_purity_loss
    (domain.2.2.2 time nonnegative) data.accuracy domain.1 trace.1
  refine ⟨?_, mul_neg_of_neg_of_pos (by linarith [domain.2.1]) loss⟩
  simpa [(cyclicity time nonnegative).2, neg_mul] using trace.2

theorem actual_nonselective_purity_strictly_decreases
    (data : NonselectivePurityData) (domain : data.DomainAt)
    (evolution : data.EquationThreeOneAt)
    (calculation : data.TraceSquareCalculationAt)
    (cyclicity : data.HamiltonianTraceCyclicityAt) :
    StrictAntiOn data.purityAt (Set.Ici 0) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (0 : Real))
  · intro time nonnegative
    exact (data.equation_three_three_has_strictly_negative_purity_derivative
      domain evolution calculation cyclicity time nonnegative).1.continuousWithinAt
  · intro time member
    exact (data.equation_three_three_has_strictly_negative_purity_derivative
      domain evolution calculation cyclicity time (interior_subset member)).1.mono interior_subset
  · intro time member
    exact (data.equation_three_three_has_strictly_negative_purity_derivative
      domain evolution calculation cyclicity time (interior_subset member)).2

theorem a_pure_preparation_becomes_an_actual_mixed_kernel
    (data : NonselectivePurityData) (domain : data.DomainAt)
    (evolution : data.EquationThreeOneAt)
    (calculation : data.TraceSquareCalculationAt)
    (cyclicity : data.HamiltonianTraceCyclicityAt)
    (pure : (data.kernelAt 0).PureAt) (time : Real) (positive : 0 < time) :
    (data.kernelAt time).MixedAt ∧ ¬(data.kernelAt time).PureAt := by
  have strict := data.actual_nonselective_purity_strictly_decreases domain evolution calculation cyclicity
    (show (0 : Real) ∈ Set.Ici 0 from by simp) (le_of_lt positive) positive
  have mixed : (data.kernelAt time).MixedAt :=
    ⟨domain.2.2.2 time (le_of_lt positive), by simpa [purityAt, pure.2] using strict⟩
  exact ⟨mixed, CoordinateKernel.purity_below_one_is_not_a_pure_statistical_state _ mixed⟩

end NonselectivePurityData

namespace FiniteDensity
open Matrix
open scoped ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev DensityMatrix := Matrix (Fin 2) (Fin 2) Complex

def traceValue (density : DensityMatrix) : Complex := density.trace

def purityValue (density : DensityMatrix) : Real := (density * density).trace.re

def DensityAt (density : DensityMatrix) : Prop :=
  density.PosSemidef ∧ density.trace = 1

def PureAt (density : DensityMatrix) : Prop :=
  DensityAt density ∧ purityValue density = 1

def MixedAt (density : DensityMatrix) : Prop :=
  DensityAt density ∧ purityValue density < 1

def twoBranch (coherence : Real) : DensityMatrix :=
  !![1 / 2, (coherence : Complex) / 2; (coherence : Complex) / 2, 1 / 2]

def plusVector : Fin 2 -> Complex := ![1, 1]
def minusVector : Fin 2 -> Complex := ![1, -1]

theorem two_branch_diagonal (coherence : Real) (index : Fin 2) :
    twoBranch coherence index index = 1 / 2 := by
  fin_cases index <;> rfl

theorem two_branch_off_diagonal (coherence : Real) :
    twoBranch coherence 0 1 = (coherence : Complex) / 2 := rfl

theorem two_branch_density_has_an_actual_positive_decomposition (coherence : Real) :
    twoBranch coherence =
      ((1 + coherence) / 4 : Real) • vecMulVec plusVector (star plusVector) +
      ((1 - coherence) / 4 : Real) • vecMulVec minusVector (star minusVector) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoBranch, plusVector, minusVector, Matrix.vecMulVec, Complex.real_smul] <;> ring

theorem the_two_branch_matrix_is_a_density (coherence : Real)
    (lower : -1 ≤ coherence) (upper : coherence ≤ 1) :
    DensityAt (twoBranch coherence) := by
  constructor
  · rw [two_branch_density_has_an_actual_positive_decomposition]
    exact ((Matrix.posSemidef_vecMulVec_self_star plusVector).smul
      (show (0 : Real) ≤ (1 + coherence) / 4 by linarith)).add
      ((Matrix.posSemidef_vecMulVec_self_star minusVector).smul
        (show (0 : Real) ≤ (1 - coherence) / 4 by linarith))
  · norm_num [twoBranch, Matrix.trace, Fin.sum_univ_two]

theorem two_branch_purity_is_computed_from_the_actual_density (coherence : Real) :
    purityValue (twoBranch coherence) = (1 + coherence ^ 2) / 2 := by
  simp [purityValue, twoBranch, Matrix.trace, Fin.sum_univ_two,
    Complex.add_re, Complex.mul_re]
  ring

theorem the_reference_preparation_is_an_actual_pure_density :
    PureAt (twoBranch 1) := by
  exact ⟨the_two_branch_matrix_is_a_density 1 (by norm_num) (by norm_num),
    by rw [two_branch_purity_is_computed_from_the_actual_density]; norm_num⟩

theorem the_diagonal_reference_is_an_actual_mixed_density :
    MixedAt (twoBranch 0) := by
  exact ⟨the_two_branch_matrix_is_a_density 0 (by norm_num) (by norm_num),
    by rw [two_branch_purity_is_computed_from_the_actual_density]; norm_num⟩

theorem a_mixed_density_need_not_have_zero_off_diagonal_coherence :
    (MixedAt (twoBranch (1 / 2)) ∧
      purityValue (twoBranch (1 / 2)) = 5 / 8) ∧
      ¬twoBranch (1 / 2) 0 1 = 0 := by
  refine ⟨⟨⟨the_two_branch_matrix_is_a_density _ (by norm_num) (by norm_num), ?_⟩, ?_⟩, ?_⟩
  · rw [two_branch_purity_is_computed_from_the_actual_density]; norm_num
  · rw [two_branch_purity_is_computed_from_the_actual_density]; norm_num
  · norm_num [twoBranch]

theorem unit_trace_does_not_supply_purity :
    DensityAt (twoBranch 0) ∧ ¬PureAt (twoBranch 0) := by
  refine ⟨the_diagonal_reference_is_an_actual_mixed_density.1, ?_⟩
  intro pure
  have actual := two_branch_purity_is_computed_from_the_actual_density 0
  rw [pure.2] at actual
  norm_num at actual

def nonpositiveUnitTrace : DensityMatrix := !![2, 0; 0, -1]

theorem unit_trace_does_not_supply_a_positive_density :
    (nonpositiveUnitTrace.IsHermitian ∧ nonpositiveUnitTrace.trace = 1) ∧
      ¬DensityAt nonpositiveUnitTrace := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [nonpositiveUnitTrace, Matrix.conjTranspose, starRingEnd_apply]
  · norm_num [nonpositiveUnitTrace, Matrix.trace, Fin.sum_univ_two]
  · intro density
    have nonnegative := density.1.diag_nonneg (i := 1)
    norm_num [nonpositiveUnitTrace] at nonnegative

def basisPreparation (branch : Fin 2) : DensityMatrix :=
  Matrix.diagonal (fun index => if index = branch then 1 else 0)

def phasePreparation (branch : Fin 2) : DensityMatrix :=
  twoBranch (if branch = 0 then 1 else -1)

def equalWeightMean (preparations : Fin 2 -> DensityMatrix) : DensityMatrix :=
  (1 / 2 : Real) • preparations 0 + (1 / 2 : Real) • preparations 1

def IsEqualWeightPureDecomposition
    (preparations : Fin 2 -> DensityMatrix) (density : DensityMatrix) : Prop :=
  (∀ branch, PureAt (preparations branch)) ∧ equalWeightMean preparations = density

theorem basis_preparations_are_actual_pure_states (branch : Fin 2) :
    PureAt (basisPreparation branch) := by
  constructor
  · constructor
    · apply Matrix.PosSemidef.diagonal
      intro index
      dsimp
      split_ifs <;> norm_num
    · fin_cases branch <;>
        norm_num [basisPreparation, Matrix.trace, Fin.sum_univ_two]
  · fin_cases branch <;>
      norm_num [purityValue, basisPreparation, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

theorem phase_preparations_are_actual_pure_states (branch : Fin 2) :
    PureAt (phasePreparation branch) := by
  fin_cases branch
  · exact the_reference_preparation_is_an_actual_pure_density
  · change PureAt (twoBranch (-1))
    exact ⟨the_two_branch_matrix_is_a_density _ (by norm_num) (by norm_num),
      by rw [two_branch_purity_is_computed_from_the_actual_density]; norm_num⟩

theorem the_two_preparation_pairs_have_the_same_density :
    equalWeightMean basisPreparation = twoBranch 0 ∧
      equalWeightMean phasePreparation = twoBranch 0 := by
  constructor
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [equalWeightMean, basisPreparation, phasePreparation, twoBranch,
        Matrix.diagonal, Complex.real_smul]

theorem the_same_density_does_not_identify_preparation_support :
    (IsEqualWeightPureDecomposition basisPreparation (twoBranch 0) ∧
      IsEqualWeightPureDecomposition phasePreparation (twoBranch 0)) ∧
      ¬Set.range basisPreparation = Set.range phasePreparation := by
  refine ⟨⟨⟨basis_preparations_are_actual_pure_states,
    the_two_preparation_pairs_have_the_same_density.1⟩,
    ⟨phase_preparations_are_actual_pure_states,
    the_two_preparation_pairs_have_the_same_density.2⟩⟩, ?_⟩
  intro sameSupport
  have member : basisPreparation 0 ∈ Set.range phasePreparation := by
    rw [← sameSupport]
    exact ⟨0, rfl⟩
  rcases member with ⟨branch, equality⟩
  have entry := congrArg (fun density : DensityMatrix => density 0 1) equality
  fin_cases branch <;>
    norm_num [basisPreparation, phasePreparation, twoBranch, Matrix.diagonal] at entry

end
end FiniteDensity

open MeasureTheory

/-- Finite ordered jump times and their actual localization centers. -/
abbrev TimedLocalizationHistory := Σ n : Nat, (Fin n -> Real) × (Fin n -> Real)

namespace TimedLocalizationHistory

def count (history : TimedLocalizationHistory) : Nat := history.1

def times (history : TimedLocalizationHistory) : Fin history.count -> Real := history.2.1

def centers (history : TimedLocalizationHistory) : Fin history.count -> Real := history.2.2

def WellTimedAt (history : TimedLocalizationHistory) (horizon : Real) : Prop :=
  StrictMono history.times ∧ ∀ index, 0 < history.times index ∧ history.times index ≤ horizon

def Survives (history : TimedLocalizationHistory) (tube : Real -> Set Real) : Prop :=
  ∀ index, history.centers index ∈ tube (history.times index)

def empty : TimedLocalizationHistory := ⟨0, (Fin.elim0, Fin.elim0)⟩

theorem no_tests_pass_every_tube (horizon : Real) (tube : Real -> Set Real) :
    empty.WellTimedAt horizon ∧ empty.Survives tube ∧ empty.count = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, rfl⟩
  · intro first second less
    exact Fin.elim0 first
  · intro index
    exact Fin.elim0 index
  · intro index
    exact Fin.elim0 index

theorem a_wider_tube_retains_every_accepted_history
    (history : TimedLocalizationHistory) (narrow wide : Real -> Set Real)
    (contains : ∀ time, narrow time ⊆ wide time)
    (accepted : history.Survives narrow) : history.Survives wide := by
  intro index
  exact contains (history.times index) (accepted index)

def events (history : TimedLocalizationHistory) : List (Real × Real) :=
  List.ofFn (fun index => (history.times index, history.centers index))

def ofEvents (events : List (Real × Real)) : TimedLocalizationHistory :=
  ⟨events.length, (fun index => (events.get index).1, fun index => (events.get index).2)⟩

noncomputable def restrictTo (cutoff : Real) (history : TimedLocalizationHistory) :
    TimedLocalizationHistory := by
  classical
  exact ofEvents (history.events.filter (fun event => decide (event.1 ≤ cutoff)))

theorem zero_count_passes_every_tube (history : TimedLocalizationHistory)
    (zero : history.count = 0) (horizon : Real) (tube : Real -> Set Real) :
    history.WellTimedAt horizon ∧ history.Survives tube := by
  have impossible (index : Fin history.count) : False := by
    have bound := index.isLt
    omega
  exact ⟨⟨fun first _ _ => (impossible first).elim,
    fun index => (impossible index).elim⟩, fun index => (impossible index).elim⟩

end TimedLocalizationHistory

/-- Algebraic operator products are interpreted only on the represented domain.
This does not identify an unbounded Hamiltonian with an ordinary position kernel. -/
structure KernelHamiltonianDynamics where
  Operator : Type u
  [operatorRing : Ring Operator]
  [operatorStarRing : StarRing Operator]
  [operatorAlgebra : Algebra Complex Operator]
  [operatorStarModule : StarModule Complex Operator]
  kernelOf : Operator →ₗ[Complex] CoordinateKernel
  operatorOf : CoordinateKernel -> Operator
  representedOperators : Set Operator
  hamiltonian : Operator
  evolution : Real -> Operator

attribute [instance] KernelHamiltonianDynamics.operatorRing
  KernelHamiltonianDynamics.operatorStarRing KernelHamiltonianDynamics.operatorAlgebra
  KernelHamiltonianDynamics.operatorStarModule

namespace KernelHamiltonianDynamics

def KernelDomainAt (data : KernelHamiltonianDynamics) (kernel : CoordinateKernel) : Prop :=
  data.operatorOf kernel ∈ data.representedOperators ∧
    data.kernelOf (data.operatorOf kernel) = kernel

def evolvedOperator (data : KernelHamiltonianDynamics)
    (duration : Real) (kernel : CoordinateKernel) : data.Operator :=
  data.evolution duration * data.operatorOf kernel * star (data.evolution duration)

def flow (data : KernelHamiltonianDynamics) (duration : Real)
    (kernel : CoordinateKernel) : CoordinateKernel :=
  data.kernelOf (data.evolvedOperator duration kernel)

def commutatorOperator (data : KernelHamiltonianDynamics)
    (kernel : CoordinateKernel) : data.Operator :=
  data.hamiltonian * data.operatorOf kernel - data.operatorOf kernel * data.hamiltonian

def commutator (data : KernelHamiltonianDynamics) (kernel : CoordinateKernel) : CoordinateKernel :=
  data.kernelOf (data.commutatorOperator kernel)

def ForwardUnitaryEvolutionAt (data : KernelHamiltonianDynamics) : Prop :=
  star data.hamiltonian = data.hamiltonian ∧ data.evolution 0 = 1 ∧
    (∀ duration, 0 ≤ duration →
      star (data.evolution duration) * data.evolution duration = 1 ∧
        data.evolution duration * star (data.evolution duration) = 1) ∧
    ∀ first second, 0 ≤ first → 0 ≤ second →
      data.evolution (first + second) = data.evolution first * data.evolution second

/-- The selected regular operator domain, not a global kernel for every operator. -/
def RepresentationDomainAt (data : KernelHamiltonianDynamics) : Prop :=
  (∀ operator ∈ data.representedOperators, data.operatorOf (data.kernelOf operator) = operator) ∧
    ∀ kernel, data.KernelDomainAt kernel → ∀ duration, 0 ≤ duration →
      data.evolvedOperator duration kernel ∈ data.representedOperators ∧
        data.commutatorOperator (data.flow duration kernel) ∈ data.representedOperators

def SchrodingerFlowAt (data : KernelHamiltonianDynamics) (hbar : Real) : Prop :=
  0 < hbar ∧ data.ForwardUnitaryEvolutionAt ∧ data.RepresentationDomainAt ∧
    ∀ kernel, data.KernelDomainAt kernel → ∀ duration, 0 ≤ duration →
      (data.flow duration kernel).traceValue = kernel.traceValue ∧
        ∀ first second, HasDerivWithinAt
          (fun parameter => data.flow parameter kernel first second)
          (-(Complex.I / (hbar : Complex)) * data.commutator (data.flow duration kernel) first second)
          (Set.Ici 0) duration

theorem zero_duration_retains_the_represented_kernel
    (data : KernelHamiltonianDynamics) (unitary : data.ForwardUnitaryEvolutionAt)
    (kernel : CoordinateKernel) (domain : data.KernelDomainAt kernel) :
    data.flow 0 kernel = kernel := by
  simpa [flow, evolvedOperator, unitary.2.1] using domain.2

theorem unitary_propagation_stays_in_the_represented_domain
    (data : KernelHamiltonianDynamics) (representation : data.RepresentationDomainAt)
    (kernel : CoordinateKernel) (domain : data.KernelDomainAt kernel)
    (duration : Real) (nonnegative : 0 ≤ duration) :
    data.KernelDomainAt (data.flow duration kernel) := by
  have represented := (representation.2 kernel domain duration nonnegative).1
  have lifted : data.operatorOf (data.flow duration kernel) = data.evolvedOperator duration kernel :=
    representation.1 _ represented
  exact ⟨by rw [lifted]; exact represented, by rw [lifted]; rfl⟩

theorem the_represented_hamiltonian_flow_composes
    (data : KernelHamiltonianDynamics) (unitary : data.ForwardUnitaryEvolutionAt)
    (representation : data.RepresentationDomainAt)
    (kernel : CoordinateKernel) (domain : data.KernelDomainAt kernel)
    (first second : Real) (firstNonnegative : 0 ≤ first) (secondNonnegative : 0 ≤ second) :
    data.flow (first + second) kernel = data.flow first (data.flow second kernel) := by
  have lifted : data.operatorOf (data.flow second kernel) = data.evolvedOperator second kernel :=
    representation.1 _ (representation.2 kernel domain second secondNonnegative).1
  change data.kernelOf (data.evolvedOperator (first + second) kernel) =
    data.kernelOf (data.evolution first * data.operatorOf (data.flow second kernel) *
      star (data.evolution first))
  rw [lifted]
  simp only [evolvedOperator, unitary.2.2.2 first second firstNonnegative secondNonnegative,
    StarMul.star_mul, mul_assoc]

theorem conjugation_preserves_adjoint_symmetry
    (data : KernelHamiltonianDynamics) (duration : Real) (kernel : CoordinateKernel)
    (hermitian : star (data.operatorOf kernel) = data.operatorOf kernel) :
    star (data.evolvedOperator duration kernel) = data.evolvedOperator duration kernel := by
  simp only [evolvedOperator, StarMul.star_mul, star_star, hermitian, mul_assoc]

end KernelHamiltonianDynamics

/-- Hamiltonian propagation is separate from the Gaussian jump operation. -/
structure TimedLocalizationData where
  accuracy : Real
  rate : Real
  initialKernel : CoordinateKernel
  dynamics : KernelHamiltonianDynamics

namespace TimedLocalizationData

def hamiltonianFlow (data : TimedLocalizationData) : Real -> CoordinateKernel -> CoordinateKernel :=
  data.dynamics.flow

noncomputable def jump (data : TimedLocalizationData)
    (kernel : CoordinateKernel) (center : Real) : CoordinateKernel :=
  fun first second => kernel.gaussianLocalizationIntegrand data.accuracy first second center

def JumpDomainAt (data : TimedLocalizationData) : Prop :=
  ∀ kernel, data.dynamics.KernelDomainAt kernel → ∀ center,
    data.dynamics.KernelDomainAt (data.jump kernel center)

noncomputable def advance (data : TimedLocalizationData)
    (previous : Real × CoordinateKernel) (event : Real × Real) : Real × CoordinateKernel :=
  (event.1, data.jump (data.hamiltonianFlow (event.1 - previous.1) previous.2) event.2)

noncomputable def branch (data : TimedLocalizationData)
    (horizon : Real) (history : TimedLocalizationHistory) : CoordinateKernel :=
  let finalJump := history.events.foldl data.advance (0, data.initialKernel)
  data.hamiltonianFlow (horizon - finalJump.1) finalJump.2

theorem no_jumps_still_leave_hamiltonian_evolution
    (data : TimedLocalizationData) (horizon : Real) :
    data.branch horizon TimedLocalizationHistory.empty =
      data.dynamics.flow horizon data.initialKernel := by
  have emptyEvents : TimedLocalizationHistory.empty.events = [] := rfl
  simp [branch, emptyEvents, hamiltonianFlow]

def timeSimplex (horizon : Real) (n : Nat) : Set (Fin n -> Real) :=
  {times | StrictMono times ∧ ∀ index, 0 < times index ∧ times index ≤ horizon}

/-- Ordered-time density: the simplex supplies the factorial, not this factor. -/
noncomputable def clockDensity (data : TimedLocalizationData) (horizon : Real) (n : Nat) : Real :=
  Real.exp (-data.rate * horizon) * data.rate ^ n

noncomputable def referenceMeasure (data : TimedLocalizationData)
    (horizon : Real) : Measure TimedLocalizationHistory :=
  Measure.sum (fun n =>
    Measure.map (fun coordinates : (Fin n -> Real) × (Fin n -> Real) =>
        (⟨n, coordinates⟩ : TimedLocalizationHistory))
      (ENNReal.ofReal (data.clockDensity horizon n) •
        ((volume.restrict (timeSimplex horizon n)).prod volume)))

/-- The joint law uses the trace of the actual time-ordered Gaussian branch. -/
noncomputable def law (data : TimedLocalizationData)
    (horizon : Real) : Measure TimedLocalizationHistory :=
  (data.referenceMeasure horizon).withDensity
    (fun history => ENNReal.ofReal (data.branch horizon history).weightValue)

/-- The full unselected history integral; Gaussian and trace mathematics supply it. -/
def NormalizationCalculationAt (data : TimedLocalizationData) (horizon : Real) : Prop :=
  (∫⁻ history, ENNReal.ofReal (data.branch horizon history).weightValue
    ∂data.referenceMeasure horizon) = 1

theorem the_history_normalization_integral_gives_a_probability_law
    (data : TimedLocalizationData) (horizon : Real)
    (normalization : data.NormalizationCalculationAt horizon) :
    IsProbabilityMeasure (data.law horizon) := by
  refine ⟨?_⟩
  simpa [law, withDensity_apply] using normalization

noncomputable def expectedCount (data : TimedLocalizationData) (horizon : Real) : Real :=
  ∫ history, (history.count : Real) ∂data.law horizon

/-- The Poisson marginal of the same marked history law, not a second clock. -/
def CountCalculationAt (data : TimedLocalizationData) (horizon : Real) : Prop :=
  0 ≤ horizon ∧ 0 ≤ data.rate ∧
  (∀ count : Nat, (data.law horizon).real {history | history.count = count} =
    Real.exp (-data.rate * horizon) * (data.rate * horizon) ^ count / (Nat.factorial count : Real)) ∧
  Integrable (fun history : TimedLocalizationHistory => (history.count : Real)) (data.law horizon) ∧
  data.expectedCount horizon = data.rate * horizon

/-- Marginalizing actual later records must recover the earlier law. -/
def ProjectiveLawCalculationAt (data : TimedLocalizationData) : Prop :=
  ∀ earlier later, 0 ≤ earlier → earlier ≤ later →
    Measurable (TimedLocalizationHistory.restrictTo earlier) ∧
      Measure.map (TimedLocalizationHistory.restrictTo earlier) (data.law later) = data.law earlier

noncomputable def conditionalBranch (data : TimedLocalizationData)
    (horizon : Real) (history : TimedLocalizationHistory) : CoordinateKernel :=
  (data.branch horizon history).conditioned

def survivalEvent (horizon : Real) (tube : Real -> Set Real) : Set TimedLocalizationHistory :=
  {history | history.WellTimedAt horizon ∧ history.Survives tube}

noncomputable def selectedEnsemble (data : TimedLocalizationData)
    (horizon : Real) (tube : Real -> Set Real) : CoordinateKernel :=
  fun first second => ∫ history in survivalEvent horizon tube,
    data.conditionalBranch horizon history first second ∂data.law horizon

noncomputable def survivalProbability (data : TimedLocalizationData)
    (horizon : Real) (tube : Real -> Set Real) : Real :=
  (data.law horizon).real (survivalEvent horizon tube)

theorem the_no_jump_probability_is_strictly_positive_at_finite_time
    (data : TimedLocalizationData) (horizon : Real)
    (countCalculation : data.CountCalculationAt horizon) :
    (data.law horizon).real {history | history.count = 0} = Real.exp (-data.rate * horizon) ∧
      0 < (data.law horizon).real {history | history.count = 0} := by
  have zeroCount : (data.law horizon).real {history | history.count = 0} =
      Real.exp (-data.rate * horizon) := by simpa using countCalculation.2.2.1 0
  exact ⟨zeroCount, zeroCount.symm ▸ Real.exp_pos _⟩

theorem no_jump_histories_give_a_lower_survival_bound
    (data : TimedLocalizationData) (horizon : Real) (tube : Real -> Set Real)
    (normalization : data.NormalizationCalculationAt horizon)
    (countCalculation : data.CountCalculationAt horizon) :
    Real.exp (-data.rate * horizon) ≤ data.survivalProbability horizon tube := by
  letI : IsProbabilityMeasure (data.law horizon) :=
    data.the_history_normalization_integral_gives_a_probability_law horizon normalization
  rw [← (data.the_no_jump_probability_is_strictly_positive_at_finite_time horizon countCalculation).1]
  exact measureReal_mono (fun history zero => history.zero_count_passes_every_tube zero horizon tube)

theorem positive_rate_does_not_mean_every_history_contains_a_jump
    (data : TimedLocalizationData) (horizon : Real)
    (countCalculation : data.CountCalculationAt horizon) :
    ¬∀ᵐ history ∂data.law horizon, 0 < history.count := by
  intro allJump
  have zeroMeasure := ae_iff.mp allJump
  have zero : (data.law horizon) {history | history.count = 0} = 0 := by
    simpa only [Nat.not_lt, Nat.le_zero_eq] using zeroMeasure
  have positive := (data.the_no_jump_probability_is_strictly_positive_at_finite_time
    horizon countCalculation).2
  simp [measureReal_def, zero] at positive

/-- Normalization and analytic regularity are mathematical inputs, not an event probability. -/
def HistoryDomainAt (data : TimedLocalizationData) (horizon : Real) : Prop :=
  0 < data.accuracy ∧ 0 < data.rate ∧ 0 ≤ horizon ∧
    data.initialKernel.UnitTraceAt ∧ IsProbabilityMeasure (data.law horizon) ∧
    ∀ᵐ history ∂data.law horizon,
      history.WellTimedAt horizon ∧ (data.branch horizon history).RealTraceAt ∧
        0 < (data.branch horizon history).weightValue

/-- Positivity, operator-domain validity, and integral regularity are distinct inputs. -/
def RegularityCalculationAt (data : TimedLocalizationData) (horizon : Real) : Prop :=
  0 < data.accuracy ∧ 0 < data.rate ∧ 0 ≤ horizon ∧
    data.initialKernel.StatisticalAt ∧ data.dynamics.KernelDomainAt data.initialKernel ∧
    AEMeasurable (fun history => ENNReal.ofReal (data.branch horizon history).weightValue)
      (data.referenceMeasure horizon) ∧
    (∀ᵐ history ∂data.referenceMeasure horizon,
      history.WellTimedAt horizon ∧ (data.branch horizon history).RealTraceAt ∧
        0 ≤ (data.branch horizon history).weightValue) ∧
    ∀ᵐ history ∂data.law horizon,
      history.WellTimedAt horizon ∧ data.dynamics.KernelDomainAt (data.branch horizon history) ∧
        (data.branch horizon history).RealTraceAt ∧ 0 < (data.branch horizon history).weightValue ∧
        (data.conditionalBranch horizon history).DensityExpansionAt ∧
        (∀ first second, data.conditionalBranch horizon history first second =
          star (data.conditionalBranch horizon history second first)) ∧
        Integrable (fun pair : Real × Real =>
          Complex.normSq (data.conditionalBranch horizon history pair.1 pair.2)) ∧
        0 < (data.conditionalBranch horizon history).purityValue

theorem the_history_mathematics_supplies_the_normalized_law_domain
    (data : TimedLocalizationData) (horizon : Real)
    (normalization : data.NormalizationCalculationAt horizon)
    (regularity : data.RegularityCalculationAt horizon) : data.HistoryDomainAt horizon := by
  rcases regularity with ⟨accuracy, rate, time, initial, _initialDomain, _measurable, _raw, sampled⟩
  refine ⟨accuracy, rate, time, initial.1,
    data.the_history_normalization_integral_gives_a_probability_law horizon normalization, ?_⟩
  filter_upwards [sampled] with history valid
  exact ⟨valid.1, valid.2.2.1, valid.2.2.2.1⟩

theorem regular_history_branches_are_actual_statistical_states
    (data : TimedLocalizationData) (horizon : Real)
    (regularity : data.RegularityCalculationAt horizon) :
    ∀ᵐ history ∂data.law horizon, (data.conditionalBranch horizon history).StatisticalAt := by
  rcases regularity with ⟨_accuracy, _rate, _time, _initial, _initialDomain, _measurable, _raw, sampled⟩
  filter_upwards [sampled] with history valid
  rcases valid with ⟨_timed, _domain, realTrace, positive, expansion, hermitian, square, purity⟩
  exact ⟨CoordinateKernel.positive_real_trace_normalizes_conditioning _ realTrace positive,
    expansion, hermitian, square, purity⟩

def TraceInterchangeAt (data : TimedLocalizationData)
    (horizon : Real) (tube : Real -> Set Real) : Prop :=
  MeasurableSet (survivalEvent horizon tube) ∧
  Integrable (fun pair : TimedLocalizationHistory × Real =>
    data.conditionalBranch horizon pair.1 pair.2 pair.2)
    (((data.law horizon).restrict (survivalEvent horizon tube)).prod volume)

theorem the_conditional_branch_is_normalized_almost_surely
    (data : TimedLocalizationData) (horizon : Real) (domain : data.HistoryDomainAt horizon) :
    ∀ᵐ history ∂data.law horizon, (data.conditionalBranch horizon history).UnitTraceAt := by
  filter_upwards [domain.2.2.2.2.2] with history valid
  exact CoordinateKernel.positive_real_trace_normalizes_conditioning _ valid.2.1 valid.2.2

theorem the_selected_ensemble_trace_is_the_actual_survival_probability
    (data : TimedLocalizationData) (horizon : Real) (tube : Real -> Set Real)
    (domain : data.HistoryDomainAt horizon)
    (interchange : data.TraceInterchangeAt horizon tube) :
    (data.selectedEnsemble horizon tube).traceValue =
      (data.survivalProbability horizon tube : Complex) := by
  letI : IsProbabilityMeasure (data.law horizon) := domain.2.2.2.2.1
  have normalized := data.the_conditional_branch_is_normalized_almost_surely horizon domain
  have restricted : ∀ᵐ history ∂(data.law horizon).restrict (survivalEvent horizon tube),
      (data.conditionalBranch horizon history).traceValue = 1 :=
    (ae_restrict_of_ae normalized).mono (fun _ unit => unit.2)
  unfold CoordinateKernel.traceValue selectedEnsemble
  rw [← integral_integral_swap
    (f := fun history position => data.conditionalBranch horizon history position position)
    interchange.2]
  change (∫ history in survivalEvent horizon tube,
    (data.conditionalBranch horizon history).traceValue ∂data.law horizon) = _
  rw [integral_congr_ae restricted, integral_const]
  simp only [measureReal_restrict_apply_univ]
  change ((data.law horizon).real (survivalEvent horizon tube) : Complex) * 1 = _
  exact mul_one _

theorem the_selected_ensemble_has_real_integrable_trace
    (data : TimedLocalizationData) (horizon : Real) (tube : Real -> Set Real)
    (domain : data.HistoryDomainAt horizon)
    (interchange : data.TraceInterchangeAt horizon tube) :
    (data.selectedEnsemble horizon tube).RealTraceAt := by
  letI : IsProbabilityMeasure (data.law horizon) := domain.2.2.2.2.1
  refine ⟨interchange.2.integral_prod_right, ?_⟩
  rw [data.the_selected_ensemble_trace_is_the_actual_survival_probability horizon tube domain interchange]
  rfl

theorem the_selected_trace_weight_is_the_event_probability
    (data : TimedLocalizationData) (horizon : Real) (tube : Real -> Set Real)
    (domain : data.HistoryDomainAt horizon)
    (interchange : data.TraceInterchangeAt horizon tube) :
    (data.selectedEnsemble horizon tube).weightValue = data.survivalProbability horizon tube := by
  unfold CoordinateKernel.weightValue
  rw [data.the_selected_ensemble_trace_is_the_actual_survival_probability horizon tube domain interchange]
  rfl

theorem actual_history_probability_inherits_the_survival_bound
    (historyData : TimedLocalizationData) (trajectoryData : SelectiveTrajectoryData)
    (time : Real) (nonnegative : 0 ≤ time)
    (domain : historyData.HistoryDomainAt time)
    (interchange : historyData.TraceInterchangeAt time trajectoryData.regionAt)
    (representation : trajectoryData.kernelAt time =
      historyData.selectedEnsemble time trajectoryData.regionAt)
    (setup : trajectoryData.SetupAt)
    (traceCalculation : trajectoryData.TraceCalculationAt)
    (windowCalculation : trajectoryData.GaussianWindowCalculationAt) :
    historyData.survivalProbability time trajectoryData.regionAt ≤
      Real.exp (-trajectoryData.rate * trajectoryData.leakFraction * time) := by
  have bound := trajectoryData.the_selected_trace_obeys_the_exponential_survival_bound
    setup traceCalculation windowCalculation time nonnegative
  rw [SelectiveTrajectoryData.massAt, representation,
    historyData.the_selected_trace_weight_is_the_event_probability time trajectoryData.regionAt
      domain interchange] at bound
  exact bound

end TimedLocalizationData

namespace TimedLocalizationHistory.Countermodels

noncomputable def oneTest (center : Real) : TimedLocalizationHistory :=
  ⟨1, (fun _ => 1 / 2, fun _ => center)⟩

def testTube (_time : Real) : Set Real := Set.Icc (-1) 1

def agreesAtTests (history : TimedLocalizationHistory) (path : Real -> Real) : Prop :=
  ∀ index, path (history.times index) = history.centers index

def continuouslyInside (horizon : Real) (tube : Real -> Set Real) (path : Real -> Real) : Prop :=
  ∀ time ∈ Set.Icc 0 horizon, path time ∈ tube time

noncomputable def excursionPath (time : Real) : Real := 32 * time * (1 - time) * (time - 1 / 2)

theorem one_test_has_a_valid_time (center : Real) : (oneTest center).WellTimedAt 1 := by
  change StrictMono (fun _ : Fin 1 => (1 / 2 : Real)) ∧
    ∀ _ : Fin 1, (0 : Real) < 1 / 2 ∧ (1 / 2 : Real) ≤ 1
  refine ⟨?_, ?_⟩
  · intro first second less
    have equal : first = second := Subsingleton.elim _ _
    exact False.elim (ne_of_lt less equal)
  · intro index
    norm_num

theorem identical_test_counts_do_not_fix_survival :
    ((oneTest 0).WellTimedAt 1 ∧ (oneTest 2).WellTimedAt 1 ∧
      (oneTest 0).count = (oneTest 2).count ∧
      (oneTest 0).Survives testTube) ∧ ¬(oneTest 2).Survives testTube := by
  refine ⟨⟨one_test_has_a_valid_time _, one_test_has_a_valid_time _, rfl, ?_⟩, ?_⟩
  · intro index
    change (-1 : Real) ≤ 0 ∧ (0 : Real) ≤ 1
    norm_num
  · intro accepted
    have outside := accepted (0 : Fin 1)
    change (-1 : Real) ≤ 2 ∧ (2 : Real) ≤ 1 at outside
    norm_num at outside

theorem passing_tests_does_not_imply_continuous_path_confinement :
    ((oneTest 0).WellTimedAt 1 ∧ (oneTest 0).Survives testTube ∧
      agreesAtTests (oneTest 0) excursionPath ∧ Continuous excursionPath) ∧
      ¬continuouslyInside 1 testTube excursionPath := by
  refine ⟨⟨one_test_has_a_valid_time _, ?_, ?_, ?_⟩, ?_⟩
  · exact identical_test_counts_do_not_fix_survival.1.2.2.2
  · intro index
    change excursionPath (1 / 2) = 0
    norm_num [excursionPath]
    rfl
  · unfold excursionPath
    exact ((continuous_const.mul continuous_id).mul
      (continuous_const.sub continuous_id)).mul (continuous_id.sub continuous_const)
  · intro confined
    have outside := confined (1 / 4) (by norm_num)
    norm_num [testTube, excursionPath] at outside

theorem an_accepted_single_test_history_does_not_supply_many_tests :
    ((oneTest 0).WellTimedAt 1 ∧ (oneTest 0).Survives testTube ∧
      (oneTest 0).count = 1) ∧ ¬2 ≤ (oneTest 0).count := by
  refine ⟨⟨one_test_has_a_valid_time _,
    identical_test_counts_do_not_fix_survival.1.2.2.2, rfl⟩, ?_⟩
  change ¬2 ≤ (1 : Nat)
  omega

end TimedLocalizationHistory.Countermodels

inductive GRWPhysicalDomain where
  | microscopicSystems
  | macroscopicSystems
deriving DecidableEq

inductive GRWUnifiedPhenomenon where
  | domainAppropriateBehavior

structure GRWTypes where
  Description : Type u
  IndividualState : Type u
  StatisticalState : Type u
  DynamicsToken : Type u
  System : Type u
  Constituent : Type u
  Hamiltonian : Type u
  Equation : Type u
  LocalizationProcess : Type u
  Rate : Type u
  Accuracy : Type u
  Distance : Type u
  Time : Type u
  Mass : Type u
  Energy : Type u
  Temperature : Type u
  Position : Type u
  Momentum : Type u
  Branch : Type u
  Outcome : Type u
  Pointer : Type u
  Record : Type u
  Apparatus : Type u
  Intervention : Type u
  Value : Type u
  Observable : Type u
  Regime : Type u
  PhaseSpaceDensity : Type u
  DiffusionEquation : Type u

/--
Paper-local physical vocabulary.  It contains physical data and
proposition-valued relations, never proof fields for desired conclusions.
-/
structure LocalizationFramework (T : GRWTypes) where
  grwDescription : T.Description
  standardQuantumDescription : T.Description
  grwDynamics : T.DynamicsToken

  microscopicSystem : T.System
  macroscopicObject : T.System
  compositeSystem : T.System
  measuringApparatusSystem : T.System
  selectedConstituent : T.Constituent
  selectedHamiltonian : T.Hamiltonian
  masterEquation : T.Equation
  elementaryLocalization : T.LocalizationProcess

  initialIndividualState : T.IndividualState
  firstIndividualOutcome : T.IndividualState
  secondIndividualOutcome : T.IndividualState
  initialStatisticalState : T.StatisticalState
  evolvedStatisticalState : T.StatisticalState
  reducedCenterOfMassState : T.StatisticalState

  microscopicRate : T.Rate
  macroscopicRate : T.Rate
  localizationAccuracy : T.Accuracy
  localizationDistance : T.Distance
  shortMacroscopicTime : T.Time
  longMicroscopicTime : T.Time
  selectedMass : T.Mass
  energyIncrease : T.Energy
  temperatureIncrease : T.Temperature

  firstPointerBranch : T.Branch
  secondPointerBranch : T.Branch
  selectedOutcome : T.Outcome
  selectedPointer : T.Pointer
  selectedRecord : T.Record
  selectedApparatus : T.Apparatus
  selectedIntervention : T.Intervention
  selectedObservable : T.Observable
  microscopicObservableSector : T.Observable → Prop

  microscopicRegime : T.Regime
  macroscopicRegime : T.Regime
  measurementRegime : T.Regime
  freeParticleRegime : T.Regime
  rigidBodyRegime : T.Regime
  unifiedRegime : T.Regime

  selectedPhaseSpaceDensity : T.PhaseSpaceDensity
  selectedDiffusionEquation : T.DiffusionEquation
  localizationAccuracyValue : T.Accuracy → Real
  localizationRateValue : T.Rate → Real
  reducedPlanckConstantValue : Real
  statisticalKernelValueAt :
    T.StatisticalState → T.Time → Real → Real → Complex
  localizedStatisticalKernelValueAt :
    T.LocalizationProcess → T.StatisticalState → T.Time →
      Real → Real → Complex
  statisticalKernelTimeDerivativeValueAt :
    T.StatisticalState → T.Time → Real → Real → Complex
  hamiltonianCommutatorKernelValueAt :
    T.Hamiltonian → T.StatisticalState → T.Time → Real → Real → Complex

  ensembleEvolves :
    T.Time → T.StatisticalState → T.StatisticalState → Prop
  individualEvolves :
    T.Time → T.IndividualState → T.IndividualState → Prop

  modifiedEvolutionEquation :
    T.Equation → T.DynamicsToken → T.Regime → Prop
  hasHamiltonianPart : T.Equation → T.Hamiltonian → Prop
  hasLocalizationPart : T.Equation → T.LocalizationProcess → Prop
  localizationOccursAtRandomTimes :
    T.LocalizationProcess → T.Rate → T.Regime → Prop
  localizationHasAccuracy :
    T.LocalizationProcess → T.Accuracy → Prop
  accuracyCorrespondsToDistance :
    T.Accuracy → T.Distance → Prop
  localizationMapTracePreserving :
    T.LocalizationProcess → Prop
  masterEquationTracePreserving : T.Equation → Prop
  masterEquationFormsForwardSemigroup : T.Equation → Prop
  ensembleEvolutionForwardDeterministic :
    T.Equation → T.Regime → Prop
  individualLocalizationProcessStochastic :
    T.LocalizationProcess → T.Regime → Prop

  statisticalDensityKernelValue : T.StatisticalState -> CoordinateKernel
  ensembleTimeLabelAt : Real -> T.Time
  ensembleObservationDurationValue : Real

  freeMacroscopicParticle : T.System → T.Regime → Prop
  farSeparatedPositions :
    T.Position → T.Position → T.Distance → Prop
  offDiagonalCoherence :
    T.StatisticalState → T.Position → T.Position → Prop
  coherenceExponentiallySuppressedBy :
    T.StatisticalState → T.Rate → T.Accuracy → T.Regime → Prop
  positionMeanFollowsClassicalMotion :
    T.StatisticalState → T.Regime → Prop
  momentumMeanConserved : T.StatisticalState → T.Regime → Prop
  spreadDifferenceNegligibleUntil :
    T.StatisticalState → T.Time → T.Regime → Prop
  farSeparatedSuperpositionSuppressed :
    T.StatisticalState → T.Distance → T.Regime → Prop


  trajectoryKernelValueAt : T.System -> T.Regime -> Real -> CoordinateKernel
  trajectoryHamiltonianCommutatorValueAt :
    T.Hamiltonian -> T.System -> T.Regime -> Real -> CoordinateKernel
  trajectoryHamiltonianDynamicsAt :
    T.Hamiltonian -> T.System -> T.Regime -> KernelHamiltonianDynamics.{u}
  trajectoryLowerEndpointValueAt : T.System -> T.Regime -> Real -> Real
  trajectoryUpperEndpointValueAt : T.System -> T.Regime -> Real -> Real
  trajectoryMaximumWidthValueAt : T.System -> T.Regime -> Real
  trajectoryDurationValueAt : T.Time -> Real
  trajectoryResolutionMarginValueAt : T.System -> T.Regime -> Real
  trajectoryMinimumExpectedTestCountValueAt : T.System -> T.Regime -> Real
  trajectoryTubeSelected : T.System → T.Regime → Prop
  trajectoryDescriptionClassicallyAccurateUntil :
    T.System → T.Time → T.Regime → Prop
  arbitrarilyLongTrajectoryAgreementEstablished :
    T.System → T.Regime → Prop

  constituentOf : T.Constituent → T.System → Prop
  everyConstituentSubjectToLocalization :
    T.System → T.LocalizationProcess → T.Rate → T.Regime → Prop
  constituentRatesAddForComposite :
    T.System → T.Rate → T.Rate → Prop
  centerOfMassEquationHasSameForm :
    T.System → T.Equation → T.Rate → T.Regime → Prop
  centerOfMassDynamicsDerivedFromConstituents :
    T.System → T.Regime → Prop
  rigidInternalCoordinatesNarrowerThanLocalization :
    T.System → T.Distance → T.Regime → Prop
  internalAndCenterOfMassMotionsDecouple :
    T.System → T.Regime → Prop
  internalStructureUnaffected :
    T.System → T.Regime → Prop

  statisticalStateContainsBranch :
    T.StatisticalState → T.Branch → T.Regime → Prop
  pointerBranchPositionsDifferMacroscopically :
    T.Branch → T.Branch → T.Distance → Prop
  macroscopicConstituentsDifferBetweenBranches :
    T.System → T.Branch → T.Branch → Prop
  oneConstituentLocalizationDestroysBranchCoherence :
    T.LocalizationProcess → T.Branch → T.Branch → Prop
  branchDecorrelationOccursAtAmplifiedRate :
    T.Branch → T.Branch → T.Rate → Prop
  branchInterferenceUnavailable :
    T.Branch → T.Branch → T.Regime → Prop
  measurementInteractionProducesPointerBranches :
    T.Intervention → T.Branch → T.Branch → Prop
  apparatusTriggeringRapid :
    T.Intervention → T.Regime → Prop
  wavePacketReductionOccurs :
    T.Intervention → T.Apparatus → T.Regime → Prop
  pointerPositionDefinite :
    T.Pointer → T.Record → T.Regime → Prop
  measurementAnalysisExhaustive : T.Regime → Prop

  microscopicLocalizationExtremelyRare :
    T.System → T.Rate → T.Regime → Prop
  microscopicLocalizationNearlyIneffective :
    T.System → T.Distance → T.Regime → Prop
  microscopicPredictionsAgreeWithStandard :
    T.Description → T.Description → T.Regime → Prop
  macroscopicSuppressionRapid :
    T.System → T.Time → T.Regime → Prop
  macroscopicMotionClassicallyAccurateUntil :
    T.System → T.Time → T.Regime → Prop
  parameterChoiceSimultaneouslyAdmissible :
    T.Rate → T.Accuracy → Prop

  energyExpectationIncreasesBy :
    T.Equation → T.Energy → T.Time → Prop
  energyExactlyConserved : T.Equation → Prop
  energyIncreaseEmpiricallyNegligible :
    T.Energy → T.Regime → Prop
  temperatureIncreaseEmpiricallyNegligible :
    T.Temperature → T.Regime → Prop

  phaseSpaceDensityDerivedByApproximation :
    T.StatisticalState → T.PhaseSpaceDensity → T.Regime → Prop
  phaseSpaceDensityObeys :
    T.PhaseSpaceDensity → T.DiffusionEquation → Prop
  diffusionEquationHasClassicalLiouvilleDrift :
    T.DiffusionEquation → Prop
  diffusionCoefficientsMacroscopicallySmall :
    T.DiffusionEquation → T.Regime → Prop
  diffusionEquationRetainsStochasticTerms :
    T.DiffusionEquation → T.Regime → Prop
  stochasticClassicalPhaseSpaceMechanics :
    T.PhaseSpaceDensity → T.Regime → Prop
  modifiedQuantumEvolutionExactlyReplacedByClassicalPhaseSpaceAt :
    T.StatisticalState → T.PhaseSpaceDensity → T.Regime → T.Regime → Prop

  localizationPhysicalOriginSupplied :
    T.LocalizationProcess → Prop
  interactingMacroscopicCalculationSupplied : T.Regime → Prop
  analysisRestrictedToFreeOneDimensionalCase : T.Regime → Prop
  fullerMeasurementTreatmentDeferred : T.Regime → Prop

  physicallyAdmissible :
    T.IndividualState → T.Regime → Prop
  representedBy :
    T.Description → T.IndividualState → T.Regime → Prop
  observableIn : T.Observable → T.Regime → Prop
  predicts : T.Description → T.Observable → T.Value → Prop
  physicalSystem : T.System → Prop
  governs :
    T.DynamicsToken → T.System → T.Regime → Prop
  stochasticEvolution : T.DynamicsToken → T.Regime → Prop
  fundamentalCollapse : T.DynamicsToken → T.Regime → Prop
  spontaneouslyLocalizes : T.DynamicsToken → T.Regime → Prop
  macroscopicRecord : T.Record → Prop
  recordMadeDefiniteBy :
    T.DynamicsToken → T.Record → T.Regime → Prop

inductive GRWSuppressionTheory where
  | objectiveStochasticLocalizationTheory
deriving DecidableEq, Repr

inductive GRWSuppressionWorld where
  | selectedMacroscopicLocalizationProcess
deriving DecidableEq, Repr

/-- GRW's paper-local source of macroscopic coherence suppression. -/
inductive GRWCoherenceSuppressionDerivation where
  | universalStochasticConstituentLocalizationAndAmplifiedBranchDecorrelation
deriving DecidableEq, Repr

namespace LocalizationFramework

variable {T : GRWTypes}

open PhysicsLogic.Paradigm.ClassicalQuantum

open PhysicsLogic.Framework

def ensembleDynamics
    (framework : LocalizationFramework T) :
    Dynamics T.StatisticalState T.Time where
  evolves := framework.ensembleEvolves

def individualDynamics
    (framework : LocalizationFramework T) :
    Dynamics T.IndividualState T.Time where
  evolves := framework.individualEvolves

def toObjectiveLocalizationContext
    (framework : LocalizationFramework T) :
    ObjectiveLocalizationContext
      T.Description T.IndividualState T.DynamicsToken T.System T.Record
        T.Observable T.Value T.Regime where
  completeness :=
    { physicallyAdmissible := framework.physicallyAdmissible
      representedBy := framework.representedBy }
  predictions :=
    { observableIn := framework.observableIn
      predicts := framework.predicts }
  physicalSystem := framework.physicalSystem
  governs := framework.governs
  stochasticEvolution := framework.stochasticEvolution
  fundamentalCollapse := framework.fundamentalCollapse
  spontaneouslyLocalizes := framework.spontaneouslyLocalizes
  macroscopicRecord := framework.macroscopicRecord
  recordMadeDefiniteBy := framework.recordMadeDefiniteBy

/--
Original journal p. 473: the Gaussian localization map uses positive
accuracy `alpha`, positive Poisson rate `lambda`, and positive
`hbar`. The positivity is retained as paper-local formula domain
rather than inferred from a later interpretation.
-/
def LocalizationFormulaDomainAt
    (framework : LocalizationFramework T) : Prop :=
  let alpha := framework.localizationAccuracyValue framework.localizationAccuracy
  let lambda := framework.localizationRateValue framework.macroscopicRate
  0 < alpha ∧
    0 < lambda ∧
      0 < framework.reducedPlanckConstantValue

/--
Journal p. 473, equation (2.9), in the coordinate representation. The
integrand keeps the two Gaussian localization factors around the selected
density kernel; integrability remains explicit imported mathematics.
-/
noncomputable def equationTwoNineLocalizationIntegrandValueAt
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time)
    (qPrime qDoublePrime integrationPosition : Real) : Complex :=
  CoordinateKernel.gaussianLocalizationIntegrand
    (framework.statisticalKernelValueAt state time)
    (framework.localizationAccuracyValue framework.localizationAccuracy)
    qPrime qDoublePrime integrationPosition

/-- The nonselective localization integral printed in equation (2.9). -/
noncomputable def equationTwoNineLocalizationIntegralValueAt
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time)
    (qPrime qDoublePrime : Real) : Complex :=
  MeasureTheory.integral MeasureTheory.volume
    (framework.equationTwoNineLocalizationIntegrandValueAt
      state time qPrime qDoublePrime)

/--
Journal p. 473, equation (2.9): the nonselective elementary localization map
is the Gaussian integral over the localization center.
-/
def EquationTwoNineNonselectiveLocalizationFormulaAt
    (framework : LocalizationFramework T) : Prop :=
  framework.LocalizationFormulaDomainAt ∧
    ∀ state time qPrime qDoublePrime,
      MeasureTheory.Integrable
          (framework.equationTwoNineLocalizationIntegrandValueAt
            state time qPrime qDoublePrime)
          MeasureTheory.volume ∧
        framework.localizedStatisticalKernelValueAt
            framework.elementaryLocalization state time
              qPrime qDoublePrime =
          framework.equationTwoNineLocalizationIntegralValueAt
            state time qPrime qDoublePrime

/--
Journal p. 473, equation (2.10): in coordinate representation the
nonselective localization multiplies the density kernel by
`exp[-alpha (q' - q'')^2 / 4]`.
-/
def EquationTwoTenCoordinateDampingFormulaAt
    (framework : LocalizationFramework T) : Prop :=
  let alpha := framework.localizationAccuracyValue framework.localizationAccuracy
  framework.LocalizationFormulaDomainAt ∧
    ∀ state time qPrime qDoublePrime,
      framework.localizedStatisticalKernelValueAt
          framework.elementaryLocalization state time
            qPrime qDoublePrime =
        Complex.ofReal
            (Real.exp
              (-(alpha / 4) * (qPrime - qDoublePrime) ^ 2)) *
          framework.statisticalKernelValueAt
            state time qPrime qDoublePrime

/-- Equation (2.10): its finite Gaussian multiplier is positive. -/
theorem finite_localization_preserves_nonzero_coordinate_kernel
    (framework : LocalizationFramework T)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (qPrime qDoublePrime : Real) :
    framework.localizedStatisticalKernelValueAt
        framework.elementaryLocalization state time qPrime qDoublePrime ≠ 0 ↔
      framework.statisticalKernelValueAt state time qPrime qDoublePrime ≠ 0 := by
  rw [damping.2 state time qPrime qDoublePrime]
  exact mul_ne_zero_iff.trans
    (and_iff_right
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))))

/-- Equation (3.2): localization leaves each diagonal kernel value unchanged. -/
theorem coordinate_localization_preserves_the_diagonal
    (framework : LocalizationFramework T)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (state : T.StatisticalState) (time : T.Time) (position : Real) :
    framework.localizedStatisticalKernelValueAt
        framework.elementaryLocalization state time position position =
      framework.statisticalKernelValueAt state time position position := by
  simpa using damping.2 state time position position

/-- The same finite Gaussian is strictly below one at distinct coordinates. -/
theorem distinct_coordinates_have_strictly_partial_localization
    (framework : LocalizationFramework T)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (qPrime qDoublePrime : Real)
    (distinct : qPrime ≠ qDoublePrime) :
    0 < Real.exp
        (-(framework.localizationAccuracyValue framework.localizationAccuracy / 4) *
          (qPrime - qDoublePrime) ^ 2) ∧
      Real.exp
        (-(framework.localizationAccuracyValue framework.localizationAccuracy / 4) *
          (qPrime - qDoublePrime) ^ 2) < 1 := by
  have alpha := damping.1.1
  have distance : 0 < (qPrime - qDoublePrime) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr distinct)
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos alpha (by norm_num))) distance)⟩

/--
Journal p. 473, equation (3.1): the statistical-state kernel obeys the
Hamiltonian commutator term plus the non-Hamiltonian Poisson localization
term `-lambda (rho - T[rho])`.
-/
def EquationThreeOneMasterEquationFormulaAt
    (framework : LocalizationFramework T) : Prop :=
  let lambda := framework.localizationRateValue framework.macroscopicRate
  let hbar := framework.reducedPlanckConstantValue
  framework.LocalizationFormulaDomainAt ∧
    ∀ state time qPrime qDoublePrime,
      framework.statisticalKernelTimeDerivativeValueAt
          state time qPrime qDoublePrime =
        -(Complex.I / (hbar : Complex)) *
            framework.hamiltonianCommutatorKernelValueAt
              framework.selectedHamiltonian state time
                qPrime qDoublePrime -
          (lambda : Complex) *
            (framework.statisticalKernelValueAt
                state time qPrime qDoublePrime -
              framework.localizedStatisticalKernelValueAt
                framework.elementaryLocalization state time
                  qPrime qDoublePrime)

/--
Journal p. 473, equation (3.4): the non-Hamiltonian term damps off-diagonal
coordinates by `lambda (1 - exp[-alpha (q' - q'')^2 / 4])`.
-/
def EquationThreeFourCoordinateLocalizationTermFormulaAt
    (framework : LocalizationFramework T) : Prop :=
  let alpha := framework.localizationAccuracyValue framework.localizationAccuracy
  let lambda := framework.localizationRateValue framework.macroscopicRate
  framework.LocalizationFormulaDomainAt ∧
    ∀ state time qPrime qDoublePrime,
      (lambda : Complex) *
          (framework.statisticalKernelValueAt
              state time qPrime qDoublePrime -
            framework.localizedStatisticalKernelValueAt
              framework.elementaryLocalization state time
                qPrime qDoublePrime) =
        (lambda : Complex) *
          ((1 : Complex) -
            Complex.ofReal
              (Real.exp
                (-(alpha / 4) * (qPrime - qDoublePrime) ^ 2))) *
            framework.statisticalKernelValueAt
              state time qPrime qDoublePrime

/--
The original p. 473 localization-map and master-equation spine. The
operator/integral calculations remain imported, but the printed physics
cannot be replaced by a named `modifiedEvolutionEquation` predicate.
-/
def LocalizationMasterFormulaPackageAt
    (framework : LocalizationFramework T) : Prop :=
  framework.EquationTwoNineNonselectiveLocalizationFormulaAt ∧
    framework.EquationTwoTenCoordinateDampingFormulaAt ∧
      framework.EquationThreeOneMasterEquationFormulaAt ∧
        framework.EquationThreeFourCoordinateLocalizationTermFormulaAt

/--
Equation (3.4) is not an unrelated named damping assertion: the paper obtains
it from the coordinate localization identity (2.10) by substitution into
`lambda (rho - T[rho])`.
-/
theorem equation_three_four_follows_from_equation_two_ten
    (framework : LocalizationFramework T)
    (coordinateDamping :
      framework.EquationTwoTenCoordinateDampingFormulaAt) :
    framework.EquationThreeFourCoordinateLocalizationTermFormulaAt := by
  unfold EquationThreeFourCoordinateLocalizationTermFormulaAt
  dsimp
  rcases coordinateDamping with ⟨domain, damping⟩
  refine ⟨domain, ?_⟩
  intro state time qPrime qDoublePrime
  rw [damping state time qPrime qDoublePrime]
  ring

def toNonselectivePurityData (framework : LocalizationFramework T) : NonselectivePurityData where
  accuracy := framework.localizationAccuracyValue framework.localizationAccuracy
  rate := framework.localizationRateValue framework.macroscopicRate
  hbar := framework.reducedPlanckConstantValue
  kernelAt := fun time =>
    framework.statisticalKernelValueAt framework.initialStatisticalState
      (framework.ensembleTimeLabelAt time)
  hamiltonianCommutatorAt := fun time =>
    framework.hamiltonianCommutatorKernelValueAt framework.selectedHamiltonian
      framework.initialStatisticalState (framework.ensembleTimeLabelAt time)

def pureStatisticalState (framework : LocalizationFramework T) (state : T.StatisticalState) : Prop :=
  (framework.statisticalDensityKernelValue state).PureAt

def statisticalMixture (framework : LocalizationFramework T) (state : T.StatisticalState) : Prop :=
  (framework.statisticalDensityKernelValue state).MixedAt

/-- Same-state endpoint and derivative realization, not a supplied mixed-state result. -/
def NonselectivePuritySetupAt (framework : LocalizationFramework T) : Prop :=
  0 < framework.ensembleObservationDurationValue ∧
    framework.toNonselectivePurityData.DomainAt ∧
    (∀ time, 0 ≤ time → ∀ first second,
      HasDerivWithinAt
        (fun parameter => framework.toNonselectivePurityData.kernelAt parameter first second)
        (framework.statisticalKernelTimeDerivativeValueAt framework.initialStatisticalState
          (framework.ensembleTimeLabelAt time) first second) (Set.Ici 0) time) ∧
    framework.toNonselectivePurityData.kernelAt 0 =
      framework.statisticalDensityKernelValue framework.initialStatisticalState ∧
    framework.toNonselectivePurityData.kernelAt framework.ensembleObservationDurationValue =
      framework.statisticalDensityKernelValue framework.evolvedStatisticalState

/-- Mixedness of the actual evolved state; no particular ensemble decomposition is actualized. -/
def localizationTransformsPureStateToMixture
    (framework : LocalizationFramework T) (mechanism : T.LocalizationProcess)
    (original reduced : T.StatisticalState) : Prop :=
  mechanism = framework.elementaryLocalization ∧
    framework.toNonselectivePurityData.kernelAt 0 = framework.statisticalDensityKernelValue original ∧
    framework.toNonselectivePurityData.kernelAt framework.ensembleObservationDurationValue =
      framework.statisticalDensityKernelValue reduced ∧
    framework.toNonselectivePurityData.EquationThreeOneAt ∧
    framework.pureStatisticalState original ∧ framework.statisticalMixture reduced

def MacroscopicMasterEquationSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.modifiedEvolutionEquation
      framework.masterEquation framework.grwDynamics
        framework.macroscopicRegime ∧
    framework.hasHamiltonianPart
      framework.masterEquation framework.selectedHamiltonian ∧
    framework.hasLocalizationPart
      framework.masterEquation framework.elementaryLocalization ∧
    framework.localizationOccursAtRandomTimes
      framework.elementaryLocalization framework.macroscopicRate
        framework.macroscopicRegime ∧
    framework.localizationHasAccuracy
      framework.elementaryLocalization framework.localizationAccuracy ∧
    framework.localizationMapTracePreserving
      framework.elementaryLocalization ∧
    framework.LocalizationMasterFormulaPackageAt ∧
    framework.NonselectivePuritySetupAt

/--
The setup for the postulated master equation retains the original p. 473
Gaussian map and coordinate master-equation formulas rather than only a named
modified-evolution predicate.
-/
theorem master_equation_setup_retains_printed_localization_formulas
    (framework : LocalizationFramework T)
    (setup : framework.MacroscopicMasterEquationSetup) :
    framework.LocalizationMasterFormulaPackageAt := by
  rcases setup with
    ⟨_modified, _hamiltonian, _localization, _random, _accuracy,
      _tracePreserving, formulas, _puritySetup⟩
  exact formulas

theorem master_equation_setup_retains_actual_purity_evolution
    (framework : LocalizationFramework T)
    (setup : framework.MacroscopicMasterEquationSetup) :
    framework.NonselectivePuritySetupAt ∧
      framework.toNonselectivePurityData.EquationThreeOneAt := by
  have formulas := framework.master_equation_setup_retains_printed_localization_formulas setup
  rcases setup with ⟨_modified, _hamiltonian, _localization, _random, _accuracy,
    _tracePreserving, _formulas, puritySetup⟩
  refine ⟨puritySetup, ?_⟩
  intro time nonnegative first second
  have derivative := puritySetup.2.2.1 time nonnegative first second
  rw [formulas.2.2.1.2 framework.initialStatisticalState (framework.ensembleTimeLabelAt time)
    first second] at derivative
  rw [formulas.2.1.2 framework.initialStatisticalState (framework.ensembleTimeLabelAt time)
    first second] at derivative
  simpa [toNonselectivePurityData, NonselectivePurityData.localizedKernelAt,
    CoordinateKernel.gaussianDamping] using derivative

section SelectiveLocalization

open MeasureTheory

/-- Journal p.473, (2.7): the same Gaussian sandwich restricted to the result region. -/
noncomputable def equationTwoSevenSelectiveLocalizationKernelValueAt
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time)
    (region : Set Real) : CoordinateKernel :=
  fun first second =>
    MeasureTheory.integral (MeasureTheory.volume.restrict region)
      (framework.equationTwoNineLocalizationIntegrandValueAt state time first second)

theorem static_and_trajectory_selection_use_the_same_gaussian_operation
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time) (region : Set Real) :
    framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time region =
      CoordinateKernel.selectiveLocalization (framework.statisticalKernelValueAt state time)
        (framework.localizationAccuracyValue framework.localizationAccuracy) region := rfl

/-- Journal p.473, (2.8): the trace weight of that actual selective operation. -/
noncomputable def equationTwoEightLocalizationProbabilityValueAt
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time) (region : Set Real) : Real :=
  (framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time region).weightValue

noncomputable def conditionedLocalizationKernelValueAt
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time) (region : Set Real) : CoordinateKernel :=
  (framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time region).conditioned

theorem forgetting_the_localization_result_recovers_the_nonselective_kernel
    (framework : LocalizationFramework T)
    (formula : framework.EquationTwoNineNonselectiveLocalizationFormulaAt)
    (state : T.StatisticalState) (time : T.Time) :
    framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time Set.univ =
      framework.localizedStatisticalKernelValueAt framework.elementaryLocalization state time := by
  funext first second
  simpa [equationTwoSevenSelectiveLocalizationKernelValueAt,
    equationTwoNineLocalizationIntegralValueAt] using (formula.2 state time first second).2.symm

theorem complementary_localization_results_reconstruct_the_nonselective_kernel
    (framework : LocalizationFramework T)
    (formula : framework.EquationTwoNineNonselectiveLocalizationFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (region : Set Real) (measurable : MeasurableSet region)
    (first second : Real) :
    framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time region first second +
      framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time regionᶜ first second =
        framework.localizedStatisticalKernelValueAt framework.elementaryLocalization
          state time first second := by
  rw [(formula.2 state time first second).2]
  exact MeasureTheory.integral_add_compl measurable (formula.2 state time first second).1

theorem the_coordinate_localization_map_preserves_unit_trace
    (framework : LocalizationFramework T)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (normalized : CoordinateKernel.UnitTraceAt (framework.statisticalKernelValueAt state time)) :
    CoordinateKernel.UnitTraceAt
      (framework.localizedStatisticalKernelValueAt framework.elementaryLocalization state time) := by
  have diagonal :
      (fun position => framework.localizedStatisticalKernelValueAt
        framework.elementaryLocalization state time position position) =
      (fun position => framework.statisticalKernelValueAt state time position position) := by
    funext position
    exact framework.coordinate_localization_preserves_the_diagonal damping state time position
  simpa only [CoordinateKernel.UnitTraceAt, CoordinateKernel.traceValue, diagonal] using normalized

theorem the_full_result_region_has_unit_weight_and_needs_no_renormalization
    (framework : LocalizationFramework T)
    (formula : framework.EquationTwoNineNonselectiveLocalizationFormulaAt)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (normalized : CoordinateKernel.UnitTraceAt (framework.statisticalKernelValueAt state time)) :
    framework.equationTwoEightLocalizationProbabilityValueAt state time Set.univ = 1 ∧
      (framework.equationTwoSevenSelectiveLocalizationKernelValueAt
        state time Set.univ).UnitTraceAt ∧
      framework.conditionedLocalizationKernelValueAt state time Set.univ =
        framework.localizedStatisticalKernelValueAt framework.elementaryLocalization state time := by
  have full := framework.forgetting_the_localization_result_recovers_the_nonselective_kernel
    formula state time
  have unit := framework.the_coordinate_localization_map_preserves_unit_trace
    damping state time normalized
  have selectedUnit :
      (framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time Set.univ).UnitTraceAt := by
    rw [full]
    exact unit
  have probability :
      framework.equationTwoEightLocalizationProbabilityValueAt state time Set.univ = 1 := by
    change (CoordinateKernel.traceValue _).re = 1
    rw [selectedUnit.2]
    rfl
  refine ⟨probability, selectedUnit, ?_⟩
  funext first second
  change _ / (framework.equationTwoEightLocalizationProbabilityValueAt
    state time Set.univ : Complex) = _
  rw [probability]
  simpa using congrFun (congrFun full first) second

theorem complementary_event_trace_weights_sum_to_one
    (framework : LocalizationFramework T)
    (formula : framework.EquationTwoNineNonselectiveLocalizationFormulaAt)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (region : Set Real) (measurable : MeasurableSet region)
    (normalized : CoordinateKernel.UnitTraceAt (framework.statisticalKernelValueAt state time))
    (firstRegular : (framework.equationTwoSevenSelectiveLocalizationKernelValueAt
      state time region).RealTraceAt)
    (secondRegular : (framework.equationTwoSevenSelectiveLocalizationKernelValueAt
      state time regionᶜ).RealTraceAt) :
    framework.equationTwoEightLocalizationProbabilityValueAt state time region +
      framework.equationTwoEightLocalizationProbabilityValueAt state time regionᶜ = 1 := by
  have partition := framework.complementary_localization_results_reconstruct_the_nonselective_kernel
    formula state time region measurable
  have traceSum :
      CoordinateKernel.traceValue
        (framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time region) +
      CoordinateKernel.traceValue
        (framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time regionᶜ) =
      CoordinateKernel.traceValue
        (framework.localizedStatisticalKernelValueAt framework.elementaryLocalization state time) := by
    unfold CoordinateKernel.traceValue
    rw [← MeasureTheory.integral_add firstRegular.1 secondRegular.1]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with position
    exact partition position position
  have unit := framework.the_coordinate_localization_map_preserves_unit_trace
    damping state time normalized
  rw [unit.2] at traceSum
  exact congrArg Complex.re traceSum

theorem positive_selective_weight_gives_a_unit_trace_conditional_kernel
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time) (region : Set Real)
    (regular : (framework.equationTwoSevenSelectiveLocalizationKernelValueAt
      state time region).RealTraceAt)
    (positive : 0 < framework.equationTwoEightLocalizationProbabilityValueAt state time region) :
    (framework.conditionedLocalizationKernelValueAt state time region).UnitTraceAt :=
  CoordinateKernel.positive_real_trace_normalizes_conditioning _ regular positive

theorem positive_complementary_conditionals_recover_the_nonselective_kernel
    (framework : LocalizationFramework T)
    (formula : framework.EquationTwoNineNonselectiveLocalizationFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (region : Set Real) (measurable : MeasurableSet region)
    (firstPositive : 0 < framework.equationTwoEightLocalizationProbabilityValueAt state time region)
    (secondPositive : 0 < framework.equationTwoEightLocalizationProbabilityValueAt state time regionᶜ)
    (first second : Real) :
    (framework.equationTwoEightLocalizationProbabilityValueAt state time region : Complex) *
        framework.conditionedLocalizationKernelValueAt state time region first second +
      (framework.equationTwoEightLocalizationProbabilityValueAt state time regionᶜ : Complex) *
        framework.conditionedLocalizationKernelValueAt state time regionᶜ first second =
      framework.localizedStatisticalKernelValueAt framework.elementaryLocalization
        state time first second := by
  dsimp only [equationTwoEightLocalizationProbabilityValueAt,
    conditionedLocalizationKernelValueAt] at firstPositive secondPositive ⊢
  rw [CoordinateKernel.positive_weight_recovers_the_weighted_subensemble _ firstPositive,
    CoordinateKernel.positive_weight_recovers_the_weighted_subensemble _ secondPositive]
  exact framework.complementary_localization_results_reconstruct_the_nonselective_kernel
    formula state time region measurable first second

theorem an_empty_result_region_cannot_define_a_unit_trace_conditional_state
    (framework : LocalizationFramework T)
    (state : T.StatisticalState) (time : T.Time) :
    framework.equationTwoEightLocalizationProbabilityValueAt state time ∅ = 0 ∧
      ¬(framework.conditionedLocalizationKernelValueAt state time ∅).UnitTraceAt := by
  have zero : framework.equationTwoEightLocalizationProbabilityValueAt state time ∅ = 0 := by
    simp [equationTwoEightLocalizationProbabilityValueAt, CoordinateKernel.weightValue,
      CoordinateKernel.traceValue, equationTwoSevenSelectiveLocalizationKernelValueAt]
  exact ⟨zero, CoordinateKernel.zero_weight_cannot_produce_unit_trace _ zero⟩


/--
The binary-event consequence of (2.7)-(2.10). Positivity and trace
regularity remain explicit mathematical inputs; no individual result is selected.
-/
theorem positive_complementary_results_give_normalized_trace_conditionals
    (framework : LocalizationFramework T)
    (formula : framework.EquationTwoNineNonselectiveLocalizationFormulaAt)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (region : Set Real) (measurable : MeasurableSet region)
    (normalized : CoordinateKernel.UnitTraceAt (framework.statisticalKernelValueAt state time))
    (firstRegular : (framework.equationTwoSevenSelectiveLocalizationKernelValueAt
      state time region).RealTraceAt)
    (secondRegular : (framework.equationTwoSevenSelectiveLocalizationKernelValueAt
      state time regionᶜ).RealTraceAt)
    (firstPositive : 0 < framework.equationTwoEightLocalizationProbabilityValueAt state time region)
    (secondPositive : 0 < framework.equationTwoEightLocalizationProbabilityValueAt state time regionᶜ) :
    (0 < framework.equationTwoEightLocalizationProbabilityValueAt state time region ∧
      framework.equationTwoEightLocalizationProbabilityValueAt state time region < 1) ∧
    (0 < framework.equationTwoEightLocalizationProbabilityValueAt state time regionᶜ ∧
      framework.equationTwoEightLocalizationProbabilityValueAt state time regionᶜ < 1) ∧
    (framework.conditionedLocalizationKernelValueAt state time region).UnitTraceAt ∧
    (framework.conditionedLocalizationKernelValueAt state time regionᶜ).UnitTraceAt ∧
    ∀ first second,
      (framework.equationTwoEightLocalizationProbabilityValueAt state time region : Complex) *
          framework.conditionedLocalizationKernelValueAt state time region first second +
        (framework.equationTwoEightLocalizationProbabilityValueAt state time regionᶜ : Complex) *
          framework.conditionedLocalizationKernelValueAt state time regionᶜ first second =
        framework.localizedStatisticalKernelValueAt framework.elementaryLocalization
          state time first second := by
  have total := framework.complementary_event_trace_weights_sum_to_one
    formula damping state time region measurable normalized firstRegular secondRegular
  refine ⟨⟨firstPositive, by linarith⟩, ⟨secondPositive, by linarith⟩, ?_, ?_, ?_⟩
  · exact framework.positive_selective_weight_gives_a_unit_trace_conditional_kernel
      state time region firstRegular firstPositive
  · exact framework.positive_selective_weight_gives_a_unit_trace_conditional_kernel
      state time regionᶜ secondRegular secondPositive
  · exact framework.positive_complementary_conditionals_recover_the_nonselective_kernel
      formula state time region measurable firstPositive secondPositive

/-- The existing master-equation setup supplies the actual selective partition law. -/
theorem master_equation_setup_supplies_the_selective_partition
    (framework : LocalizationFramework T)
    (setup : framework.MacroscopicMasterEquationSetup)
    (state : T.StatisticalState) (time : T.Time)
    (region : Set Real) (measurable : MeasurableSet region)
    (first second : Real) :
    framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time region first second +
      framework.equationTwoSevenSelectiveLocalizationKernelValueAt state time regionᶜ first second =
      framework.localizedStatisticalKernelValueAt framework.elementaryLocalization
        state time first second := by
  have formulas := framework.master_equation_setup_retains_printed_localization_formulas setup
  exact framework.complementary_localization_results_reconstruct_the_nonselective_kernel
    formulas.1 state time region measurable first second



end SelectiveLocalization


def EnsembleSemigroupCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.MacroscopicMasterEquationSetup →
    framework.masterEquationTracePreserving framework.masterEquation ∧
      framework.masterEquationFormsForwardSemigroup
        framework.masterEquation ∧
      framework.ensembleEvolutionForwardDeterministic
          framework.masterEquation framework.macroscopicRegime ∧
        framework.ensembleDynamics.TotalDeterministicEvolution

def MacroscopicMasterEquationCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.EnsembleSemigroupCalculation ∧
    framework.toNonselectivePurityData.TraceSquareCalculationAt ∧
    framework.toNonselectivePurityData.HamiltonianTraceCyclicityAt

theorem master_calculation_derives_the_actual_purity_decrease
    (framework : LocalizationFramework T)
    (setup : framework.MacroscopicMasterEquationSetup)
    (calculation : framework.MacroscopicMasterEquationCalculation)
    (time : Real) (nonnegative : 0 ≤ time) :
    HasDerivWithinAt framework.toNonselectivePurityData.purityAt
        (-2 * framework.toNonselectivePurityData.rate *
          framework.toNonselectivePurityData.lossAt time) (Set.Ici 0) time ∧
      -2 * framework.toNonselectivePurityData.rate *
        framework.toNonselectivePurityData.lossAt time < 0 := by
  have realized := framework.master_equation_setup_retains_actual_purity_evolution setup
  exact framework.toNonselectivePurityData.equation_three_three_has_strictly_negative_purity_derivative
    realized.1.2.1 realized.2 calculation.2.1 calculation.2.2 time nonnegative

theorem random_localization_yields_trace_preserving_mixture_dynamics
    (framework : LocalizationFramework T)
    (setup : framework.MacroscopicMasterEquationSetup)
    (calculation : framework.MacroscopicMasterEquationCalculation)
    (pure : framework.pureStatisticalState framework.initialStatisticalState) :
    framework.masterEquationTracePreserving framework.masterEquation ∧
      framework.masterEquationFormsForwardSemigroup
        framework.masterEquation ∧
      framework.ensembleEvolutionForwardDeterministic
          framework.masterEquation framework.macroscopicRegime ∧
        framework.ensembleDynamics.TotalDeterministicEvolution ∧
          framework.localizationTransformsPureStateToMixture
            framework.elementaryLocalization framework.initialStatisticalState
              framework.evolvedStatisticalState ∧
          framework.statisticalMixture framework.evolvedStatisticalState := by
  have result := calculation.1 setup
  have realized := framework.master_equation_setup_retains_actual_purity_evolution setup
  have preparation : (framework.toNonselectivePurityData.kernelAt 0).PureAt := by
    rw [realized.1.2.2.2.1]
    exact pure
  have mixedKernel := framework.toNonselectivePurityData.a_pure_preparation_becomes_an_actual_mixed_kernel
    realized.1.2.1 realized.2 calculation.2.1 calculation.2.2 preparation
    framework.ensembleObservationDurationValue realized.1.1
  have mixed : framework.statisticalMixture framework.evolvedStatisticalState := by
    unfold statisticalMixture
    rw [← realized.1.2.2.2.2]
    exact mixedKernel.1
  have transition : framework.localizationTransformsPureStateToMixture
      framework.elementaryLocalization framework.initialStatisticalState framework.evolvedStatisticalState :=
    ⟨rfl, realized.1.2.2.2.1, realized.1.2.2.2.2, realized.2, pure, mixed⟩
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2, transition, mixed⟩

def IndividualStochasticSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.individualLocalizationProcessStochastic
      framework.elementaryLocalization framework.macroscopicRegime ∧
    framework.localizationOccursAtRandomTimes
      framework.elementaryLocalization framework.macroscopicRate
        framework.macroscopicRegime

def toObjectiveChanceContext
    (framework : LocalizationFramework T) :
    ObjectiveChanceContext
      Unit T.LocalizationProcess T.Rate T.Regime where
  objectiveChance := fun _ process rate regime =>
    framework.localizationOccursAtRandomTimes process rate regime ∧
      framework.individualLocalizationProcessStochastic process regime

theorem individual_stochastic_setup_realizes_objective_localization_rate
    (framework : LocalizationFramework T)
    (setup : framework.IndividualStochasticSetup) :
    framework.toObjectiveChanceContext.objectiveChance
      () framework.elementaryLocalization framework.macroscopicRate
        framework.macroscopicRegime :=
  ⟨setup.2, setup.1⟩

def IndividualBranchingCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.IndividualStochasticSetup →
    framework.individualDynamics.ForwardBranchingAt
      framework.shortMacroscopicTime framework.initialIndividualState

theorem deterministic_ensemble_evolution_coexists_with_individual_branching
    (framework : LocalizationFramework T)
    (masterSetup : framework.MacroscopicMasterEquationSetup)
    (masterCalculation : framework.MacroscopicMasterEquationCalculation)
    (pure : framework.pureStatisticalState framework.initialStatisticalState)
    (individualSetup : framework.IndividualStochasticSetup)
    (branchingCalculation : framework.IndividualBranchingCalculation) :
    framework.ensembleDynamics.TotalDeterministicEvolution ∧
      framework.individualDynamics.ForwardBranchingAt
        framework.shortMacroscopicTime framework.initialIndividualState := by
  have ensemble :=
    framework.random_localization_yields_trace_preserving_mixture_dynamics
      masterSetup masterCalculation pure
  exact ⟨ensemble.2.2.2.1, branchingCalculation individualSetup⟩

/-!
## Nonselective mixture and individual realization

The paper's fixed master equation and its random individual localization
process have different logical subjects. The first maps a pure statistical
state to a statistical mixture. The second admits distinct possible final
individual states, while each concrete transition has one final state. The
mixture statement remains paper-local; the shared actualization context owns
only the second, realization-level subject.
-/

/-- Paper-local ensemble statement; it contains no individual outcome. -/
def ProducesMixedStatisticalState
    (framework : LocalizationFramework T)
    (original reduced : T.StatisticalState)
    (mechanism : T.LocalizationProcess) : Prop :=
  framework.pureStatisticalState original ∧
    framework.localizationTransformsPureStateToMixture
      mechanism original reduced ∧
      framework.statisticalMixture reduced

/-- Exact individual-realization semantics for the stochastic process. -/
def toLocalizationActualizationContext
    (framework : LocalizationFramework T) :
    OutcomeActualizationContext
      T.StatisticalState T.IndividualState T.LocalizationProcess
        T.IndividualState T.Regime where
  possibleOutcome := fun state outcome regime =>
    state = framework.initialStatisticalState ∧
      regime = framework.macroscopicRegime ∧
        framework.individualEvolves
          framework.shortMacroscopicTime framework.initialIndividualState
            outcome
  realizesMechanism := fun realization state mechanism regime =>
    state = framework.initialStatisticalState ∧
      mechanism = framework.elementaryLocalization ∧
        regime = framework.macroscopicRegime ∧
          framework.individualEvolves
            framework.shortMacroscopicTime framework.initialIndividualState
              realization
  actualOutcomeIn := fun realization outcome _ => outcome = realization

theorem master_equation_route_realizes_mixed_state_production
    (framework : LocalizationFramework T)
    (setup : framework.MacroscopicMasterEquationSetup)
    (calculation : framework.MacroscopicMasterEquationCalculation)
    (pure : framework.pureStatisticalState framework.initialStatisticalState) :
    framework.ProducesMixedStatisticalState
      framework.initialStatisticalState framework.evolvedStatisticalState
        framework.elementaryLocalization := by
  have result :=
    framework.random_localization_yields_trace_preserving_mixture_dynamics
      setup calculation pure
  exact ⟨pure, result.2.2.2.2.1, result.2.2.2.2.2⟩

theorem individual_localization_realizes_distinct_possible_outcomes
    (framework : LocalizationFramework T)
    (setup : framework.IndividualStochasticSetup)
    (calculation : framework.IndividualBranchingCalculation) :
    ∃ first second,
      first ≠ second ∧
        framework.toLocalizationActualizationContext.MultiplePossibleOutcomesAt
          framework.initialStatisticalState framework.macroscopicRegime ∧
        framework.toLocalizationActualizationContext.SelectsUniquePossibleOutcomeIn
          framework.initialStatisticalState framework.elementaryLocalization
            first framework.macroscopicRegime ∧
        framework.toLocalizationActualizationContext.SelectsUniquePossibleOutcomeIn
          framework.initialStatisticalState framework.elementaryLocalization
            second framework.macroscopicRegime := by
  obtain ⟨first, second, firstEvolution, secondEvolution, distinct⟩ :=
    calculation setup
  have firstPossible :
      framework.toLocalizationActualizationContext.possibleOutcome
        framework.initialStatisticalState first framework.macroscopicRegime :=
    ⟨rfl, rfl, firstEvolution⟩
  have secondPossible :
      framework.toLocalizationActualizationContext.possibleOutcome
        framework.initialStatisticalState second framework.macroscopicRegime :=
    ⟨rfl, rfl, secondEvolution⟩
  have multiple :
      framework.toLocalizationActualizationContext.MultiplePossibleOutcomesAt
        framework.initialStatisticalState framework.macroscopicRegime :=
    ⟨first, second, firstPossible, secondPossible, distinct⟩
  have firstSelected :
      framework.toLocalizationActualizationContext.SelectsUniquePossibleOutcomeIn
        framework.initialStatisticalState framework.elementaryLocalization
          first framework.macroscopicRegime := by
    refine
      ⟨⟨rfl, rfl, rfl, firstEvolution⟩,
        first, firstPossible, rfl, ?_⟩
    intro candidate actual
    exact actual
  have secondSelected :
      framework.toLocalizationActualizationContext.SelectsUniquePossibleOutcomeIn
        framework.initialStatisticalState framework.elementaryLocalization
          second framework.macroscopicRegime := by
    refine
      ⟨⟨rfl, rfl, rfl, secondEvolution⟩,
        second, secondPossible, rfl, ?_⟩
    intro candidate actual
    exact actual
  exact
    ⟨first, second, distinct, multiple, firstSelected, secondSelected⟩

theorem nonselective_mixture_and_individual_actualization_remain_distinct
    (framework : LocalizationFramework T)
    (masterSetup : framework.MacroscopicMasterEquationSetup)
    (masterCalculation : framework.MacroscopicMasterEquationCalculation)
    (pure : framework.pureStatisticalState framework.initialStatisticalState)
    (individualSetup : framework.IndividualStochasticSetup)
    (branchingCalculation : framework.IndividualBranchingCalculation) :
    framework.ProducesMixedStatisticalState
        framework.initialStatisticalState framework.evolvedStatisticalState
          framework.elementaryLocalization ∧
      ∃ first second,
        first ≠ second ∧
          framework.toLocalizationActualizationContext.MultiplePossibleOutcomesAt
            framework.initialStatisticalState framework.macroscopicRegime ∧
          framework.toLocalizationActualizationContext.SelectsUniquePossibleOutcomeIn
            framework.initialStatisticalState framework.elementaryLocalization
              first framework.macroscopicRegime ∧
          framework.toLocalizationActualizationContext.SelectsUniquePossibleOutcomeIn
            framework.initialStatisticalState framework.elementaryLocalization
              second framework.macroscopicRegime :=
  ⟨framework.master_equation_route_realizes_mixed_state_production
      masterSetup masterCalculation pure,
    framework.individual_localization_realizes_distinct_possible_outcomes
      individualSetup branchingCalculation⟩

def ObjectiveChanceAndEnsembleResult
    (framework : LocalizationFramework T) : Prop :=
  framework.toObjectiveChanceContext.objectiveChance
      () framework.elementaryLocalization framework.macroscopicRate
        framework.macroscopicRegime ∧
    framework.ensembleDynamics.TotalDeterministicEvolution

theorem objective_localization_chance_coexists_with_deterministic_ensemble_evolution
    (framework : LocalizationFramework T)
    (masterSetup : framework.MacroscopicMasterEquationSetup)
    (masterCalculation : framework.MacroscopicMasterEquationCalculation)
    (pure : framework.pureStatisticalState framework.initialStatisticalState)
    (individualSetup : framework.IndividualStochasticSetup)
    (branchingCalculation : framework.IndividualBranchingCalculation) :
    framework.ObjectiveChanceAndEnsembleResult := by
  have coexistence :=
    framework.deterministic_ensemble_evolution_coexists_with_individual_branching
      masterSetup masterCalculation pure individualSetup
        branchingCalculation
  exact
    ⟨framework.individual_stochastic_setup_realizes_objective_localization_rate
      individualSetup, coexistence.1⟩

def FreeMacroscopicSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.MacroscopicMasterEquationSetup ∧
    framework.freeMacroscopicParticle
      framework.macroscopicObject framework.freeParticleRegime ∧
    framework.accuracyCorrespondsToDistance
      framework.localizationAccuracy framework.localizationDistance

def FreeMacroscopicCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.FreeMacroscopicSetup →
    framework.coherenceExponentiallySuppressedBy
      framework.evolvedStatisticalState framework.macroscopicRate
        framework.localizationAccuracy framework.freeParticleRegime ∧
    framework.farSeparatedSuperpositionSuppressed
      framework.evolvedStatisticalState framework.localizationDistance
        framework.freeParticleRegime ∧
    framework.positionMeanFollowsClassicalMotion
      framework.evolvedStatisticalState framework.freeParticleRegime ∧
    framework.momentumMeanConserved
      framework.evolvedStatisticalState framework.freeParticleRegime ∧
    framework.spreadDifferenceNegligibleUntil
      framework.evolvedStatisticalState framework.shortMacroscopicTime
        framework.freeParticleRegime

theorem free_particle_solution_suppresses_far_coherence_and_tracks_classical_means
    (framework : LocalizationFramework T)
    (setup : framework.FreeMacroscopicSetup)
    (calculation : framework.FreeMacroscopicCalculation) :
    framework.coherenceExponentiallySuppressedBy
        framework.evolvedStatisticalState framework.macroscopicRate
          framework.localizationAccuracy framework.freeParticleRegime ∧
      framework.farSeparatedSuperpositionSuppressed
        framework.evolvedStatisticalState framework.localizationDistance
          framework.freeParticleRegime ∧
      framework.positionMeanFollowsClassicalMotion
        framework.evolvedStatisticalState framework.freeParticleRegime ∧
      framework.momentumMeanConserved
        framework.evolvedStatisticalState framework.freeParticleRegime ∧
      framework.spreadDifferenceNegligibleUntil
        framework.evolvedStatisticalState framework.shortMacroscopicTime
          framework.freeParticleRegime :=
  calculation setup


def toSelectiveTrajectoryData (framework : LocalizationFramework T) : SelectiveTrajectoryData where
  accuracy := framework.localizationAccuracyValue framework.localizationAccuracy
  rate := framework.localizationRateValue framework.macroscopicRate
  hbar := framework.reducedPlanckConstantValue
  kernelAt := framework.trajectoryKernelValueAt framework.macroscopicObject framework.freeParticleRegime
  hamiltonianCommutatorAt := framework.trajectoryHamiltonianCommutatorValueAt
    framework.selectedHamiltonian framework.macroscopicObject framework.freeParticleRegime
  lowerEndpointAt := framework.trajectoryLowerEndpointValueAt
    framework.macroscopicObject framework.freeParticleRegime
  upperEndpointAt := framework.trajectoryUpperEndpointValueAt
    framework.macroscopicObject framework.freeParticleRegime
  maximumWidth := framework.trajectoryMaximumWidthValueAt
    framework.macroscopicObject framework.freeParticleRegime
  observationTime := framework.trajectoryDurationValueAt framework.shortMacroscopicTime
  resolutionMargin := framework.trajectoryResolutionMarginValueAt
    framework.macroscopicObject framework.freeParticleRegime
  minimumExpectedTestCount := framework.trajectoryMinimumExpectedTestCountValueAt
    framework.macroscopicObject framework.freeParticleRegime

def toTimedLocalizationData (framework : LocalizationFramework T) : TimedLocalizationData where
  accuracy := framework.localizationAccuracyValue framework.localizationAccuracy
  rate := framework.localizationRateValue framework.macroscopicRate
  initialKernel := framework.toSelectiveTrajectoryData.kernelAt 0
  dynamics := framework.trajectoryHamiltonianDynamicsAt
    framework.selectedHamiltonian framework.macroscopicObject framework.freeParticleRegime

/-- The selected macroscopic tube event, not an independently assigned probability. -/
noncomputable def trajectorySurvivalProbabilityValueAt
    (framework : LocalizationFramework T) (time : Real) : Real :=
  framework.toTimedLocalizationData.survivalProbability time
    framework.toSelectiveTrajectoryData.regionAt

/-- Reconstructed history mathematics for (2.7)-(2.9), (3.1), and (5.1).
The ensemble representation and operator-domain inputs do not assume the
trace/event-probability identity that is subsequently deduced by Fubini. -/
def TrajectoryHistoryCalculation (framework : LocalizationFramework T) : Prop :=
  framework.toTimedLocalizationData.dynamics.SchrodingerFlowAt framework.reducedPlanckConstantValue ∧
    framework.toTimedLocalizationData.JumpDomainAt ∧
    framework.toTimedLocalizationData.ProjectiveLawCalculationAt ∧
    ∀ time, 0 ≤ time →
      framework.toTimedLocalizationData.NormalizationCalculationAt time ∧
      framework.toTimedLocalizationData.RegularityCalculationAt time ∧
      framework.toTimedLocalizationData.CountCalculationAt time ∧
      framework.toTimedLocalizationData.TraceInterchangeAt time framework.toSelectiveTrajectoryData.regionAt ∧
      framework.toSelectiveTrajectoryData.kernelAt time =
        framework.toTimedLocalizationData.selectedEnsemble time framework.toSelectiveTrajectoryData.regionAt ∧
      framework.toTimedLocalizationData.dynamics.KernelDomainAt
        (framework.toSelectiveTrajectoryData.kernelAt time) ∧
      framework.toSelectiveTrajectoryData.hamiltonianCommutatorAt time =
        framework.toTimedLocalizationData.dynamics.commutator (framework.toSelectiveTrajectoryData.kernelAt time)

def TrajectoryProbabilityDefinedAt (framework : LocalizationFramework T) : Prop :=
  framework.toTimedLocalizationData.dynamics.SchrodingerFlowAt framework.reducedPlanckConstantValue ∧
    framework.toTimedLocalizationData.JumpDomainAt ∧
    framework.toTimedLocalizationData.ProjectiveLawCalculationAt ∧
    ∀ time, 0 ≤ time →
      IsProbabilityMeasure (framework.toTimedLocalizationData.law time) ∧
      (∀ᵐ history ∂framework.toTimedLocalizationData.law time,
        (framework.toTimedLocalizationData.conditionalBranch time history).StatisticalAt) ∧
      framework.toTimedLocalizationData.expectedCount time = framework.toSelectiveTrajectoryData.rate * time ∧
      framework.toSelectiveTrajectoryData.kernelAt time =
        framework.toTimedLocalizationData.selectedEnsemble time framework.toSelectiveTrajectoryData.regionAt ∧
      framework.toTimedLocalizationData.dynamics.KernelDomainAt
        (framework.toSelectiveTrajectoryData.kernelAt time) ∧
      framework.toSelectiveTrajectoryData.hamiltonianCommutatorAt time =
        framework.toTimedLocalizationData.dynamics.commutator (framework.toSelectiveTrajectoryData.kernelAt time)

theorem trajectory_history_calculation_defines_actual_probabilities
    (framework : LocalizationFramework T)
    (calculation : framework.TrajectoryHistoryCalculation) : framework.TrajectoryProbabilityDefinedAt := by
  rcases calculation with ⟨dynamics, jumps, projective, atTime⟩
  refine ⟨dynamics, jumps, projective, ?_⟩
  intro time nonnegative
  rcases atTime time nonnegative with ⟨normalization, regularity, counts, _interchange, representation, domain, commutator⟩
  exact ⟨framework.toTimedLocalizationData.the_history_normalization_integral_gives_a_probability_law
      time normalization,
    framework.toTimedLocalizationData.regular_history_branches_are_actual_statistical_states time regularity,
    counts.2.2.2.2, representation, domain, commutator⟩

theorem the_actual_trajectory_event_probability_is_the_selected_trace
    (framework : LocalizationFramework T)
    (calculation : framework.TrajectoryHistoryCalculation)
    (time : Real) (nonnegative : 0 ≤ time) :
    framework.trajectorySurvivalProbabilityValueAt time = framework.toSelectiveTrajectoryData.massAt time := by
  rcases calculation.2.2.2 time nonnegative with
    ⟨normalization, regularity, _counts, interchange, representation, _domain, _commutator⟩
  rw [SelectiveTrajectoryData.massAt, representation]
  exact (framework.toTimedLocalizationData.the_selected_trace_weight_is_the_event_probability
    time framework.toSelectiveTrajectoryData.regionAt
    (framework.toTimedLocalizationData.the_history_mathematics_supplies_the_normalized_law_domain
      time normalization regularity) interchange).symm

def TrajectorySetup (framework : LocalizationFramework T) : Prop :=
  framework.freeMacroscopicParticle framework.macroscopicObject framework.freeParticleRegime ∧
    framework.trajectoryTubeSelected framework.macroscopicObject framework.freeParticleRegime ∧
    framework.toSelectiveTrajectoryData.SetupAt ∧
    framework.toSelectiveTrajectoryData.ChosenResolutionAt

/-- Practical accuracy is not inferred from a near-one upper survival bound. -/
def PracticalTrajectoryApproximation (framework : LocalizationFramework T) : Prop :=
  framework.TrajectorySetup →
    framework.trajectoryDescriptionClassicallyAccurateUntil
      framework.macroscopicObject framework.shortMacroscopicTime framework.freeParticleRegime

/-- The qualified comparison with classical tubes remains an interpretive input. -/
def TrajectoryInterpretationCalculation (framework : LocalizationFramework T) : Prop :=
  framework.TrajectorySetup → framework.toSelectiveTrajectoryData.SurvivalResultAt →
    ¬framework.arbitrarilyLongTrajectoryAgreementEstablished
      framework.macroscopicObject framework.freeParticleRegime

def TrajectoryCalculation (framework : LocalizationFramework T) : Prop :=
  framework.toSelectiveTrajectoryData.TraceCalculationAt ∧
    framework.toSelectiveTrajectoryData.GaussianWindowCalculationAt ∧
    framework.PracticalTrajectoryApproximation ∧
    framework.TrajectoryHistoryCalculation ∧
    framework.TrajectoryInterpretationCalculation

def TrajectoryResultAt (framework : LocalizationFramework T) : Prop :=
  (framework.toSelectiveTrajectoryData.SurvivalResultAt ∧
    ∀ time, 0 ≤ time →
      framework.trajectorySurvivalProbabilityValueAt time =
          framework.toSelectiveTrajectoryData.massAt time) ∧
    framework.TrajectoryProbabilityDefinedAt ∧
    framework.trajectoryDescriptionClassicallyAccurateUntil
      framework.macroscopicObject framework.shortMacroscopicTime framework.freeParticleRegime ∧
    ¬framework.arbitrarilyLongTrajectoryAgreementEstablished
      framework.macroscopicObject framework.freeParticleRegime

theorem selective_evolution_defines_scoped_macroscopic_trajectories
    (framework : LocalizationFramework T)
    (setup : framework.TrajectorySetup)
    (calculation : framework.TrajectoryCalculation) :
    framework.TrajectoryResultAt := by
  have survival := framework.toSelectiveTrajectoryData.the_finite_width_selected_ensemble_has_vanishing_survival
    setup.2.2.1 calculation.1 calculation.2.1
  have histories := calculation.2.2.2.1
  exact ⟨⟨survival, framework.the_actual_trajectory_event_probability_is_the_selected_trace histories⟩,
    framework.trajectory_history_calculation_defines_actual_probabilities histories,
    calculation.2.2.1 setup, calculation.2.2.2.2 setup survival⟩

theorem the_trajectory_probability_inherits_the_computed_survival_bound
    (framework : LocalizationFramework T)
    (setup : framework.TrajectorySetup)
    (calculation : framework.TrajectoryCalculation)
    (time : Real) (nonnegative : 0 ≤ time) :
    0 ≤ framework.trajectorySurvivalProbabilityValueAt time ∧
      framework.trajectorySurvivalProbabilityValueAt time ≤
        Real.exp (-framework.toSelectiveTrajectoryData.rate *
          framework.toSelectiveTrajectoryData.leakFraction * time) := by
  have result := framework.selective_evolution_defines_scoped_macroscopic_trajectories setup calculation
  rw [result.1.2 time nonnegative]
  exact result.1.1.2.2.2.1 time nonnegative

theorem the_actual_trajectory_probability_is_between_the_no_jump_and_leakage_bounds
    (framework : LocalizationFramework T) (setup : framework.TrajectorySetup)
    (calculation : framework.TrajectoryCalculation) (time : Real) (nonnegative : 0 ≤ time) :
    Real.exp (-framework.toSelectiveTrajectoryData.rate * time) ≤
        framework.trajectorySurvivalProbabilityValueAt time ∧
      framework.trajectorySurvivalProbabilityValueAt time ≤
        Real.exp (-framework.toSelectiveTrajectoryData.rate * framework.toSelectiveTrajectoryData.leakFraction * time) := by
  have histories := calculation.2.2.2.1.2.2.2 time nonnegative
  exact ⟨framework.toTimedLocalizationData.no_jump_histories_give_a_lower_survival_bound
      time framework.toSelectiveTrajectoryData.regionAt histories.1 histories.2.2.1,
    (framework.the_trajectory_probability_inherits_the_computed_survival_bound
      setup calculation time nonnegative).2⟩

theorem the_resolution_margin_bounds_the_mean_not_every_realized_count
    (framework : LocalizationFramework T) (setup : framework.TrajectorySetup)
    (calculation : framework.TrajectoryCalculation) :
    framework.toSelectiveTrajectoryData.minimumExpectedTestCount ≤
        framework.toTimedLocalizationData.expectedCount framework.toSelectiveTrajectoryData.observationTime ∧
      ¬∀ᵐ history ∂framework.toTimedLocalizationData.law framework.toSelectiveTrajectoryData.observationTime,
        0 < history.count := by
  have nonnegative := le_of_lt setup.2.2.2.1
  have counts := (calculation.2.2.2.1.2.2.2 _ nonnegative).2.2.1
  refine ⟨?_, framework.toTimedLocalizationData.positive_rate_does_not_mean_every_history_contains_a_jump
    _ counts⟩
  rw [counts.2.2.2.2]
  exact setup.2.2.2.2.2.2.1

def UniversalConstituentSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.MacroscopicMasterEquationSetup ∧
    framework.constituentOf
      framework.selectedConstituent framework.compositeSystem ∧
    framework.everyConstituentSubjectToLocalization
      framework.compositeSystem framework.elementaryLocalization
        framework.microscopicRate framework.microscopicRegime ∧
    framework.constituentRatesAddForComposite
      framework.compositeSystem framework.microscopicRate
        framework.macroscopicRate

def MacroscopicBranchPairSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.firstPointerBranch ≠ framework.secondPointerBranch ∧
    framework.statisticalStateContainsBranch
      framework.evolvedStatisticalState framework.firstPointerBranch
        framework.macroscopicRegime ∧
    framework.statisticalStateContainsBranch
      framework.evolvedStatisticalState framework.secondPointerBranch
        framework.macroscopicRegime ∧
    framework.pointerBranchPositionsDifferMacroscopically
      framework.firstPointerBranch framework.secondPointerBranch
        framework.localizationDistance ∧
    framework.macroscopicConstituentsDifferBetweenBranches
      framework.measuringApparatusSystem framework.firstPointerBranch
        framework.secondPointerBranch ∧
    framework.oneConstituentLocalizationDestroysBranchCoherence
      framework.elementaryLocalization framework.firstPointerBranch
        framework.secondPointerBranch

def CompositeAmplificationCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.UniversalConstituentSetup →
    framework.MacroscopicBranchPairSetup →
      framework.centerOfMassEquationHasSameForm
        framework.compositeSystem framework.masterEquation
          framework.macroscopicRate framework.macroscopicRegime ∧
      framework.centerOfMassDynamicsDerivedFromConstituents
        framework.compositeSystem framework.macroscopicRegime ∧
      framework.branchDecorrelationOccursAtAmplifiedRate
        framework.firstPointerBranch framework.secondPointerBranch
          framework.macroscopicRate

theorem constituent_localizations_amplify_and_induce_center_of_mass_dynamics
    (framework : LocalizationFramework T)
    (constituentSetup : framework.UniversalConstituentSetup)
    (branchSetup : framework.MacroscopicBranchPairSetup)
    (calculation : framework.CompositeAmplificationCalculation) :
    framework.centerOfMassEquationHasSameForm
        framework.compositeSystem framework.masterEquation
          framework.macroscopicRate framework.macroscopicRegime ∧
      framework.centerOfMassDynamicsDerivedFromConstituents
        framework.compositeSystem framework.macroscopicRegime ∧
      framework.branchDecorrelationOccursAtAmplifiedRate
        framework.firstPointerBranch framework.secondPointerBranch
          framework.macroscopicRate :=
  calculation constituentSetup branchSetup

def RigidBodySetup
    (framework : LocalizationFramework T) : Prop :=
  framework.UniversalConstituentSetup ∧
    framework.rigidInternalCoordinatesNarrowerThanLocalization
      framework.compositeSystem framework.localizationDistance
        framework.rigidBodyRegime

def RigidBodyCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.RigidBodySetup →
    framework.internalAndCenterOfMassMotionsDecouple
      framework.compositeSystem framework.rigidBodyRegime ∧
    framework.internalStructureUnaffected
      framework.compositeSystem framework.rigidBodyRegime ∧
    framework.centerOfMassEquationHasSameForm
      framework.compositeSystem framework.masterEquation
        framework.macroscopicRate framework.rigidBodyRegime

theorem rigid_body_approximation_localizes_center_of_mass_without_internal_damage
    (framework : LocalizationFramework T)
    (setup : framework.RigidBodySetup)
    (calculation : framework.RigidBodyCalculation) :
    framework.internalAndCenterOfMassMotionsDecouple
        framework.compositeSystem framework.rigidBodyRegime ∧
      framework.internalStructureUnaffected
        framework.compositeSystem framework.rigidBodyRegime ∧
      framework.centerOfMassEquationHasSameForm
        framework.compositeSystem framework.masterEquation
          framework.macroscopicRate framework.rigidBodyRegime :=
  calculation setup

def ParameterCalibrationBasis
    (framework : LocalizationFramework T) : Prop :=
  framework.farSeparatedSuperpositionSuppressed
      framework.evolvedStatisticalState framework.localizationDistance
        framework.freeParticleRegime ∧
    framework.trajectoryDescriptionClassicallyAccurateUntil
      framework.macroscopicObject framework.shortMacroscopicTime
        framework.freeParticleRegime ∧
    ¬framework.arbitrarilyLongTrajectoryAgreementEstablished
      framework.macroscopicObject framework.freeParticleRegime ∧
    framework.branchDecorrelationOccursAtAmplifiedRate
      framework.firstPointerBranch framework.secondPointerBranch
        framework.macroscopicRate ∧
    framework.internalStructureUnaffected
      framework.compositeSystem framework.rigidBodyRegime

def ParameterCalibrationSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.ParameterCalibrationBasis ∧
    framework.parameterChoiceSimultaneouslyAdmissible
      framework.microscopicRate framework.localizationAccuracy ∧
    framework.accuracyCorrespondsToDistance
      framework.localizationAccuracy framework.localizationDistance

def ParameterCalibrationCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.ParameterCalibrationSetup →
    framework.microscopicLocalizationExtremelyRare
      framework.microscopicSystem framework.microscopicRate
        framework.microscopicRegime ∧
    framework.microscopicLocalizationNearlyIneffective
      framework.microscopicSystem framework.localizationDistance
        framework.microscopicRegime ∧
    framework.microscopicPredictionsAgreeWithStandard
      framework.grwDescription framework.standardQuantumDescription
        framework.microscopicRegime ∧
    framework.macroscopicSuppressionRapid
      framework.macroscopicObject framework.shortMacroscopicTime
        framework.macroscopicRegime ∧
    framework.macroscopicMotionClassicallyAccurateUntil
      framework.macroscopicObject framework.shortMacroscopicTime
        framework.macroscopicRegime

theorem one_parameter_choice_separates_microscopic_and_macroscopic_behavior
    (framework : LocalizationFramework T)
    (setup : framework.ParameterCalibrationSetup)
    (calculation : framework.ParameterCalibrationCalculation) :
    framework.microscopicPredictionsAgreeWithStandard
        framework.grwDescription framework.standardQuantumDescription
          framework.microscopicRegime ∧
      framework.macroscopicSuppressionRapid
        framework.macroscopicObject framework.shortMacroscopicTime
          framework.macroscopicRegime ∧
      framework.macroscopicMotionClassicallyAccurateUntil
        framework.macroscopicObject framework.shortMacroscopicTime
          framework.macroscopicRegime := by
  have result := calculation setup
  exact ⟨result.2.2.1, result.2.2.2.1, result.2.2.2.2⟩

/--
The paper's unification claim is stronger than merely listing one microscopic
and one macroscopic result. The same GRW dynamics is applied to microscopic
constituents and to the derived macroscopic center-of-mass dynamics, while one
parameter choice controls both consequences. The consequences remain
domain-specific: practical agreement with standard quantum mechanics in the
microscopic domain, and rapid suppression plus time-scoped classical motion in
the macroscopic domain.
-/
def toMicroscopicMacroscopicUnificationContext
    (framework : LocalizationFramework T) :
    UnificationContext
      T.DynamicsToken GRWPhysicalDomain GRWUnifiedPhenomenon T.Regime where
  appliesTo := fun candidate domain regime =>
    candidate = framework.grwDynamics ∧
      regime = framework.unifiedRegime ∧
        framework.MacroscopicMasterEquationSetup ∧
          framework.ParameterCalibrationSetup ∧
            match domain with
            | .microscopicSystems =>
                framework.everyConstituentSubjectToLocalization
                  framework.compositeSystem framework.elementaryLocalization
                    framework.microscopicRate framework.microscopicRegime
            | .macroscopicSystems =>
                framework.centerOfMassDynamicsDerivedFromConstituents
                  framework.compositeSystem framework.macroscopicRegime
  derives := fun candidate domain phenomenon regime =>
    candidate = framework.grwDynamics ∧
      phenomenon = .domainAppropriateBehavior ∧
        regime = framework.unifiedRegime ∧
          match domain with
          | .microscopicSystems =>
              framework.microscopicPredictionsAgreeWithStandard
                framework.grwDescription framework.standardQuantumDescription
                  framework.microscopicRegime
          | .macroscopicSystems =>
              framework.macroscopicSuppressionRapid
                  framework.macroscopicObject framework.shortMacroscopicTime
                    framework.macroscopicRegime ∧
                framework.macroscopicMotionClassicallyAccurateUntil
                  framework.macroscopicObject framework.shortMacroscopicTime
                    framework.macroscopicRegime

theorem one_grw_dynamics_and_parameter_choice_unify_micro_macro_behavior
    (framework : LocalizationFramework T)
    (constituentSetup : framework.UniversalConstituentSetup)
    (macroscopicDerived :
      framework.centerOfMassDynamicsDerivedFromConstituents
        framework.compositeSystem framework.macroscopicRegime)
    (parameterSetup : framework.ParameterCalibrationSetup)
    (calculation : framework.ParameterCalibrationCalculation) :
    framework.toMicroscopicMacroscopicUnificationContext
      |>.UnifiesAcrossDomains framework.grwDynamics
        .domainAppropriateBehavior framework.unifiedRegime := by
  have result :=
    framework.one_parameter_choice_separates_microscopic_and_macroscopic_behavior
      parameterSetup calculation
  apply one_scheme_deriving_two_domains_realizes_unification
    framework.toMicroscopicMacroscopicUnificationContext
      framework.grwDynamics .domainAppropriateBehavior
        framework.unifiedRegime .microscopicSystems .macroscopicSystems
  · decide
  · exact
      ⟨rfl, rfl, constituentSetup.1, parameterSetup,
        constituentSetup.2.2.1⟩
  · exact
      ⟨rfl, rfl, constituentSetup.1, parameterSetup,
        macroscopicDerived⟩
  · exact ⟨rfl, rfl, rfl, result.1⟩
  · exact ⟨rfl, rfl, rfl, result.2.1, result.2.2⟩

def MeasurementTriggerSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.measurementInteractionProducesPointerBranches
      framework.selectedIntervention framework.firstPointerBranch
        framework.secondPointerBranch ∧
    framework.pointerBranchPositionsDifferMacroscopically
      framework.firstPointerBranch framework.secondPointerBranch
        framework.localizationDistance ∧
    framework.macroscopicConstituentsDifferBetweenBranches
      framework.measuringApparatusSystem framework.firstPointerBranch
        framework.secondPointerBranch ∧
    framework.oneConstituentLocalizationDestroysBranchCoherence
      framework.elementaryLocalization framework.firstPointerBranch
        framework.secondPointerBranch ∧
    framework.branchDecorrelationOccursAtAmplifiedRate
      framework.firstPointerBranch framework.secondPointerBranch
        framework.macroscopicRate ∧
    framework.apparatusTriggeringRapid
      framework.selectedIntervention framework.measurementRegime

def MeasurementReductionCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.MeasurementTriggerSetup →
    framework.wavePacketReductionOccurs
      framework.selectedIntervention framework.selectedApparatus
        framework.measurementRegime ∧
    framework.pointerPositionDefinite
      framework.selectedPointer framework.selectedRecord
        framework.measurementRegime ∧
    framework.recordMadeDefiniteBy
      framework.grwDynamics framework.selectedRecord
        framework.measurementRegime

def RapidTriggeringBridge
    (framework : LocalizationFramework T) : Prop :=
  framework.macroscopicSuppressionRapid
      framework.macroscopicObject framework.shortMacroscopicTime
        framework.macroscopicRegime →
    framework.apparatusTriggeringRapid
      framework.selectedIntervention framework.measurementRegime

theorem amplified_localization_yields_scoped_pointer_reduction
    (framework : LocalizationFramework T)
    (setup : framework.MeasurementTriggerSetup)
    (calculation : framework.MeasurementReductionCalculation) :
    framework.wavePacketReductionOccurs
        framework.selectedIntervention framework.selectedApparatus
          framework.measurementRegime ∧
      framework.pointerPositionDefinite
        framework.selectedPointer framework.selectedRecord
          framework.measurementRegime ∧
      framework.recordMadeDefiniteBy
        framework.grwDynamics framework.selectedRecord
          framework.measurementRegime :=
  calculation setup

def ObjectiveLocalizationRealization
    (framework : LocalizationFramework T) : Prop :=
  framework.toObjectiveLocalizationContext.completeness.CompleteAt
      framework.grwDescription framework.unifiedRegime ∧
    framework.stochasticEvolution
      framework.grwDynamics framework.unifiedRegime ∧
    framework.fundamentalCollapse
      framework.grwDynamics framework.unifiedRegime ∧
    framework.spontaneouslyLocalizes
      framework.grwDynamics framework.unifiedRegime ∧
    framework.toObjectiveLocalizationContext.UniversalDynamicsAt
      framework.grwDynamics framework.unifiedRegime ∧
    framework.toObjectiveLocalizationContext.MacroscopicDefinitenessAt
      framework.grwDynamics framework.unifiedRegime ∧
    framework.toObjectiveLocalizationContext.predictions.EmpiricallyEquivalent
      framework.grwDescription framework.standardQuantumDescription
        framework.unifiedRegime framework.microscopicObservableSector ∧
    framework.physicalSystem framework.measuringApparatusSystem ∧
    framework.macroscopicRecord framework.selectedRecord

theorem paper_commitments_realize_objective_stochastic_localization
    (framework : LocalizationFramework T)
    (realization : framework.ObjectiveLocalizationRealization) :
    framework.toObjectiveLocalizationContext.ObjectiveStochasticLocalizationAt
      framework.grwDescription framework.standardQuantumDescription
        framework.grwDynamics framework.unifiedRegime
          framework.microscopicObservableSector := by
  rcases realization with
    ⟨complete, stochastic, collapse, localizes, universal, definite,
      equivalent, physicalApparatus, macroscopicRecord⟩
  have law :
      framework.toObjectiveLocalizationContext
        |>.ObjectiveStochasticLocalizationLawAt
          framework.grwDescription framework.standardQuantumDescription
            framework.grwDynamics framework.unifiedRegime
              framework.microscopicObservableSector :=
    ⟨complete, stochastic, collapse, localizes, universal, definite,
      equivalent⟩
  have scope :
      framework.toObjectiveLocalizationContext
        |>.ObjectiveStochasticLocalizationScopeInhabited :=
    ⟨⟨framework.measuringApparatusSystem, physicalApparatus⟩,
      ⟨framework.selectedRecord, macroscopicRecord⟩⟩
  exact ⟨law, scope⟩

def BranchInterferenceInterpretation
    (framework : LocalizationFramework T) : Prop :=
  framework.MacroscopicBranchPairSetup →
    framework.branchDecorrelationOccursAtAmplifiedRate
        framework.firstPointerBranch framework.secondPointerBranch
          framework.macroscopicRate →
      framework.branchInterferenceUnavailable
        framework.firstPointerBranch framework.secondPointerBranch
          framework.macroscopicRegime

def toMacroscopicCoherenceSuppressionContext
    (framework : LocalizationFramework T) :
    MacroscopicCoherenceSuppressionContext
      T.StatisticalState T.Branch T.LocalizationProcess T.Regime where
  selectedState := framework.evolvedStatisticalState
  selectedFirstBranch := framework.firstPointerBranch
  selectedSecondBranch := framework.secondPointerBranch
  selectedMechanism := framework.elementaryLocalization
  selectedRegime := framework.macroscopicRegime
  containsBranch := framework.statisticalStateContainsBranch
  macroscopicallyDistinct := fun firstBranch secondBranch regime =>
    firstBranch = framework.firstPointerBranch ∧
      secondBranch = framework.secondPointerBranch ∧
      regime = framework.macroscopicRegime ∧
      framework.pointerBranchPositionsDifferMacroscopically
        firstBranch secondBranch framework.localizationDistance ∧
      framework.macroscopicConstituentsDifferBetweenBranches
        framework.measuringApparatusSystem firstBranch secondBranch
  mechanismActsOnPair := fun mechanism state firstBranch secondBranch regime =>
    mechanism = framework.elementaryLocalization ∧
      state = framework.evolvedStatisticalState ∧
      firstBranch = framework.firstPointerBranch ∧
      secondBranch = framework.secondPointerBranch ∧
      regime = framework.macroscopicRegime ∧
      framework.oneConstituentLocalizationDestroysBranchCoherence
        mechanism firstBranch secondBranch
  interbranchCoherenceSuppressed := fun state firstBranch secondBranch regime =>
    state = framework.evolvedStatisticalState ∧
      firstBranch = framework.firstPointerBranch ∧
      secondBranch = framework.secondPointerBranch ∧
      regime = framework.macroscopicRegime ∧
      framework.branchDecorrelationOccursAtAmplifiedRate
        firstBranch secondBranch framework.macroscopicRate
  interferenceUnavailable := fun firstBranch secondBranch regime =>
    firstBranch = framework.firstPointerBranch ∧
      secondBranch = framework.secondPointerBranch ∧
      regime = framework.macroscopicRegime ∧
      framework.branchInterferenceUnavailable firstBranch secondBranch regime

def macroscopicCoherenceSuppressionModel
    (framework : LocalizationFramework T) :
    MacroscopicCoherenceSuppressionModel
      T.StatisticalState T.Branch T.LocalizationProcess T.Regime :=
  framework.toMacroscopicCoherenceSuppressionContext.calculationModel

theorem macroscopic_coherence_suppression_model_retains_paper_semantics
    (framework : LocalizationFramework T) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        framework.macroscopicCoherenceSuppressionModel :=
  rfl

/--
Grounding identifies the selected calculation with GRW's stochastic modified
dynamics and a physical macroscopic apparatus. It assumes no selected branch
pair, constituent-rate calculation, amplified decorrelation, or interference
conclusion.
-/
def CoherenceSuppressionModelGroundingSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.governs
      framework.grwDynamics framework.measuringApparatusSystem
        framework.macroscopicRegime ∧
    framework.stochasticEvolution
      framework.grwDynamics framework.macroscopicRegime ∧
    framework.spontaneouslyLocalizes
      framework.grwDynamics framework.macroscopicRegime ∧
    framework.modifiedEvolutionEquation
      framework.masterEquation framework.grwDynamics
        framework.macroscopicRegime ∧
    framework.hasLocalizationPart
      framework.masterEquation framework.elementaryLocalization ∧
    framework.physicalSystem framework.measuringApparatusSystem

def toMacroscopicCoherenceSuppressionInterpretation
    (framework : LocalizationFramework T) :
    MacroscopicCoherenceSuppressionInterpretation
      GRWSuppressionTheory GRWSuppressionWorld T.StatisticalState T.Branch
        T.LocalizationProcess T.Regime where
  theoryUsesSuppressionModel := fun theory model =>
    theory = .objectiveStochasticLocalizationTheory ∧
      model = framework.macroscopicCoherenceSuppressionModel ∧
      framework.governs
          framework.grwDynamics framework.measuringApparatusSystem
            framework.macroscopicRegime ∧
        framework.stochasticEvolution
            framework.grwDynamics framework.macroscopicRegime ∧
          framework.spontaneouslyLocalizes
              framework.grwDynamics framework.macroscopicRegime ∧
            framework.modifiedEvolutionEquation
                framework.masterEquation framework.grwDynamics
                  framework.macroscopicRegime ∧
              framework.hasLocalizationPart
                framework.masterEquation framework.elementaryLocalization
  suppressionModelRepresentsWorld := fun model world =>
    world = .selectedMacroscopicLocalizationProcess ∧
      model = framework.macroscopicCoherenceSuppressionModel ∧
      framework.physicalSystem framework.measuringApparatusSystem
  theoryClaim := fun _ model claim =>
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicCoherenceSuppressionClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicCoherenceSuppressionClaimHoldsAt model claim

theorem localization_setup_realizes_shared_macroscopic_branch_pair
    (framework : LocalizationFramework T)
    (setup : framework.MacroscopicBranchPairSetup) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicBranchPairSetupAt
        framework.macroscopicCoherenceSuppressionModel := by
  rcases setup with
    ⟨branchesDistinct, firstContained, secondContained,
      positionsDistinct, constituentsDiffer, destroysCoherence⟩
  exact
    ⟨framework
        |>.macroscopic_coherence_suppression_model_retains_paper_semantics,
      branchesDistinct, firstContained, secondContained,
        ⟨rfl, rfl, rfl, positionsDistinct, constituentsDiffer⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, destroysCoherence⟩⟩

theorem amplification_calculation_realizes_shared_coherence_suppression
    (framework : LocalizationFramework T)
    (constituentSetup : framework.UniversalConstituentSetup)
    (calculation : framework.CompositeAmplificationCalculation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.CoherenceSuppressionCalculationAt
        framework.macroscopicCoherenceSuppressionModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨branchesDistinct, firstContained, secondContained,
      ⟨_firstBranch, _secondBranch, _regime, positionsDistinct,
        constituentsDiffer⟩,
      ⟨_mechanism, _state, _mechanismFirstBranch,
        _mechanismSecondBranch, _mechanismRegime, destroysCoherence⟩⟩
  have localBranchSetup : framework.MacroscopicBranchPairSetup :=
    ⟨branchesDistinct, firstContained, secondContained, positionsDistinct,
      constituentsDiffer, destroysCoherence⟩
  have amplified := calculation constituentSetup localBranchSetup
  exact ⟨rfl, rfl, rfl, rfl, amplified.2.2⟩

theorem grw_interpretation_realizes_shared_interference_bridge
    (framework : LocalizationFramework T)
    (interpretation : framework.BranchInterferenceInterpretation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.InterferenceInterpretationAt
        framework.macroscopicCoherenceSuppressionModel := by
  intro sharedSetup suppressed
  rcases sharedSetup with
    ⟨branchesDistinct, firstContained, secondContained,
      ⟨_firstBranch, _secondBranch, _regime, positionsDistinct,
        constituentsDiffer⟩,
      ⟨_mechanism, _state, _mechanismFirstBranch,
        _mechanismSecondBranch, _mechanismRegime, destroysCoherence⟩⟩
  have localBranchSetup : framework.MacroscopicBranchPairSetup :=
    ⟨branchesDistinct, firstContained, secondContained, positionsDistinct,
      constituentsDiffer, destroysCoherence⟩
  exact
    ⟨rfl, rfl, rfl,
      interpretation localBranchSetup suppressed.2.2.2.2⟩

theorem grw_inputs_make_shared_suppression_route_applicable
    (framework : LocalizationFramework T)
    (branchSetup : framework.MacroscopicBranchPairSetup)
    (constituentSetup : framework.UniversalConstituentSetup)
    (calculation : framework.CompositeAmplificationCalculation)
    (interpretation : framework.BranchInterferenceInterpretation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicCoherenceSuppressionRouteApplicableAt
        framework.macroscopicCoherenceSuppressionModel := by
  apply
    framework.toMacroscopicCoherenceSuppressionContext
      |>.setup_calculation_and_bridge_make_suppression_route_applicable
  · exact
      framework.localization_setup_realizes_shared_macroscopic_branch_pair
        branchSetup
  · exact
      framework.amplification_calculation_realizes_shared_coherence_suppression
        constituentSetup calculation
  · exact
      framework.grw_interpretation_realizes_shared_interference_bridge
        interpretation

/--
GRW's source route retains the universal stochastic localization postulate,
its application to every constituent, the macroscopically distinct branch
setup, the amplified-rate calculation, and the separate interference bridge.
It stops before the later rapid-triggering pointer-reduction route.
-/
def grwCoherenceSuppressionDerivationObtains
    (framework : LocalizationFramework T) :
    GRWCoherenceSuppressionDerivation -> Prop
  | .universalStochasticConstituentLocalizationAndAmplifiedBranchDecorrelation =>
      framework.UniversalConstituentSetup ∧
        framework.MacroscopicBranchPairSetup ∧
          framework.CompositeAmplificationCalculation ∧
            framework.BranchInterferenceInterpretation

/-!
GRW's raw constituent-localization and amplification premises realize the
source-sensitive mechanism without accepting established suppression,
statistical-mixture, wave-packet-reduction, or definite-pointer conclusions.
-/
theorem
    constituent_localization_realizes_source_mechanistic_coherence_suppression_explanation
    (framework : LocalizationFramework T)
    (constituentSetup : framework.UniversalConstituentSetup)
    (branchSetup : framework.MacroscopicBranchPairSetup)
    (calculation : framework.CompositeAmplificationCalculation)
    (interpretation : framework.BranchInterferenceInterpretation) :
    framework.macroscopicCoherenceSuppressionModel
      |>.DirectSourceMechanisticCoherenceSuppressionExplanationAt
        .universalStochasticConstituentLocalizationAndAmplifiedBranchDecorrelation
          framework.grwCoherenceSuppressionDerivationObtains := by
  have route :=
    framework.grw_inputs_make_shared_suppression_route_applicable
      branchSetup constituentSetup calculation interpretation
  have sourceRealized :
      framework.grwCoherenceSuppressionDerivationObtains
        .universalStochasticConstituentLocalizationAndAmplifiedBranchDecorrelation :=
    ⟨constituentSetup, branchSetup, calculation, interpretation⟩
  exact
    framework.toMacroscopicCoherenceSuppressionContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_coherence_suppression_explanation
        .universalStochasticConstituentLocalizationAndAmplifiedBranchDecorrelation
          framework.grwCoherenceSuppressionDerivationObtains sourceRealized
            route

theorem amplified_localization_realizes_shared_coherence_suppression
    (framework : LocalizationFramework T)
    (branchSetup : framework.MacroscopicBranchPairSetup)
    (constituentSetup : framework.UniversalConstituentSetup)
    (calculation : framework.CompositeAmplificationCalculation)
    (interpretation : framework.BranchInterferenceInterpretation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.EstablishedMacroscopicCoherenceSuppressionAt
        framework.macroscopicCoherenceSuppressionModel :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.applicable_route_establishes_macroscopic_coherence_suppression
      (framework.grw_inputs_make_shared_suppression_route_applicable
        branchSetup constituentSetup calculation interpretation)

/--
Physical Review D 34 (1986), pp. 478-482: constituent localization is amplified
by the number of differently located constituents, suppressing coherence of
the selected macroscopic pointer branches. The paper's subsequent rapid-
triggering reduction and definite-pointer conclusion remains a separate
paper-local route, not a consequence of this shared stopping point.
-/
theorem
    amplified_localization_exhibits_nonvacuous_shared_macroscopic_coherence_suppression
    (framework : LocalizationFramework T)
    (branchSetup : framework.MacroscopicBranchPairSetup)
    (constituentSetup : framework.UniversalConstituentSetup)
    (calculation : framework.CompositeAmplificationCalculation)
    (interpretation : framework.BranchInterferenceInterpretation) :
    framework.macroscopicCoherenceSuppressionModel
      |>.NonvacuousMacroscopicCoherenceSuppressionAt :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.established_suppression_exhibits_nonvacuous_macroscopic_coherence_suppression
      (framework.amplified_localization_realizes_shared_coherence_suppression
        branchSetup constituentSetup calculation interpretation)

/--
The completed GRW amplification result realizes the shared mechanistic
explanation of interbranch-coherence suppression. The stronger stochastic
collapse and definite-pointer conclusions remain paper-local.
-/
theorem amplified_localization_realizes_mechanistic_coherence_explanation
    (framework : LocalizationFramework T)
    (branchSetup : framework.MacroscopicBranchPairSetup)
    (constituentSetup : framework.UniversalConstituentSetup)
    (calculation : framework.CompositeAmplificationCalculation)
    (interpretation : framework.BranchInterferenceInterpretation) :
    framework.macroscopicCoherenceSuppressionModel
      |>.DirectMechanisticCoherenceSuppressionExplanationAt :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.established_suppression_realizes_mechanistic_explanation
      (framework.amplified_localization_realizes_shared_coherence_suppression
        branchSetup constituentSetup calculation interpretation)

theorem grw_coherence_suppression_model_inputs_establish_theory_model_grounding
    (framework : LocalizationFramework T)
    (groundingSetup : framework.CoherenceSuppressionModelGroundingSetup)
    (branchSetup : framework.MacroscopicBranchPairSetup) :
    framework.toMacroscopicCoherenceSuppressionContext.TheoryModelGroundingAt
      framework.toMacroscopicCoherenceSuppressionInterpretation
      .objectiveStochasticLocalizationTheory
        .selectedMacroscopicLocalizationProcess
      framework.macroscopicCoherenceSuppressionModel := by
  have theoryUse :
      framework.toMacroscopicCoherenceSuppressionInterpretation
        |>.theoryUsesSuppressionModel
          .objectiveStochasticLocalizationTheory
            framework.macroscopicCoherenceSuppressionModel :=
    ⟨rfl, rfl, groundingSetup.1, groundingSetup.2.1,
      groundingSetup.2.2.1, groundingSetup.2.2.2.1,
      groundingSetup.2.2.2.2.1⟩
  have represents :
      framework.toMacroscopicCoherenceSuppressionInterpretation
        |>.suppressionModelRepresentsWorld
          framework.macroscopicCoherenceSuppressionModel
            .selectedMacroscopicLocalizationProcess :=
    ⟨rfl, rfl, groundingSetup.2.2.2.2.2⟩
  apply framework.toMacroscopicCoherenceSuppressionContext
    |>.theory_model_inputs_establish_grounding
      framework.toMacroscopicCoherenceSuppressionInterpretation
  · exact
      framework
        |>.localization_setup_realizes_shared_macroscopic_branch_pair
          branchSetup
  · exact theoryUse
  · exact represents
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem amplified_localization_establishes_grounded_shared_suppression
    (framework : LocalizationFramework T)
    (groundingSetup : framework.CoherenceSuppressionModelGroundingSetup)
    (branchSetup : framework.MacroscopicBranchPairSetup)
    (constituentSetup : framework.UniversalConstituentSetup)
    (calculation : framework.CompositeAmplificationCalculation)
    (interpretation : framework.BranchInterferenceInterpretation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
        framework.toMacroscopicCoherenceSuppressionInterpretation
        .objectiveStochasticLocalizationTheory
          .selectedMacroscopicLocalizationProcess
      framework.macroscopicCoherenceSuppressionModel :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.established_suppression_and_grounding_establish_grounded_suppression
      framework.toMacroscopicCoherenceSuppressionInterpretation
      .objectiveStochasticLocalizationTheory
      .selectedMacroscopicLocalizationProcess
      framework.macroscopicCoherenceSuppressionModel
      (framework.amplified_localization_realizes_shared_coherence_suppression
        branchSetup constituentSetup calculation interpretation)
      (framework
        |>.grw_coherence_suppression_model_inputs_establish_theory_model_grounding
          groundingSetup branchSetup)

theorem grounded_amplified_localization_transfers_every_shared_claim
    (framework : LocalizationFramework T)
    (grounded :
      framework.toMacroscopicCoherenceSuppressionContext
        |>.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
          framework.toMacroscopicCoherenceSuppressionInterpretation
          .objectiveStochasticLocalizationTheory
          .selectedMacroscopicLocalizationProcess
          framework.macroscopicCoherenceSuppressionModel) :
    ∀ claim : MacroscopicCoherenceSuppressionClaim,
      (framework.toMacroscopicCoherenceSuppressionContext.toTheoryModelContext
        framework.toMacroscopicCoherenceSuppressionInterpretation
        |>.theoryEntails
          (MacroscopicCoherenceSuppressionContext.suppressionTheoryAt
            GRWSuppressionTheory.objectiveStochasticLocalizationTheory
            framework.macroscopicCoherenceSuppressionModel)
          claim ()) ∧
        (framework.toMacroscopicCoherenceSuppressionContext.toTheoryModelContext
          framework.toMacroscopicCoherenceSuppressionInterpretation
          |>.trueIn
            (MacroscopicCoherenceSuppressionContext.suppressionWorldAt
              GRWSuppressionWorld.selectedMacroscopicLocalizationProcess
              framework.macroscopicCoherenceSuppressionModel)
            claim ()) :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.grounded_suppression_transfers_all_shared_claims grounded

def EnergyAssessmentSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.MacroscopicMasterEquationSetup ∧
    framework.ParameterCalibrationSetup ∧
    framework.modifiedEvolutionEquation
      framework.masterEquation framework.grwDynamics
        framework.freeParticleRegime

def EnergyIncreaseCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.EnergyAssessmentSetup →
    framework.energyExpectationIncreasesBy
      framework.masterEquation framework.energyIncrease
        framework.longMicroscopicTime ∧
    ¬framework.energyExactlyConserved framework.masterEquation ∧
    framework.energyIncreaseEmpiricallyNegligible
      framework.energyIncrease framework.microscopicRegime ∧
    framework.temperatureIncreaseEmpiricallyNegligible
      framework.temperatureIncrease framework.macroscopicRegime

theorem energy_nonconservation_is_explicit_but_parametrically_small
    (framework : LocalizationFramework T)
    (setup : framework.EnergyAssessmentSetup)
    (calculation : framework.EnergyIncreaseCalculation) :
    framework.energyExpectationIncreasesBy
        framework.masterEquation framework.energyIncrease
          framework.longMicroscopicTime ∧
      ¬framework.energyExactlyConserved framework.masterEquation ∧
      framework.energyIncreaseEmpiricallyNegligible
        framework.energyIncrease framework.microscopicRegime ∧
      framework.temperatureIncreaseEmpiricallyNegligible
        framework.temperatureIncrease framework.macroscopicRegime :=
  calculation setup

def PhaseSpaceApproximationSetup
    (framework : LocalizationFramework T) : Prop :=
  framework.ParameterCalibrationSetup ∧
    framework.freeMacroscopicParticle
      framework.macroscopicObject framework.freeParticleRegime ∧
    framework.positionMeanFollowsClassicalMotion
      framework.evolvedStatisticalState framework.freeParticleRegime ∧
    framework.spreadDifferenceNegligibleUntil
      framework.evolvedStatisticalState framework.shortMacroscopicTime
        framework.freeParticleRegime

def PhaseSpaceDiffusionCalculation
    (framework : LocalizationFramework T) : Prop :=
  framework.PhaseSpaceApproximationSetup →
    framework.phaseSpaceDensityDerivedByApproximation
      framework.evolvedStatisticalState framework.selectedPhaseSpaceDensity
        framework.freeParticleRegime ∧
    framework.phaseSpaceDensityObeys
      framework.selectedPhaseSpaceDensity
        framework.selectedDiffusionEquation ∧
    framework.diffusionEquationHasClassicalLiouvilleDrift
      framework.selectedDiffusionEquation ∧
    framework.diffusionCoefficientsMacroscopicallySmall
      framework.selectedDiffusionEquation framework.macroscopicRegime ∧
    framework.diffusionEquationRetainsStochasticTerms
        framework.selectedDiffusionEquation framework.macroscopicRegime ∧
      framework.stochasticClassicalPhaseSpaceMechanics
        framework.selectedPhaseSpaceDensity framework.macroscopicRegime

def PhaseSpaceRecoveryExactnessBridge
    (framework : LocalizationFramework T) : Prop :=
  framework.diffusionEquationRetainsStochasticTerms
      framework.selectedDiffusionEquation framework.macroscopicRegime →
    ¬framework.modifiedQuantumEvolutionExactlyReplacedByClassicalPhaseSpaceAt
      framework.evolvedStatisticalState framework.selectedPhaseSpaceDensity
        framework.freeParticleRegime framework.macroscopicRegime

theorem approximated_macroscopic_state_obeys_small_diffusion_classical_mechanics
    (framework : LocalizationFramework T)
    (setup : framework.PhaseSpaceApproximationSetup)
    (calculation : framework.PhaseSpaceDiffusionCalculation) :
    framework.phaseSpaceDensityDerivedByApproximation
        framework.evolvedStatisticalState framework.selectedPhaseSpaceDensity
          framework.freeParticleRegime ∧
      framework.phaseSpaceDensityObeys
        framework.selectedPhaseSpaceDensity
          framework.selectedDiffusionEquation ∧
      framework.diffusionEquationHasClassicalLiouvilleDrift
        framework.selectedDiffusionEquation ∧
      framework.diffusionCoefficientsMacroscopicallySmall
        framework.selectedDiffusionEquation framework.macroscopicRegime ∧
      framework.diffusionEquationRetainsStochasticTerms
          framework.selectedDiffusionEquation framework.macroscopicRegime ∧
        framework.stochasticClassicalPhaseSpaceMechanics
          framework.selectedPhaseSpaceDensity framework.macroscopicRegime :=
  calculation setup

/--
The GRW statistical state and its approximate phase-space description as a
controlled classical-recovery context.  The quantum free-particle regime and
the macroscopic classical regime remain separate indices.
-/
def toClassicalRecoveryContext
    (framework : LocalizationFramework T) :
    ClassicalRecoveryContext
      T.StatisticalState T.PhaseSpaceDensity T.Regime T.Regime where
  classicalDescriptionOf := fun _state => framework.selectedPhaseSpaceDensity
  quantumDescriptionValidAt := fun state quantumRegime =>
    state = framework.evolvedStatisticalState ∧
      quantumRegime = framework.freeParticleRegime ∧
        framework.freeMacroscopicParticle
          framework.macroscopicObject quantumRegime
  controlConditionAt := fun state quantumRegime classicalRegime =>
    state = framework.evolvedStatisticalState ∧
      quantumRegime = framework.freeParticleRegime ∧
        classicalRegime = framework.macroscopicRegime ∧
          framework.positionMeanFollowsClassicalMotion state quantumRegime ∧
            framework.spreadDifferenceNegligibleUntil
                state framework.shortMacroscopicTime quantumRegime ∧
              framework.diffusionCoefficientsMacroscopicallySmall
                framework.selectedDiffusionEquation classicalRegime
  recoveryCalculationAt :=
    fun state phaseSpaceDensity quantumRegime classicalRegime =>
      state = framework.evolvedStatisticalState ∧
        phaseSpaceDensity = framework.selectedPhaseSpaceDensity ∧
          quantumRegime = framework.freeParticleRegime ∧
            classicalRegime = framework.macroscopicRegime ∧
              framework.phaseSpaceDensityDerivedByApproximation
                  state phaseSpaceDensity quantumRegime ∧
                framework.phaseSpaceDensityObeys
                    phaseSpaceDensity framework.selectedDiffusionEquation ∧
                  framework.diffusionEquationHasClassicalLiouvilleDrift
                    framework.selectedDiffusionEquation
  classicalBehaviorAt := fun phaseSpaceDensity classicalRegime =>
    phaseSpaceDensity = framework.selectedPhaseSpaceDensity ∧
      classicalRegime = framework.macroscopicRegime ∧
        framework.stochasticClassicalPhaseSpaceMechanics
          phaseSpaceDensity classicalRegime

theorem phase_space_route_realizes_controlled_classical_recovery
    (framework : LocalizationFramework T)
    (setup : framework.PhaseSpaceApproximationSetup)
    (calculation : framework.PhaseSpaceDiffusionCalculation) :
    framework.toClassicalRecoveryContext.EstablishedAt
      framework.evolvedStatisticalState framework.freeParticleRegime
        framework.macroscopicRegime := by
  have result :=
    framework.approximated_macroscopic_state_obeys_small_diffusion_classical_mechanics
      setup calculation
  apply applicable_route_establishes_controlled_classical_recovery
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨⟨rfl, rfl, setup.2.1⟩,
        rfl, rfl, rfl, setup.2.2.1, setup.2.2.2, result.2.2.2.1⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, result.1, result.2.1, result.2.2.1⟩
  · intro _contextSetup _contextCalculation
    exact ⟨rfl, rfl, result.2.2.2.2.2⟩

def toClassicalRecoveryExactnessContext
    (framework : LocalizationFramework T) :
    ClassicalRecoveryExactnessContext
      T.StatisticalState T.PhaseSpaceDensity T.Regime T.Regime where
  toClassicalRecoveryContext := framework.toClassicalRecoveryContext
  exactClassicalReplacementAt :=
    fun state phaseSpaceDensity quantumRegime classicalRegime =>
      state = framework.evolvedStatisticalState ∧
        phaseSpaceDensity = framework.selectedPhaseSpaceDensity ∧
          quantumRegime = framework.freeParticleRegime ∧
            classicalRegime = framework.macroscopicRegime ∧
              framework.modifiedQuantumEvolutionExactlyReplacedByClassicalPhaseSpaceAt
                state phaseSpaceDensity quantumRegime classicalRegime

def EffectiveClassicalRecoveryResult
    (framework : LocalizationFramework T) : Prop :=
  framework.toClassicalRecoveryExactnessContext.EffectiveButNotExactAt
    framework.evolvedStatisticalState framework.freeParticleRegime
      framework.macroscopicRegime

theorem phase_space_route_realizes_effective_but_not_exact_classical_recovery
    (framework : LocalizationFramework T)
    (setup : framework.PhaseSpaceApproximationSetup)
    (calculation : framework.PhaseSpaceDiffusionCalculation)
    (exactnessBridge : framework.PhaseSpaceRecoveryExactnessBridge) :
    framework.toClassicalRecoveryExactnessContext.EffectiveButNotExactAt
      framework.evolvedStatisticalState framework.freeParticleRegime
        framework.macroscopicRegime := by
  have result :=
    framework
      |>.approximated_macroscopic_state_obeys_small_diffusion_classical_mechanics
        setup calculation
  apply
    controlled_recovery_and_failed_exact_replacement_establish_effective_classicality
  · exact
      framework
        |>.phase_space_route_realizes_controlled_classical_recovery
          setup calculation
  · intro exactReplacement
    rcases exactReplacement with
      ⟨_state, _density, _quantumRegime, _classicalRegime, exact⟩
    exact (exactnessBridge result.2.2.2.2.1) exact

def ScopeAssessment
    (framework : LocalizationFramework T) : Prop :=
  ¬framework.localizationPhysicalOriginSupplied
      framework.elementaryLocalization ∧
    framework.analysisRestrictedToFreeOneDimensionalCase
      framework.freeParticleRegime ∧
    ¬framework.interactingMacroscopicCalculationSupplied
      framework.macroscopicRegime ∧
    framework.fullerMeasurementTreatmentDeferred
      framework.measurementRegime ∧
    ¬framework.measurementAnalysisExhaustive framework.measurementRegime

theorem paper_scope_retains_postulate_approximations_and_deferred_measurement
    (framework : LocalizationFramework T)
    (assessment : framework.ScopeAssessment) :
    ¬framework.localizationPhysicalOriginSupplied
        framework.elementaryLocalization ∧
      framework.analysisRestrictedToFreeOneDimensionalCase
        framework.freeParticleRegime ∧
      ¬framework.interactingMacroscopicCalculationSupplied
        framework.macroscopicRegime ∧
      framework.fullerMeasurementTreatmentDeferred
        framework.measurementRegime ∧
      ¬framework.measurementAnalysisExhaustive framework.measurementRegime :=
  assessment

namespace Countermodels

noncomputable section

structure ReducedGRWLocalizationReadout where
  constituentCountValue : Nat
  elementaryLocalizationRateValue : Real
  macroscopicLocalizationRateValue : Real
  localizationAccuracyValue : Real
  localizationDistanceValue : Real
  reducedPlanckConstantValue : Real
  massValue : Real
  firstBranchValue : Nat
  secondBranchValue : Nat
  branchSeparationValue : Real
  differentlyLocatedConstituentCountValue : Nat
  shortMacroscopicTimeValue : Real
  coordinateDampingExponentValue : Real
  coordinateDampingResidualValue : Real
  densityKernelValue : Real
  localizedDensityKernelValue : Real
  localizationMasterTermValue : Real
  densityKernelTimeDerivativeValue : Real
  hamiltonianKernelTermValue : Real
  modifiedEvolutionResidualValue : Real
  masterEquationResidualValue : Real
  stochasticOutcomeCountValue : Nat
  firstBranchWeightValue : Real
  secondBranchWeightValue : Real
  initialStatisticalDensityValue : FiniteDensity.DensityMatrix
  finalStatisticalDensityValue : FiniteDensity.DensityMatrix
  statisticalMixtureTransitionCountValue : Nat
  spontaneousLocalizationResidualValue : Real
  internalSpreadValue : Real
  internalDecouplingResidualValue : Real
  energyIncreaseRateValue : Real
  energyIncreaseResidualValue : Real
  pointerRecordCountValue : Nat
  pointerReductionResidualValue : Real
  interactionAnalysisResidualValue : Real
  exhaustiveMeasurementResidualValue : Real

def ReducedGRWLocalizationReadout.initialStatisticalStatePurityValue
    (readout : ReducedGRWLocalizationReadout) : Real :=
  FiniteDensity.purityValue readout.initialStatisticalDensityValue

def ReducedGRWLocalizationReadout.finalStatisticalStatePurityValue
    (readout : ReducedGRWLocalizationReadout) : Real :=
  FiniteDensity.purityValue readout.finalStatisticalDensityValue

def ReducedGRWLocalizationReadout.statisticalMixtureResidualValue
    (readout : ReducedGRWLocalizationReadout) : Real :=
  readout.finalStatisticalStatePurityValue -
    (readout.firstBranchWeightValue ^ 2 + readout.secondBranchWeightValue ^ 2)

def ReducedGRWLocalizationReadout.interferenceResidualValue
    (readout : ReducedGRWLocalizationReadout) : Real :=
  ‖readout.finalStatisticalDensityValue 0 1‖

def ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  0 < readout.localizationAccuracyValue ∧
    0 < readout.elementaryLocalizationRateValue ∧
      0 < readout.reducedPlanckConstantValue ∧
        readout.densityKernelTimeDerivativeValue =
            readout.hamiltonianKernelTermValue +
              readout.localizationMasterTermValue +
                readout.modifiedEvolutionResidualValue ∧
          readout.modifiedEvolutionResidualValue = 0

def ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.coordinateDampingExponentValue =
      -(readout.localizationAccuracyValue / 4) *
          readout.branchSeparationValue ^ 2 +
        readout.coordinateDampingResidualValue ∧
    readout.coordinateDampingResidualValue = 0 ∧
      readout.localizedDensityKernelValue =
          Real.exp readout.coordinateDampingExponentValue * readout.densityKernelValue ∧
        readout.localizationMasterTermValue =
            -readout.elementaryLocalizationRateValue *
                (readout.densityKernelValue -
                  readout.localizedDensityKernelValue) +
              readout.masterEquationResidualValue ∧
          readout.masterEquationResidualValue = 0

def ReducedGRWLocalizationReadout.HasStochasticDynamicsAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  1 < readout.stochasticOutcomeCountValue ∧
    0 < readout.elementaryLocalizationRateValue ∧
      0 ≤ readout.firstBranchWeightValue ∧
        0 ≤ readout.secondBranchWeightValue ∧
          readout.firstBranchWeightValue +
            readout.secondBranchWeightValue = 1

def ReducedGRWLocalizationReadout.HasSpontaneousLocalizationAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.HasStochasticDynamicsAt ∧
    readout.HasPrintedLocalizationFormulasAt ∧
      readout.spontaneousLocalizationResidualValue = 0

def ReducedGRWLocalizationReadout.HasStatisticalMixtureAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.firstBranchValue ≠ readout.secondBranchValue ∧
    0 < readout.firstBranchWeightValue ∧
      0 < readout.secondBranchWeightValue ∧
        readout.firstBranchWeightValue + readout.secondBranchWeightValue = 1 ∧
          0 < readout.statisticalMixtureTransitionCountValue ∧
            readout.finalStatisticalDensityValue 0 0 = (readout.firstBranchWeightValue : Complex) ∧
            readout.finalStatisticalDensityValue 1 1 = (readout.secondBranchWeightValue : Complex) ∧
            FiniteDensity.PureAt readout.initialStatisticalDensityValue ∧
            FiniteDensity.MixedAt readout.finalStatisticalDensityValue

def ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.pointerRecordCountValue = 1 ∧
    readout.pointerReductionResidualValue = 0

def ReducedGRWLocalizationReadout.HasConstituentRateAdditionAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  0 < readout.constituentCountValue ∧
    readout.macroscopicLocalizationRateValue =
      (readout.constituentCountValue : Real) *
        readout.elementaryLocalizationRateValue

def ReducedGRWLocalizationReadout.HasMacroscopicBranchPairSetupAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.firstBranchValue ≠ readout.secondBranchValue ∧
    readout.localizationDistanceValue < readout.branchSeparationValue ∧
      0 < readout.differentlyLocatedConstituentCountValue

def ReducedGRWLocalizationReadout.HasBranchDecorrelationAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.HasMacroscopicBranchPairSetupAt ∧
    readout.HasConstituentRateAdditionAt ∧
      1 ≤ (readout.differentlyLocatedConstituentCountValue : Real) *
          readout.elementaryLocalizationRateValue *
          readout.shortMacroscopicTimeValue ∧
        readout.interferenceResidualValue = 0

def ReducedGRWLocalizationReadout.HasRapidSuppressionAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.HasMacroscopicBranchPairSetupAt ∧
    readout.HasConstituentRateAdditionAt ∧
      1 ≤ readout.macroscopicLocalizationRateValue *
          readout.shortMacroscopicTimeValue ∧
        readout.interferenceResidualValue = 0

def ReducedGRWLocalizationReadout.HasEnergyIncreaseAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  0 < readout.localizationAccuracyValue ∧
    0 < readout.elementaryLocalizationRateValue ∧
      0 < readout.reducedPlanckConstantValue ∧
        0 < readout.massValue ∧
          readout.energyIncreaseRateValue =
              readout.reducedPlanckConstantValue ^ 2 *
                  readout.elementaryLocalizationRateValue *
                  readout.localizationAccuracyValue /
                    (4 * readout.massValue) +
                readout.energyIncreaseResidualValue ∧
            readout.energyIncreaseResidualValue = 0 ∧
              0 < readout.energyIncreaseRateValue

def ReducedGRWLocalizationReadout.HasExactEnergyConservationAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.energyIncreaseRateValue = 0

def ReducedGRWLocalizationReadout.HasCenterOfMassLocalizationAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.HasConstituentRateAdditionAt ∧
    0 < readout.localizationDistanceValue ∧
      1 ≤ readout.macroscopicLocalizationRateValue *
        readout.shortMacroscopicTimeValue

def ReducedGRWLocalizationReadout.HasProtectedInternalStructureAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  0 ≤ readout.internalSpreadValue ∧
    readout.internalSpreadValue < readout.localizationDistanceValue ∧
      readout.internalDecouplingResidualValue = 0

def ReducedGRWLocalizationReadout.HasExhaustiveMeasurementAnalysisAt
    (readout : ReducedGRWLocalizationReadout) : Prop :=
  readout.interactionAnalysisResidualValue = 0 ∧
    readout.exhaustiveMeasurementResidualValue = 0

def completeReducedGRWLocalizationReadout : ReducedGRWLocalizationReadout where
  constituentCountValue := 100
  elementaryLocalizationRateValue := 1
  macroscopicLocalizationRateValue := 100
  localizationAccuracyValue := 4
  localizationDistanceValue := 1
  reducedPlanckConstantValue := 1
  massValue := 1
  firstBranchValue := 0
  secondBranchValue := 1
  branchSeparationValue := 2
  differentlyLocatedConstituentCountValue := 100
  shortMacroscopicTimeValue := 1 / 10
  coordinateDampingExponentValue := -4
  coordinateDampingResidualValue := 0
  densityKernelValue := 1
  localizedDensityKernelValue := Real.exp (-4)
  localizationMasterTermValue := -(1 - Real.exp (-4))
  densityKernelTimeDerivativeValue := -(1 - Real.exp (-4))
  hamiltonianKernelTermValue := 0
  modifiedEvolutionResidualValue := 0
  masterEquationResidualValue := 0
  stochasticOutcomeCountValue := 2
  firstBranchWeightValue := 1 / 2
  secondBranchWeightValue := 1 / 2
  initialStatisticalDensityValue := FiniteDensity.twoBranch 1
  finalStatisticalDensityValue := FiniteDensity.twoBranch 0
  statisticalMixtureTransitionCountValue := 1
  spontaneousLocalizationResidualValue := 0
  internalSpreadValue := 1 / 2
  internalDecouplingResidualValue := 0
  energyIncreaseRateValue := 1
  energyIncreaseResidualValue := 0
  pointerRecordCountValue := 1
  pointerReductionResidualValue := 0
  interactionAnalysisResidualValue := 0
  exhaustiveMeasurementResidualValue := 0

/-- A valid algebraic master term is not enough: this zero violates (2.10). -/
def exactErasureWithoutFiniteGaussianDamping : ReducedGRWLocalizationReadout :=
  { completeReducedGRWLocalizationReadout with
    localizedDensityKernelValue := 0
    localizationMasterTermValue := -1
    densityKernelTimeDerivativeValue := -1 }

def namedModifiedEquationWithoutPrintedFormulas :
    ReducedGRWLocalizationReadout :=
  { completeReducedGRWLocalizationReadout with
    coordinateDampingExponentValue := 0
    coordinateDampingResidualValue := 1
    localizationMasterTermValue := 0
    densityKernelTimeDerivativeValue := 0
    modifiedEvolutionResidualValue := 0
    masterEquationResidualValue := 1 }

def stochasticDynamicsWithoutLocalization :
    ReducedGRWLocalizationReadout :=
  { completeReducedGRWLocalizationReadout with
    spontaneousLocalizationResidualValue := 1 }

def statisticalMixtureWithoutPointerRecord :
    ReducedGRWLocalizationReadout :=
  { completeReducedGRWLocalizationReadout with
    pointerRecordCountValue := 0
    pointerReductionResidualValue := 1 }

def partiallyCoherentMixedReadout : ReducedGRWLocalizationReadout :=
  { statisticalMixtureWithoutPointerRecord with
    finalStatisticalDensityValue := FiniteDensity.twoBranch (1 / 2) }

theorem the_partially_coherent_readout_keeps_actual_purity_and_coherence :
    partiallyCoherentMixedReadout.finalStatisticalStatePurityValue = 5 / 8 ∧
      partiallyCoherentMixedReadout.interferenceResidualValue = 1 / 4 := by
  norm_num [partiallyCoherentMixedReadout, statisticalMixtureWithoutPointerRecord,
    completeReducedGRWLocalizationReadout,
    ReducedGRWLocalizationReadout.finalStatisticalStatePurityValue,
    ReducedGRWLocalizationReadout.interferenceResidualValue,
    FiniteDensity.two_branch_purity_is_computed_from_the_actual_density,
    FiniteDensity.two_branch_off_diagonal]

theorem a_mixed_state_readout_does_not_require_exact_diagonalization :
    partiallyCoherentMixedReadout.HasStatisticalMixtureAt ∧
      ¬partiallyCoherentMixedReadout.interferenceResidualValue = 0 := by
  constructor
  · norm_num [ReducedGRWLocalizationReadout.HasStatisticalMixtureAt,
      partiallyCoherentMixedReadout, statisticalMixtureWithoutPointerRecord,
      completeReducedGRWLocalizationReadout, FiniteDensity.two_branch_diagonal,
      FiniteDensity.the_reference_preparation_is_an_actual_pure_density]
    exact FiniteDensity.a_mixed_density_need_not_have_zero_off_diagonal_coherence.1.1
  · rw [the_partially_coherent_readout_keeps_actual_purity_and_coherence.2]
    norm_num

def constituentRateAdditionWithoutBranchPair :
    ReducedGRWLocalizationReadout :=
  { completeReducedGRWLocalizationReadout with
    branchSeparationValue := 0
    differentlyLocatedConstituentCountValue := 0
    finalStatisticalDensityValue := FiniteDensity.twoBranch 1 }

def centerOfMassLocalizationWithoutInternalProtection :
    ReducedGRWLocalizationReadout :=
  { completeReducedGRWLocalizationReadout with
    internalSpreadValue := 2
    internalDecouplingResidualValue := 1 }

def definitePointerWithoutExhaustiveMeasurement :
    ReducedGRWLocalizationReadout :=
  { completeReducedGRWLocalizationReadout with
    interactionAnalysisResidualValue := 1
    exhaustiveMeasurementResidualValue := 1 }

theorem finite_gaussian_localization_is_not_exact_coordinate_erasure :
    (completeReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt ∧
      ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt
          completeReducedGRWLocalizationReadout ∧
      completeReducedGRWLocalizationReadout.densityKernelValue = 1 ∧
      0 < completeReducedGRWLocalizationReadout.localizedDensityKernelValue ∧
      completeReducedGRWLocalizationReadout.localizedDensityKernelValue < 1) ∧
    ¬completeReducedGRWLocalizationReadout.localizedDensityKernelValue = 0 := by
  have positive := Real.exp_pos (-4 : Real)
  have below : Real.exp (-4 : Real) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  norm_num [ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt,
    ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt,
    completeReducedGRWLocalizationReadout, positive, below, ne_of_gt positive]

theorem exact_erasure_does_not_satisfy_the_finite_gaussian_formula :
    (exactErasureWithoutFiniteGaussianDamping.HasNamedModifiedEvolutionEquationAt ∧
      exactErasureWithoutFiniteGaussianDamping.coordinateDampingExponentValue = -4 ∧
      exactErasureWithoutFiniteGaussianDamping.densityKernelValue = 1 ∧
      exactErasureWithoutFiniteGaussianDamping.localizedDensityKernelValue = 0) ∧
    ¬ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt
      exactErasureWithoutFiniteGaussianDamping := by
  constructor
  · norm_num [ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt,
      exactErasureWithoutFiniteGaussianDamping, completeReducedGRWLocalizationReadout]
  · intro printed
    have kernel := printed.2.2.1
    change (0 : Real) = Real.exp (-4) * 1 at kernel
    exact (ne_of_gt (Real.exp_pos (-4 : Real))) (by simpa using kernel.symm)

theorem complete_reduced_grw_localization_readout_realizes_source_boundaries :
    ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt
        completeReducedGRWLocalizationReadout ∧
      ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt
          completeReducedGRWLocalizationReadout ∧
        ReducedGRWLocalizationReadout.HasStochasticDynamicsAt
            completeReducedGRWLocalizationReadout ∧
          ReducedGRWLocalizationReadout.HasSpontaneousLocalizationAt
              completeReducedGRWLocalizationReadout ∧
            ReducedGRWLocalizationReadout.HasStatisticalMixtureAt
                completeReducedGRWLocalizationReadout ∧
              ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt
                  completeReducedGRWLocalizationReadout ∧
                ReducedGRWLocalizationReadout.HasBranchDecorrelationAt
                    completeReducedGRWLocalizationReadout ∧
                  ReducedGRWLocalizationReadout.HasRapidSuppressionAt
                      completeReducedGRWLocalizationReadout ∧
                    ReducedGRWLocalizationReadout.HasEnergyIncreaseAt
                        completeReducedGRWLocalizationReadout ∧
                      ReducedGRWLocalizationReadout.HasCenterOfMassLocalizationAt
                          completeReducedGRWLocalizationReadout ∧
                        ReducedGRWLocalizationReadout.HasProtectedInternalStructureAt
                            completeReducedGRWLocalizationReadout ∧
                          ReducedGRWLocalizationReadout.HasExhaustiveMeasurementAnalysisAt
                            completeReducedGRWLocalizationReadout := by
  norm_num [ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt,
    ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt,
    ReducedGRWLocalizationReadout.HasStochasticDynamicsAt,
    ReducedGRWLocalizationReadout.HasSpontaneousLocalizationAt,
    ReducedGRWLocalizationReadout.HasStatisticalMixtureAt,
    ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt,
    ReducedGRWLocalizationReadout.HasBranchDecorrelationAt,
    ReducedGRWLocalizationReadout.HasRapidSuppressionAt,
    ReducedGRWLocalizationReadout.HasMacroscopicBranchPairSetupAt,
    ReducedGRWLocalizationReadout.HasConstituentRateAdditionAt,
    ReducedGRWLocalizationReadout.HasEnergyIncreaseAt,
    ReducedGRWLocalizationReadout.HasCenterOfMassLocalizationAt,
    ReducedGRWLocalizationReadout.HasProtectedInternalStructureAt,
    ReducedGRWLocalizationReadout.HasExhaustiveMeasurementAnalysisAt,
    completeReducedGRWLocalizationReadout,
    ReducedGRWLocalizationReadout.interferenceResidualValue,
    FiniteDensity.two_branch_diagonal, FiniteDensity.two_branch_off_diagonal,
    FiniteDensity.the_reference_preparation_is_an_actual_pure_density,
    FiniteDensity.the_diagonal_reference_is_an_actual_mixed_density]
  all_goals exact (by norm_num : (1 : Real) ≤ 10)

noncomputable def grwLocalizedMixedBoundaryReadout :
    MacroscopicCoherenceBoundaryReadout Nat where
  firstBranch := completeReducedGRWLocalizationReadout.firstBranchValue
  secondBranch := completeReducedGRWLocalizationReadout.secondBranchValue
  firstBranchWeight :=
    completeReducedGRWLocalizationReadout.firstBranchWeightValue
  secondBranchWeight :=
    completeReducedGRWLocalizationReadout.secondBranchWeightValue
  interbranchCoherenceMagnitude :=
    completeReducedGRWLocalizationReadout.interferenceResidualValue
  operationalInterferenceThreshold := 1 / 1000
  initialSelectedStatePurity :=
    completeReducedGRWLocalizationReadout.initialStatisticalStatePurityValue
  finalSelectedStatePurity :=
    completeReducedGRWLocalizationReadout.finalStatisticalStatePurityValue
  reducedPointerPurity :=
    completeReducedGRWLocalizationReadout.finalStatisticalStatePurityValue
  statisticalMixtureTransitionCount :=
    completeReducedGRWLocalizationReadout.statisticalMixtureTransitionCountValue
  statisticalMixtureResidual :=
    completeReducedGRWLocalizationReadout.statisticalMixtureResidualValue
  selectedBranchCount :=
    completeReducedGRWLocalizationReadout.pointerRecordCountValue
  selectedBranch := completeReducedGRWLocalizationReadout.firstBranchValue
  branchSelectionResidual :=
    completeReducedGRWLocalizationReadout.pointerReductionResidualValue

theorem grw_localization_realizes_shared_coherence_mixture_and_outcome_boundary :
    grwLocalizedMixedBoundaryReadout.HasOperationallySuppressedCoherenceAt ∧
      grwLocalizedMixedBoundaryReadout.HasDiagonalReducedPointerDescriptionAt ∧
        grwLocalizedMixedBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt ∧
          grwLocalizedMixedBoundaryReadout.HasOneActualizedBranchAt := by
  norm_num [MacroscopicCoherenceBoundaryReadout.HasWeightedBranchPairAt,
    MacroscopicCoherenceBoundaryReadout.HasOperationallySuppressedCoherenceAt,
    MacroscopicCoherenceBoundaryReadout.HasDiagonalReducedPointerDescriptionAt,
    MacroscopicCoherenceBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt,
    MacroscopicCoherenceBoundaryReadout.HasOneActualizedBranchAt,
    grwLocalizedMixedBoundaryReadout, completeReducedGRWLocalizationReadout,
    ReducedGRWLocalizationReadout.interferenceResidualValue,
    ReducedGRWLocalizationReadout.initialStatisticalStatePurityValue,
    ReducedGRWLocalizationReadout.finalStatisticalStatePurityValue,
    ReducedGRWLocalizationReadout.statisticalMixtureResidualValue,
    FiniteDensity.two_branch_off_diagonal,
    FiniteDensity.two_branch_purity_is_computed_from_the_actual_density]

  exact (by norm_num : (1 : Real) = 1 ∧ (1 : Real) / 2 < 1)

theorem named_modified_evolution_equation_does_not_supply_printed_localization_formulas :
    ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt
        namedModifiedEquationWithoutPrintedFormulas ∧
      ¬ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt
        namedModifiedEquationWithoutPrintedFormulas := by
  norm_num [ReducedGRWLocalizationReadout.HasNamedModifiedEvolutionEquationAt,
    ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt,
    namedModifiedEquationWithoutPrintedFormulas,
    completeReducedGRWLocalizationReadout]

theorem stochastic_dynamics_does_not_imply_spontaneous_localization :
    ReducedGRWLocalizationReadout.HasStochasticDynamicsAt
        stochasticDynamicsWithoutLocalization ∧
      ¬ReducedGRWLocalizationReadout.HasSpontaneousLocalizationAt
        stochasticDynamicsWithoutLocalization := by
  norm_num [ReducedGRWLocalizationReadout.HasStochasticDynamicsAt,
    ReducedGRWLocalizationReadout.HasSpontaneousLocalizationAt,
    ReducedGRWLocalizationReadout.HasPrintedLocalizationFormulasAt,
    stochasticDynamicsWithoutLocalization,
    completeReducedGRWLocalizationReadout]

inductive TwoState where
  | initial
  | first
  | second
deriving DecidableEq

def branchingIndividualDynamics : Dynamics TwoState Unit where
  evolves _ source final :=
    source = .initial ∧ (final = .first ∨ final = .second)

theorem branching_individual_process_need_not_make_ensemble_relation_branch :
    branchingIndividualDynamics.ForwardBranchingAt () .initial := by
  refine ⟨.first, .second, ?_, ?_, ?_⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inr rfl⟩
  · intro equality
    cases equality

theorem statistical_mixture_does_not_by_itself_supply_a_measurement_record :
    ReducedGRWLocalizationReadout.HasStatisticalMixtureAt
        statisticalMixtureWithoutPointerRecord ∧
      ¬ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt
        statisticalMixtureWithoutPointerRecord := by
  norm_num [ReducedGRWLocalizationReadout.HasStatisticalMixtureAt,
    ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt,
    statisticalMixtureWithoutPointerRecord,
    completeReducedGRWLocalizationReadout,
    FiniteDensity.two_branch_diagonal,
    FiniteDensity.the_reference_preparation_is_an_actual_pure_density,
    FiniteDensity.the_diagonal_reference_is_an_actual_mixed_density]

theorem rapid_suppression_does_not_imply_exact_energy_conservation :
    ReducedGRWLocalizationReadout.HasRapidSuppressionAt
        completeReducedGRWLocalizationReadout ∧
      ReducedGRWLocalizationReadout.HasEnergyIncreaseAt
          completeReducedGRWLocalizationReadout ∧
        ¬ReducedGRWLocalizationReadout.HasExactEnergyConservationAt
          completeReducedGRWLocalizationReadout := by
  norm_num [ReducedGRWLocalizationReadout.HasRapidSuppressionAt,
    ReducedGRWLocalizationReadout.HasMacroscopicBranchPairSetupAt,
    ReducedGRWLocalizationReadout.HasConstituentRateAdditionAt,
    ReducedGRWLocalizationReadout.HasEnergyIncreaseAt,
    ReducedGRWLocalizationReadout.HasExactEnergyConservationAt,
    completeReducedGRWLocalizationReadout,
    ReducedGRWLocalizationReadout.interferenceResidualValue,
    FiniteDensity.two_branch_off_diagonal]
  all_goals exact (by norm_num : (1 : Real) ≤ 10)

theorem constituent_rate_addition_does_not_by_itself_supply_selected_branch_decorrelation :
    ReducedGRWLocalizationReadout.HasConstituentRateAdditionAt
        constituentRateAdditionWithoutBranchPair ∧
      ¬ReducedGRWLocalizationReadout.HasMacroscopicBranchPairSetupAt
          constituentRateAdditionWithoutBranchPair ∧
        ¬ReducedGRWLocalizationReadout.HasBranchDecorrelationAt
          constituentRateAdditionWithoutBranchPair := by
  norm_num [ReducedGRWLocalizationReadout.HasConstituentRateAdditionAt,
    ReducedGRWLocalizationReadout.HasMacroscopicBranchPairSetupAt,
    ReducedGRWLocalizationReadout.HasBranchDecorrelationAt,
    constituentRateAdditionWithoutBranchPair,
    completeReducedGRWLocalizationReadout]

theorem center_of_mass_localization_does_not_by_itself_protect_internal_structure :
    ReducedGRWLocalizationReadout.HasCenterOfMassLocalizationAt
        centerOfMassLocalizationWithoutInternalProtection ∧
      ¬ReducedGRWLocalizationReadout.HasProtectedInternalStructureAt
        centerOfMassLocalizationWithoutInternalProtection := by
  norm_num [ReducedGRWLocalizationReadout.HasCenterOfMassLocalizationAt,
    ReducedGRWLocalizationReadout.HasConstituentRateAdditionAt,
    ReducedGRWLocalizationReadout.HasProtectedInternalStructureAt,
    centerOfMassLocalizationWithoutInternalProtection,
    completeReducedGRWLocalizationReadout]
  all_goals exact (by norm_num : (1 : Real) ≤ 10)

theorem definite_pointer_record_does_not_make_measurement_analysis_exhaustive :
    ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt
        definitePointerWithoutExhaustiveMeasurement ∧
      ¬ReducedGRWLocalizationReadout.HasExhaustiveMeasurementAnalysisAt
        definitePointerWithoutExhaustiveMeasurement := by
  norm_num [ReducedGRWLocalizationReadout.HasDefinitePointerRecordAt,
    ReducedGRWLocalizationReadout.HasExhaustiveMeasurementAnalysisAt,
    definitePointerWithoutExhaustiveMeasurement,
    completeReducedGRWLocalizationReadout]

end

end Countermodels

theorem the_nonselective_full_region_has_no_selection_trace_loss
    (framework : LocalizationFramework T)
    (formula : framework.EquationTwoNineNonselectiveLocalizationFormulaAt)
    (damping : framework.EquationTwoTenCoordinateDampingFormulaAt)
    (state : T.StatisticalState) (time : T.Time)
    (normalized : CoordinateKernel.UnitTraceAt (framework.statisticalKernelValueAt state time)) :
    -framework.localizationRateValue framework.macroscopicRate *
        CoordinateKernel.weightValue (framework.statisticalKernelValueAt state time) +
      framework.localizationRateValue framework.macroscopicRate *
        framework.equationTwoEightLocalizationProbabilityValueAt state time Set.univ = 0 := by
  have probability := (framework.the_full_result_region_has_unit_weight_and_needs_no_renormalization
    formula damping state time normalized).1
  have weight : CoordinateKernel.weightValue (framework.statisticalKernelValueAt state time) = 1 := by
    unfold CoordinateKernel.weightValue
    rw [normalized.2]
    rfl
  rw [probability, weight]
  ring

end LocalizationFramework

namespace CoordinateKernel.Countermodels


noncomputable section

/-- A normalized square-integrable box wave function; no Hamiltonian domain is claimed. -/
def boxWaveFunction (position : Real) : Complex :=
  if position ∈ Set.Icc (0 : Real) 1 then 1 else 0

/-- A genuinely weighted rank-one kernel, not an assigned probability readout. -/
def weightedBoxKernel (weight : Real) : CoordinateKernel :=
  fun first second =>
    (weight : Complex) * boxWaveFunction first * star (boxWaveFunction second)

theorem weighted_box_diagonal_is_the_weighted_interval_indicator (weight : Real) :
    (fun position => weightedBoxKernel weight position position) =
      (Set.Icc (0 : Real) 1).indicator (fun _ => (weight : Complex)) := by
  funext position
  by_cases member : position ∈ Set.Icc (0 : Real) 1
  · simp [weightedBoxKernel, boxWaveFunction, member]
  · simp [weightedBoxKernel, boxWaveFunction, member]

theorem weighted_box_diagonal_is_integrable (weight : Real) :
    MeasureTheory.Integrable (fun position => weightedBoxKernel weight position position) := by
  rw [weighted_box_diagonal_is_the_weighted_interval_indicator]
  apply (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
  exact MeasureTheory.integrableOn_const (by simp)

theorem the_weighted_box_trace_is_calculated_from_its_kernel (weight : Real) :
    (weightedBoxKernel weight).traceValue = (weight : Complex) := by
  unfold traceValue
  rw [weighted_box_diagonal_is_the_weighted_interval_indicator,
    MeasureTheory.integral_indicator measurableSet_Icc]
  simp

theorem the_weighted_box_has_real_trace (weight : Real) :
    (weightedBoxKernel weight).RealTraceAt := by
  refine ⟨weighted_box_diagonal_is_integrable weight, ?_⟩
  rw [the_weighted_box_trace_is_calculated_from_its_kernel]
  rfl

theorem the_box_preparation_has_unit_trace :
    (weightedBoxKernel 1).UnitTraceAt := by
  exact ⟨weighted_box_diagonal_is_integrable 1,
    by simpa using the_weighted_box_trace_is_calculated_from_its_kernel 1⟩


theorem half_weight_conditioning_recovers_the_box_preparation :
    (weightedBoxKernel (1 / 2)).conditioned = weightedBoxKernel 1 := by
  have weight : (weightedBoxKernel (1 / 2)).weightValue = 1 / 2 := by
    unfold weightValue
    rw [the_weighted_box_trace_is_calculated_from_its_kernel]
    rfl
  funext first second
  unfold conditioned
  rw [weight]
  by_cases firstMember : first ∈ Set.Icc (0 : Real) 1
  all_goals
    by_cases secondMember : second ∈ Set.Icc (0 : Real) 1
    all_goals norm_num [weightedBoxKernel, boxWaveFunction, firstMember, secondMember]

theorem a_half_weight_subensemble_is_not_its_normalized_conditional_kernel :
    ((weightedBoxKernel (1 / 2)).RealTraceAt ∧
      (weightedBoxKernel (1 / 2)).weightValue = 1 / 2 ∧
      (weightedBoxKernel (1 / 2)).conditioned.UnitTraceAt) ∧
      ¬(weightedBoxKernel (1 / 2)).UnitTraceAt := by
  have weight : (weightedBoxKernel (1 / 2)).weightValue = 1 / 2 := by
    unfold weightValue
    rw [the_weighted_box_trace_is_calculated_from_its_kernel]
    rfl
  have positive : 0 < (weightedBoxKernel (1 / 2)).weightValue := by rw [weight]; norm_num
  have subunit : (weightedBoxKernel (1 / 2)).weightValue < 1 := by rw [weight]; norm_num
  exact ⟨⟨the_weighted_box_has_real_trace _, weight,
    positive_real_trace_normalizes_conditioning _ (the_weighted_box_has_real_trace _) positive⟩,
    subunit_weight_is_not_a_normalized_state _ subunit⟩

theorem a_zero_weight_selection_does_not_define_a_unit_trace_conditional :
    ((weightedBoxKernel 0).RealTraceAt ∧
      (weightedBoxKernel 0).weightValue = 0) ∧
      ¬(weightedBoxKernel 0).conditioned.UnitTraceAt := by
  have weight : (weightedBoxKernel 0).weightValue = 0 := by
    unfold weightValue
    rw [the_weighted_box_trace_is_calculated_from_its_kernel]
    rfl
  exact ⟨⟨the_weighted_box_has_real_trace 0, weight⟩,
    zero_weight_cannot_produce_unit_trace _ weight⟩

end
end CoordinateKernel.Countermodels

namespace CoordinateKernel.Countermodels
noncomputable section

def exponentialSelectedKernel (time : Real) : CoordinateKernel :=
  weightedBoxKernel (Real.exp (-time))

theorem the_selected_exponential_kernel_has_its_actual_survival_weight (time : Real) :
    (exponentialSelectedKernel time).weightValue = Real.exp (-time) := by
  unfold exponentialSelectedKernel weightValue
  rw [the_weighted_box_trace_is_calculated_from_its_kernel]
  rfl

theorem normalized_conditioning_does_not_preserve_survival_mass :
    ((exponentialSelectedKernel 0).UnitTraceAt ∧
      (exponentialSelectedKernel 1).RealTraceAt ∧
      0 < (exponentialSelectedKernel 1).weightValue ∧
      (exponentialSelectedKernel 1).conditioned.UnitTraceAt) ∧
      ¬(exponentialSelectedKernel 1).UnitTraceAt := by
  have positive : 0 < (exponentialSelectedKernel 1).weightValue := by
    rw [the_selected_exponential_kernel_has_its_actual_survival_weight]
    exact Real.exp_pos _
  have subunit : (exponentialSelectedKernel 1).weightValue < 1 := by
    rw [the_selected_exponential_kernel_has_its_actual_survival_weight]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨⟨?_, the_weighted_box_has_real_trace _, positive, ?_⟩, ?_⟩
  · simpa [exponentialSelectedKernel] using the_box_preparation_has_unit_trace
  · exact CoordinateKernel.positive_real_trace_normalizes_conditioning _
      (the_weighted_box_has_real_trace _) positive
  · exact CoordinateKernel.subunit_weight_is_not_a_normalized_state _ subunit

theorem a_near_one_upper_bound_does_not_establish_high_survival :
    ((weightedBoxKernel 1).UnitTraceAt ∧
      (weightedBoxKernel (1 / 4)).RealTraceAt ∧
      0 < (weightedBoxKernel (1 / 4)).weightValue ∧
      (weightedBoxKernel (1 / 4)).weightValue ≤ 99 / 100) ∧
      ¬9 / 10 ≤ (weightedBoxKernel (1 / 4)).weightValue := by
  have weight : (weightedBoxKernel (1 / 4)).weightValue = 1 / 4 := by
    unfold weightValue
    rw [the_weighted_box_trace_is_calculated_from_its_kernel]
    rfl
  refine ⟨⟨the_box_preparation_has_unit_trace, the_weighted_box_has_real_trace _, ?_, ?_⟩, ?_⟩
  all_goals rw [weight]; norm_num
end
end CoordinateKernel.Countermodels

namespace SelectiveTrajectoryData.Countermodels

def expandingLowerEndpoint (time : Real) : Real := -time - 1
def expandingUpperEndpoint (time : Real) : Real := time + 1

theorem finite_intervals_do_not_supply_a_common_width_bound :
    (∀ time, 0 ≤ time →
      expandingLowerEndpoint time < expandingUpperEndpoint time ∧
      Bornology.IsBounded (Set.Icc (expandingLowerEndpoint time) (expandingUpperEndpoint time)) ∧
      MeasurableSet (Set.Icc (expandingLowerEndpoint time) (expandingUpperEndpoint time))) ∧
    ¬∃ maximum : Real, ∀ time, 0 ≤ time →
      expandingUpperEndpoint time - expandingLowerEndpoint time ≤ maximum := by
  constructor
  · intro time nonnegative
    refine ⟨?_, Metric.isBounded_Icc _ _, measurableSet_Icc⟩
    unfold expandingLowerEndpoint expandingUpperEndpoint
    linarith
  · rintro ⟨maximum, bound⟩
    have nonnegative : 0 ≤ max maximum 0 + 1 := by
      have := le_max_right maximum (0 : Real)
      linarith
    have atLater := bound (max maximum 0 + 1) nonnegative
    have above := le_max_left maximum (0 : Real)
    unfold expandingLowerEndpoint expandingUpperEndpoint at atLater
    linarith
end SelectiveTrajectoryData.Countermodels

end PhysicsLogic.Papers.GRW1986
