import PhysicsLogic.Framework.FinitePrecisionTrajectoryPredictability
import PhysicsLogic.Paradigm.ComputationalEvidence
import PhysicsLogic.Paradigm.Dynamics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Lorenz 1963

This module parses Edward Lorenz's *Deterministic Nonperiodic Flow*.  It keeps
five logically different parts of the paper separate:

* the phase-space argument that a nonperiodic central trajectory is unstable
  and a nonperiodic noncentral trajectory is not uniformly stable;
* the finite-memory and bounded-step facts about numerical integration;
* the severe three-mode truncation of the convection equations and its stated
  physical scope;
* the finite numerical evidence for irregular, expanding return dynamics,
  explicitly retained as evidence rather than mathematical proof;
* the conditional and qualified transfer from the finite model to atmospheric
  predictability.

The differential-equation, stability, truncation, and numerical calculations
are explicit theorem hypotheses.  The shared finite-precision trajectory
framework is used only for the selected nearby-state divergence route.  It
does not identify deterministic evolution with practical predictability, and
it does not treat the finite model as the atmosphere.

The source-sensitive shared adapter retains Lorenz's central nonperiodic-
instability argument and an explicit bridge selecting a finite-resolution
trajectory witness; it does not infer an exact atmospheric forecast horizon.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Lorenz1963

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ComputationalEvidence
open PhysicsLogic.Paradigm.Dynamics

universe u

structure LorenzTypes where
  System : Type u
  State : Type u
  Trajectory : Type u
  Time : Type u
  Resolution : Type u
  Regime : Type u
  NumericalRun : Type u
  Scheme : Type u
  Parameter : Type u

/-- The paper-local route producing Lorenz's finite-resolution limit. -/
inductive LorenzFinitePrecisionTrajectoryDerivation where
  | centralNonperiodicInstabilityAndFiniteResolutionDivergence
deriving DecidableEq, Repr

/-- Pointwise physical data for the convection equations and Fourier modes. -/
structure LorenzConvectionSourceReadout where
  gravityValue : Real
  thermalExpansionValue : Real
  layerDepthValue : Real
  temperatureDifferenceValue : Real
  kinematicViscosityValue : Real
  thermalDiffusivityValue : Real
  aspectRatioValue : Real
  aspectRatioSquaredValue : Real
  rayleighNumberValue : Real
  criticalRayleighNumberValue : Real
  prandtlNumberValue : Real
  reducedRayleighRatioValue : Real
  geometricBValue : Real
  horizontalCoordinateValue : Real
  verticalCoordinateValue : Real
  physicalTimeValue : Real
  dimensionlessTimeValue : Real
  streamFunctionValue : Real
  temperatureDepartureValue : Real
  xModeValue : Real
  yModeValue : Real
  zModeValue : Real
  vorticityTimeDerivativeValue : Real
  streamVorticityJacobianValue : Real
  streamBiharmonicValue : Real
  temperatureHorizontalDerivativeValue : Real
  temperatureTimeDerivativeValue : Real
  streamTemperatureJacobianValue : Real
  streamHorizontalDerivativeValue : Real
  temperatureLaplacianValue : Real

namespace LorenzConvectionSourceReadout

/--
Journal pp. 134-135, equations (17)-(18), Rayleigh controls `Ra` and `Rc`
in (21)-(22), Fourier modes (23)-(24), and the dimensionless rescalings.
-/
def EquationsAndFourierTruncationAt
    (readout : LorenzConvectionSourceReadout) : Prop :=
  0 < readout.gravityValue ∧
    0 < readout.thermalExpansionValue ∧
    0 < readout.layerDepthValue ∧
    0 < readout.temperatureDifferenceValue ∧
    0 < readout.kinematicViscosityValue ∧
    0 < readout.thermalDiffusivityValue ∧
    0 < readout.aspectRatioValue ∧
    readout.aspectRatioSquaredValue = readout.aspectRatioValue ^ 2 ∧
    readout.vorticityTimeDerivativeValue =
      -readout.streamVorticityJacobianValue +
        readout.kinematicViscosityValue * readout.streamBiharmonicValue +
        readout.gravityValue * readout.thermalExpansionValue *
          readout.temperatureHorizontalDerivativeValue ∧
    readout.temperatureTimeDerivativeValue =
      -readout.streamTemperatureJacobianValue +
        (readout.temperatureDifferenceValue / readout.layerDepthValue) *
          readout.streamHorizontalDerivativeValue +
        readout.thermalDiffusivityValue * readout.temperatureLaplacianValue ∧
    readout.rayleighNumberValue =
      readout.gravityValue * readout.thermalExpansionValue *
        readout.layerDepthValue ^ 3 * readout.temperatureDifferenceValue /
          (readout.kinematicViscosityValue * readout.thermalDiffusivityValue) ∧
    readout.criticalRayleighNumberValue =
      Real.pi ^ 4 * (1 + readout.aspectRatioSquaredValue) ^ 3 /
        readout.aspectRatioSquaredValue ∧
    readout.prandtlNumberValue =
      readout.kinematicViscosityValue / readout.thermalDiffusivityValue ∧
    readout.reducedRayleighRatioValue =
      readout.rayleighNumberValue / readout.criticalRayleighNumberValue ∧
    readout.geometricBValue = 4 / (1 + readout.aspectRatioSquaredValue) ∧
    readout.dimensionlessTimeValue =
      Real.pi ^ 2 / readout.layerDepthValue ^ 2 *
        (1 + readout.aspectRatioSquaredValue) *
          readout.thermalDiffusivityValue * readout.physicalTimeValue ∧
    readout.aspectRatioValue /
        ((1 + readout.aspectRatioSquaredValue) *
          readout.thermalDiffusivityValue) * readout.streamFunctionValue =
      readout.xModeValue * Real.sqrt 2 *
        Real.sin (Real.pi * readout.aspectRatioValue *
          readout.horizontalCoordinateValue / readout.layerDepthValue) *
        Real.sin (Real.pi * readout.verticalCoordinateValue /
          readout.layerDepthValue) ∧
    (Real.pi * readout.rayleighNumberValue /
        (readout.criticalRayleighNumberValue *
          readout.temperatureDifferenceValue)) *
        readout.temperatureDepartureValue =
      readout.yModeValue * Real.sqrt 2 *
        Real.cos (Real.pi * readout.aspectRatioValue *
          readout.horizontalCoordinateValue / readout.layerDepthValue) *
        Real.sin (Real.pi * readout.verticalCoordinateValue /
          readout.layerDepthValue) -
        readout.zModeValue *
          Real.sin (2 * Real.pi * readout.verticalCoordinateValue /
            readout.layerDepthValue)

end LorenzConvectionSourceReadout

/-- Source-valued linearization, equilibria, and phase-volume readouts. -/
structure LorenzLinearizationSourceReadout where
  sigmaValue : Real
  rayleighRatioValue : Real
  geometricBValue : Real
  xValue : Real
  yValue : Real
  zValue : Real
  jacobian11Value : Real
  jacobian12Value : Real
  jacobian13Value : Real
  jacobian21Value : Real
  jacobian22Value : Real
  jacobian23Value : Real
  jacobian31Value : Real
  jacobian32Value : Real
  jacobian33Value : Real
  divergenceValue : Real
  initialPhaseVolumeValue : Real
  phaseVolumeDerivativeValue : Real
  elapsedDimensionlessTimeValue : Real
  finalPhaseVolumeValue : Real
  initialTrajectorySeparationValue : Real
  finalTrajectorySeparationValue : Real
  positiveSteadyXValue : Real
  positiveSteadyYValue : Real
  positiveSteadyZValue : Real
  negativeSteadyXValue : Real
  negativeSteadyYValue : Real
  negativeSteadyZValue : Real
  onsetRayleighRatioValue : Real
  steadyConvectionInstabilityRatioValue : Real
  originCharacteristicPolynomialValueAt : Real → Real
  convectiveCharacteristicPolynomialValueAt : Real → Real

namespace LorenzLinearizationSourceReadout

/-- Journal pp. 135-136, equations (29)-(34), and p. 140 equation (37). -/
def LinearizedSteadyDynamicsAt
    (readout : LorenzLinearizationSourceReadout) : Prop :=
  0 < readout.sigmaValue ∧
    0 < readout.geometricBValue ∧
    1 < readout.rayleighRatioValue ∧
    readout.geometricBValue + 1 < readout.sigmaValue ∧
    readout.jacobian11Value = -readout.sigmaValue ∧
    readout.jacobian12Value = readout.sigmaValue ∧
    readout.jacobian13Value = 0 ∧
    readout.jacobian21Value = readout.rayleighRatioValue - readout.zValue ∧
    readout.jacobian22Value = -1 ∧
    readout.jacobian23Value = -readout.xValue ∧
    readout.jacobian31Value = readout.yValue ∧
    readout.jacobian32Value = readout.xValue ∧
    readout.jacobian33Value = -readout.geometricBValue ∧
    readout.divergenceValue =
      -(readout.sigmaValue + readout.geometricBValue + 1) ∧
    0 < readout.initialPhaseVolumeValue ∧
    readout.phaseVolumeDerivativeValue =
      readout.divergenceValue * readout.initialPhaseVolumeValue ∧
    0 < readout.elapsedDimensionlessTimeValue ∧
    readout.finalPhaseVolumeValue =
      Real.exp (readout.divergenceValue *
        readout.elapsedDimensionlessTimeValue) *
          readout.initialPhaseVolumeValue ∧
    readout.onsetRayleighRatioValue = 1 ∧
    0 < readout.positiveSteadyXValue ∧
    readout.positiveSteadyYValue = readout.positiveSteadyXValue ∧
    readout.positiveSteadyXValue ^ 2 =
      readout.geometricBValue * (readout.rayleighRatioValue - 1) ∧
    readout.positiveSteadyZValue = readout.rayleighRatioValue - 1 ∧
    readout.negativeSteadyXValue = -readout.positiveSteadyXValue ∧
    readout.negativeSteadyYValue = -readout.positiveSteadyYValue ∧
    readout.negativeSteadyZValue = readout.positiveSteadyZValue ∧
    (∀ eigenvalue,
      readout.originCharacteristicPolynomialValueAt eigenvalue =
        (eigenvalue + readout.geometricBValue) *
          (eigenvalue ^ 2 + (readout.sigmaValue + 1) * eigenvalue +
            readout.sigmaValue * (1 - readout.rayleighRatioValue))) ∧
    (∀ eigenvalue,
      readout.convectiveCharacteristicPolynomialValueAt eigenvalue =
        eigenvalue ^ 3 +
          (readout.sigmaValue + readout.geometricBValue + 1) *
            eigenvalue ^ 2 +
          (readout.rayleighRatioValue + readout.sigmaValue) *
            readout.geometricBValue * eigenvalue +
          2 * readout.sigmaValue * readout.geometricBValue *
            (readout.rayleighRatioValue - 1)) ∧
    readout.steadyConvectionInstabilityRatioValue =
      readout.sigmaValue *
        (readout.sigmaValue + readout.geometricBValue + 3) /
          (readout.sigmaValue - readout.geometricBValue - 1)

def PhaseVolumeContractsAt
    (readout : LorenzLinearizationSourceReadout) : Prop :=
  0 < readout.initialPhaseVolumeValue ∧
    0 < readout.finalPhaseVolumeValue ∧
      readout.finalPhaseVolumeValue < readout.initialPhaseVolumeValue

def SelectedTrajectorySeparationContractsAt
    (readout : LorenzLinearizationSourceReadout) : Prop :=
  readout.finalTrajectorySeparationValue ≤
    readout.initialTrajectorySeparationValue

/-- The exact divergence and exponential law entail genuine volume loss. -/
theorem source_linearization_and_volume_law_imply_phase_volume_contraction
    (readout : LorenzLinearizationSourceReadout)
    (source : readout.LinearizedSteadyDynamicsAt) :
    readout.PhaseVolumeContractsAt := by
  rcases source with
    ⟨sigmaPositive, bPositive, _, _, _, _, _, _, _, _, _, _, _, divergence,
      initialPositive, _, elapsedPositive, volumeLaw, _⟩
  have divergenceNegative : readout.divergenceValue < 0 := by
    rw [divergence]
    linarith
  have exponentNegative :
      readout.divergenceValue * readout.elapsedDimensionlessTimeValue < 0 :=
    mul_neg_of_neg_of_pos divergenceNegative elapsedPositive
  have factorPositive :=
    Real.exp_pos
      (readout.divergenceValue * readout.elapsedDimensionlessTimeValue)
  have factorBelowOne := Real.exp_lt_one_iff.mpr exponentNegative
  refine ⟨initialPositive, ?_, ?_⟩
  · rw [volumeLaw]
    exact mul_pos factorPositive initialPositive
  · rw [volumeLaw]
    have positiveGap :=
      mul_pos (sub_pos.mpr factorBelowOne) initialPositive
    nlinarith

end LorenzLinearizationSourceReadout

/-- Finite empirical evidence and the explicitly idealized p. 139 map. -/
structure LorenzIdealizedReturnMapReadout where
  nextMaximumAt : Real → Option Real
  observedIntegrationStepCount : Nat
  idealizedLeftSlopeValue : Real
  idealizedRightSlopeValue : Real
  exactSurrogateIdentifiedWithEmpiricalFlow : Bool
  physicalNonperiodicityMathematicallyProven : Bool

namespace LorenzIdealizedReturnMapReadout

/-- Equation (35) is undefined at its midpoint and outside its unit domain. -/
noncomputable def printedTentMap (maximum : Real) : Option Real :=
  if 0 ≤ maximum ∧ maximum ≤ 1 then
    if maximum < (1 / 2 : Real) then
      some (2 * maximum)
    else if maximum = (1 / 2 : Real) then
      none
    else
      some (2 - 2 * maximum)
  else
    none

/-- Exact surrogate dynamics never certify the numerically integrated flow. -/
def EquationThirtyFiveIdealizationAt
    (readout : LorenzIdealizedReturnMapReadout) : Prop :=
  (∀ maximum, 0 ≤ maximum → maximum < (1 / 2 : Real) →
    readout.nextMaximumAt maximum = some (2 * maximum)) ∧
    readout.nextMaximumAt (1 / 2 : Real) = none ∧
    (∀ maximum, (1 / 2 : Real) < maximum → maximum ≤ 1 →
      readout.nextMaximumAt maximum = some (2 - 2 * maximum)) ∧
    readout.idealizedLeftSlopeValue = 2 ∧
    readout.idealizedRightSlopeValue = -2 ∧
    readout.observedIntegrationStepCount = 6000 ∧
    readout.exactSurrogateIdentifiedWithEmpiricalFlow = false ∧
    readout.physicalNonperiodicityMathematicallyProven = false

end LorenzIdealizedReturnMapReadout

/--
Paper-local physical data and proposition-valued semantics.  No field carries
a proof of a desired conclusion.
-/
structure LorenzFramework (T : LorenzTypes) where
  finiteHydrodynamicSystem : T.System
  reducedConvectionModel : T.System
  atmosphere : T.System

  selectedTrajectory : T.Trajectory
  limitingTrajectory : T.Trajectory
  referenceInitialState : T.State
  comparisonInitialState : T.State
  referenceFinalState : T.State
  comparisonFinalState : T.State
  selectedTime : T.Time
  inputResolution : T.Resolution
  predictionResolution : T.Resolution

  selectedRun : T.NumericalRun
  selectedReducedState : T.State
  numericalInitialState : T.State
  forwardScheme : T.Scheme
  centeredDifferenceScheme : T.Scheme
  selectedTimeStep : T.Parameter
  sigma : T.Parameter
  rayleighRatio : T.Parameter
  geometricParameter : T.Parameter

  finiteModelRegime : T.Regime
  numericalRegime : T.Regime
  nearOnsetRegime : T.Regime
  strongConvectionRegime : T.Regime
  atmosphericRegime : T.Regime

  stateInSystemAt : T.State → T.System → T.Regime → Prop
  xValueAt : T.State → Real
  yValueAt : T.State → Real
  zValueAt : T.State → Real
  xDerivativeValueAt : T.State → Real
  yDerivativeValueAt : T.State → Real
  zDerivativeValueAt : T.State → Real
  parameterValueAt : T.Parameter → Real
  convectionSourceReadout : LorenzConvectionSourceReadout
  linearizationSourceReadout : LorenzLinearizationSourceReadout
  idealizedReturnMapReadout : LorenzIdealizedReturnMapReadout

  validFiniteModelAt : T.System → T.Regime → Prop
  finiteDimensionalAt : T.System → T.Regime → Prop
  deterministicEvolutionAt : T.System → T.Regime → Prop
  forcedDissipativeAt : T.System → T.Regime → Prop
  boundedPhaseRegionAt : T.System → T.Regime → Prop

  centralTrajectoryAt : T.Trajectory → T.System → T.Regime → Prop
  stableTrajectoryAt : T.Trajectory → T.System → T.Regime → Prop
  uniformlyStableTrajectoryAt : T.Trajectory → T.System → T.Regime → Prop
  quasiPeriodicTrajectoryAt : T.Trajectory → T.System → T.Regime → Prop
  nonperiodicTrajectoryAt : T.Trajectory → T.System → T.Regime → Prop
  trajectoryLimitsToAt :
    T.Trajectory → T.Trajectory → T.System → T.Regime → Prop

  admissibleInitialStateAt : T.System → T.State → T.Regime → Prop
  finiteResolutionSpecificationAt :
    T.System → T.Resolution → T.Regime → Prop
  initialStatesCompatibleAt :
    T.State → T.State → T.Resolution → T.Regime → Prop
  trajectoryAt :
    T.System → T.State → T.Time → T.State → T.Regime → Prop
  statesSeparatedBeyondAt :
    T.State → T.State → T.Resolution → T.Regime → Prop
  pointPredictionReliableAt :
    T.System → T.State → T.Time → T.Resolution → T.Resolution →
      T.Regime → Prop

  finitePrecisionRunAt : T.NumericalRun → T.System → T.Regime → Prop
  finiteStateMemoryAt : T.NumericalRun → T.System → T.Regime → Prop
  deterministicUpdateAt : T.Scheme → T.System → T.Regime → Prop
  boundedNumericalRunAt : T.NumericalRun → T.System → T.Regime → Prop
  eventuallyPeriodicRunAt : T.NumericalRun → T.System → T.Regime → Prop
  timeStepSmallEnoughAt : T.Parameter → T.System → T.Regime → Prop
  schemeDeterminesUniqueFutureAt : T.Scheme → T.System → T.Regime → Prop

  hydrodynamicEquationsTruncatedToAt :
    T.System → T.System → T.Regime → Prop
  variablesRetainConvectionMeaningAt : T.System → T.Regime → Prop
  phaseVolumeContractsAt : T.System → T.Regime → Prop
  threeSteadyStatesAt : T.System → T.Regime → Prop
  physicallyRepresentsNearOnsetAt :
    T.System → T.System → T.Regime → Prop
  strongConvectionFidelityEstablishedAt :
    T.System → T.System → T.Regime → Prop

  parametersSelectedAt :
    T.Parameter → T.Parameter → T.Parameter → T.System → T.Regime → Prop
  numericalTrajectoryCalculatedAt :
    T.NumericalRun → T.System → T.Regime → Prop
  irregularTransitionsObservedAt :
    T.NumericalRun → T.System → T.Regime → Prop
  returnMapCalculatedAt : T.NumericalRun → T.System → T.Regime → Prop
  expandingReturnMapAt : T.NumericalRun → T.System → T.Regime → Prop
  selectedTrajectoriesUnstableAt :
    T.NumericalRun → T.System → T.Regime → Prop
  nonperiodicFlowSupportedAt : T.NumericalRun → T.System → T.Regime → Prop
  nonperiodicFlowMathematicallyProvenAt :
    T.NumericalRun → T.System → T.Regime → Prop

  finiteDimensionalDescriptionEstablishedAt :
    T.System → T.Regime → Prop
  deterministicDescriptionEstablishedAt :
    T.System → T.Regime → Prop
  nonperiodicityEstablishedAt : T.System → T.Regime → Prop
  observationalErrorInevitableAt : T.System → T.Regime → Prop
  analogueRecurrenceEstablishedAt : T.System → T.Regime → Prop
  forecastHorizonIdentifiedAt : T.System → T.Regime → Prop

variable {T : LorenzTypes}

namespace LorenzFramework

/--
Lorenz's parameter `b = 4 / (1 + a^2)` below equations (25)-(27).
`geometricParameter` stores the selected value of `a^2`.
-/
noncomputable def lorenzBValue (framework : LorenzFramework T) : Real :=
  4 / (1 + framework.parameterValueAt framework.geometricParameter)

/--
The sign domain stated for the dimensionless convection parameters.  It also
keeps the denominator in Lorenz's definition of `b` away from zero.
-/
def LorenzParameterDomain (framework : LorenzFramework T) : Prop :=
  0 < framework.parameterValueAt framework.sigma ∧
    0 < framework.parameterValueAt framework.rayleighRatio ∧
      0 ≤ framework.parameterValueAt framework.geometricParameter

/--
Journal p. 135, equations (25)-(27), at one state of the reduced convection
system.  The derivatives are with respect to Lorenz's dimensionless time
`τ`; no differential-equation existence theorem is imported here.
-/
def ThreeModeEquationsAt
    (framework : LorenzFramework T) (state : T.State) : Prop :=
  framework.xDerivativeValueAt state =
      -(framework.parameterValueAt framework.sigma *
          framework.xValueAt state) +
        framework.parameterValueAt framework.sigma *
          framework.yValueAt state ∧
    framework.yDerivativeValueAt state =
      -(framework.xValueAt state * framework.zValueAt state) +
        framework.parameterValueAt framework.rayleighRatio *
          framework.xValueAt state -
          framework.yValueAt state ∧
      framework.zDerivativeValueAt state =
        framework.xValueAt state * framework.yValueAt state -
          framework.lorenzBValue * framework.zValueAt state

/--
The old label-only three-mode predicate is now the actual global equation
claim: the selected reduced model, in its near-onset regime, satisfies
Lorenz's equations (25)-(27) at every state belonging to that model.
-/
def threeModeSystemAt
    (framework : LorenzFramework T) (system : T.System)
    (regime : T.Regime) : Prop :=
  system = framework.reducedConvectionModel ∧
    regime = framework.nearOnsetRegime ∧
      framework.LorenzParameterDomain ∧
        framework.stateInSystemAt framework.selectedReducedState system regime ∧
          ∀ state,
            framework.stateInSystemAt state system regime →
              framework.ThreeModeEquationsAt state

/--
Journal p. 136 numerical choices: `σ = 10`, `r = 28`,
`a^2 = 1/2` (hence `b = 8/3`), `Δτ = .01`, and initial
`(X,Y,Z) = (0,1,0)`.
-/
def NumericalValueSetup (framework : LorenzFramework T) : Prop :=
  framework.stateInSystemAt framework.numericalInitialState
      framework.reducedConvectionModel framework.numericalRegime ∧
    framework.parameterValueAt framework.sigma = 10 ∧
      framework.parameterValueAt framework.rayleighRatio = 28 ∧
        framework.parameterValueAt framework.geometricParameter = (1 : Real) / 2 ∧
          framework.lorenzBValue = (8 : Real) / 3 ∧
            framework.parameterValueAt framework.selectedTimeStep =
                (1 : Real) / 100 ∧
              framework.xValueAt framework.numericalInitialState = 0 ∧
                framework.yValueAt framework.numericalInitialState = 1 ∧
                  framework.zValueAt framework.numericalInitialState = 0

/-- The selected convection equations retain their dimensional origin. -/
def SourceConvectionReductionAt (framework : LorenzFramework T) : Prop :=
  framework.convectionSourceReadout.EquationsAndFourierTruncationAt ∧
    framework.convectionSourceReadout.prandtlNumberValue =
      framework.parameterValueAt framework.sigma ∧
    framework.convectionSourceReadout.reducedRayleighRatioValue =
      framework.parameterValueAt framework.rayleighRatio ∧
    framework.convectionSourceReadout.aspectRatioSquaredValue =
      framework.parameterValueAt framework.geometricParameter ∧
    framework.convectionSourceReadout.geometricBValue = framework.lorenzBValue ∧
    framework.convectionSourceReadout.xModeValue =
      framework.xValueAt framework.selectedReducedState ∧
    framework.convectionSourceReadout.yModeValue =
      framework.yValueAt framework.selectedReducedState ∧
    framework.convectionSourceReadout.zModeValue =
      framework.zValueAt framework.selectedReducedState

/-- The selected Jacobian and equilibria use the actual reduced parameters. -/
def SourceLinearizedStabilityAt (framework : LorenzFramework T) : Prop :=
  framework.linearizationSourceReadout.LinearizedSteadyDynamicsAt ∧
    framework.linearizationSourceReadout.sigmaValue =
      framework.parameterValueAt framework.sigma ∧
    framework.linearizationSourceReadout.rayleighRatioValue =
      framework.parameterValueAt framework.rayleighRatio ∧
    framework.linearizationSourceReadout.geometricBValue =
      framework.lorenzBValue ∧
    framework.linearizationSourceReadout.xValue =
      framework.xValueAt framework.numericalInitialState ∧
    framework.linearizationSourceReadout.yValue =
      framework.yValueAt framework.numericalInitialState ∧
    framework.linearizationSourceReadout.zValue =
      framework.zValueAt framework.numericalInitialState

/-- Equation (35) remains an idealized partial map, not the empirical flow. -/
def SourceIdealizedReturnMapAt (framework : LorenzFramework T) : Prop :=
  framework.idealizedReturnMapReadout.EquationThirtyFiveIdealizationAt

/-- The numerical run is above the convective steady-state instability. -/
def SelectedNumericalInstabilityAt (framework : LorenzFramework T) : Prop :=
  framework.SourceLinearizedStabilityAt ∧
    framework.linearizationSourceReadout.steadyConvectionInstabilityRatioValue =
      (470 : Real) / 19 ∧
    framework.linearizationSourceReadout.steadyConvectionInstabilityRatioValue <
      framework.linearizationSourceReadout.rayleighRatioValue ∧
    framework.linearizationSourceReadout.positiveSteadyXValue =
      6 * Real.sqrt 2 ∧
    framework.linearizationSourceReadout.positiveSteadyYValue =
      6 * Real.sqrt 2 ∧
    framework.linearizationSourceReadout.positiveSteadyZValue = 27 ∧
    framework.linearizationSourceReadout.negativeSteadyXValue =
      -(6 * Real.sqrt 2) ∧
    framework.linearizationSourceReadout.negativeSteadyYValue =
      -(6 * Real.sqrt 2) ∧
    framework.linearizationSourceReadout.negativeSteadyZValue = 27 ∧
    framework.linearizationSourceReadout.divergenceValue = -(41 : Real) / 3 ∧
    framework.linearizationSourceReadout.elapsedDimensionlessTimeValue =
      (7 : Real) / 10 ∧
    framework.linearizationSourceReadout.finalPhaseVolumeValue =
      Real.exp (-(287 : Real) / 30) *
        framework.linearizationSourceReadout.initialPhaseVolumeValue

/-- The p. 136 threshold follows from equation (34), not from its label. -/
theorem selected_parameter_values_derive_steady_convection_instability_threshold
    (framework : LorenzFramework T)
    (source : framework.SourceLinearizedStabilityAt)
    (selected : framework.NumericalValueSetup) :
    framework.linearizationSourceReadout.steadyConvectionInstabilityRatioValue =
        (470 : Real) / 19 ∧
      framework.linearizationSourceReadout.steadyConvectionInstabilityRatioValue <
        framework.linearizationSourceReadout.rayleighRatioValue := by
  have sigmaValue : framework.linearizationSourceReadout.sigmaValue = 10 :=
    source.2.1.trans selected.2.1
  have rayleighValue :
      framework.linearizationSourceReadout.rayleighRatioValue = 28 :=
    source.2.2.1.trans selected.2.2.1
  have geometricValue :
      framework.linearizationSourceReadout.geometricBValue =
        (8 : Real) / 3 :=
    source.2.2.2.1.trans selected.2.2.2.2.1
  rcases source.1 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, thresholdFormula⟩
  have threshold :
      framework.linearizationSourceReadout.steadyConvectionInstabilityRatioValue =
        (470 : Real) / 19 := by
    rw [sigmaValue, geometricValue] at thresholdFormula
    convert thresholdFormula using 1
    norm_num
  refine ⟨threshold, ?_⟩
  rw [threshold, rayleighValue]
  norm_num

/-- Rayleigh's selected aspect ratio gives the source's exact onset value. -/
theorem selected_geometry_derives_original_critical_rayleigh_number
    (framework : LorenzFramework T)
    (source : framework.SourceConvectionReductionAt)
    (selected : framework.NumericalValueSetup) :
    framework.convectionSourceReadout.criticalRayleighNumberValue =
      27 * Real.pi ^ 4 / 4 := by
  have aspectSquared :
      framework.convectionSourceReadout.aspectRatioSquaredValue =
        (1 : Real) / 2 :=
    source.2.2.2.1.trans selected.2.2.2.1
  rcases source.1 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, criticalRayleigh, _⟩
  rw [aspectSquared] at criticalRayleigh
  calc
    framework.convectionSourceReadout.criticalRayleighNumberValue =
        Real.pi ^ 4 * (1 + (1 : Real) / 2) ^ 3 / ((1 : Real) / 2) :=
      criticalRayleigh
    _ = 27 * Real.pi ^ 4 / 4 := by ring

def finiteModelDynamics (framework : LorenzFramework T) :
    Dynamics T.State T.Time where
  evolves := fun time initial final =>
    framework.trajectoryAt framework.finiteHydrodynamicSystem
      initial time final framework.finiteModelRegime

def finiteModelPredictiveAccess (framework : LorenzFramework T) :
    PredictiveAccess T.State T.Time where
  evolves := framework.finiteModelDynamics.evolves
  successorPredictable := fun time state =>
    framework.pointPredictionReliableAt framework.finiteHydrodynamicSystem
      state time framework.inputResolution framework.predictionResolution
        framework.finiteModelRegime

def CentralNonperiodicSetup (framework : LorenzFramework T) : Prop :=
  framework.validFiniteModelAt
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    framework.finiteDimensionalAt
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    framework.deterministicEvolutionAt
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    framework.centralTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    framework.nonperiodicTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime

def CentralTrajectoryOwnLimitBridge
    (framework : LorenzFramework T) : Prop :=
  framework.centralTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime →
    framework.trajectoryLimitsToAt framework.selectedTrajectory
      framework.selectedTrajectory framework.finiteHydrodynamicSystem
        framework.finiteModelRegime

def StableLimitQuasiPeriodicityCalculation
    (framework : LorenzFramework T) : Prop :=
  ∀ trajectory limit,
    framework.trajectoryLimitsToAt trajectory limit
        framework.finiteHydrodynamicSystem framework.finiteModelRegime →
      framework.stableTrajectoryAt limit framework.finiteHydrodynamicSystem
          framework.finiteModelRegime →
        framework.quasiPeriodicTrajectoryAt trajectory
          framework.finiteHydrodynamicSystem framework.finiteModelRegime

def NonperiodicityExclusionBridge
    (framework : LorenzFramework T) : Prop :=
  ∀ trajectory,
    framework.nonperiodicTrajectoryAt trajectory
        framework.finiteHydrodynamicSystem framework.finiteModelRegime →
      ¬framework.quasiPeriodicTrajectoryAt trajectory
        framework.finiteHydrodynamicSystem framework.finiteModelRegime

theorem central_nonperiodic_trajectory_is_unstable
    (framework : LorenzFramework T)
    (setup : framework.CentralNonperiodicSetup)
    (ownLimit : framework.CentralTrajectoryOwnLimitBridge)
    (calculation : framework.StableLimitQuasiPeriodicityCalculation)
    (exclusion : framework.NonperiodicityExclusionBridge) :
    ¬framework.stableTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime := by
  intro stable
  have limit :=
    ownLimit setup.2.2.2.1
  have quasi :=
    calculation framework.selectedTrajectory framework.selectedTrajectory
      limit stable
  exact exclusion framework.selectedTrajectory setup.2.2.2.2 quasi

def NoncentralNonperiodicSetup (framework : LorenzFramework T) : Prop :=
  framework.validFiniteModelAt
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    framework.nonperiodicTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    ¬framework.centralTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime

def UniformStabilityLimitCalculation
    (framework : LorenzFramework T) : Prop :=
  framework.uniformlyStableTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime →
    framework.trajectoryLimitsToAt framework.selectedTrajectory
        framework.limitingTrajectory framework.finiteHydrodynamicSystem
          framework.finiteModelRegime ∧
      framework.stableTrajectoryAt framework.limitingTrajectory
        framework.finiteHydrodynamicSystem framework.finiteModelRegime

theorem noncentral_nonperiodic_trajectory_is_not_uniformly_stable
    (framework : LorenzFramework T)
    (setup : framework.NoncentralNonperiodicSetup)
    (limitCalculation : framework.UniformStabilityLimitCalculation)
    (quasiCalculation : framework.StableLimitQuasiPeriodicityCalculation)
    (exclusion : framework.NonperiodicityExclusionBridge) :
    ¬framework.uniformlyStableTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime := by
  intro uniformlyStable
  rcases limitCalculation uniformlyStable with ⟨limitsTo, stableLimit⟩
  have quasi :=
    quasiCalculation framework.selectedTrajectory framework.limitingTrajectory
      limitsTo stableLimit
  exact exclusion framework.selectedTrajectory setup.2.1 quasi

def FinitePrecisionTrajectorySetup
    (framework : LorenzFramework T) : Prop :=
  framework.validFiniteModelAt
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    framework.deterministicEvolutionAt
      framework.finiteHydrodynamicSystem framework.finiteModelRegime ∧
    framework.admissibleInitialStateAt framework.finiteHydrodynamicSystem
      framework.referenceInitialState framework.finiteModelRegime ∧
    framework.admissibleInitialStateAt framework.finiteHydrodynamicSystem
      framework.comparisonInitialState framework.finiteModelRegime ∧
    framework.finiteResolutionSpecificationAt
      framework.finiteHydrodynamicSystem framework.inputResolution
        framework.finiteModelRegime ∧
    framework.initialStatesCompatibleAt framework.referenceInitialState
      framework.comparisonInitialState framework.inputResolution
        framework.finiteModelRegime

/--
The paper's deterministic-equation assertion is realized as uniqueness of the
paper-local trajectory relation. It remains an explicit semantic bridge rather
than following from the word `deterministic` alone.
-/
def FiniteModelDeterminismRealization
    (framework : LorenzFramework T) : Prop :=
  framework.deterministicEvolutionAt
      framework.finiteHydrodynamicSystem framework.finiteModelRegime →
    framework.finiteModelDynamics.ForwardDeterministic

def FinitePrecisionDivergenceCalculation
    (framework : LorenzFramework T) : Prop :=
  framework.FinitePrecisionTrajectorySetup →
    framework.trajectoryAt framework.finiteHydrodynamicSystem
        framework.referenceInitialState framework.selectedTime
          framework.referenceFinalState framework.finiteModelRegime ∧
      framework.trajectoryAt framework.finiteHydrodynamicSystem
        framework.comparisonInitialState framework.selectedTime
          framework.comparisonFinalState framework.finiteModelRegime ∧
      framework.statesSeparatedBeyondAt framework.referenceFinalState
        framework.comparisonFinalState framework.predictionResolution
          framework.finiteModelRegime

/-!
The central nonperiodic-instability theorem does not by itself select a
finite observation time or resolution. This explicit paper-local bridge
supplies the corresponding calculated trajectory pair without pretending
that the asymptotic instability statement fixes an exact forecast horizon.
-/
def CentralInstabilityFiniteResolutionWitnessBridge
    (framework : LorenzFramework T) : Prop :=
  (¬framework.stableTrajectoryAt framework.selectedTrajectory
      framework.finiteHydrodynamicSystem framework.finiteModelRegime) →
    framework.FinitePrecisionDivergenceCalculation

def PointPredictionReliabilityBridge
    (framework : LorenzFramework T) : Prop :=
  framework.FinitePrecisionTrajectorySetup →
    framework.pointPredictionReliableAt framework.finiteHydrodynamicSystem
        framework.referenceInitialState framework.selectedTime
          framework.inputResolution framework.predictionResolution
            framework.finiteModelRegime →
      ¬∃ referenceFinal comparisonFinal,
        framework.trajectoryAt framework.finiteHydrodynamicSystem
            framework.referenceInitialState framework.selectedTime
              referenceFinal framework.finiteModelRegime ∧
          framework.trajectoryAt framework.finiteHydrodynamicSystem
            framework.comparisonInitialState framework.selectedTime
              comparisonFinal framework.finiteModelRegime ∧
          framework.statesSeparatedBeyondAt referenceFinal comparisonFinal
            framework.predictionResolution framework.finiteModelRegime

theorem finite_precision_divergence_limits_point_prediction
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (calculation : framework.FinitePrecisionDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.deterministicEvolutionAt framework.finiteHydrodynamicSystem
        framework.finiteModelRegime ∧
      framework.trajectoryAt framework.finiteHydrodynamicSystem
        framework.referenceInitialState framework.selectedTime
          framework.referenceFinalState framework.finiteModelRegime ∧
      framework.trajectoryAt framework.finiteHydrodynamicSystem
        framework.comparisonInitialState framework.selectedTime
          framework.comparisonFinalState framework.finiteModelRegime ∧
      framework.statesSeparatedBeyondAt framework.referenceFinalState
        framework.comparisonFinalState framework.predictionResolution
          framework.finiteModelRegime ∧
      ¬framework.pointPredictionReliableAt framework.finiteHydrodynamicSystem
        framework.referenceInitialState framework.selectedTime
          framework.inputResolution framework.predictionResolution
            framework.finiteModelRegime := by
  have divergence := calculation setup
  refine ⟨setup.2.1, divergence.1, divergence.2.1, divergence.2.2, ?_⟩
  intro reliable
  exact
    bridge setup reliable
      ⟨framework.referenceFinalState, framework.comparisonFinalState,
        divergence⟩

theorem finite_deterministic_flow_realizes_unique_but_unpredictable_evolution
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization)
    (calculation : framework.FinitePrecisionDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.finiteModelPredictiveAccess
      |>.UniqueButUnpredictableAt
        framework.selectedTime framework.referenceInitialState := by
  have result :=
    framework.finite_precision_divergence_limits_point_prediction
      setup calculation bridge
  have existence :
      framework.finiteModelDynamics.HasForwardEvolutionAt
        framework.selectedTime framework.referenceInitialState :=
    ⟨framework.referenceFinalState, result.2.1⟩
  have unique :
      framework.finiteModelDynamics.UniqueForwardEvolutionAt
        framework.selectedTime framework.referenceInitialState :=
    forward_existence_and_determinism_establish_unique_evolution_at
      framework.finiteModelDynamics framework.selectedTime
        framework.referenceInitialState existence (determinism setup.2.1)
  constructor
  · simpa [finiteModelPredictiveAccess] using unique
  · simpa [finiteModelPredictiveAccess] using result.2.2.2.2

def NumericalMethodSetup (framework : LorenzFramework T) : Prop :=
  framework.finitePrecisionRunAt framework.selectedRun
      framework.reducedConvectionModel framework.numericalRegime ∧
    framework.finiteStateMemoryAt framework.selectedRun
      framework.reducedConvectionModel framework.numericalRegime ∧
    framework.deterministicUpdateAt framework.forwardScheme
      framework.reducedConvectionModel framework.numericalRegime ∧
    framework.timeStepSmallEnoughAt framework.selectedTimeStep
      framework.reducedConvectionModel framework.numericalRegime

def FiniteMemoryRecurrenceCalculation
    (framework : LorenzFramework T) : Prop :=
  framework.NumericalMethodSetup →
    framework.boundedNumericalRunAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime →
      framework.eventuallyPeriodicRunAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime

def DissipativeStepBoundCalculation
    (framework : LorenzFramework T) : Prop :=
  framework.NumericalMethodSetup →
    framework.boundedNumericalRunAt framework.selectedRun
      framework.reducedConvectionModel framework.numericalRegime

def CenteredDifferenceFailureCalculation
    (framework : LorenzFramework T) : Prop :=
  framework.NumericalMethodSetup →
    ¬framework.schemeDeterminesUniqueFutureAt
      framework.centeredDifferenceScheme framework.reducedConvectionModel
        framework.numericalRegime

theorem finite_numerical_method_has_recurrence_bound_and_scheme_scope
    (framework : LorenzFramework T)
    (setup : framework.NumericalMethodSetup)
    (recurrence : framework.FiniteMemoryRecurrenceCalculation)
    (bounded : framework.DissipativeStepBoundCalculation)
    (centered : framework.CenteredDifferenceFailureCalculation) :
    framework.eventuallyPeriodicRunAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.boundedNumericalRunAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      ¬framework.schemeDeterminesUniqueFutureAt
        framework.centeredDifferenceScheme framework.reducedConvectionModel
          framework.numericalRegime :=
  have boundedRun := bounded setup
  ⟨recurrence setup boundedRun, boundedRun, centered setup⟩

def ThreeModeReductionSetup (framework : LorenzFramework T) : Prop :=
  framework.validFiniteModelAt framework.reducedConvectionModel
      framework.nearOnsetRegime ∧
    framework.hydrodynamicEquationsTruncatedToAt
      framework.finiteHydrodynamicSystem framework.reducedConvectionModel
        framework.nearOnsetRegime

def ThreeModeReductionCalculation
    (framework : LorenzFramework T) : Prop :=
  framework.ThreeModeReductionSetup →
    framework.threeModeSystemAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.variablesRetainConvectionMeaningAt
        framework.reducedConvectionModel framework.nearOnsetRegime ∧
      framework.forcedDissipativeAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.boundedPhaseRegionAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.phaseVolumeContractsAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.threeSteadyStatesAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.SourceConvectionReductionAt ∧
      framework.SourceLinearizedStabilityAt

def ReductionScopeBridge (framework : LorenzFramework T) : Prop :=
  framework.ThreeModeReductionSetup →
    framework.physicallyRepresentsNearOnsetAt
        framework.reducedConvectionModel framework.finiteHydrodynamicSystem
          framework.nearOnsetRegime ∧
      ¬framework.strongConvectionFidelityEstablishedAt
        framework.reducedConvectionModel framework.finiteHydrodynamicSystem
          framework.strongConvectionRegime

theorem severe_truncation_yields_bounded_three_mode_model_with_limited_scope
    (framework : LorenzFramework T)
    (setup : framework.ThreeModeReductionSetup)
    (calculation : framework.ThreeModeReductionCalculation)
    (scope : framework.ReductionScopeBridge) :
    framework.threeModeSystemAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.variablesRetainConvectionMeaningAt
        framework.reducedConvectionModel framework.nearOnsetRegime ∧
      framework.forcedDissipativeAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.boundedPhaseRegionAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.phaseVolumeContractsAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.threeSteadyStatesAt framework.reducedConvectionModel
        framework.nearOnsetRegime ∧
      framework.SourceConvectionReductionAt ∧
      framework.SourceLinearizedStabilityAt ∧
      framework.physicallyRepresentsNearOnsetAt
        framework.reducedConvectionModel framework.finiteHydrodynamicSystem
          framework.nearOnsetRegime ∧
      ¬framework.strongConvectionFidelityEstablishedAt
        framework.reducedConvectionModel framework.finiteHydrodynamicSystem
          framework.strongConvectionRegime := by
  rcases calculation setup with ⟨modes, meaning, dissipative, bounded,
    contraction, steady, sourceConvection, sourceLinearization⟩
  rcases scope setup with ⟨nearOnset, noStrongFidelity⟩
  exact
    ⟨modes, meaning, dissipative, bounded, contraction, steady,
      sourceConvection, sourceLinearization, nearOnset, noStrongFidelity⟩

/--
The reduction route exposes the source's actual equations rather than merely
retaining the name “three-mode system.”  This projection is intentionally
local to Lorenz's reduced model and near-onset regime.
-/
theorem three_mode_reduction_retains_equations_twenty_five_to_twenty_seven
    (framework : LorenzFramework T)
    (setup : framework.ThreeModeReductionSetup)
    (calculation : framework.ThreeModeReductionCalculation) :
    framework.LorenzParameterDomain ∧
      framework.stateInSystemAt framework.selectedReducedState
          framework.reducedConvectionModel framework.nearOnsetRegime ∧
        ∀ state,
          framework.stateInSystemAt state framework.reducedConvectionModel
              framework.nearOnsetRegime →
            framework.ThreeModeEquationsAt state := by
  have modes := (calculation setup).1
  exact ⟨modes.2.2.1, modes.2.2.2.1, modes.2.2.2.2⟩

/-- The truncation route includes the PDE, Fourier modes, and linearization. -/
theorem three_mode_reduction_retains_original_convection_and_stability_equations
    (framework : LorenzFramework T)
    (setup : framework.ThreeModeReductionSetup)
    (calculation : framework.ThreeModeReductionCalculation) :
    framework.SourceConvectionReductionAt ∧
      framework.SourceLinearizedStabilityAt := by
  rcases calculation setup with
    ⟨_modes, _meaning, _dissipative, _bounded, _contraction, _steady,
      sourceConvection, sourceLinearization⟩
  exact ⟨sourceConvection, sourceLinearization⟩

inductive LorenzComputationalCheck where
  | finiteReturnMapSegment
deriving DecidableEq, Repr

def selectedLorenzComputationalCheck
    (check : LorenzComputationalCheck) : Prop :=
  check = .finiteReturnMapSegment

def NumericalEvidenceSetup (framework : LorenzFramework T) : Prop :=
  framework.parametersSelectedAt framework.sigma framework.rayleighRatio
      framework.geometricParameter framework.reducedConvectionModel
        framework.numericalRegime ∧
    framework.NumericalValueSetup ∧
      framework.numericalTrajectoryCalculatedAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime

/-- The evidence route retains Lorenz's exact p. 136 parameter choices. -/
theorem numerical_evidence_setup_retains_original_parameter_values
    (framework : LorenzFramework T)
    (setup : framework.NumericalEvidenceSetup) :
    framework.NumericalValueSetup :=
  setup.2.1

def ReturnMapEvidenceCalculation
    (framework : LorenzFramework T) : Prop :=
  framework.NumericalEvidenceSetup →
    framework.irregularTransitionsObservedAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.returnMapCalculatedAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.expandingReturnMapAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.selectedTrajectoriesUnstableAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.nonperiodicFlowSupportedAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.SourceIdealizedReturnMapAt ∧
      framework.SelectedNumericalInstabilityAt

def NumericalEvidenceQualification
    (framework : LorenzFramework T) : Prop :=
  framework.NumericalEvidenceSetup →
    ¬framework.nonperiodicFlowMathematicallyProvenAt framework.selectedRun
      framework.reducedConvectionModel framework.numericalRegime

/--
Lorenz's finite return-map computation supports a claim about the selected
three-variable model. Mathematical proof and atmospheric transfer are not
part of this paper-local computational-evidence interpretation.
-/
def toComputationalEvidenceContext
    (framework : LorenzFramework T) :
    ComputationalEvidenceContext
      T.System T.NumericalRun T.NumericalRun T.System
        LorenzComputationalCheck T.Regime where
  modelScopedAt := fun model regime =>
    model = framework.reducedConvectionModel /\
      regime = framework.numericalRegime /\
        framework.parametersSelectedAt
          framework.sigma framework.rayleighRatio
            framework.geometricParameter model regime /\
          framework.NumericalValueSetup
  runRepresentsModelAt := fun run model regime =>
    run = framework.selectedRun /\
      model = framework.reducedConvectionModel /\
        regime = framework.numericalRegime /\
          framework.numericalTrajectoryCalculatedAt run model regime
  runExecutedAt := fun run model regime =>
    run = framework.selectedRun /\
      model = framework.reducedConvectionModel /\
        regime = framework.numericalRegime /\
          framework.numericalTrajectoryCalculatedAt run model regime
  resultProducedAt := fun result run model regime =>
    result = run /\
      run = framework.selectedRun /\
        model = framework.reducedConvectionModel /\
          regime = framework.numericalRegime /\
            framework.irregularTransitionsObservedAt result model regime /\
              framework.returnMapCalculatedAt result model regime /\
                framework.expandingReturnMapAt result model regime /\
                  framework.selectedTrajectoriesUnstableAt
                    result model regime
  checkRelevantAt := fun check run model result claim regime =>
    check = .finiteReturnMapSegment /\
      run = framework.selectedRun /\
        result = run /\
          claim = model /\
            model = framework.reducedConvectionModel /\
              regime = framework.numericalRegime
  checkPassedAt := fun check run model result claim regime =>
    check = .finiteReturnMapSegment /\
      run = framework.selectedRun /\
        result = run /\
          claim = model /\
            model = framework.reducedConvectionModel /\
              regime = framework.numericalRegime /\
                framework.returnMapCalculatedAt result model regime /\
                  framework.expandingReturnMapAt result model regime
  resultSupportsClaimAt := fun result claim run model regime =>
    result = run /\
      run = framework.selectedRun /\
        claim = model /\
          model = framework.reducedConvectionModel /\
            regime = framework.numericalRegime /\
              framework.nonperiodicFlowSupportedAt result model regime

def toMathematicalCertificationContext
    (framework : LorenzFramework T) :
    MathematicalCertificationContext
      T.System T.NumericalRun T.NumericalRun T.System
        LorenzComputationalCheck T.Regime where
  evidence := framework.toComputationalEvidenceContext
  claimMathematicallyProvenAt := fun claim model regime =>
    claim = model /\
      framework.nonperiodicFlowMathematicallyProvenAt
        framework.selectedRun model regime

theorem finite_return_map_calculation_supports_but_does_not_prove_nonperiodic_flow
    (framework : LorenzFramework T)
    (setup : framework.NumericalEvidenceSetup)
    (calculation : framework.ReturnMapEvidenceCalculation)
    (qualification : framework.NumericalEvidenceQualification) :
    framework.irregularTransitionsObservedAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.returnMapCalculatedAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.expandingReturnMapAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.selectedTrajectoriesUnstableAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.nonperiodicFlowSupportedAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime ∧
      framework.SourceIdealizedReturnMapAt ∧
      framework.SelectedNumericalInstabilityAt ∧
      ¬framework.nonperiodicFlowMathematicallyProvenAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime := by
  rcases calculation setup with
    ⟨irregular, returnMap, expanding, unstable, supported,
      idealizedMap, numericalInstability⟩
  exact
    ⟨irregular, returnMap, expanding, unstable, supported,
      idealizedMap, numericalInstability,
      qualification setup⟩

/-- Equation (35) and its threshold remain attached to qualified evidence. -/
theorem qualified_evidence_retains_partial_idealized_map_and_instability_threshold
    (framework : LorenzFramework T)
    (setup : framework.NumericalEvidenceSetup)
    (calculation : framework.ReturnMapEvidenceCalculation)
    (qualification : framework.NumericalEvidenceQualification) :
    framework.SourceIdealizedReturnMapAt ∧
      framework.SelectedNumericalInstabilityAt ∧
      ¬framework.nonperiodicFlowMathematicallyProvenAt framework.selectedRun
        framework.reducedConvectionModel framework.numericalRegime := by
  have result :=
    framework
      |>.finite_return_map_calculation_supports_but_does_not_prove_nonperiodic_flow
        setup calculation qualification
  exact result.2.2.2.2.2

theorem finite_return_map_realizes_scoped_computational_evidence_without_proof
    (framework : LorenzFramework T)
    (setup : framework.NumericalEvidenceSetup)
    (calculation : framework.ReturnMapEvidenceCalculation)
    (qualification : framework.NumericalEvidenceQualification) :
    (framework.toComputationalEvidenceContext
      |>.ScopedComputationalEvidenceAt
        selectedLorenzComputationalCheck framework.selectedRun
          framework.reducedConvectionModel framework.selectedRun
            framework.reducedConvectionModel framework.numericalRegime) /\
      Not (framework.toMathematicalCertificationContext
        |>.MathematicallyCertifiedComputationalClaimAt
          selectedLorenzComputationalCheck framework.selectedRun
            framework.reducedConvectionModel framework.selectedRun
              framework.reducedConvectionModel framework.numericalRegime) := by
  have result :=
    framework
      |>.finite_return_map_calculation_supports_but_does_not_prove_nonperiodic_flow
        setup calculation qualification
  have selectedChecks :
      framework.toComputationalEvidenceContext
        |>.SelectedChecksPassAt
          selectedLorenzComputationalCheck framework.selectedRun
            framework.reducedConvectionModel framework.selectedRun
              framework.reducedConvectionModel framework.numericalRegime := by
    constructor
    · constructor
      · exact ⟨.finiteReturnMapSegment, rfl⟩
      · intro check selected
        subst check
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro check selected
      subst check
      exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl,
          result.2.1, result.2.2.1⟩
  have evidence :
      framework.toComputationalEvidenceContext
        |>.ScopedComputationalEvidenceAt
          selectedLorenzComputationalCheck framework.selectedRun
            framework.reducedConvectionModel framework.selectedRun
              framework.reducedConvectionModel framework.numericalRegime :=
    ⟨⟨rfl, rfl, setup.1, setup.2.1⟩,
      ⟨rfl, rfl, rfl, setup.2.2⟩,
      ⟨rfl, rfl, rfl, setup.2.2⟩,
      ⟨rfl, rfl, rfl, rfl, result.1, result.2.1,
        result.2.2.1, result.2.2.2.1⟩,
      selectedChecks,
      ⟨rfl, rfl, rfl, rfl, rfl, result.2.2.2.2.1⟩⟩
  refine ⟨evidence, ?_⟩
  intro certified
  exact result.2.2.2.2.2.2.2 certified.2.2

def AtmosphericApplicationConditional
    (framework : LorenzFramework T) : Prop :=
  framework.finiteDimensionalDescriptionEstablishedAt framework.atmosphere
      framework.atmosphericRegime →
    framework.deterministicDescriptionEstablishedAt framework.atmosphere
        framework.atmosphericRegime →
      framework.nonperiodicityEstablishedAt framework.atmosphere
          framework.atmosphericRegime →
        framework.observationalErrorInevitableAt framework.atmosphere
            framework.atmosphericRegime →
          ¬framework.pointPredictionReliableAt framework.atmosphere
            framework.referenceInitialState framework.selectedTime
              framework.inputResolution framework.predictionResolution
                framework.atmosphericRegime

def AtmosphericScopeQualifications
    (framework : LorenzFramework T) : Prop :=
  ¬framework.finiteDimensionalDescriptionEstablishedAt framework.atmosphere
      framework.atmosphericRegime ∧
    ¬framework.deterministicDescriptionEstablishedAt framework.atmosphere
      framework.atmosphericRegime ∧
    ¬framework.nonperiodicityEstablishedAt framework.atmosphere
      framework.atmosphericRegime ∧
    ¬framework.analogueRecurrenceEstablishedAt framework.atmosphere
      framework.atmosphericRegime ∧
    ¬framework.forecastHorizonIdentifiedAt framework.atmosphere
      framework.atmosphericRegime

theorem atmospheric_forecast_limit_is_conditional_and_horizon_remains_open
    (framework : LorenzFramework T)
    (conditional : framework.AtmosphericApplicationConditional)
    (scope : framework.AtmosphericScopeQualifications) :
    framework.AtmosphericApplicationConditional ∧
      framework.AtmosphericScopeQualifications :=
  ⟨conditional, scope⟩

def toSharedTrajectoryContext
    (framework : LorenzFramework T) :
    FinitePrecisionTrajectoryContext
      T.System T.State T.Time T.Resolution T.Regime where
  selectedSystem := framework.finiteHydrodynamicSystem
  selectedReferenceInitialState := framework.referenceInitialState
  selectedComparisonInitialState := framework.comparisonInitialState
  selectedTime := framework.selectedTime
  selectedInputResolution := framework.inputResolution
  selectedPredictionResolution := framework.predictionResolution
  selectedRegime := framework.finiteModelRegime
  validity := { validAt := framework.validFiniteModelAt }
  deterministicEvolutionAt := framework.deterministicEvolutionAt
  admissibleInitialStateAt := framework.admissibleInitialStateAt
  finiteResolutionSpecificationAt :=
    framework.finiteResolutionSpecificationAt
  initialStatesCompatibleAt := framework.initialStatesCompatibleAt
  trajectoryAt := framework.trajectoryAt
  statesSeparatedBeyondAt := framework.statesSeparatedBeyondAt
  pointPredictionReliableAt := framework.pointPredictionReliableAt

def selectedFinitePrecisionTrajectoryModel
    (framework : LorenzFramework T) :
    FinitePrecisionTrajectoryModel
      T.System T.State T.Time T.Resolution T.Regime :=
  framework.toSharedTrajectoryContext.selectedModel

theorem selected_finite_precision_trajectory_model_retains_paper_semantics
    (framework : LorenzFramework T) :
    framework.toSharedTrajectoryContext
      |>.SelectedFinitePrecisionTrajectorySemanticsAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  rfl

theorem finite_model_determinism_realizes_shared_trajectory_determinism
    (framework : LorenzFramework T)
    (determinism : framework.FiniteModelDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.TrajectoryDeterminismRealizationAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  intro classified
  exact
    forward_determinism_is_forward_determinism_at
      framework.finiteModelDynamics (determinism classified)
        framework.selectedTime framework.referenceInitialState

theorem finite_model_setup_realizes_shared_nearby_initial_setup
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup) :
    framework.toSharedTrajectoryContext
      |>.NearbyInitialTrajectorySetupAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  setup

theorem finite_model_setup_and_determinism_realize_shared_selected_setup
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.SelectedFinitePrecisionTrajectorySetupAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  ⟨framework.selected_finite_precision_trajectory_model_retains_paper_semantics,
    framework.finite_model_setup_realizes_shared_nearby_initial_setup setup,
    framework.finite_model_determinism_realizes_shared_trajectory_determinism
      determinism⟩

theorem divergence_calculation_realizes_shared_divergence_calculation
    (framework : LorenzFramework T)
    (calculation : framework.FinitePrecisionDivergenceCalculation) :
    framework.toSharedTrajectoryContext
      |>.TrajectoryDivergenceCalculationAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  intro sharedSetup
  have result := calculation sharedSetup
  exact
    ⟨framework.referenceFinalState, framework.comparisonFinalState,
      result.1, result.2.1, result.2.2⟩

theorem point_prediction_bridge_realizes_shared_reliability_exclusion
    (framework : LorenzFramework T)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.ReliablePointPredictionExcludesDivergenceAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  intro sharedSetup reliable divergence
  exact bridge sharedSetup reliable divergence

theorem paper_inputs_make_shared_predictability_route_applicable
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization)
    (calculation : framework.FinitePrecisionDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.FinitePrecisionPredictabilityRouteApplicableAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  framework.toSharedTrajectoryContext
    |>.setup_calculation_and_bridge_make_route_applicable
      framework.selected_finite_precision_trajectory_model_retains_paper_semantics
      (framework
        |>.finite_model_setup_realizes_shared_nearby_initial_setup setup)
      (framework
        |>.finite_model_determinism_realizes_shared_trajectory_determinism
          determinism)
      (framework
        |>.divergence_calculation_realizes_shared_divergence_calculation
          calculation)
      (framework
        |>.point_prediction_bridge_realizes_shared_reliability_exclusion
          bridge)

/-- The raw Lorenz route retained by the source-sensitive explanation. -/
def lorenzFinitePrecisionTrajectoryDerivationObtains
    (framework : LorenzFramework T) :
    LorenzFinitePrecisionTrajectoryDerivation -> Prop
  | .centralNonperiodicInstabilityAndFiniteResolutionDivergence =>
      framework.CentralNonperiodicSetup ∧
        framework.CentralTrajectoryOwnLimitBridge ∧
          framework.StableLimitQuasiPeriodicityCalculation ∧
            framework.NonperiodicityExclusionBridge ∧
              framework.CentralInstabilityFiniteResolutionWitnessBridge ∧
                framework.FinitePrecisionTrajectorySetup ∧
                  framework.FiniteModelDeterminismRealization ∧
                    framework.PointPredictionReliabilityBridge

/--
Lorenz's journal p. 133 finite-resolution argument directly realizes the
structural explanation of deterministic point-prediction failure.
-/
theorem lorenz_finite_model_realizes_structural_prediction_failure_explanation
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization)
    (calculation : framework.FinitePrecisionDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.DirectStructuralFinitePrecisionPredictionFailureExplanationAt :=
  framework.toSharedTrajectoryContext
    |>.applicable_route_realizes_structural_finite_precision_prediction_failure
      (framework.paper_inputs_make_shared_predictability_route_applicable
        setup determinism calculation bridge)

/-!
Lorenz's central nonperiodic-instability argument, its explicit finite-
resolution witness bridge, and the selected prediction criterion realize the
source-sensitive explanation without consuming the ordinary explanation or
an established shared limit.
-/
theorem lorenz_central_instability_realizes_source_structural_prediction_failure
    (framework : LorenzFramework T)
    (centralSetup : framework.CentralNonperiodicSetup)
    (ownLimit : framework.CentralTrajectoryOwnLimitBridge)
    (stabilityCalculation :
      framework.StableLimitQuasiPeriodicityCalculation)
    (nonperiodicityExclusion : framework.NonperiodicityExclusionBridge)
    (divergenceBridge :
      framework.CentralInstabilityFiniteResolutionWitnessBridge)
    (finiteSetup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization)
    (predictionBridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
        .centralNonperiodicInstabilityAndFiniteResolutionDivergence
          framework.lorenzFinitePrecisionTrajectoryDerivationObtains := by
  have instability :=
    framework.central_nonperiodic_trajectory_is_unstable
      centralSetup ownLimit stabilityCalculation nonperiodicityExclusion
  have divergenceCalculation := divergenceBridge instability
  have sourceRealized :
      framework.lorenzFinitePrecisionTrajectoryDerivationObtains
        .centralNonperiodicInstabilityAndFiniteResolutionDivergence :=
    ⟨centralSetup, ownLimit, stabilityCalculation, nonperiodicityExclusion,
      divergenceBridge, finiteSetup, determinism, predictionBridge⟩
  have applicable :=
    framework.paper_inputs_make_shared_predictability_route_applicable
      finiteSetup determinism divergenceCalculation predictionBridge
  exact
    framework.selectedFinitePrecisionTrajectoryModel
      |>.source_derivation_and_technical_route_realize_source_structural_prediction_failure
        .centralNonperiodicInstabilityAndFiniteResolutionDivergence
          framework.lorenzFinitePrecisionTrajectoryDerivationObtains
            sourceRealized applicable.2

theorem lorenz_finite_model_realizes_shared_predictability_limit
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization)
    (calculation : framework.FinitePrecisionDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.EstablishedFinitePrecisionPredictabilityLimitAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  have sharedSetup :=
    framework.finite_model_setup_realizes_shared_nearby_initial_setup setup
  have divergence :=
    framework.divergence_calculation_realizes_shared_divergence_calculation
      calculation sharedSetup
  have forwardDeterministic :=
    framework.finite_model_determinism_realizes_shared_trajectory_determinism
      determinism sharedSetup.2.1
  have referenceExistence :
      framework.selectedFinitePrecisionTrajectoryModel
        |>.SelectedTrajectoryDynamics
        |>.HasForwardEvolutionAt
          framework.selectedFinitePrecisionTrajectoryModel.selectedTime
            framework.selectedFinitePrecisionTrajectoryModel.referenceInitialState := by
    rcases divergence with
      ⟨referenceFinal, comparisonFinal, referenceTrajectory,
        comparisonTrajectory, separated⟩
    exact ⟨referenceFinal, referenceTrajectory⟩
  have uniqueReference :
      framework.selectedFinitePrecisionTrajectoryModel
        |>.UniqueReferenceEvolution :=
    forward_existence_and_determinism_at_establish_unique_evolution_at
      framework.selectedFinitePrecisionTrajectoryModel.SelectedTrajectoryDynamics
      framework.selectedFinitePrecisionTrajectoryModel.selectedTime
      framework.selectedFinitePrecisionTrajectoryModel.referenceInitialState
      referenceExistence forwardDeterministic
  have unreliable :
      ¬framework.selectedFinitePrecisionTrajectoryModel.pointPredictionReliableAt
        framework.selectedFinitePrecisionTrajectoryModel.system
        framework.selectedFinitePrecisionTrajectoryModel.referenceInitialState
        framework.selectedFinitePrecisionTrajectoryModel.selectedTime
        framework.selectedFinitePrecisionTrajectoryModel.inputResolution
        framework.selectedFinitePrecisionTrajectoryModel.predictionResolution
        framework.selectedFinitePrecisionTrajectoryModel.regime := by
    intro reliable
    exact
      framework.point_prediction_bridge_realizes_shared_reliability_exclusion
        bridge sharedSetup reliable divergence
  exact
    ⟨framework.selected_finite_precision_trajectory_model_retains_paper_semantics,
      sharedSetup, divergence, uniqueReference, unreliable⟩

/--
The p. 133 finite-observation argument realizes the direct shared proposition:
the selected finite flow has a nonvacuous deterministic trajectory witness,
nearby observationally compatible states diverge at the selected time, and
the corresponding point prediction is unreliable.
-/
theorem lorenz_finite_model_exhibits_nonvacuous_shared_predictability_limit
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization)
    (calculation : framework.FinitePrecisionDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.NonvacuousFinitePrecisionPredictabilityAt :=
  framework.toSharedTrajectoryContext
    |>.established_limit_exhibits_nonvacuous_finite_precision_predictability
      (framework.lorenz_finite_model_realizes_shared_predictability_limit
        setup determinism calculation bridge)

inductive TrajectoryTheory where
  | finiteDeterministicHydrodynamics

inductive TrajectoryWorld where
  | selectedFiniteFlowModel

def toSharedTrajectoryInterpretation
    (framework : LorenzFramework T) :
    FinitePrecisionTrajectoryInterpretation
      TrajectoryTheory TrajectoryWorld
        T.System T.State T.Time T.Resolution T.Regime where
  theoryUsesTrajectoryModel := fun theory model =>
    theory = .finiteDeterministicHydrodynamics ∧
      model = framework.selectedFinitePrecisionTrajectoryModel ∧
        framework.deterministicEvolutionAt
          framework.finiteHydrodynamicSystem framework.finiteModelRegime
  trajectoryModelRepresentsWorld := fun model world =>
    model = framework.selectedFinitePrecisionTrajectoryModel ∧
      world = .selectedFiniteFlowModel ∧
        framework.validFiniteModelAt
          framework.finiteHydrodynamicSystem framework.finiteModelRegime
  theoryClaim := fun _ model claim =>
    framework.toSharedTrajectoryContext.TrajectoryClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedTrajectoryContext.TrajectoryClaimHoldsAt model claim

theorem trajectory_model_inputs_establish_theory_model_grounding
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.TheoryModelGroundingAt framework.toSharedTrajectoryInterpretation
        .finiteDeterministicHydrodynamics .selectedFiniteFlowModel
          framework.selectedFinitePrecisionTrajectoryModel := by
  have theoryUse :
      framework.toSharedTrajectoryInterpretation.theoryUsesTrajectoryModel
        .finiteDeterministicHydrodynamics
          framework.selectedFinitePrecisionTrajectoryModel :=
    ⟨rfl, rfl, setup.2.1⟩
  have worldRepresentation :
      framework.toSharedTrajectoryInterpretation
        |>.trajectoryModelRepresentsWorld
          framework.selectedFinitePrecisionTrajectoryModel
          .selectedFiniteFlowModel :=
    ⟨rfl, rfl, setup.1⟩
  exact
    framework.toSharedTrajectoryContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedTrajectoryInterpretation
        .finiteDeterministicHydrodynamics .selectedFiniteFlowModel
        framework.selectedFinitePrecisionTrajectoryModel
        (framework
          |>.finite_model_setup_and_determinism_realize_shared_selected_setup
            setup determinism)
        theoryUse worldRepresentation
        (fun _claim conclusion => conclusion)
        (fun _claim conclusion => conclusion)

theorem lorenz_finite_model_establishes_grounded_predictability_limit
    (framework : LorenzFramework T)
    (setup : framework.FinitePrecisionTrajectorySetup)
    (determinism : framework.FiniteModelDeterminismRealization)
    (calculation : framework.FinitePrecisionDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
        framework.toSharedTrajectoryInterpretation
          .finiteDeterministicHydrodynamics .selectedFiniteFlowModel
            framework.selectedFinitePrecisionTrajectoryModel := by
  have established :=
    framework
      |>.lorenz_finite_model_realizes_shared_predictability_limit
        setup determinism calculation bridge
  exact
    framework.toSharedTrajectoryContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toSharedTrajectoryInterpretation established
          (framework
            |>.trajectory_model_inputs_establish_theory_model_grounding
              setup determinism)

theorem grounded_lorenz_predictability_transfers_every_shared_claim
    (framework : LorenzFramework T)
    (grounded :
      framework.toSharedTrajectoryContext
        |>.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
          framework.toSharedTrajectoryInterpretation
            .finiteDeterministicHydrodynamics .selectedFiniteFlowModel
              framework.selectedFinitePrecisionTrajectoryModel) :
    ∀ claim : FinitePrecisionTrajectoryClaim,
      (framework.toSharedTrajectoryContext.toTheoryModelContext
        framework.toSharedTrajectoryInterpretation
        |>.theoryEntails
          (FinitePrecisionTrajectoryContext.trajectoryTheoryAt
            TrajectoryTheory.finiteDeterministicHydrodynamics
              framework.selectedFinitePrecisionTrajectoryModel)
          claim ()) ∧
        (framework.toSharedTrajectoryContext.toTheoryModelContext
          framework.toSharedTrajectoryInterpretation
          |>.trueIn
            (FinitePrecisionTrajectoryContext.trajectoryWorldAt
              TrajectoryWorld.selectedFiniteFlowModel
                framework.selectedFinitePrecisionTrajectoryModel)
            claim ()) :=
  framework.toSharedTrajectoryContext
    |>.grounded_limit_transfers_all_claims_to_theory_and_world grounded

namespace Countermodels

/-- A nonzero buoyancy/advection sample with an observable second mode. -/
noncomputable def sourceConvectionWitness : LorenzConvectionSourceReadout where
  gravityValue := 3
  thermalExpansionValue := 2
  layerDepthValue := 1
  temperatureDifferenceValue := 5
  kinematicViscosityValue := 2
  thermalDiffusivityValue := 1
  aspectRatioValue := 1
  aspectRatioSquaredValue := 1
  rayleighNumberValue := 15
  criticalRayleighNumberValue := 8 * Real.pi ^ 4
  prandtlNumberValue := 2
  reducedRayleighRatioValue := 15 / (8 * Real.pi ^ 4)
  geometricBValue := 2
  horizontalCoordinateValue := 0
  verticalCoordinateValue := (1 : Real) / 4
  physicalTimeValue := 0
  dimensionlessTimeValue := 0
  streamFunctionValue := 0
  temperatureDepartureValue := 0
  xModeValue := 1
  yModeValue := 1
  zModeValue := 1
  vorticityTimeDerivativeValue := 34
  streamVorticityJacobianValue := 2
  streamBiharmonicValue := 3
  temperatureHorizontalDerivativeValue := 5
  temperatureTimeDerivativeValue := 61
  streamTemperatureJacobianValue := 7
  streamHorizontalDerivativeValue := 11
  temperatureLaplacianValue := 13

theorem source_convection_witness_realizes_original_pdes_and_fourier_modes :
    sourceConvectionWitness.EquationsAndFourierTruncationAt := by
  have squareRoot : (Real.sqrt (2 : Real)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have buoyancyArithmetic : (34 : Real) = 4 + 30 := by norm_num
  have temperatureArithmetic : (61 : Real) = 48 + 13 := by norm_num
  have quarterSine :
      Real.sin (Real.pi * ((1 : Real) / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * ((1 : Real) / 4) = Real.pi / 4 by ring]
    exact Real.sin_pi_div_four
  have doubledQuarterSine :
      Real.sin (2 * Real.pi * ((1 : Real) / 4)) = 1 := by
    rw [show 2 * Real.pi * ((1 : Real) / 4) = Real.pi / 2 by ring]
    exact Real.sin_pi_div_two
  norm_num [LorenzConvectionSourceReadout.EquationsAndFourierTruncationAt,
    sourceConvectionWitness, quarterSine, doubledQuarterSine]
  refine ⟨buoyancyArithmetic, temperatureArithmetic, rfl, by ring, rfl, ?_⟩
  nlinarith

noncomputable def missingVerticalFourierModeWitness :
    LorenzConvectionSourceReadout :=
  { sourceConvectionWitness with zModeValue := 0 }

theorem omitting_vertical_temperature_mode_violates_source_fourier_truncation :
    sourceConvectionWitness.EquationsAndFourierTruncationAt ∧
      ¬missingVerticalFourierModeWitness.EquationsAndFourierTruncationAt := by
  refine ⟨source_convection_witness_realizes_original_pdes_and_fourier_modes,
    ?_⟩
  intro missing
  have squareRoot : (Real.sqrt (2 : Real)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have quarterSine :
      Real.sin (Real.pi * ((1 : Real) / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * ((1 : Real) / 4) = Real.pi / 4 by ring]
    exact Real.sin_pi_div_four
  norm_num [LorenzConvectionSourceReadout.EquationsAndFourierTruncationAt,
    missingVerticalFourierModeWitness, sourceConvectionWitness,
    quarterSine] at missing

noncomputable def wrongBuoyancyWitness : LorenzConvectionSourceReadout :=
  { sourceConvectionWitness with vorticityTimeDerivativeValue := 33 }

theorem incorrect_buoyancy_balance_violates_original_convection_equation :
    sourceConvectionWitness.EquationsAndFourierTruncationAt ∧
      ¬wrongBuoyancyWitness.EquationsAndFourierTruncationAt := by
  refine ⟨source_convection_witness_realizes_original_pdes_and_fourier_modes,
    ?_⟩
  have impossibleBuoyancy : ¬((33 : Real) = 4 + 30) := by norm_num
  intro balance
  rcases balance with ⟨_, _, _, _, _, _, _, _, buoyancy, _⟩
  norm_num [wrongBuoyancyWitness, sourceConvectionWitness] at buoyancy
  exact impossibleBuoyancy buoyancy

noncomputable def wrongCriticalRayleighWitness :
    LorenzConvectionSourceReadout :=
  { sourceConvectionWitness with
    criticalRayleighNumberValue := 7 * Real.pi ^ 4 }

theorem incorrect_critical_rayleigh_value_violates_original_onset_formula :
    sourceConvectionWitness.EquationsAndFourierTruncationAt ∧
      ¬wrongCriticalRayleighWitness.EquationsAndFourierTruncationAt := by
  refine ⟨source_convection_witness_realizes_original_pdes_and_fourier_modes,
    ?_⟩
  intro wrong
  rcases wrong with
    ⟨_, _, _, _, _, _, _, _, _, _, _, critical, _⟩
  norm_num [wrongCriticalRayleighWitness, sourceConvectionWitness] at critical
  have piPowerPositive : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  nlinarith

/-- The paper's selected state, Jacobian, two equilibria, and volume law. -/
noncomputable def sourceLinearizationWitness :
    LorenzLinearizationSourceReadout where
  sigmaValue := 10
  rayleighRatioValue := 28
  geometricBValue := (8 : Real) / 3
  xValue := 0
  yValue := 1
  zValue := 0
  jacobian11Value := -10
  jacobian12Value := 10
  jacobian13Value := 0
  jacobian21Value := 28
  jacobian22Value := -1
  jacobian23Value := 0
  jacobian31Value := 1
  jacobian32Value := 0
  jacobian33Value := -(8 : Real) / 3
  divergenceValue := -(41 : Real) / 3
  initialPhaseVolumeValue := 1
  phaseVolumeDerivativeValue := -(41 : Real) / 3
  elapsedDimensionlessTimeValue := (7 : Real) / 10
  finalPhaseVolumeValue := Real.exp (-(287 : Real) / 30)
  initialTrajectorySeparationValue := (1 : Real) / 1000
  finalTrajectorySeparationValue := (1 : Real) / 5
  positiveSteadyXValue := 6 * Real.sqrt 2
  positiveSteadyYValue := 6 * Real.sqrt 2
  positiveSteadyZValue := 27
  negativeSteadyXValue := -(6 * Real.sqrt 2)
  negativeSteadyYValue := -(6 * Real.sqrt 2)
  negativeSteadyZValue := 27
  onsetRayleighRatioValue := 1
  steadyConvectionInstabilityRatioValue := (470 : Real) / 19
  originCharacteristicPolynomialValueAt := fun eigenvalue =>
    (eigenvalue + (8 : Real) / 3) *
      (eigenvalue ^ 2 + 11 * eigenvalue - 270)
  convectiveCharacteristicPolynomialValueAt := fun eigenvalue =>
    eigenvalue ^ 3 + (41 : Real) / 3 * eigenvalue ^ 2 +
      (304 : Real) / 3 * eigenvalue + 1440

theorem source_linearization_witness_realizes_jacobian_equilibria_and_threshold :
    sourceLinearizationWitness.LinearizedSteadyDynamicsAt := by
  have squareRoot : (Real.sqrt (2 : Real)) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have rootPositive : 0 < Real.sqrt (2 : Real) :=
    Real.sqrt_pos.2 (by norm_num)
  have equilibriumSquare : (6 * Real.sqrt (2 : Real)) ^ 2 = 72 := by
    nlinarith
  have equilibriumArithmetic : (72 : Real) = (8 : Real) / 3 * 27 := by
    norm_num
  have characteristicArithmetic :
      (1440 : Real) = (160 : Real) / 3 * 27 := by
    norm_num
  norm_num [LorenzLinearizationSourceReadout.LinearizedSteadyDynamicsAt,
    sourceLinearizationWitness, equilibriumSquare, rootPositive]
  refine ⟨equilibriumArithmetic, rfl, ?_, characteristicArithmetic⟩
  intro eigenvalue
  left
  ring

theorem selected_phase_volume_contracts_while_trajectory_separation_grows :
    sourceLinearizationWitness.PhaseVolumeContractsAt ∧
      ¬sourceLinearizationWitness.SelectedTrajectorySeparationContractsAt := by
  constructor
  · refine ⟨by norm_num [sourceLinearizationWitness], ?_, ?_⟩
    · exact Real.exp_pos _
    · simpa [sourceLinearizationWitness] using
        (Real.exp_lt_one_iff.mpr (by norm_num : -(287 : Real) / 30 < 0))
  · norm_num [LorenzLinearizationSourceReadout.SelectedTrajectorySeparationContractsAt,
      sourceLinearizationWitness]

def OmitsThermalDecayFromJacobianTraceAt
    (readout : LorenzLinearizationSourceReadout) : Prop :=
  readout.divergenceValue =
    -(readout.sigmaValue + readout.geometricBValue)

theorem original_jacobian_trace_requires_the_temperature_decay_channel :
    sourceLinearizationWitness.LinearizedSteadyDynamicsAt ∧
      ¬OmitsThermalDecayFromJacobianTraceAt sourceLinearizationWitness := by
  refine
    ⟨source_linearization_witness_realizes_jacobian_equilibria_and_threshold,
      ?_⟩
  norm_num [OmitsThermalDecayFromJacobianTraceAt,
    sourceLinearizationWitness]

def CorrectInstabilityThresholdAt
    (readout : LorenzLinearizationSourceReadout) : Prop :=
  readout.geometricBValue + 1 < readout.sigmaValue ∧
    readout.steadyConvectionInstabilityRatioValue =
      readout.sigmaValue *
        (readout.sigmaValue + readout.geometricBValue + 3) /
          (readout.sigmaValue - readout.geometricBValue - 1)

def ConductionOnsetPassedAt
    (readout : LorenzLinearizationSourceReadout) : Prop :=
  readout.onsetRayleighRatioValue = 1 ∧
    readout.onsetRayleighRatioValue < readout.rayleighRatioValue

def SteadyConvectionInstabilityPassedAt
    (readout : LorenzLinearizationSourceReadout) : Prop :=
  readout.steadyConvectionInstabilityRatioValue < readout.rayleighRatioValue

noncomputable def onsetWithoutSteadyInstabilityWitness :
    LorenzLinearizationSourceReadout :=
  { sourceLinearizationWitness with rayleighRatioValue := 2 }

theorem conduction_onset_does_not_imply_convective_steady_state_instability :
    (CorrectInstabilityThresholdAt onsetWithoutSteadyInstabilityWitness ∧
      ConductionOnsetPassedAt onsetWithoutSteadyInstabilityWitness) ∧
      ¬SteadyConvectionInstabilityPassedAt
        onsetWithoutSteadyInstabilityWitness := by
  norm_num [CorrectInstabilityThresholdAt, ConductionOnsetPassedAt,
    SteadyConvectionInstabilityPassedAt, onsetWithoutSteadyInstabilityWitness,
    sourceLinearizationWitness]

noncomputable def printedIdealizedReturnMapWitness :
    LorenzIdealizedReturnMapReadout where
  nextMaximumAt := LorenzIdealizedReturnMapReadout.printedTentMap
  observedIntegrationStepCount := 6000
  idealizedLeftSlopeValue := 2
  idealizedRightSlopeValue := -2
  exactSurrogateIdentifiedWithEmpiricalFlow := false
  physicalNonperiodicityMathematicallyProven := false

theorem idealized_return_map_witness_realizes_exact_partial_source_map :
    printedIdealizedReturnMapWitness.EquationThirtyFiveIdealizationAt := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro maximum nonnegative below
    have within : maximum ≤ (1 : Real) := by linarith
    change LorenzIdealizedReturnMapReadout.printedTentMap maximum = _
    rw [LorenzIdealizedReturnMapReadout.printedTentMap,
      if_pos ⟨nonnegative, within⟩, if_pos below]
  · norm_num [printedIdealizedReturnMapWitness,
      LorenzIdealizedReturnMapReadout.printedTentMap]
  · intro maximum above within
    have nonnegative : (0 : Real) ≤ maximum := by linarith
    have notBelow : ¬maximum < (1 / 2 : Real) := by linarith
    have notEqual : maximum ≠ (1 / 2 : Real) := by linarith
    change LorenzIdealizedReturnMapReadout.printedTentMap maximum = _
    rw [LorenzIdealizedReturnMapReadout.printedTentMap,
      if_pos ⟨nonnegative, within⟩, if_neg notBelow, if_neg notEqual]

theorem idealized_return_map_retains_all_printed_periodic_cycles :
    printedIdealizedReturnMapWitness.nextMaximumAt ((2 : Real) / 3) =
        some ((2 : Real) / 3) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((2 : Real) / 5) =
        some ((4 : Real) / 5) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((4 : Real) / 5) =
        some ((2 : Real) / 5) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((2 : Real) / 7) =
        some ((4 : Real) / 7) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((4 : Real) / 7) =
        some ((6 : Real) / 7) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((6 : Real) / 7) =
        some ((2 : Real) / 7) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((2 : Real) / 9) =
        some ((4 : Real) / 9) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((4 : Real) / 9) =
        some ((8 : Real) / 9) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((8 : Real) / 9) =
        some ((2 : Real) / 9) := by
  norm_num [printedIdealizedReturnMapWitness,
    LorenzIdealizedReturnMapReadout.printedTentMap]

theorem idealized_return_map_keeps_midpoint_and_domain_boundary_partial :
    printedIdealizedReturnMapWitness.nextMaximumAt ((1 : Real) / 4) =
        some ((1 : Real) / 2) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((1 : Real) / 2) = none ∧
      printedIdealizedReturnMapWitness.nextMaximumAt (-(1 : Real) / 10) = none ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((11 : Real) / 10) =
        none := by
  norm_num [printedIdealizedReturnMapWitness,
    LorenzIdealizedReturnMapReadout.printedTentMap]

def HasTotalMidpointContinuationAt
    (readout : LorenzIdealizedReturnMapReadout) : Prop :=
  ∃ nextMaximum, readout.nextMaximumAt ((1 : Real) / 2) = some nextMaximum

theorem exact_source_return_map_does_not_supply_a_midpoint_continuation :
    printedIdealizedReturnMapWitness.EquationThirtyFiveIdealizationAt ∧
      ¬HasTotalMidpointContinuationAt printedIdealizedReturnMapWitness := by
  refine ⟨idealized_return_map_witness_realizes_exact_partial_source_map, ?_⟩
  rintro ⟨nextMaximum, continuation⟩
  norm_num [printedIdealizedReturnMapWitness,
    LorenzIdealizedReturnMapReadout.printedTentMap] at continuation
  cases continuation

theorem idealized_return_map_has_two_distinct_preimages_on_opposite_branches :
    (1 / 3 : Real) ≠ 2 / 3 ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((1 : Real) / 3) =
        some ((2 : Real) / 3) ∧
      printedIdealizedReturnMapWitness.nextMaximumAt ((2 : Real) / 3) =
        some ((2 : Real) / 3) := by
  norm_num [printedIdealizedReturnMapWitness,
    LorenzIdealizedReturnMapReadout.printedTentMap]

def InjectiveOnDefinedReturnValuesAt
    (readout : LorenzIdealizedReturnMapReadout) : Prop :=
  ∀ first second nextMaximum,
    readout.nextMaximumAt first = some nextMaximum →
      readout.nextMaximumAt second = some nextMaximum → first = second

theorem exact_source_return_map_is_not_injective_on_defined_values :
    printedIdealizedReturnMapWitness.EquationThirtyFiveIdealizationAt ∧
      ¬InjectiveOnDefinedReturnValuesAt printedIdealizedReturnMapWitness := by
  refine ⟨idealized_return_map_witness_realizes_exact_partial_source_map, ?_⟩
  intro injective
  obtain ⟨distinct, first, second⟩ :=
    idealized_return_map_has_two_distinct_preimages_on_opposite_branches
  exact distinct (injective ((1 : Real) / 3) ((2 : Real) / 3)
    ((2 : Real) / 3) first second)

def PrintedLeftReturnBranchAt
    (readout : LorenzIdealizedReturnMapReadout) : Prop :=
  ∀ maximum, 0 ≤ maximum → maximum < (1 / 2 : Real) →
    readout.nextMaximumAt maximum = some (2 * maximum)

noncomputable def wrongReflectedReturnBranchWitness :
    LorenzIdealizedReturnMapReadout :=
  { printedIdealizedReturnMapWitness with
    nextMaximumAt := fun maximum =>
      if maximum = (4 : Real) / 5 then
        some ((4 : Real) / 5)
      else
        LorenzIdealizedReturnMapReadout.printedTentMap maximum }

theorem correct_left_return_branch_does_not_determine_the_reflected_branch :
    PrintedLeftReturnBranchAt wrongReflectedReturnBranchWitness ∧
      ¬wrongReflectedReturnBranchWitness.EquationThirtyFiveIdealizationAt := by
  constructor
  · intro maximum nonnegative below
    have notModified : maximum ≠ (4 : Real) / 5 := by linarith
    change
      (if maximum = (4 : Real) / 5 then
        some ((4 : Real) / 5)
      else
        LorenzIdealizedReturnMapReadout.printedTentMap maximum) =
        some (2 * maximum)
    rw [if_neg notModified]
    exact idealized_return_map_witness_realizes_exact_partial_source_map.1
      maximum nonnegative below
  · intro sourceMap
    have reflected := sourceMap.2.2.1 ((4 : Real) / 5)
      (by norm_num) (by norm_num)
    norm_num [wrongReflectedReturnBranchWitness] at reflected

structure ReducedNumericalEvidenceReport where
  integrationSteps : Nat
  distinctReturnMaxima : Nat
  returnSlopeMagnitude : Real
  continuumStateAt : Real -> Real

def FiniteNumericalEvidence
    (report : ReducedNumericalEvidenceReport) : Prop :=
  0 < report.integrationSteps ∧ 1 < report.distinctReturnMaxima ∧
    1 < report.returnSlopeMagnitude

def ContinuumNonperiodicityProven
    (report : ReducedNumericalEvidenceReport) : Prop :=
  ∀ period : Real, 0 < period ->
    report.continuumStateAt period ≠ report.continuumStateAt 0

def finiteIrregularReportWithPeriodicContinuation :
    ReducedNumericalEvidenceReport where
  integrationSteps := 6000
  distinctReturnMaxima := 4
  returnSlopeMagnitude := 2
  continuumStateAt := fun _ => 0

/--
A concrete p. 136 initial-state report.  It satisfies equations (25)-(27)
with Lorenz's selected values, but that local ODE fact alone is not a claim
of fidelity for strong convection.
-/
structure ThreeModeValueReport where
  sigma : Real
  rayleighRatio : Real
  aSquared : Real
  x : Real
  y : Real
  z : Real
  xDerivative : Real
  yDerivative : Real
  zDerivative : Real
  retainedModeCount : Nat
  requiredStrongConvectionModes : Nat
  omittedModeAmplitude : Real

noncomputable def reportBValue (report : ThreeModeValueReport) : Real :=
  4 / (1 + report.aSquared)

def satisfiesThreeModeEquations
    (report : ThreeModeValueReport) : Prop :=
  report.xDerivative = -(report.sigma * report.x) + report.sigma * report.y ∧
    report.yDerivative =
      -(report.x * report.z) + report.rayleighRatio * report.x - report.y ∧
      report.zDerivative =
        report.x * report.y - reportBValue report * report.z

noncomputable def selectedInitialThreeModeReport : ThreeModeValueReport where
  sigma := 10
  rayleighRatio := 28
  aSquared := (1 : Real) / 2
  x := 0
  y := 1
  z := 0
  xDerivative := 10
  yDerivative := -1
  zDerivative := 0
  retainedModeCount := 3
  requiredStrongConvectionModes := 4
  omittedModeAmplitude := 1

def ThreeModeTruncationSelected
    (report : ThreeModeValueReport) : Prop :=
  report.retainedModeCount = 3 ∧
    report.retainedModeCount < report.requiredStrongConvectionModes

def StrongConvectionFidelity
    (report : ThreeModeValueReport) : Prop :=
  report.requiredStrongConvectionModes <= report.retainedModeCount ∧
    report.omittedModeAmplitude = 0

theorem finite_numerical_evidence_does_not_prove_continuum_nonperiodicity :
    FiniteNumericalEvidence finiteIrregularReportWithPeriodicContinuation ∧
      ¬ContinuumNonperiodicityProven
        finiteIrregularReportWithPeriodicContinuation := by
  constructor
  · norm_num [FiniteNumericalEvidence,
      finiteIrregularReportWithPeriodicContinuation]
  · intro nonperiodic
    exact nonperiodic 1 (by norm_num) rfl

theorem exact_surrogate_and_finite_evidence_do_not_prove_flow_nonperiodicity :
    (printedIdealizedReturnMapWitness.EquationThirtyFiveIdealizationAt ∧
      FiniteNumericalEvidence finiteIrregularReportWithPeriodicContinuation) ∧
      ¬ContinuumNonperiodicityProven
        finiteIrregularReportWithPeriodicContinuation := by
  obtain ⟨finiteEvidence, notProven⟩ :=
    finite_numerical_evidence_does_not_prove_continuum_nonperiodicity
  exact
    ⟨⟨idealized_return_map_witness_realizes_exact_partial_source_map,
      finiteEvidence⟩, notProven⟩

noncomputable def lorenzDeterministicPointFailureWithoutEnsembleEvidence :
    FinitePrecisionTrajectoryBoundaryReadout Bool where
  referenceInitialState := false
  comparisonInitialState := true
  referenceFinalState := false
  comparisonFinalState := true
  initialStateDistance := 1 / 10000
  inputResolution := 1 / 1000
  finalStateDistance := 1 / 5
  predictionResolution := 1 / 10
  referenceSuccessorCount := 1
  firstReferenceSuccessorState := false
  secondReferenceSuccessorState := false
  ensembleRealizationCount := 0
  referenceEnsembleFraction := 4 / 5
  approximateEnsembleFraction := 4 / 5
  statisticalTolerance := 1 / 100

theorem lorenz_realizes_shared_deterministic_point_and_open_ensemble_boundary :
    lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasFiniteResolutionDivergenceAt ∧
      lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasUniqueReferenceEvolutionAt ∧
        ¬lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasOnticIndeterminismAt ∧
          ¬lorenzDeterministicPointFailureWithoutEnsembleEvidence.HasTestedEnsembleAgreementAt := by
  norm_num [FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasOnticIndeterminismAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
    lorenzDeterministicPointFailureWithoutEnsembleEvidence, abs_of_nonneg]

theorem a_three_mode_truncation_does_not_establish_strong_convection_fidelity :
    ThreeModeTruncationSelected selectedInitialThreeModeReport ∧
      ¬StrongConvectionFidelity selectedInitialThreeModeReport := by
  norm_num [ThreeModeTruncationSelected, StrongConvectionFidelity,
    selectedInitialThreeModeReport]

theorem equations_twenty_five_to_twenty_seven_do_not_supply_strong_convection_fidelity :
    satisfiesThreeModeEquations selectedInitialThreeModeReport ∧
      ¬StrongConvectionFidelity selectedInitialThreeModeReport := by
  norm_num [satisfiesThreeModeEquations, selectedInitialThreeModeReport,
    reportBValue, StrongConvectionFidelity]

theorem three_mode_equations_do_not_supply_original_convection_equations :
    satisfiesThreeModeEquations selectedInitialThreeModeReport ∧
      ¬wrongBuoyancyWitness.EquationsAndFourierTruncationAt := by
  exact
    ⟨equations_twenty_five_to_twenty_seven_do_not_supply_strong_convection_fidelity.1,
      incorrect_buoyancy_balance_violates_original_convection_equation.2⟩

structure ReducedAtmosphericScopeReport where
  initialObservationResolution : Real
  finalStateSeparation : Real
  atmosphericValidationCount : Nat
  atmosphereTransferResidual : Real
  forecastHorizonLower : Real
  forecastHorizonUpper : Real

def FiniteModelInstabilityObserved
    (report : ReducedAtmosphericScopeReport) : Prop :=
  0 < report.initialObservationResolution ∧
    report.initialObservationResolution < report.finalStateSeparation

def AtmosphericApplicabilityEstablished
    (report : ReducedAtmosphericScopeReport) : Prop :=
  0 < report.atmosphericValidationCount ∧
    report.atmosphereTransferResidual = 0

def ExactForecastHorizonIdentified
    (report : ReducedAtmosphericScopeReport) : Prop :=
  0 < report.forecastHorizonLower ∧
    report.forecastHorizonLower = report.forecastHorizonUpper

noncomputable def finiteInstabilityWithOpenAtmosphericScope :
    ReducedAtmosphericScopeReport where
  initialObservationResolution := 1 / 100
  finalStateSeparation := 1
  atmosphericValidationCount := 0
  atmosphereTransferResidual := 1
  forecastHorizonLower := 1
  forecastHorizonUpper := 100

theorem finite_model_instability_does_not_establish_atmospheric_applicability :
    FiniteModelInstabilityObserved finiteInstabilityWithOpenAtmosphericScope ∧
      ¬AtmosphericApplicabilityEstablished
        finiteInstabilityWithOpenAtmosphericScope := by
  norm_num [FiniteModelInstabilityObserved,
    AtmosphericApplicabilityEstablished,
    finiteInstabilityWithOpenAtmosphericScope]

theorem instability_does_not_identify_an_exact_forecast_horizon :
    FiniteModelInstabilityObserved finiteInstabilityWithOpenAtmosphericScope ∧
      ¬ExactForecastHorizonIdentified
        finiteInstabilityWithOpenAtmosphericScope := by
  norm_num [FiniteModelInstabilityObserved, ExactForecastHorizonIdentified,
    finiteInstabilityWithOpenAtmosphericScope]

end Countermodels

end LorenzFramework

end PhysicsLogic.Papers.Lorenz1963
