import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import PhysicsLogic.Framework.FinitePrecisionTrajectoryPredictability
import PhysicsLogic.Paradigm.Dynamics

/-!
# Formal Logic of Portegies Zwart and Boekholt 2014

This module parses *On the minimal accuracy required for simulating
self-gravitating systems by means of direct N-body methods*. It separates the
phase-space convergence criterion, arbitrary-precision reference integration,
loss of individual-trajectory agreement, statistical comparison of large
three-body ensembles, the energy-conservation applicability condition, and
the conjectural extension to untested methods and larger particle numbers.

The paper's key logical distinction is explicit: approximate individual
trajectories can be unreliable while selected ensemble distributions remain
statistically reliable. Neither conclusion is projected from the other.

The source-sensitive shared adapter begins with the raw convergence criterion
and arbitrary-precision validation, constructs the Brutus reference, and only
then compares it with the Hermite trajectory for the same realization.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.PortegiesZwartBoekholt2014

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.Dynamics
open scoped BigOperators

universe
  uSystem uState uTime uResolution uAlgorithm uRun uEnsemble
  uObservable uDistribution uThreshold uRegime

structure PZBTypes where
  System : Type uSystem
  State : Type uState
  Time : Type uTime
  Resolution : Type uResolution
  Algorithm : Type uAlgorithm
  Run : Type uRun
  Ensemble : Type uEnsemble
  Observable : Type uObservable
  Distribution : Type uDistribution
  Threshold : Type uThreshold
  Regime : Type uRegime

/-- The coordinate convention explicitly stated before source equation (1). -/
inductive PhaseSpaceCoordinateUnitSystem where
  | dimensionlessNBody
deriving DecidableEq, Repr

/--
Typed readout of the paper's Section 2 phase-space distance and convergence
criterion. The selected reference/comparison states, time, and resolution
are data; whether the printed equations hold remains a proposition below.
-/
structure PhaseSpaceDistanceFormulaReadout
    (State : Type uState) (Time : Type uTime)
    (Resolution : Type uResolution) where
  selectedReferenceState : State
  selectedComparisonState : State
  selectedTime : Time
  selectedResolution : Resolution
  particleCount : Nat
  selectedDecimalPlaces : Nat
  coordinateUnitSystem : PhaseSpaceCoordinateUnitSystem
  positionAValueAt : Time -> Fin particleCount -> Fin 3 -> Real
  positionBValueAt : Time -> Fin particleCount -> Fin 3 -> Real
  velocityAValueAt : Time -> Fin particleCount -> Fin 3 -> Real
  velocityBValueAt : Time -> Fin particleCount -> Fin 3 -> Real
  phaseSpaceDistanceValueAt : Time -> Real
  timeAfterInitialAt : Time -> Prop
  convergedToDecimalPlaces : Nat -> Prop

namespace PhaseSpaceDistanceFormulaReadout

variable {State : Type uState} {Time : Type uTime}
  {Resolution : Type uResolution}

def FormulaDomainAt
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution) :
    Prop :=
  readout.coordinateUnitSystem = .dimensionlessNBody ∧
    0 < readout.particleCount

def SquaredPositionDifferenceAt
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution)
    (time : Time) (particle : Fin readout.particleCount) : Real :=
  ∑ axis : Fin 3,
    (readout.positionAValueAt time particle axis -
      readout.positionBValueAt time particle axis) ^ 2

def SquaredVelocityDifferenceAt
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution)
    (time : Time) (particle : Fin readout.particleCount) : Real :=
  ∑ axis : Fin 3,
    (readout.velocityAValueAt time particle axis -
      readout.velocityBValueAt time particle axis) ^ 2

/--
Original author-TeX lines 205-211, equation (1):

`delta^2 = (1 / (6 N)) sum_i ((r_A-r_B)^2 + (v_A-v_B)^2)`.

The two Euclidean squares are expanded as sums over three coordinate axes,
so the source's `6 N` normalization is not hidden in a named distance
predicate.
-/
def EquationOneAt
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution) :
    Prop :=
  ∀ time : Time,
    readout.phaseSpaceDistanceValueAt time ^ 2 =
      (1 / (6 * (readout.particleCount : Real))) *
        ∑ particle : Fin readout.particleCount,
          (readout.SquaredPositionDifferenceAt time particle +
            readout.SquaredVelocityDifferenceAt time particle)

/-- The real-valued form of the paper's `10^{-p}` threshold. -/
def DecimalThresholdValueAt
    (_readout : PhaseSpaceDistanceFormulaReadout State Time Resolution)
    (places : Nat) : Real :=
  1 / (10 : Real) ^ places

/--
Author-TeX lines 220-225 and 255-259: a run is converged to `p` decimal
places exactly when the phase-space distance stays below `10^{-p}` for every
positive time. `timeAfterInitialAt` keeps the paper's `t > 0` domain
explicit without forcing the generic `Time` carrier to be `Real`.
-/
def ConvergenceCriterionAt
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution) :
    Prop :=
  ∀ places : Nat,
    0 < places ->
      (readout.convergedToDecimalPlaces places ↔
        ∀ time : Time,
          readout.timeAfterInitialAt time ->
            readout.phaseSpaceDistanceValueAt time <
              readout.DecimalThresholdValueAt places)

def SourceFormulaAt
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution) :
    Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationOneAt ∧
      readout.ConvergenceCriterionAt

/-- The source package retains both the printed distance and its criterion. -/
theorem source_formula_retains_equation_one_and_decimal_criterion
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution)
    (formula : readout.SourceFormulaAt) :
    readout.EquationOneAt ∧ readout.ConvergenceCriterionAt :=
  formula.2

/-- The paper's selected `p = 3` threshold is literally one thousandth. -/
theorem three_decimal_threshold_is_one_thousandth
    (readout : PhaseSpaceDistanceFormulaReadout State Time Resolution) :
    readout.DecimalThresholdValueAt 3 = (1 / 1000 : Real) := by
  norm_num [DecimalThresholdValueAt]

end PhaseSpaceDistanceFormulaReadout

/--
Section 3 declares dissolution at the first integral dynamical time with an
unbound, sufficiently distant, outward-moving escaper and a remaining binary.
Each condition is expressed using its physical real-valued readout.
-/
structure DissolutionCriterionReadout where
  initialVirialRadiusValue : Real
  dynamicalTimeValue : Real
  selectedIntegralStep : Nat
  reportedDissolutionTimeValue : Real
  centerOfMassKineticEnergyAt : Nat -> Real
  gravitationalPotentialEnergyAt : Nat -> Real
  distanceFromBarycenterAt : Nat -> Real
  outwardCenterOfMassVelocityAt : Nat -> Real
  remainingBinaryBindingEnergyValue : Real

namespace DissolutionCriterionReadout

def FormulaDomainAt (readout : DissolutionCriterionReadout) : Prop :=
  0 < readout.initialVirialRadiusValue ∧ 0 < readout.dynamicalTimeValue

def EscaperUnboundAt
    (readout : DissolutionCriterionReadout) (step : Nat) : Prop :=
  |readout.gravitationalPotentialEnergyAt step| <
    readout.centerOfMassKineticEnergyAt step

def OutsideTwiceInitialVirialRadiusAt
    (readout : DissolutionCriterionReadout) (step : Nat) : Prop :=
  2 * readout.initialVirialRadiusValue <
    readout.distanceFromBarycenterAt step

def RecedingFromCenterOfMassAt
    (readout : DissolutionCriterionReadout) (step : Nat) : Prop :=
  0 < readout.outwardCenterOfMassVelocityAt step

def EscaperQualifiesAt
    (readout : DissolutionCriterionReadout) (step : Nat) : Prop :=
  readout.EscaperUnboundAt step ∧
    readout.OutsideTwiceInitialVirialRadiusAt step ∧
      readout.RecedingFromCenterOfMassAt step

def FirstQualifiedIntegralStepAt
    (readout : DissolutionCriterionReadout) : Prop :=
  readout.EscaperQualifiesAt readout.selectedIntegralStep ∧
    ∀ earlier : Nat,
      earlier < readout.selectedIntegralStep ->
        ¬readout.EscaperQualifiesAt earlier

def IntegralDissolutionTimeAt
    (readout : DissolutionCriterionReadout) : Prop :=
  readout.reportedDissolutionTimeValue =
    (readout.selectedIntegralStep : Real) * readout.dynamicalTimeValue

def SurvivingBinaryBoundAt
    (readout : DissolutionCriterionReadout) : Prop :=
  readout.remainingBinaryBindingEnergyValue < 0

def SourceCriterionAt
    (readout : DissolutionCriterionReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.FirstQualifiedIntegralStepAt ∧
      readout.IntegralDissolutionTimeAt ∧
        readout.SurvivingBinaryBoundAt

theorem first_dissolution_requires_all_three_independent_escape_conditions
    (readout : DissolutionCriterionReadout)
    (criterion : readout.SourceCriterionAt) :
    readout.EscaperUnboundAt readout.selectedIntegralStep ∧
      readout.OutsideTwiceInitialVirialRadiusAt
          readout.selectedIntegralStep ∧
        readout.RecedingFromCenterOfMassAt readout.selectedIntegralStep :=
  criterion.2.1.1

noncomputable def originalDissolutionCriterionReadout :
    DissolutionCriterionReadout where
  initialVirialRadiusValue := 1
  dynamicalTimeValue := 2
  selectedIntegralStep := 1
  reportedDissolutionTimeValue := 2
  centerOfMassKineticEnergyAt := fun step => if step = 0 then 1 else 3
  gravitationalPotentialEnergyAt := fun _ => -2
  distanceFromBarycenterAt := fun step => if step = 0 then 1 else 3
  outwardCenterOfMassVelocityAt := fun step => if step = 0 then -1 else 1
  remainingBinaryBindingEnergyValue := -1

theorem original_dissolution_criterion_is_nonvacuously_realized :
    originalDissolutionCriterionReadout.SourceCriterionAt := by
  refine ⟨by norm_num [FormulaDomainAt, originalDissolutionCriterionReadout],
    ?_, by norm_num [IntegralDissolutionTimeAt,
      originalDissolutionCriterionReadout],
    by norm_num [SurvivingBinaryBoundAt,
      originalDissolutionCriterionReadout]⟩
  constructor
  · norm_num [EscaperQualifiesAt, EscaperUnboundAt,
      OutsideTwiceInitialVirialRadiusAt, RecedingFromCenterOfMassAt,
      originalDissolutionCriterionReadout]
  · intro earlier earlierBound
    change earlier < 1 at earlierBound
    have earlierZero : earlier = 0 := by omega
    subst earlier
    norm_num [EscaperQualifiesAt, EscaperUnboundAt,
      originalDissolutionCriterionReadout]

end DissolutionCriterionReadout

/--
The four source ensembles cross cold/virialized Plummer data with equal or
`1:2:4` masses. Their sample sizes, tested timestep boundary, majority-only
energy control, and the four separately reported survival half-lives are data.
-/
structure EnsembleProtocolReadout where
  kinematicClassCount : Nat
  massClassCount : Nat
  realizationCountPerClass : Nat
  totalRealizationCount : Nat
  testedAlgorithmCount : Nat
  firstMassRatioValue : Real
  secondMassRatioValue : Real
  thirdMassRatioValue : Real
  coldInitialKineticEnergyValue : Real
  virializedInitialKineticEnergyValue : Real
  virializedInitialPotentialEnergyValue : Real
  reliableTimestepValue : Real
  unreliableTimestepValue : Real
  relativeEnergyToleranceValue : Real
  realizationsWithinEnergyTolerance : Nat
  virializedEqualMassHalfLifeValue : Real
  virializedUnequalMassHalfLifeValue : Real
  coldEqualMassHalfLifeValue : Real
  coldUnequalMassHalfLifeValue : Real
  reportedExponentialFitTimeUpperBound : Real

namespace EnsembleProtocolReadout

def FourInitialConditionFamiliesAt
    (readout : EnsembleProtocolReadout) : Prop :=
  readout.kinematicClassCount = 2 ∧
    readout.massClassCount = 2 ∧
      readout.firstMassRatioValue = 1 ∧
        readout.secondMassRatioValue = 2 ∧
          readout.thirdMassRatioValue = 4 ∧
            readout.coldInitialKineticEnergyValue = 0 ∧
              0 < readout.virializedInitialKineticEnergyValue ∧
                2 * readout.virializedInitialKineticEnergyValue =
                  |readout.virializedInitialPotentialEnergyValue|

def OriginalSampleCountsAt (readout : EnsembleProtocolReadout) : Prop :=
  readout.realizationCountPerClass = 10000 ∧
    readout.totalRealizationCount =
      readout.kinematicClassCount * readout.massClassCount *
        readout.realizationCountPerClass ∧
      readout.testedAlgorithmCount = 3

def OriginalNumericalControlAt
    (readout : EnsembleProtocolReadout) : Prop :=
  readout.reliableTimestepValue = (1 / 8 : Real) ∧
    readout.unreliableTimestepValue = (1 / 4 : Real) ∧
      readout.relativeEnergyToleranceValue = (1 / 10 : Real) ∧
        readout.realizationCountPerClass <
            2 * readout.realizationsWithinEnergyTolerance ∧
          readout.realizationsWithinEnergyTolerance <
            readout.realizationCountPerClass

def OriginalSurvivalHalfLivesAt
    (readout : EnsembleProtocolReadout) : Prop :=
  readout.virializedEqualMassHalfLifeValue = 95 ∧
    readout.virializedUnequalMassHalfLifeValue = 63 ∧
      readout.coldEqualMassHalfLifeValue = 42 ∧
        readout.coldUnequalMassHalfLifeValue = 26 ∧
          readout.reportedExponentialFitTimeUpperBound = 50

def SourceProtocolAt (readout : EnsembleProtocolReadout) : Prop :=
  readout.FourInitialConditionFamiliesAt ∧
    readout.OriginalSampleCountsAt ∧
      readout.OriginalNumericalControlAt ∧
        readout.OriginalSurvivalHalfLivesAt

theorem four_ensembles_contain_forty_thousand_initial_realizations
    (readout : EnsembleProtocolReadout)
    (protocol : readout.SourceProtocolAt) :
    readout.totalRealizationCount = 40000 := by
  rcases protocol.1 with ⟨kinematic, mass, _⟩
  rcases protocol.2.1 with ⟨perClass, total, _⟩
  simpa [kinematic, mass, perClass] using total

theorem reported_energy_control_is_a_majority_not_a_universal_bound
    (readout : EnsembleProtocolReadout)
    (protocol : readout.SourceProtocolAt) :
    readout.realizationCountPerClass <
        2 * readout.realizationsWithinEnergyTolerance ∧
      readout.realizationsWithinEnergyTolerance <
        readout.realizationCountPerClass :=
  protocol.2.2.1.2.2.2

noncomputable def originalEnsembleProtocolReadout :
    EnsembleProtocolReadout where
  kinematicClassCount := 2
  massClassCount := 2
  realizationCountPerClass := 10000
  totalRealizationCount := 40000
  testedAlgorithmCount := 3
  firstMassRatioValue := 1
  secondMassRatioValue := 2
  thirdMassRatioValue := 4
  coldInitialKineticEnergyValue := 0
  virializedInitialKineticEnergyValue := 1
  virializedInitialPotentialEnergyValue := -2
  reliableTimestepValue := 1 / 8
  unreliableTimestepValue := 1 / 4
  relativeEnergyToleranceValue := 1 / 10
  realizationsWithinEnergyTolerance := 6000
  virializedEqualMassHalfLifeValue := 95
  virializedUnequalMassHalfLifeValue := 63
  coldEqualMassHalfLifeValue := 42
  coldUnequalMassHalfLifeValue := 26
  reportedExponentialFitTimeUpperBound := 50

theorem original_ensemble_protocol_is_nonvacuously_realized :
    originalEnsembleProtocolReadout.SourceProtocolAt := by
  norm_num [SourceProtocolAt, FourInitialConditionFamiliesAt,
    OriginalSampleCountsAt, OriginalNumericalControlAt,
    OriginalSurvivalHalfLivesAt, originalEnsembleProtocolReadout]

end EnsembleProtocolReadout

/-- The paper-local route producing the selected trajectory disagreement. -/
inductive PZBFinitePrecisionTrajectoryDerivation where
  | arbitraryPrecisionBrutusReferenceAndHermiteTrajectoryDisagreement
deriving DecidableEq, Repr

/--
Paper-local data and proposition-valued relations. No field stores a proof of
convergence, trajectory failure, statistical recovery, or extrapolation.
-/
structure PZBFramework (T : PZBTypes) where
  selectedThreeBodySystem : T.System
  convergedInitialState : T.State
  approximateInitialState : T.State
  convergedFinalState : T.State
  approximateFinalState : T.State
  selectedTime : T.Time
  inputResolution : T.Resolution
  predictionResolution : T.Resolution
  convergenceResolution : T.Resolution
  brutusAlgorithm : T.Algorithm
  hermiteAlgorithm : T.Algorithm
  leapfrogAlgorithm : T.Algorithm
  validationRun : T.Run
  approximateRun : T.Run
  selectedEnsemble : T.Ensemble
  selectedObservable : T.Observable
  convergedDistribution : T.Distribution
  approximateDistribution : T.Distribution
  energyConservationThreshold : T.Threshold
  resonantThreeBodyRegime : T.Regime
  phaseSpaceDistanceFormulaReadout :
    PhaseSpaceDistanceFormulaReadout T.State T.Time T.Resolution
  dissolutionCriterionReadout : DissolutionCriterionReadout
  ensembleProtocolReadout : EnsembleProtocolReadout
  dissolutionCriterionRepresentsAt :
    DissolutionCriterionReadout -> T.System -> T.Ensemble ->
      T.Observable -> T.Regime -> Prop
  ensembleProtocolRepresentsAt :
    EnsembleProtocolReadout -> T.Ensemble -> T.Algorithm ->
      T.Algorithm -> T.Algorithm -> T.Regime -> Prop

  validThreeBodyModelAt : T.System → T.Regime → Prop
  deterministicNewtonianEvolutionAt : T.System → T.Regime → Prop
  resonantThreeBodySystemAt : T.System → T.Regime → Prop
  initialStateAdmissibleAt : T.System → T.State → T.Regime → Prop
  samePhysicalInitialRealizationAt :
    T.State → T.State → T.Regime → Prop
  finiteResolutionSpecificationAt :
    T.System → T.Resolution → T.Regime → Prop
  initialStatesCompatibleAt :
    T.State → T.State → T.Resolution → T.Regime → Prop

  phaseSpaceDistanceDefinedAt :
    T.State → T.State → T.Resolution → T.Regime → Prop
  solutionConvergedAt :
    T.System → T.Algorithm → T.Run → T.Resolution → T.Regime → Prop
  arbitraryPrecisionProtocolAt :
    T.System → T.Algorithm → T.Run → T.Regime → Prop
  integrationToleranceReducedAt : T.Run → T.Regime → Prop
  wordLengthIncreasedAt : T.Run → T.Regime → Prop
  convergenceIndependentOfStepAndWordLengthAt :
    T.System → T.Run → T.Resolution → T.Regime → Prop
  unstableTriangleValidationAt :
    T.Algorithm → T.Run → T.Regime → Prop

  algorithmAppliedAt :
    T.System → T.Algorithm → T.Run → T.Regime → Prop
  trajectoryAt :
    T.System → T.State → T.Time → T.State → T.Regime → Prop
  statesSeparatedBeyondAt :
    T.State → T.State → T.Resolution → T.Regime → Prop
  individualObservableDisagreesAt :
    T.System → T.Observable → T.Regime → Prop
  pointPredictionReliableAt :
    T.System → T.State → T.Time →
      T.Resolution → T.Resolution → T.Regime → Prop

  ensembleGeneratedAt :
    T.Ensemble → T.System → T.Regime → Prop
  ensembleUsesSameInitialRealizationsAt :
    T.Ensemble → T.Run → T.Run → T.Regime → Prop
  energyConservedWithinAt :
    T.Run → T.Threshold → T.Regime → Prop
  ensembleDistributionAt :
    T.Ensemble → T.Run → T.Observable →
      T.Distribution → T.Regime → Prop
  distributionsStatisticallyIndistinguishableAt :
    T.Distribution → T.Distribution → T.Regime → Prop
  ensembleStatisticReliableAt :
    T.Ensemble → T.Observable → T.Regime → Prop

  largerParticleNumberExtensionEstablishedAt : T.Regime → Prop
  otherDirectMethodExtensionEstablishedAt : T.Regime → Prop
  collisionlessExtensionEstablishedAt : T.Regime → Prop

namespace PZBFramework

variable {T : PZBTypes}

/-- The selected exact Newtonian three-body trajectory relation. -/
def threeBodyDynamics (framework : PZBFramework T) :
    Dynamics T.State T.Time where
  evolves := fun time initial final =>
    framework.trajectoryAt framework.selectedThreeBodySystem initial time final
      framework.resonantThreeBodyRegime

/--
The deterministic Newtonian classification is realized as forward uniqueness
of the exact trajectory relation at the selected reference state and time.
The uniqueness result is an explicit imported mathematical-physics premise;
numerical convergence alone does not supply it, and no global claim is made
about collision-singular states outside the selected test.

Primary-source anchor: sections 1-2, Newtonian equations of motion and the
same-initial-realization comparison with a converged solution.
-/
def ThreeBodyDynamicsDeterminismRealization
    (framework : PZBFramework T) : Prop :=
  framework.deterministicNewtonianEvolutionAt
      framework.selectedThreeBodySystem framework.resonantThreeBodyRegime ->
    framework.threeBodyDynamics.ForwardDeterministicAt
      framework.selectedTime framework.convergedInitialState

/--
The selected Section 2 formula is tied to the actual converged and
approximate final states, comparison time, convergence resolution, and the
paper's three-body, three-decimal validation branch.
-/
def SelectedPhaseSpaceDistanceFormulaAt
    (framework : PZBFramework T) : Prop :=
  let readout := framework.phaseSpaceDistanceFormulaReadout
  readout.selectedReferenceState = framework.convergedFinalState ∧
    readout.selectedComparisonState = framework.approximateFinalState ∧
      readout.selectedTime = framework.selectedTime ∧
        readout.selectedResolution = framework.convergenceResolution ∧
          readout.particleCount = 3 ∧
            readout.selectedDecimalPlaces = 3 ∧
              readout.SourceFormulaAt

def ConvergenceCriterionSetup
    (framework : PZBFramework T) : Prop :=
  framework.validThreeBodyModelAt
      framework.selectedThreeBodySystem
        framework.resonantThreeBodyRegime ∧
    framework.deterministicNewtonianEvolutionAt
        framework.selectedThreeBodySystem
          framework.resonantThreeBodyRegime ∧
      framework.resonantThreeBodySystemAt
          framework.selectedThreeBodySystem
            framework.resonantThreeBodyRegime ∧
        framework.phaseSpaceDistanceDefinedAt
            framework.convergedFinalState framework.approximateFinalState
              framework.convergenceResolution
                framework.resonantThreeBodyRegime ∧
          framework.SelectedPhaseSpaceDistanceFormulaAt

/--
The convergence setup carries the printed phase-space distance and
all-times decimal criterion, rather than only a named distance predicate.
-/
theorem convergence_criterion_setup_retains_printed_phase_space_formula
    (framework : PZBFramework T)
    (setup : framework.ConvergenceCriterionSetup) :
    framework.SelectedPhaseSpaceDistanceFormulaAt :=
  setup.2.2.2.2

/--
The Brutus validation route independently varies integration tolerance and
word length until the requested digits cease to change.
-/
def ArbitraryPrecisionValidationCalculation
    (framework : PZBFramework T) : Prop :=
  framework.ConvergenceCriterionSetup →
    framework.arbitraryPrecisionProtocolAt
        framework.selectedThreeBodySystem framework.brutusAlgorithm
          framework.validationRun framework.resonantThreeBodyRegime ∧
      framework.integrationToleranceReducedAt
          framework.validationRun framework.resonantThreeBodyRegime ∧
        framework.wordLengthIncreasedAt
            framework.validationRun framework.resonantThreeBodyRegime ∧
          framework.unstableTriangleValidationAt
              framework.brutusAlgorithm framework.validationRun
                framework.resonantThreeBodyRegime ∧
            framework.convergenceIndependentOfStepAndWordLengthAt
                framework.selectedThreeBodySystem framework.validationRun
                  framework.convergenceResolution
                    framework.resonantThreeBodyRegime ∧
              framework.solutionConvergedAt
                  framework.selectedThreeBodySystem framework.brutusAlgorithm
                    framework.validationRun framework.convergenceResolution
                      framework.resonantThreeBodyRegime

def EstablishedConvergedReferenceMethod
    (framework : PZBFramework T) : Prop :=
  framework.ConvergenceCriterionSetup ∧
    framework.arbitraryPrecisionProtocolAt
        framework.selectedThreeBodySystem framework.brutusAlgorithm
          framework.validationRun framework.resonantThreeBodyRegime ∧
      framework.integrationToleranceReducedAt
          framework.validationRun framework.resonantThreeBodyRegime ∧
        framework.wordLengthIncreasedAt
            framework.validationRun framework.resonantThreeBodyRegime ∧
          framework.unstableTriangleValidationAt
              framework.brutusAlgorithm framework.validationRun
                framework.resonantThreeBodyRegime ∧
            framework.convergenceIndependentOfStepAndWordLengthAt
                framework.selectedThreeBodySystem framework.validationRun
                  framework.convergenceResolution
                    framework.resonantThreeBodyRegime ∧
              framework.solutionConvergedAt
                  framework.selectedThreeBodySystem framework.brutusAlgorithm
                    framework.validationRun framework.convergenceResolution
                      framework.resonantThreeBodyRegime

theorem arbitrary_precision_checks_establish_converged_reference
    (framework : PZBFramework T)
    (setup : framework.ConvergenceCriterionSetup)
    (calculation : framework.ArbitraryPrecisionValidationCalculation) :
    framework.EstablishedConvergedReferenceMethod :=
  ⟨setup, calculation setup⟩

/-!
Raw comparison conditions downstream of the arbitrary-precision reference
construction. Keeping these separate lets the source-sensitive adapter begin
before `EstablishedConvergedReferenceMethod` rather than accepting that
completed package as a premise.
-/
def IndividualComparisonConditions
    (framework : PZBFramework T) : Prop :=
  framework.initialStateAdmissibleAt
      framework.selectedThreeBodySystem framework.convergedInitialState
        framework.resonantThreeBodyRegime ∧
    framework.initialStateAdmissibleAt
        framework.selectedThreeBodySystem framework.approximateInitialState
          framework.resonantThreeBodyRegime ∧
      framework.samePhysicalInitialRealizationAt
          framework.convergedInitialState framework.approximateInitialState
            framework.resonantThreeBodyRegime ∧
        framework.finiteResolutionSpecificationAt
            framework.selectedThreeBodySystem framework.inputResolution
              framework.resonantThreeBodyRegime ∧
          framework.initialStatesCompatibleAt
              framework.convergedInitialState framework.approximateInitialState
                framework.inputResolution framework.resonantThreeBodyRegime ∧
            framework.algorithmAppliedAt
                framework.selectedThreeBodySystem framework.hermiteAlgorithm
                  framework.approximateRun framework.resonantThreeBodyRegime

def IndividualComparisonSetup
    (framework : PZBFramework T) : Prop :=
  framework.EstablishedConvergedReferenceMethod ∧
    framework.initialStateAdmissibleAt
        framework.selectedThreeBodySystem framework.convergedInitialState
          framework.resonantThreeBodyRegime ∧
      framework.initialStateAdmissibleAt
          framework.selectedThreeBodySystem framework.approximateInitialState
            framework.resonantThreeBodyRegime ∧
        framework.samePhysicalInitialRealizationAt
            framework.convergedInitialState framework.approximateInitialState
              framework.resonantThreeBodyRegime ∧
          framework.finiteResolutionSpecificationAt
              framework.selectedThreeBodySystem framework.inputResolution
                framework.resonantThreeBodyRegime ∧
            framework.initialStatesCompatibleAt
                framework.convergedInitialState
                  framework.approximateInitialState framework.inputResolution
                    framework.resonantThreeBodyRegime ∧
              framework.algorithmAppliedAt
                  framework.selectedThreeBodySystem framework.hermiteAlgorithm
                    framework.approximateRun
                      framework.resonantThreeBodyRegime

/-- Assemble the selected comparison only after the converged Brutus
reference and the raw same-realization comparison conditions are both
available. -/
theorem converged_reference_and_conditions_establish_individual_comparison_setup
    (framework : PZBFramework T)
    (reference : framework.EstablishedConvergedReferenceMethod)
    (conditions : framework.IndividualComparisonConditions) :
    framework.IndividualComparisonSetup :=
  ⟨reference, conditions⟩

/-- Build the comparison setup from the raw validation and run conditions. -/
theorem validation_and_conditions_establish_individual_comparison_setup
    (framework : PZBFramework T)
    (convergenceSetup : framework.ConvergenceCriterionSetup)
    (validation : framework.ArbitraryPrecisionValidationCalculation)
    (conditions : framework.IndividualComparisonConditions) :
    framework.IndividualComparisonSetup :=
  framework.converged_reference_and_conditions_establish_individual_comparison_setup
    (framework.arbitrary_precision_checks_establish_converged_reference
      convergenceSetup validation)
    conditions

/--
The individual comparison route uses the same physical initial realization
but obtains a selected approximate result that disagrees with the converged
reference after divergence has had time to grow.
-/
def IndividualDivergenceCalculation
    (framework : PZBFramework T) : Prop :=
  framework.IndividualComparisonSetup →
    framework.trajectoryAt
        framework.selectedThreeBodySystem framework.convergedInitialState
          framework.selectedTime framework.convergedFinalState
            framework.resonantThreeBodyRegime ∧
      framework.trajectoryAt
          framework.selectedThreeBodySystem framework.approximateInitialState
            framework.selectedTime framework.approximateFinalState
              framework.resonantThreeBodyRegime ∧
        framework.statesSeparatedBeyondAt
            framework.convergedFinalState framework.approximateFinalState
              framework.predictionResolution
                framework.resonantThreeBodyRegime ∧
          framework.individualObservableDisagreesAt
              framework.selectedThreeBodySystem framework.selectedObservable
                framework.resonantThreeBodyRegime

def EstablishedIndividualTrajectoryDisagreement
    (framework : PZBFramework T) : Prop :=
  framework.IndividualComparisonSetup ∧
    framework.trajectoryAt
        framework.selectedThreeBodySystem framework.convergedInitialState
          framework.selectedTime framework.convergedFinalState
            framework.resonantThreeBodyRegime ∧
      framework.trajectoryAt
          framework.selectedThreeBodySystem framework.approximateInitialState
            framework.selectedTime framework.approximateFinalState
              framework.resonantThreeBodyRegime ∧
        framework.statesSeparatedBeyondAt
            framework.convergedFinalState framework.approximateFinalState
              framework.predictionResolution
                framework.resonantThreeBodyRegime ∧
          framework.individualObservableDisagreesAt
              framework.selectedThreeBodySystem framework.selectedObservable
                framework.resonantThreeBodyRegime

theorem comparison_with_converged_solution_establishes_individual_disagreement
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (calculation : framework.IndividualDivergenceCalculation) :
    framework.EstablishedIndividualTrajectoryDisagreement :=
  ⟨setup, calculation setup⟩

def PointPredictionReliabilityBridge
    (framework : PZBFramework T) : Prop :=
  framework.IndividualComparisonSetup →
    framework.pointPredictionReliableAt
        framework.selectedThreeBodySystem framework.convergedInitialState
          framework.selectedTime framework.inputResolution
            framework.predictionResolution
              framework.resonantThreeBodyRegime →
      ¬(∃ convergedFinal approximateFinal,
        framework.trajectoryAt
            framework.selectedThreeBodySystem framework.convergedInitialState
              framework.selectedTime convergedFinal
                framework.resonantThreeBodyRegime ∧
          framework.trajectoryAt
              framework.selectedThreeBodySystem
                framework.approximateInitialState framework.selectedTime
                  approximateFinal framework.resonantThreeBodyRegime ∧
            framework.statesSeparatedBeyondAt
              convergedFinal approximateFinal framework.predictionResolution
                framework.resonantThreeBodyRegime)

def IndividualPointPredictionUnreliable
    (framework : PZBFramework T) : Prop :=
  ¬framework.pointPredictionReliableAt
    framework.selectedThreeBodySystem framework.convergedInitialState
      framework.selectedTime framework.inputResolution
        framework.predictionResolution framework.resonantThreeBodyRegime

theorem individual_divergence_limits_point_prediction
    (framework : PZBFramework T)
    (disagreement : framework.EstablishedIndividualTrajectoryDisagreement)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.IndividualPointPredictionUnreliable := by
  intro reliable
  apply bridge disagreement.1 reliable
  exact
    ⟨framework.convergedFinalState, framework.approximateFinalState,
      disagreement.2.1, disagreement.2.2.1, disagreement.2.2.2.1⟩

/-- Attach the energy, radius, outward-motion, and first-time criterion. -/
def SelectedDissolutionCriterionAt
    (framework : PZBFramework T) : Prop :=
  framework.dissolutionCriterionRepresentsAt
      framework.dissolutionCriterionReadout
        framework.selectedThreeBodySystem framework.selectedEnsemble
          framework.selectedObservable framework.resonantThreeBodyRegime ∧
    framework.dissolutionCriterionReadout.SourceCriterionAt

/-- Attach all four source ensembles to the three algorithms actually tested. -/
def SelectedEnsembleProtocolAt
    (framework : PZBFramework T) : Prop :=
  framework.ensembleProtocolRepresentsAt framework.ensembleProtocolReadout
      framework.selectedEnsemble framework.brutusAlgorithm
        framework.hermiteAlgorithm framework.leapfrogAlgorithm
          framework.resonantThreeBodyRegime ∧
    framework.ensembleProtocolReadout.SourceProtocolAt

def EnsembleComparisonConditions
    (framework : PZBFramework T) : Prop :=
  framework.ensembleGeneratedAt
      framework.selectedEnsemble framework.selectedThreeBodySystem
        framework.resonantThreeBodyRegime ∧
    framework.ensembleUsesSameInitialRealizationsAt
        framework.selectedEnsemble framework.validationRun
          framework.approximateRun framework.resonantThreeBodyRegime ∧
      framework.algorithmAppliedAt
          framework.selectedThreeBodySystem framework.hermiteAlgorithm
            framework.approximateRun framework.resonantThreeBodyRegime ∧
        framework.energyConservedWithinAt
            framework.approximateRun framework.energyConservationThreshold
              framework.resonantThreeBodyRegime ∧
          framework.SelectedDissolutionCriterionAt ∧
            framework.SelectedEnsembleProtocolAt

theorem ensemble_conditions_retain_original_escape_and_four_class_protocol
    (framework : PZBFramework T)
    (conditions : framework.EnsembleComparisonConditions) :
    framework.SelectedDissolutionCriterionAt ∧
      framework.SelectedEnsembleProtocolAt :=
  conditions.2.2.2.2

def EnsembleComparisonSetup
    (framework : PZBFramework T) : Prop :=
  framework.EstablishedConvergedReferenceMethod ∧
    framework.EnsembleComparisonConditions

theorem converged_reference_and_conditions_establish_ensemble_comparison_setup
    (framework : PZBFramework T)
    (reference : framework.EstablishedConvergedReferenceMethod)
    (conditions : framework.EnsembleComparisonConditions) :
    framework.EnsembleComparisonSetup :=
  ⟨reference, conditions⟩

def EnsembleDistributionCalculation
    (framework : PZBFramework T) : Prop :=
  framework.EnsembleComparisonSetup →
    framework.ensembleDistributionAt
        framework.selectedEnsemble framework.validationRun
          framework.selectedObservable framework.convergedDistribution
            framework.resonantThreeBodyRegime ∧
      framework.ensembleDistributionAt
          framework.selectedEnsemble framework.approximateRun
            framework.selectedObservable framework.approximateDistribution
              framework.resonantThreeBodyRegime ∧
        framework.distributionsStatisticallyIndistinguishableAt
          framework.convergedDistribution framework.approximateDistribution
            framework.resonantThreeBodyRegime

def EnsembleReliabilityInterpretationBridge
    (framework : PZBFramework T) : Prop :=
  framework.EnsembleComparisonSetup →
    framework.distributionsStatisticallyIndistinguishableAt
        framework.convergedDistribution framework.approximateDistribution
          framework.resonantThreeBodyRegime →
      framework.ensembleStatisticReliableAt
        framework.selectedEnsemble framework.selectedObservable
          framework.resonantThreeBodyRegime

def EstablishedEnsembleStatisticalRecovery
    (framework : PZBFramework T) : Prop :=
  framework.EnsembleComparisonSetup ∧
    framework.ensembleDistributionAt
        framework.selectedEnsemble framework.validationRun
          framework.selectedObservable framework.convergedDistribution
            framework.resonantThreeBodyRegime ∧
      framework.ensembleDistributionAt
          framework.selectedEnsemble framework.approximateRun
            framework.selectedObservable framework.approximateDistribution
              framework.resonantThreeBodyRegime ∧
        framework.distributionsStatisticallyIndistinguishableAt
            framework.convergedDistribution framework.approximateDistribution
              framework.resonantThreeBodyRegime ∧
          framework.ensembleStatisticReliableAt
            framework.selectedEnsemble framework.selectedObservable
              framework.resonantThreeBodyRegime

theorem distribution_calculation_and_bridge_establish_ensemble_recovery
    (framework : PZBFramework T)
    (setup : framework.EnsembleComparisonSetup)
    (calculation : framework.EnsembleDistributionCalculation)
    (bridge : framework.EnsembleReliabilityInterpretationBridge) :
    framework.EstablishedEnsembleStatisticalRecovery := by
  have result := calculation setup
  exact ⟨setup, result.1, result.2.1, result.2.2,
    bridge setup result.2.2⟩

theorem checked_distribution_outputs_and_bridge_establish_ensemble_recovery
    (framework : PZBFramework T)
    (setup : framework.EnsembleComparisonSetup)
    (calculation : framework.EnsembleDistributionCalculation)
    (agreement :
      framework.distributionsStatisticallyIndistinguishableAt
        framework.convergedDistribution framework.approximateDistribution
          framework.resonantThreeBodyRegime)
    (bridge : framework.EnsembleReliabilityInterpretationBridge) :
    framework.EstablishedEnsembleStatisticalRecovery := by
  have distributions := calculation setup
  exact
    ⟨setup, distributions.1, distributions.2.1, agreement,
      bridge setup agreement⟩

/--
The tested result concerns selected resonant three-body ensembles and the
algorithms actually compared. The paper calls broader extensions conjectural
or matters for independent investigation.
-/
def ExtrapolationScopeQualification
    (framework : PZBFramework T) : Prop :=
  ¬framework.largerParticleNumberExtensionEstablishedAt
      framework.resonantThreeBodyRegime ∧
    ¬framework.otherDirectMethodExtensionEstablishedAt
        framework.resonantThreeBodyRegime ∧
      ¬framework.collisionlessExtensionEstablishedAt
        framework.resonantThreeBodyRegime

theorem individual_failure_and_ensemble_recovery_are_compatible
    (framework : PZBFramework T)
    (individual : framework.IndividualPointPredictionUnreliable)
    (ensemble : framework.EstablishedEnsembleStatisticalRecovery) :
    framework.IndividualPointPredictionUnreliable ∧
      framework.ensembleStatisticReliableAt
        framework.selectedEnsemble framework.selectedObservable
          framework.resonantThreeBodyRegime :=
  ⟨individual, ensemble.2.2.2.2⟩

theorem ensemble_recovery_retains_original_dissolution_and_protocol
    (framework : PZBFramework T)
    (result : framework.EstablishedEnsembleStatisticalRecovery) :
    framework.SelectedDissolutionCriterionAt ∧
      framework.SelectedEnsembleProtocolAt :=
  framework.ensemble_conditions_retain_original_escape_and_four_class_protocol
    result.1.2

def toSharedTrajectoryContext
    (framework : PZBFramework T) :
    FinitePrecisionTrajectoryContext
      T.System T.State T.Time T.Resolution T.Regime where
  selectedSystem := framework.selectedThreeBodySystem
  selectedReferenceInitialState := framework.convergedInitialState
  selectedComparisonInitialState := framework.approximateInitialState
  selectedTime := framework.selectedTime
  selectedInputResolution := framework.inputResolution
  selectedPredictionResolution := framework.predictionResolution
  selectedRegime := framework.resonantThreeBodyRegime
  validity :=
    { validAt := framework.validThreeBodyModelAt }
  deterministicEvolutionAt :=
    framework.deterministicNewtonianEvolutionAt
  admissibleInitialStateAt :=
    framework.initialStateAdmissibleAt
  finiteResolutionSpecificationAt :=
    framework.finiteResolutionSpecificationAt
  initialStatesCompatibleAt :=
    framework.initialStatesCompatibleAt
  trajectoryAt := framework.trajectoryAt
  statesSeparatedBeyondAt := framework.statesSeparatedBeyondAt
  pointPredictionReliableAt := framework.pointPredictionReliableAt

def selectedFinitePrecisionTrajectoryModel
    (framework : PZBFramework T) :
    FinitePrecisionTrajectoryModel
      T.System T.State T.Time T.Resolution T.Regime :=
  framework.toSharedTrajectoryContext.selectedModel

theorem selected_finite_precision_trajectory_model_retains_paper_semantics
    (framework : PZBFramework T) :
    framework.toSharedTrajectoryContext
      |>.SelectedFinitePrecisionTrajectorySemanticsAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  rfl

theorem three_body_determinism_realizes_shared_trajectory_determinism
    (framework : PZBFramework T)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.TrajectoryDeterminismRealizationAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  determinism

theorem individual_setup_realizes_shared_nearby_initial_setup
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup) :
    framework.toSharedTrajectoryContext
      |>.NearbyInitialTrajectorySetupAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  ⟨setup.1.1.1, setup.1.1.2.1, setup.2.1,
    setup.2.2.1, setup.2.2.2.2.1, setup.2.2.2.2.2.1⟩

theorem individual_setup_and_determinism_realize_shared_selected_setup
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.SelectedFinitePrecisionTrajectorySetupAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  ⟨framework.selected_finite_precision_trajectory_model_retains_paper_semantics,
    framework.individual_setup_realizes_shared_nearby_initial_setup setup,
    framework.three_body_determinism_realizes_shared_trajectory_determinism
      determinism⟩

/--
The shared nearby-state setup retains the selected model validity,
deterministic classification, two admissible initial states, input resolution,
and compatibility. Replaying those facts into the stronger individual
comparison setup keeps the Brutus convergence certificate, same-realization
fact, and Hermite-algorithm application paper-local.
-/
theorem shared_nearby_setup_replays_individual_comparison_setup
    (framework : PZBFramework T)
    (paperSetup : framework.IndividualComparisonSetup)
    (sharedSetup :
      framework.toSharedTrajectoryContext
        |>.NearbyInitialTrajectorySetupAt
          framework.selectedFinitePrecisionTrajectoryModel) :
    framework.IndividualComparisonSetup := by
  rcases sharedSetup with
    ⟨valid, deterministic, convergedAdmissible, approximateAdmissible,
      finiteResolution, compatible⟩
  rcases paperSetup with
    ⟨referenceMethod, _cachedConvergedAdmissible,
      _cachedApproximateAdmissible, sameRealization,
      _cachedFiniteResolution, _cachedCompatible, algorithm⟩
  rcases referenceMethod with
    ⟨criterion, protocol, tolerance, wordLength, validation,
      convergenceIndependent, converged⟩
  rcases criterion with
    ⟨_cachedValid, _cachedDeterministic, resonant, distance, formula⟩
  have localReferenceMethod :
      framework.EstablishedConvergedReferenceMethod :=
    ⟨⟨valid, deterministic, resonant, distance, formula⟩, protocol, tolerance,
      wordLength, validation, convergenceIndependent, converged⟩
  exact
    ⟨localReferenceMethod, convergedAdmissible, approximateAdmissible,
      sameRealization, finiteResolution, compatible, algorithm⟩

theorem individual_calculation_realizes_shared_divergence_calculation
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (calculation : framework.IndividualDivergenceCalculation) :
    framework.toSharedTrajectoryContext
      |>.TrajectoryDivergenceCalculationAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  intro sharedSetup
  have localSetup :=
    framework.shared_nearby_setup_replays_individual_comparison_setup
      setup sharedSetup
  have result := calculation localSetup
  exact
    ⟨framework.convergedFinalState, framework.approximateFinalState,
      result.1, result.2.1, result.2.2.1⟩

theorem point_prediction_bridge_realizes_shared_reliability_exclusion
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.ReliablePointPredictionExcludesDivergenceAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  intro sharedSetup reliable divergence
  have localSetup :=
    framework.shared_nearby_setup_replays_individual_comparison_setup
      setup sharedSetup
  exact bridge localSetup reliable divergence

theorem paper_inputs_make_shared_predictability_route_applicable
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization)
    (calculation : framework.IndividualDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.FinitePrecisionPredictabilityRouteApplicableAt
        framework.selectedFinitePrecisionTrajectoryModel :=
  framework.toSharedTrajectoryContext
    |>.setup_calculation_and_bridge_make_route_applicable
      framework.selected_finite_precision_trajectory_model_retains_paper_semantics
      (framework.individual_setup_realizes_shared_nearby_initial_setup setup)
      (framework
        |>.three_body_determinism_realizes_shared_trajectory_determinism
          determinism)
      (framework
        |>.individual_calculation_realizes_shared_divergence_calculation
          setup calculation)
      (framework
        |>.point_prediction_bridge_realizes_shared_reliability_exclusion
          setup bridge)

/--
The raw arbitrary-precision and individual-comparison route retained by the
source-sensitive explanation.
-/
def pzbFinitePrecisionTrajectoryDerivationObtains
    (framework : PZBFramework T) :
    PZBFinitePrecisionTrajectoryDerivation -> Prop
  | .arbitraryPrecisionBrutusReferenceAndHermiteTrajectoryDisagreement =>
      framework.ConvergenceCriterionSetup ∧
        framework.ArbitraryPrecisionValidationCalculation ∧
          framework.IndividualComparisonConditions ∧
            framework.ThreeBodyDynamicsDeterminismRealization ∧
              framework.IndividualDivergenceCalculation ∧
                framework.PointPredictionReliabilityBridge

/--
The individual-comparison argument of Sections 1-3 directly realizes the
structural explanation of deterministic point-prediction failure.
-/
theorem individual_comparison_realizes_structural_prediction_failure_explanation
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization)
    (calculation : framework.IndividualDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.DirectStructuralFinitePrecisionPredictionFailureExplanationAt :=
  framework.toSharedTrajectoryContext
    |>.applicable_route_realizes_structural_finite_precision_prediction_failure
      (framework.paper_inputs_make_shared_predictability_route_applicable
        setup determinism calculation bridge)

/-!
The Brutus validation is reconstructed from raw convergence premises before
the Hermite comparison enters the common route. The source theorem therefore
does not accept an established reference method, a packaged comparison setup,
the ordinary explanation, or a completed predictability endpoint.
-/
theorem
    arbitrary_precision_comparison_realizes_source_structural_prediction_failure
    (framework : PZBFramework T)
    (convergenceSetup : framework.ConvergenceCriterionSetup)
    (validation : framework.ArbitraryPrecisionValidationCalculation)
    (conditions : framework.IndividualComparisonConditions)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization)
    (calculation : framework.IndividualDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.DirectSourceStructuralFinitePrecisionPredictionFailureExplanationAt
        .arbitraryPrecisionBrutusReferenceAndHermiteTrajectoryDisagreement
          framework.pzbFinitePrecisionTrajectoryDerivationObtains := by
  have comparisonSetup :=
    framework.validation_and_conditions_establish_individual_comparison_setup
      convergenceSetup validation conditions
  have sourceRealized :
      framework.pzbFinitePrecisionTrajectoryDerivationObtains
        .arbitraryPrecisionBrutusReferenceAndHermiteTrajectoryDisagreement :=
    ⟨convergenceSetup, validation, conditions, determinism, calculation,
      bridge⟩
  have applicable :=
    framework.paper_inputs_make_shared_predictability_route_applicable
      comparisonSetup determinism calculation bridge
  exact
    framework.selectedFinitePrecisionTrajectoryModel
      |>.source_derivation_and_technical_route_realize_source_structural_prediction_failure
        .arbitraryPrecisionBrutusReferenceAndHermiteTrajectoryDisagreement
          framework.pzbFinitePrecisionTrajectoryDerivationObtains
            sourceRealized applicable.2

theorem individual_comparison_realizes_shared_predictability_limit
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization)
    (calculation : framework.IndividualDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.EstablishedFinitePrecisionPredictabilityLimitAt
        framework.selectedFinitePrecisionTrajectoryModel := by
  have sharedSetup :=
    framework.individual_setup_realizes_shared_nearby_initial_setup setup
  have divergence :=
    framework.individual_calculation_realizes_shared_divergence_calculation
      setup calculation sharedSetup
  have forwardDeterministic :=
    framework.three_body_determinism_realizes_shared_trajectory_determinism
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
        setup bridge sharedSetup reliable divergence
  exact
    ⟨framework.selected_finite_precision_trajectory_model_retains_paper_semantics,
      sharedSetup, divergence, uniqueReference, unreliable⟩

/--
The approximate-versus-converged individual comparison in Secs. 1-3 realizes
the direct shared proposition. It ends at selected point-prediction failure;
the paper's separate ensemble-reliability result is not imported here.
-/
theorem individual_comparison_exhibits_nonvacuous_shared_predictability_limit
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization)
    (calculation : framework.IndividualDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.selectedFinitePrecisionTrajectoryModel
      |>.NonvacuousFinitePrecisionPredictabilityAt :=
  framework.toSharedTrajectoryContext
    |>.established_limit_exhibits_nonvacuous_finite_precision_predictability
      (framework.individual_comparison_realizes_shared_predictability_limit
        setup determinism calculation bridge)

inductive TrajectoryTheory where
  | newtonianThreeBodyDynamics

inductive TrajectoryWorld where
  | selectedResonantThreeBodySystem

def toSharedTrajectoryInterpretation
    (framework : PZBFramework T) :
    FinitePrecisionTrajectoryInterpretation
      TrajectoryTheory TrajectoryWorld
        T.System T.State T.Time T.Resolution T.Regime where
  theoryUsesTrajectoryModel := fun theory model =>
    theory = .newtonianThreeBodyDynamics ∧
      model = framework.selectedFinitePrecisionTrajectoryModel ∧
        framework.deterministicNewtonianEvolutionAt
          framework.selectedThreeBodySystem framework.resonantThreeBodyRegime
  trajectoryModelRepresentsWorld := fun model world =>
    model = framework.selectedFinitePrecisionTrajectoryModel ∧
      world = .selectedResonantThreeBodySystem ∧
        framework.resonantThreeBodySystemAt
          framework.selectedThreeBodySystem framework.resonantThreeBodyRegime
  theoryClaim := fun _ model claim =>
    framework.toSharedTrajectoryContext
      |>.TrajectoryClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedTrajectoryContext
      |>.TrajectoryClaimHoldsAt model claim

theorem trajectory_model_inputs_establish_theory_model_grounding
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization) :
    framework.toSharedTrajectoryContext
      |>.TheoryModelGroundingAt
        framework.toSharedTrajectoryInterpretation
          .newtonianThreeBodyDynamics .selectedResonantThreeBodySystem
            framework.selectedFinitePrecisionTrajectoryModel := by
  have theoryUse :
    framework.toSharedTrajectoryInterpretation
      |>.theoryUsesTrajectoryModel
          .newtonianThreeBodyDynamics
            framework.selectedFinitePrecisionTrajectoryModel :=
    ⟨rfl, rfl, setup.1.1.2.1⟩
  have worldRepresentation :
      framework.toSharedTrajectoryInterpretation
        |>.trajectoryModelRepresentsWorld
          framework.selectedFinitePrecisionTrajectoryModel
            .selectedResonantThreeBodySystem :=
    ⟨rfl, rfl, setup.1.1.2.2.1⟩
  exact
    framework.toSharedTrajectoryContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedTrajectoryInterpretation
        .newtonianThreeBodyDynamics .selectedResonantThreeBodySystem
        framework.selectedFinitePrecisionTrajectoryModel
        (framework
          |>.individual_setup_and_determinism_realize_shared_selected_setup
            setup determinism)
        theoryUse worldRepresentation
        (fun _claim conclusion => conclusion)
        (fun _claim conclusion => conclusion)

theorem individual_comparison_establishes_grounded_predictability_limit
    (framework : PZBFramework T)
    (setup : framework.IndividualComparisonSetup)
    (determinism : framework.ThreeBodyDynamicsDeterminismRealization)
    (calculation : framework.IndividualDivergenceCalculation)
    (bridge : framework.PointPredictionReliabilityBridge) :
    framework.toSharedTrajectoryContext
      |>.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
        framework.toSharedTrajectoryInterpretation
          .newtonianThreeBodyDynamics .selectedResonantThreeBodySystem
            framework.selectedFinitePrecisionTrajectoryModel := by
  have established :=
    framework
      |>.individual_comparison_realizes_shared_predictability_limit
        setup determinism calculation bridge
  exact
    framework.toSharedTrajectoryContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toSharedTrajectoryInterpretation established
          (framework
            |>.trajectory_model_inputs_establish_theory_model_grounding
              setup determinism)

theorem grounded_individual_predictability_transfers_every_shared_claim
    (framework : PZBFramework T)
    (grounded :
      framework.toSharedTrajectoryContext
        |>.TheoryModelGroundedFinitePrecisionPredictabilityLimitAt
          framework.toSharedTrajectoryInterpretation
            .newtonianThreeBodyDynamics .selectedResonantThreeBodySystem
              framework.selectedFinitePrecisionTrajectoryModel) :
    ∀ claim : FinitePrecisionTrajectoryClaim,
      (framework.toSharedTrajectoryContext.toTheoryModelContext
        framework.toSharedTrajectoryInterpretation
        |>.theoryEntails
          (FinitePrecisionTrajectoryContext.trajectoryTheoryAt
            TrajectoryTheory.newtonianThreeBodyDynamics
              framework.selectedFinitePrecisionTrajectoryModel)
          claim ()) ∧
        (framework.toSharedTrajectoryContext.toTheoryModelContext
          framework.toSharedTrajectoryInterpretation
          |>.trueIn
            (FinitePrecisionTrajectoryContext.trajectoryWorldAt
              TrajectoryWorld.selectedResonantThreeBodySystem
                framework.selectedFinitePrecisionTrajectoryModel)
            claim ()) :=
  framework.toSharedTrajectoryContext
    |>.grounded_limit_transfers_all_claims_to_theory_and_world grounded

namespace Countermodels

structure ReducedEnsembleComparisonReadout where
  relativeEnergyError : Real
  energyTolerance : Real
  referenceSurvivalFraction : Real
  approximateSurvivalFraction : Real
  statisticalTolerance : Real
  individualPhaseSpaceDistance : Real
  individualRecognitionThreshold : Real

def EnergyConservedWithinTolerance
    (readout : ReducedEnsembleComparisonReadout) : Prop :=
  0 < readout.energyTolerance ∧
    |readout.relativeEnergyError| <= readout.energyTolerance

def SelectedDistributionsStatisticallyAgree
    (readout : ReducedEnsembleComparisonReadout) : Prop :=
  0 < readout.statisticalTolerance ∧
    |readout.approximateSurvivalFraction -
        readout.referenceSurvivalFraction| <= readout.statisticalTolerance

def IndividualTrajectoryIsUnreliable
    (readout : ReducedEnsembleComparisonReadout) : Prop :=
  0 < readout.individualRecognitionThreshold ∧
    readout.individualRecognitionThreshold <
      readout.individualPhaseSpaceDistance

noncomputable def energyControlWithoutStatisticalAgreement :
    ReducedEnsembleComparisonReadout where
  relativeEnergyError := 1 / 100
  energyTolerance := 1 / 10
  referenceSurvivalFraction := 4 / 5
  approximateSurvivalFraction := 1 / 5
  statisticalTolerance := 1 / 10
  individualPhaseSpaceDistance := 1 / 5
  individualRecognitionThreshold := 1 / 10

theorem energy_conservation_alone_does_not_supply_statistical_agreement :
    EnergyConservedWithinTolerance
        energyControlWithoutStatisticalAgreement ∧
      ¬SelectedDistributionsStatisticallyAgree
        energyControlWithoutStatisticalAgreement := by
  norm_num [EnergyConservedWithinTolerance,
    SelectedDistributionsStatisticallyAgree,
    energyControlWithoutStatisticalAgreement, abs_of_nonneg, abs_of_nonpos]

noncomputable def pointwiseFailureAndEnsembleSuccess :
    ReducedEnsembleComparisonReadout where
  relativeEnergyError := 1 / 100
  energyTolerance := 1 / 10
  referenceSurvivalFraction := 4 / 5
  approximateSurvivalFraction := 4 / 5
  statisticalTolerance := 1 / 100
  individualPhaseSpaceDistance := 1 / 5
  individualRecognitionThreshold := 1 / 10

theorem unreliable_individual_trajectory_is_compatible_with_reliable_ensemble :
    EnergyConservedWithinTolerance pointwiseFailureAndEnsembleSuccess ∧
      IndividualTrajectoryIsUnreliable pointwiseFailureAndEnsembleSuccess ∧
        SelectedDistributionsStatisticallyAgree
          pointwiseFailureAndEnsembleSuccess := by
  norm_num [EnergyConservedWithinTolerance,
    IndividualTrajectoryIsUnreliable,
    SelectedDistributionsStatisticallyAgree,
    pointwiseFailureAndEnsembleSuccess, abs_of_nonneg]

noncomputable def pzbDeterministicPointFailureWithEnsembleAgreement :
    FinitePrecisionTrajectoryBoundaryReadout Bool where
  referenceInitialState := false
  comparisonInitialState := true
  referenceFinalState := false
  comparisonFinalState := true
  initialStateDistance := 1 / 10000
  inputResolution := 1 / 1000
  finalStateDistance :=
    pointwiseFailureAndEnsembleSuccess.individualPhaseSpaceDistance
  predictionResolution :=
    pointwiseFailureAndEnsembleSuccess.individualRecognitionThreshold
  referenceSuccessorCount := 1
  firstReferenceSuccessorState := false
  secondReferenceSuccessorState := false
  ensembleRealizationCount := 10000
  referenceEnsembleFraction :=
    pointwiseFailureAndEnsembleSuccess.referenceSurvivalFraction
  approximateEnsembleFraction :=
    pointwiseFailureAndEnsembleSuccess.approximateSurvivalFraction
  statisticalTolerance :=
    pointwiseFailureAndEnsembleSuccess.statisticalTolerance

theorem pzb_realizes_shared_deterministic_point_and_ensemble_boundary :
    pzbDeterministicPointFailureWithEnsembleAgreement.HasFiniteResolutionDivergenceAt ∧
      pzbDeterministicPointFailureWithEnsembleAgreement.HasUniqueReferenceEvolutionAt ∧
        ¬pzbDeterministicPointFailureWithEnsembleAgreement.HasOnticIndeterminismAt ∧
          pzbDeterministicPointFailureWithEnsembleAgreement.HasTestedEnsembleAgreementAt := by
  norm_num [FinitePrecisionTrajectoryBoundaryReadout.HasFiniteResolutionDivergenceAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasUniqueReferenceEvolutionAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasOnticIndeterminismAt,
    FinitePrecisionTrajectoryBoundaryReadout.HasTestedEnsembleAgreementAt,
    pzbDeterministicPointFailureWithEnsembleAgreement,
    pointwiseFailureAndEnsembleSuccess, abs_of_nonneg]

structure ReducedPhaseSpaceDistanceReadout where
  particleCount : Nat
  positionDifferenceSquare : Real
  velocityDifferenceSquare : Real
  phaseSpaceDistanceSquare : Real

def PhaseSpaceComparisonAvailable
    (readout : ReducedPhaseSpaceDistanceReadout) : Prop :=
  0 < readout.particleCount ∧
    0 <= readout.positionDifferenceSquare ∧
      0 <= readout.velocityDifferenceSquare ∧
        0 < readout.phaseSpaceDistanceSquare

def PrintedPhaseSpaceDistanceEquation
    (readout : ReducedPhaseSpaceDistanceReadout) : Prop :=
  readout.phaseSpaceDistanceSquare =
    (1 / (6 * (readout.particleCount : Real))) *
      (readout.positionDifferenceSquare + readout.velocityDifferenceSquare)

def wrongPhaseSpaceDistanceReadout :
    ReducedPhaseSpaceDistanceReadout where
  particleCount := 1
  positionDifferenceSquare := 6
  velocityDifferenceSquare := 0
  phaseSpaceDistanceSquare := 2

theorem named_phase_space_distance_does_not_supply_equation_one :
    PhaseSpaceComparisonAvailable wrongPhaseSpaceDistanceReadout ∧
      ¬PrintedPhaseSpaceDistanceEquation
        wrongPhaseSpaceDistanceReadout := by
  norm_num [PhaseSpaceComparisonAvailable,
    PrintedPhaseSpaceDistanceEquation, wrongPhaseSpaceDistanceReadout]

/-- Positive escape energy alone does not cross the paper's spatial cutoff. -/
noncomputable def unboundEscaperInsideSourceRadius :
    DissolutionCriterionReadout :=
  { DissolutionCriterionReadout.originalDissolutionCriterionReadout with
      distanceFromBarycenterAt := fun _ => 1 }

theorem unbound_energy_does_not_establish_twice_virial_escape_radius :
    unboundEscaperInsideSourceRadius.EscaperUnboundAt 1 ∧
      ¬unboundEscaperInsideSourceRadius.OutsideTwiceInitialVirialRadiusAt 1 := by
  norm_num [DissolutionCriterionReadout.EscaperUnboundAt,
    DissolutionCriterionReadout.OutsideTwiceInitialVirialRadiusAt,
    unboundEscaperInsideSourceRadius,
    DissolutionCriterionReadout.originalDissolutionCriterionReadout]

/-- An unbound remote particle can still be approaching the barycenter. -/
noncomputable def inwardMovingUnboundRemoteEscaper :
    DissolutionCriterionReadout :=
  { DissolutionCriterionReadout.originalDissolutionCriterionReadout with
      outwardCenterOfMassVelocityAt := fun _ => -1 }

theorem energy_and_radius_do_not_establish_outward_escape :
    (inwardMovingUnboundRemoteEscaper.EscaperUnboundAt 1 ∧
      inwardMovingUnboundRemoteEscaper.OutsideTwiceInitialVirialRadiusAt 1) ∧
      ¬inwardMovingUnboundRemoteEscaper.RecedingFromCenterOfMassAt 1 := by
  norm_num [DissolutionCriterionReadout.EscaperUnboundAt,
    DissolutionCriterionReadout.OutsideTwiceInitialVirialRadiusAt,
    DissolutionCriterionReadout.RecedingFromCenterOfMassAt,
    inwardMovingUnboundRemoteEscaper,
    DissolutionCriterionReadout.originalDissolutionCriterionReadout]

/-- A qualifying later integral step is not necessarily the first one. -/
noncomputable def lateQualifiedDissolutionStep :
    DissolutionCriterionReadout :=
  { DissolutionCriterionReadout.originalDissolutionCriterionReadout with
      selectedIntegralStep := 2 }

theorem qualifying_escape_step_does_not_establish_first_dissolution :
    lateQualifiedDissolutionStep.EscaperQualifiesAt
        lateQualifiedDissolutionStep.selectedIntegralStep ∧
      ¬lateQualifiedDissolutionStep.FirstQualifiedIntegralStepAt := by
  constructor
  · norm_num [DissolutionCriterionReadout.EscaperQualifiesAt,
      DissolutionCriterionReadout.EscaperUnboundAt,
      DissolutionCriterionReadout.OutsideTwiceInitialVirialRadiusAt,
      DissolutionCriterionReadout.RecedingFromCenterOfMassAt,
      lateQualifiedDissolutionStep,
      DissolutionCriterionReadout.originalDissolutionCriterionReadout]
  · intro first
    have earlier := first.2 1 (by norm_num [lateQualifiedDissolutionStep])
    apply earlier
    norm_num [DissolutionCriterionReadout.EscaperQualifiesAt,
      DissolutionCriterionReadout.EscaperUnboundAt,
      DissolutionCriterionReadout.OutsideTwiceInitialVirialRadiusAt,
      DissolutionCriterionReadout.RecedingFromCenterOfMassAt,
      lateQualifiedDissolutionStep,
      DissolutionCriterionReadout.originalDissolutionCriterionReadout]

/-- Escaper kinematics do not by themselves prove the remaining pair is bound. -/
noncomputable def qualifyingEscaperWithoutBoundBinary :
    DissolutionCriterionReadout :=
  { DissolutionCriterionReadout.originalDissolutionCriterionReadout with
      remainingBinaryBindingEnergyValue := 1 }

theorem qualifying_escaper_does_not_establish_surviving_bound_binary :
    qualifyingEscaperWithoutBoundBinary.EscaperQualifiesAt 1 ∧
      ¬qualifyingEscaperWithoutBoundBinary.SurvivingBinaryBoundAt := by
  norm_num [DissolutionCriterionReadout.EscaperQualifiesAt,
    DissolutionCriterionReadout.EscaperUnboundAt,
    DissolutionCriterionReadout.OutsideTwiceInitialVirialRadiusAt,
    DissolutionCriterionReadout.RecedingFromCenterOfMassAt,
    DissolutionCriterionReadout.SurvivingBinaryBoundAt,
    qualifyingEscaperWithoutBoundBinary,
    DissolutionCriterionReadout.originalDissolutionCriterionReadout]

/-- Naming all four physical classes does not fix the number of realizations. -/
noncomputable def fourFamiliesWithoutFortyThousandRealizations :
    EnsembleProtocolReadout :=
  { EnsembleProtocolReadout.originalEnsembleProtocolReadout with
      totalRealizationCount := 10000 }

theorem four_initial_condition_classes_do_not_fix_total_sample_count :
    fourFamiliesWithoutFortyThousandRealizations.FourInitialConditionFamiliesAt ∧
      ¬fourFamiliesWithoutFortyThousandRealizations.OriginalSampleCountsAt := by
  norm_num [EnsembleProtocolReadout.FourInitialConditionFamiliesAt,
    EnsembleProtocolReadout.OriginalSampleCountsAt,
    fourFamiliesWithoutFortyThousandRealizations,
    EnsembleProtocolReadout.originalEnsembleProtocolReadout]

def EveryRealizationMeetsEnergyToleranceAt
    (readout : EnsembleProtocolReadout) : Prop :=
  readout.realizationsWithinEnergyTolerance =
    readout.realizationCountPerClass

theorem majority_energy_control_does_not_bound_every_realization :
    (EnsembleProtocolReadout.originalEnsembleProtocolReadout
        |>.OriginalNumericalControlAt) ∧
      ¬EveryRealizationMeetsEnergyToleranceAt
        EnsembleProtocolReadout.originalEnsembleProtocolReadout := by
  norm_num [EnsembleProtocolReadout.OriginalNumericalControlAt,
    EveryRealizationMeetsEnergyToleranceAt,
    EnsembleProtocolReadout.originalEnsembleProtocolReadout]

def WithinReportedReliableTimestepAt (step : Real) : Prop :=
  0 < step ∧ step ≤ (1 / 8 : Real)

theorem positive_timestep_does_not_establish_reported_reliable_threshold :
    (0 : Real) < (1 / 4 : Real) ∧
      ¬WithinReportedReliableTimestepAt (1 / 4 : Real) := by
  norm_num [WithinReportedReliableTimestepAt]

def EqualSurvivalHalfLivesAt
    (readout : EnsembleProtocolReadout) : Prop :=
  readout.virializedEqualMassHalfLifeValue =
      readout.virializedUnequalMassHalfLifeValue ∧
    readout.coldEqualMassHalfLifeValue =
      readout.coldUnequalMassHalfLifeValue

theorem four_ensemble_protocol_does_not_imply_equal_survival_half_lives :
    EnsembleProtocolReadout.originalEnsembleProtocolReadout.SourceProtocolAt ∧
      ¬EqualSurvivalHalfLivesAt
        EnsembleProtocolReadout.originalEnsembleProtocolReadout := by
  refine ⟨EnsembleProtocolReadout.original_ensemble_protocol_is_nonvacuously_realized,
    ?_⟩
  norm_num [EqualSurvivalHalfLivesAt,
    EnsembleProtocolReadout.originalEnsembleProtocolReadout]

def ExponentialFitAppliesAt
    (readout : EnsembleProtocolReadout) (time : Real) : Prop :=
  time ≤ readout.reportedExponentialFitTimeUpperBound

theorem reported_survival_fit_does_not_extend_to_arbitrary_late_times :
    (EnsembleProtocolReadout.originalEnsembleProtocolReadout
        |>.OriginalSurvivalHalfLivesAt) ∧
      ¬ExponentialFitAppliesAt
        EnsembleProtocolReadout.originalEnsembleProtocolReadout 60 := by
  norm_num [EnsembleProtocolReadout.OriginalSurvivalHalfLivesAt,
    ExponentialFitAppliesAt,
    EnsembleProtocolReadout.originalEnsembleProtocolReadout]

end Countermodels

end PZBFramework

end PhysicsLogic.Papers.PortegiesZwartBoekholt2014
