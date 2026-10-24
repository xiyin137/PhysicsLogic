import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.OperationalValue
import PhysicsLogic.Framework.OperationalErrorDisturbance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Heisenberg 1927

This module parses W. Heisenberg's *Über den anschaulichen Inhalt der
quantentheoretischen Kinematik und Mechanik*. It keeps distinct:

* the operational definition of a quantity through a measurement procedure;
* the gamma-ray microscope accuracy-and-disturbance argument;
* the operational definitions and limits of trajectory, velocity, and energy;
* the selected Gaussian/Jordan-transform calculation of equation (6);
* experiment-relative exactness and the two-field transition calculation;
* the obstruction to a direct high-excitation classical limit;
* the repeated-observation argument about probability packets and paths;
* free-packet spreading and the diffraction-grating classicality test;
* transition-time resolution, resonance fluorescence, weak quantization, and
  the coupled rotor-rack distinction;
* the paper's qualified rejection of the classical causal premise; and
* the corrections and limitations stated in the proof-stage addendum.

The module deliberately does not import the later shared
`StateDispersionUncertainty` framework. Heisenberg's `p₁ q₁ ∼ h` concerns
operational measurement accuracy and intervention-induced momentum
uncertainty. Kennard's and Robertson's later results concern dispersions of a
prepared state. The paper's optical, Compton, Fourier-transform, packet, and
interpretive calculations remain explicit proposition-valued hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Heisenberg1927

open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Philosophy.Observability
open PhysicsLogic.Philosophy.OperationalValue
open PhysicsLogic.Framework

universe
  uDescription uSystem uState uPreparation uIntervention uProcedure
  uApparatus uQuantity uValue uRecord uRegime uAccuracy uScale
  uAmplitude uProbability uTime uTrajectory uLaw uField uHamiltonian
  uSpectrum uPeriod uCoupling

inductive HeisenbergTheory where
  | operationalQuantumKinematics

inductive HeisenbergWorld where
  | gammaMicroscopeElectron

/--
Heisenberg's source-specific operational-tradeoff derivation: the corrected
gamma-microscope mechanism, its separate selected-Gaussian calculation, and
the paper's final qualified scope assessment.
-/
inductive HeisenbergOperationalTradeoffDerivation where
  | gammaMicroscopeCorrectedRecoilSelectedGaussianRoleAndQualifiedScope
deriving DecidableEq, Repr

structure HeisenbergTypes where
  Description : Type uDescription
  System : Type uSystem
  State : Type uState
  Preparation : Type uPreparation
  Intervention : Type uIntervention
  Procedure : Type uProcedure
  Apparatus : Type uApparatus
  Quantity : Type uQuantity
  Value : Type uValue
  Record : Type uRecord
  Regime : Type uRegime
  Accuracy : Type uAccuracy
  Scale : Type uScale
  Amplitude : Type uAmplitude
  Probability : Type uProbability
  Time : Type uTime
  Trajectory : Type uTrajectory
  Law : Type uLaw
  Field : Type uField
  Hamiltonian : Type uHamiltonian
  Spectrum : Type uSpectrum
  Period : Type uPeriod
  Coupling : Type uCoupling

/--
Paper-local physical vocabulary. Relations are proposition-valued; no field
supplies a proof of a desired conclusion.
-/
structure HeisenbergFramework (T : HeisenbergTypes) where
  selectedDescription : T.Description
  electronSystem : T.System
  boundElectronSystem : T.System
  macroscopicSystem : T.System
  stationaryAtomSystem : T.System
  harmonicOscillatorSystem : T.System
  freeParticleSystem : T.System
  gratingElectronSystem : T.System
  interruptedPeriodicSystem : T.System
  coupledRotatorRackSystem : T.System
  rotatorSystem : T.System
  rackSystem : T.System

  initialState : T.State
  firstLocalizedState : T.State
  evolvedPacketState : T.State
  secondLocalizedState : T.State
  stationaryOneSState : T.State
  highExcitationState : T.State
  highExcitationPacketState : T.State
  coherentAfterFirstFieldState : T.State
  unmeasuredFinalTransitionState : T.State
  intermediateMeasuredState : T.State
  measuredFinalTransitionState : T.State
  exactPositionState : T.State
  finiteFreePacketState : T.State
  evolvedFreePacketState : T.State
  excitedAtomState : T.State
  groundAtomState : T.State
  resonanceCoherentState : T.State
  energySeparatedState : T.State
  rotatorState : T.State

  selectedPreparation : T.Preparation
  gammaIntervention : T.Intervention
  gammaProcedure : T.Procedure
  collisionPositionProcedure : T.Procedure
  dopplerVelocityProcedure : T.Procedure
  franckHertzEnergyProcedure : T.Procedure
  sternGerlachEnergyProcedure : T.Procedure
  referenceValueProcedure : T.Procedure
  samePartitionProcedure : T.Procedure
  differentPartitionProcedure : T.Procedure
  uninterruptedTransitionProcedure : T.Procedure
  intermediateStateProcedure : T.Procedure
  gratingLocalizationProcedure : T.Procedure
  jumpTimeProcedure : T.Procedure
  resonancePhaseProcedure : T.Procedure
  rotatorEnergyProcedure : T.Procedure
  gammaApparatus : T.Apparatus
  firstRecord : T.Record
  secondRecord : T.Record

  position : T.Quantity
  momentum : T.Quantity
  velocity : T.Quantity
  energy : T.Quantity
  actionVariable : T.Quantity
  phase : T.Quantity
  firstPositionValue : T.Value
  secondPositionValue : T.Value
  selectedMomentumValue : T.Value
  positionAccuracy : T.Accuracy
  momentumAccuracy : T.Accuracy
  energyAccuracy : T.Accuracy
  finitePositionWidth : T.Accuracy
  finiteMomentumWidth : T.Accuracy
  planckScale : T.Scale
  exactGaussianScale : T.Scale
  electronSizeBound : T.Scale
  gratingSpacing : T.Scale
  electronWavelength : T.Scale
  shortenedWavelength : T.Scale
  selectedMassScale : T.Scale
  packetBroadeningScale : T.Scale
  rotatorLevelSpacing : T.Scale
  interactionEnergyScale : T.Scale
  accuracyMagnitude : T.Accuracy → Real
  scaleMagnitude : T.Scale → Real
  valueMagnitude : T.Value → Real
  amplitudeValueAt : T.Amplitude → T.Quantity → Real → Complex
  complexIntegralValueAt : (Real → Complex) → Complex
  jordanKernelValueAt : Real → Real → Complex
  complexFunctionsProportionalAt :
    (Real → Complex) → (Real → Complex) → T.Regime → Prop
  realFunctionsProportionalAt :
    (Real → Real) → (Real → Real) → T.Regime → Prop

  selectedGaussianAmplitude : T.Amplitude
  stationaryPositionAmplitude : T.Amplitude
  stationaryMomentumAmplitude : T.Amplitude
  firstFieldAmplitude : T.Amplitude
  secondFieldAmplitude : T.Amplitude
  coherentCompositeAmplitude : T.Amplitude
  phaseRandomizedAmplitude : T.Amplitude
  freeInitialAmplitude : T.Amplitude
  freeEvolvedAmplitude : T.Amplitude
  resonanceAmplitude : T.Amplitude
  separatedResonanceAmplitude : T.Amplitude
  secondPositionProbability : T.Probability
  stationaryPositionProbability : T.Probability
  stationaryMomentumProbability : T.Probability
  coherentTransitionProbability : T.Probability
  measuredTransitionProbability : T.Probability
  phaseAveragedTransitionProbability : T.Probability
  freePacketProbability : T.Probability
  gratingQuantumProbability : T.Probability
  gratingLocalizedProbability : T.Probability
  firstObservationTime : T.Time
  secondObservationTime : T.Time
  energyMeasurementDuration : T.Time
  transitionTime : T.Time
  transitionTimeWindow : T.Time
  disturbanceInterval : T.Time
  observedTrajectory : T.Trajectory
  highExcitationTrajectory : T.Trajectory
  freeParticleTrajectory : T.Trajectory
  selectedConservationLaw : T.Law
  hamiltonEquationsLaw : T.Law
  linearSchrodingerLaw : T.Law
  energyConservationLaw : T.Law

  firstTransitionField : T.Field
  secondTransitionField : T.Field
  resonanceRadiationField : T.Field
  separatingMagneticField : T.Field
  selectedHamiltonian : T.Hamiltonian
  freeParticleHamiltonian : T.Hamiltonian
  coupledSystemHamiltonian : T.Hamiltonian
  rotatorHamiltonian : T.Hamiltonian
  emittedSpectrum : T.Spectrum
  highExcitationPeriod : T.Period
  interruptedSystemPeriod : T.Period
  rotatorPeriod : T.Period
  coupledSystemPeriod : T.Period
  rotorRackCoupling : T.Coupling

  quantumRegime : T.Regime
  freeElectronRegime : T.Regime
  boundElectronRegime : T.Regime
  microMacroRegime : T.Regime
  stationaryStateRegime : T.Regime
  energyMeasurementRegime : T.Regime
  transitionRegime : T.Regime
  highExcitationRegime : T.Regime
  freePacketRegime : T.Regime
  gratingRegime : T.Regime
  jumpTimingRegime : T.Regime
  resonanceRegime : T.Regime
  interruptedRegime : T.Regime
  coupledSystemRegime : T.Regime

  validDescriptionAt : T.Description → T.Regime → Prop

  prepares :
    T.Preparation → T.System → T.State → T.Regime → Prop
  performs :
    T.Procedure → T.Apparatus → T.Intervention → T.System →
      T.State → T.State → T.Record → T.Regime → Prop
  recordIndicates :
    T.Record → T.Quantity → T.Value → T.Regime → Prop
  stateEquivalent :
    T.State → T.State → T.Regime → Prop

  quantityMeaningFixedByProcedureAt :
    T.Quantity → T.Procedure → T.System → T.Regime → Prop
  quantityHasPhysicalMeaningAt :
    T.Quantity → T.System → T.Regime → Prop
  lightQuantumScattersFromElectronAt :
    T.Intervention → T.System → T.Regime → Prop
  wavelengthFixesPositionResolutionAt :
    T.Procedure → T.Accuracy → T.Regime → Prop
  scatteringChangesElectronMomentumAt :
    T.Intervention → T.System → T.Accuracy → T.Regime → Prop
  positionAccuracyRepresentsResolutionAt :
    T.Accuracy → T.Procedure → T.System → T.Regime → Prop
  momentumAccuracyRepresentsUncontrolledRecoilAt :
    T.Accuracy → T.Intervention → T.System → T.Regime → Prop
  scaleRepresentsPlanckConstantAt :
    T.Scale → T.Regime → Prop
  sameOrderOfMagnitudeAt :
    Real → Real → T.Regime → Prop
  sameOrderOfMagnitudeOnlyForPositiveAt :
    ∀ first second regime,
      sameOrderOfMagnitudeAt first second regime →
        0 < first ∧ 0 < second
  operationalAccuracyIdentifiedWithPreparedStateDispersionAt :
    T.Accuracy → T.Accuracy → T.State → T.Regime → Prop

  nonrelativisticScopeAt : T.Description → T.Regime → Prop
  massAndInteractionsDetermineHamiltonianAt :
    T.System → T.Hamiltonian → T.Regime → Prop
  collisionPositionMeasurementCalculatedAt :
    T.Procedure → T.System → T.Accuracy → T.Regime → Prop
  successiveCollisionLocalizationBoundsSizeAt :
    T.Procedure → T.System → T.Scale → T.Regime → Prop
  stationaryOrbitMeasurementDisruptsStateAt :
    T.Procedure → T.State → T.System → T.Regime → Prop
  undisturbedTrajectoryDefinedForStateAt :
    T.Trajectory → T.State → T.System → T.Regime → Prop
  ensemblePositionProbabilityCalculatedAt :
    T.Probability → T.Amplitude → T.State → T.Quantity → T.Regime → Prop
  dopplerVelocityMeasurementCalculatedAt :
    T.Procedure → T.System → T.Quantity → T.Accuracy → T.Regime → Prop
  boundForcesRemovedBeforeVelocityMeasurementAt :
    T.Procedure → T.State → T.System → T.Regime → Prop
  instantaneousMomentumFunctionDefinedForStateAt :
    T.State → T.System → T.Regime → Prop
  ensembleMomentumProbabilityCalculatedAt :
    T.Probability → T.Amplitude → T.State → T.Quantity → T.Regime → Prop

  franckHertzReducesAtomicEnergyMeasurementAt :
    T.Procedure → T.System → T.System → T.Regime → Prop
  sternGerlachMeasuresActionDependentMomentAt :
    T.Procedure → T.System → T.Quantity → T.Regime → Prop
  phaseRemainsDeterminateAfterEnergyMeasurementAt :
    T.Procedure → T.System → T.Regime → Prop
  energyAccuracyTimeProductOfOrderAt :
    T.Accuracy → T.Time → T.Scale → T.Procedure → T.System → T.Regime → Prop

  amplitudeRepresentsPositionDeterminationAt :
    T.Amplitude → T.Quantity → T.Value → T.Accuracy →
      T.System → T.Regime → Prop
  amplitudeNormalizedAt :
    T.Amplitude → T.Regime → Prop
  gaussianLocalizedAroundAt :
    T.Amplitude → T.Value → T.Accuracy → T.Regime → Prop
  jordanTransformationApplicableAt :
    T.Amplitude → T.Quantity → T.Quantity → T.Regime → Prop
  jordanTransformCalculatedAt :
    T.Amplitude → T.Quantity → T.Quantity → T.Regime → Prop
  transformedAmplitudeHasMomentumAccuracyAt :
    T.Amplitude → T.Accuracy → T.Regime → Prop
  selectedGaussianAccuracyProductEqualsAt :
    T.Accuracy → T.Accuracy → T.Scale → T.Amplitude → T.Regime → Prop
  exactGaussianScaleIsPlanckOverTwoPiAt :
    T.Scale → T.Scale → T.Regime → Prop

  experimentSelectsValueRepresentationAt :
    T.Procedure → T.Quantity → T.Description → T.Regime → Prop
  selectedQuantityExactInExperimentAt :
    T.Quantity → T.Procedure → T.Regime → Prop
  experimentPartitionsKnownAndUnknownAt :
    T.Procedure → T.Description → T.Regime → Prop
  sameKnownUnknownPartitionAt :
    T.Procedure → T.Procedure → T.Regime → Prop
  differentKnownUnknownPartitionAt :
    T.Procedure → T.Procedure → T.Regime → Prop
  experimentResultsExactlyInterderivableAt :
    T.Procedure → T.Procedure → T.Regime → Prop
  experimentResultsOnlyStatisticallyRelatedAt :
    T.Procedure → T.Procedure → T.Regime → Prop

  transitionFieldActsOnStateAt :
    T.Field → T.State → T.System → T.Regime → Prop
  transitionAmplitudeCalculatedAt :
    T.Amplitude → T.Field → T.State → T.State → T.Regime → Prop
  coherentSequentialAmplitudeComposedAt :
    T.Amplitude → T.Amplitude → T.Amplitude → T.Regime → Prop
  transitionProbabilityFromAmplitudeAt :
    T.Probability → T.Amplitude → T.Regime → Prop
  intermediateMeasurementSelectsStateAt :
    T.Procedure → T.State → T.System → T.Regime → Prop
  intermediateMeasurementDestroysPhaseRelationsAt :
    T.Procedure → T.System → T.Regime → Prop
  intermediateMeasurementRandomizesAmplitudeAt :
    T.Procedure → T.Amplitude → T.State → T.Regime → Prop
  incoherentSequentialProbabilityCalculatedAt :
    T.Probability → T.Amplitude → T.Amplitude → T.Regime → Prop
  phaseAverageMatchesIncoherentProbabilityAt :
    T.Probability → T.Probability → T.Regime → Prop
  measurementSequencesPhysicallyDistinctAt :
    T.Procedure → T.Procedure → T.Regime → Prop
  transitionSequenceProducesStateAt :
    T.Procedure → T.State → T.System → T.Regime → Prop
  schrodingerLinearitySupportsSuperpositionAt :
    T.Law → T.Regime → Prop
  nonlinearReplacementRejectedByAuthorAt :
    T.Description → T.Regime → Prop

  highExcitationPacketProposedAsClassicalTrajectoryAt :
    T.State → T.Trajectory → T.System → T.Regime → Prop
  permanentPeriodicPacketAt :
    T.State → T.Period → T.Regime → Prop
  packetEmittedSpectrumHarmonicAt :
    T.State → T.Spectrum → T.Regime → Prop
  genericQuantumSpectrumHarmonicAt :
    T.System → T.Spectrum → T.Regime → Prop
  harmonicOscillatorIsExceptionAt :
    T.System → T.Regime → Prop
  highExcitationPacketEventuallySpreadsAt :
    T.State → T.Period → T.Regime → Prop
  directHighExcitationClassicalReplacementAt :
    T.State → T.System → T.Regime → Prop
  observationRequiredForClassicalTrajectoryAt :
    T.Trajectory → T.System → T.Regime → Prop

  probabilityPacketAssignedAfterObservationAt :
    T.State → T.Record → T.Time → T.Regime → Prop
  packetSpreadsFromToAt :
    T.State → T.State → T.Time → T.Time → T.Regime → Prop
  secondOutcomeProbabilityCalculatedFromAt :
    T.Probability → T.State → T.Value → T.Regime → Prop
  observationSelectsOutcomeAt :
    T.Record → T.Value → T.State → T.Regime → Prop
  subsequentPossibilitiesRestrictedByAt :
    T.Record → T.Regime → Prop
  observationRelocalizesPacketAt :
    T.Procedure → T.State → T.State → T.Accuracy → T.Regime → Prop
  trajectoryPassesRecordedPositionsAt :
    T.Trajectory → T.Value → T.Value → T.Time → T.Time → T.Regime → Prop
  trajectoryBetweenObservationsEmpiricallyDefinedAt :
    T.Trajectory → T.System → T.Time → T.Time → T.Regime → Prop
  futurePositionKnownOnlyStatisticallyAt :
    T.Probability → T.System → T.Regime → Prop
  positionMomentumFollowClassicalEquationsWithinAccuracyAt :
    T.Trajectory → T.Law → T.Accuracy → T.Accuracy → T.Regime → Prop
  quantumAndClassicalStatisticalLawsIdenticalAt :
    T.System → T.Regime → Prop

  freeParticleHamiltonianAt :
    T.Hamiltonian → T.System → T.Regime → Prop
  freeParticleHamiltonEquationsAt :
    T.Law → T.Hamiltonian → T.System → T.Regime → Prop
  freeParticleSolutionCalculatedAt :
    T.Trajectory → T.Law → T.System → T.Regime → Prop
  exactPositionStatePreparedAt :
    T.State → T.System → T.Regime → Prop
  finiteWidthPacketPreparedAt :
    T.State → T.Amplitude → T.Accuracy → T.Accuracy → T.System → T.Regime → Prop
  exactPositionFiniteRegionProbabilityAt :
    T.Probability → T.State → T.System → T.Regime → Prop
  freePacketEvolutionCalculatedAt :
    T.State → T.State → T.Amplitude → T.Amplitude → T.Time → T.System →
      T.Regime → Prop
  freePacketClassicalCentreCalculatedAt :
    T.Probability → T.Trajectory → T.Regime → Prop
  freePacketBroadeningCalculatedAt :
    T.Probability → T.Scale → T.Regime → Prop
  packetBroadeningDependsOnTimeMassAndWidthAt :
    T.Scale → T.Time → T.Scale → T.Accuracy → T.Regime → Prop

  gratingSpacingComparableToWavelengthAt :
    T.Scale → T.Scale → T.Regime → Prop
  quantumGratingReflectionCalculatedAt :
    T.Probability → T.System → T.Regime → Prop
  classicalAndQuantumGratingPredictionsDifferMacroscopicallyAt :
    T.Probability → T.System → T.Regime → Prop
  singleElectronTrajectoryContradictsClassicalPredictionAt :
    T.System → T.Regime → Prop
  localizationIdentifiesGratingImpactAt :
    T.Procedure → T.System → T.Accuracy → T.Regime → Prop
  localizationIncreasesMomentumUncertaintyAt :
    T.Procedure → T.Accuracy → T.Regime → Prop
  increasedMomentumShortensWavelengthAt :
    T.Accuracy → T.Scale → T.Scale → T.Regime → Prop
  shortWavelengthReflectionApproachesClassicalAt :
    T.Probability → T.Scale → T.System → T.Regime → Prop

  radiativeTransitionBetweenStatesAt :
    T.State → T.State → T.System → T.Regime → Prop
  timeBinnedEnergyMeasurementAt :
    T.Procedure → T.Time → T.System → T.Regime → Prop
  transitionTimeResolutionProductOfOrderAt :
    T.Accuracy → T.Time → T.Scale → T.System → T.Regime → Prop
  stateFindingResetsTransitionAssignmentAt :
    T.Procedure → T.State → T.System → T.Regime → Prop
  transitionTimeLocalizedWithinWindowAt :
    T.Time → T.Time → T.System → T.Regime → Prop
  smallerWindowCannotDistinguishEnergyStatesAt :
    T.Time → T.State → T.State → T.Regime → Prop

  resonanceFieldFixesAtomicPhaseAt :
    T.Field → T.State → T.System → T.Regime → Prop
  resonanceAmplitudeRepresentsPhaseSuperpositionAt :
    T.Amplitude → T.State → T.Regime → Prop
  atomicEnergyDefiniteAt : T.State → T.System → T.Regime → Prop
  coherentRadiationBeforeEnergyMeasurementAt :
    T.State → T.Field → T.Regime → Prop
  magneticFieldMeasuresEnergyAt :
    T.Field → T.System → T.Regime → Prop
  magneticFieldSeparatesEnergyStatesAt :
    T.Field → T.State → T.State → T.State → T.Regime → Prop
  magneticFieldDestroysPhaseRelationAt :
    T.Field → T.State → T.Regime → Prop
  postMeasurementRadiationOnlyFromUpperStateAt :
    T.State → T.Field → T.Regime → Prop
  postMeasurementRadiationCoherentAt :
    T.State → T.Field → T.Regime → Prop
  periodicInterferenceTermSurvivesAt :
    T.Amplitude → T.Regime → Prop
  measuredEnergyConservationRetainedAt :
    T.Law → T.System → T.Regime → Prop

  disturbancesInterruptPeriodicSystemAt :
    T.System → T.Time → T.Regime → Prop
  unambiguousEnergyMeasurementFitsBetweenDisturbancesAt :
    T.Procedure → T.Time → T.System → T.Regime → Prop
  finiteIntervalEnergyAccuracyCalculatedAt :
    T.Accuracy → T.Time → T.Scale → T.Regime → Prop
  intervalShorterThanPeriodAt : T.Time → T.Period → T.Regime → Prop
  discreteStationaryEnergyMeaningfulAt :
    T.System → T.Regime → Prop
  onticEnergyDeviationQuestionMeaningfulAt :
    T.System → T.Regime → Prop

  coupledSystemComposedOfAt :
    T.System → T.System → T.System → T.Coupling → T.Regime → Prop
  coupledSystemPeriodDiffersFromRotorPeriodAt :
    T.Period → T.Period → T.System → T.Regime → Prop
  interactionEnergyAtLeastRotorSpacingAt :
    T.Coupling → T.Scale → T.Scale → T.Regime → Prop
  coupledTotalEnergyEqualsRotorEnergyAt :
    T.System → T.System → T.Regime → Prop
  subsystemEnergyMeasurementRequiresDecouplingAt :
    T.Procedure → T.System → T.System → T.Coupling → T.Regime → Prop
  decouplingCanChangeSubsystemEnergyAt :
    T.Coupling → T.System → T.Regime → Prop
  decoupledRotorHasQuantizedEnergyAt :
    T.State → T.System → T.Hamiltonian → T.Regime → Prop
  coupledSystemAllowsDenseEnergyValuesAt :
    T.System → T.Hamiltonian → T.Regime → Prop

  exactRelationRetainedWhenTermsPreciselyMeasurableAt :
    T.Law → T.Regime → Prop
  completePresentKnowledgeAvailableAt :
    T.System → T.Regime → Prop
  classicalCausalPremiseApplicableAt :
    T.Law → T.System → T.Regime → Prop
  observationSelectsAndRestrictsPossibilitiesAt :
    T.Record → T.System → T.Regime → Prop
  hiddenCausalWorldSpeculationPhysicallyProductiveAt :
    T.Description → T.Regime → Prop
  physicsFormallyDescribesObservationRelationsAt :
    T.Description → T.Regime → Prop
  objectiveChanceEstablishedAt :
    T.Description → T.Regime → Prop

  equationOneQualitativeAt :
    T.Scale → T.Regime → Prop
  allQuantitativeQuantumLawsDerivedFromEquationOneAloneAt :
    T.Scale → T.Regime → Prop
  matrixRepresentationAdoptedBySimplicityAt :
    T.Description → T.Regime → Prop
  mathematicalRepresentationForcesLiteralOntologyAt :
    T.Description → T.Regime → Prop

  freeElectronAt :
    T.System → T.Regime → Prop
  boundElectronAt :
    T.System → T.Regime → Prop
  uncertaintyDueOnlyToDiscontinuousRecoilAt :
    T.Intervention → T.Regime → Prop
  waveAndCorpuscularRequirementsJointlyNeededAt :
    T.Procedure → T.Regime → Prop
  beamDivergenceEssentialAt :
    T.Apparatus → T.Regime → Prop
  recoilDirectionLimitedByBeamDivergenceAt :
    T.Intervention → T.Apparatus → T.Accuracy → T.Regime → Prop
  simpleComptonTheoryStrictlyApplicableAt :
    T.System → T.Regime → Prop
  uncertaintyApplicationRequiresAdditionalCareAt :
    T.System → T.Regime → Prop
  microscopicArgumentAutomaticallyTransfersToMacroscopicAt :
    T.System → T.System → T.Regime → Prop
  resonanceFluorescenceDiscussionFullyCorrectAt :
    T.Description → T.Regime → Prop

  theoryUsesSharedOperationalErrorDisturbanceModelAt :
    HeisenbergTheory ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Quantity T.Record T.Accuracy T.Accuracy T.Scale
            T.Regime -> Prop
  sharedOperationalErrorDisturbanceModelRepresentsWorldAt :
    OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Quantity T.Record T.Accuracy T.Accuracy T.Scale
            T.Regime ->
      HeisenbergWorld -> Prop
  theoryAcceptsSharedOperationalErrorDisturbanceClaimAt :
    HeisenbergTheory ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Quantity T.Record T.Accuracy T.Accuracy T.Scale
            T.Regime ->
      OperationalErrorDisturbanceClaim -> Prop
  worldRealizesSharedOperationalErrorDisturbanceClaimAt :
    HeisenbergWorld ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Quantity T.Record T.Accuracy T.Accuracy T.Scale
            T.Regime ->
      OperationalErrorDisturbanceClaim -> Prop

namespace HeisenbergFramework

variable {T : HeisenbergTypes}

def stateChangeMeasurementContext
    (framework : HeisenbergFramework T) :
    StateChangeMeasurementContext
      T.System T.State T.Intervention T.Procedure T.Apparatus T.Record
        T.Regime where
  performs := framework.performs
  stateEquivalent := framework.stateEquivalent

/--
The neutral operational-meaning semantics selected by the paper-local
quantity and procedure relations.
-/
def operationalQuantityMeaningContext
    (framework : HeisenbergFramework T) :
    OperationalMeaningContext T.Quantity T.Procedure T.System T.Regime where
  hasPhysicalMeaningAt := framework.quantityHasPhysicalMeaningAt
  procedureSpecifiedForAt := fun procedure quantity system regime =>
    framework.quantityMeaningFixedByProcedureAt
      quantity procedure system regime

/--
Heisenberg's Section 1 necessity claim for the selected electron position:
physical meaning requires specification of a measurement procedure.
-/
def PositionMeaningRequiresSpecifiedProcedure
    (framework : HeisenbergFramework T) : Prop :=
  framework.quantityHasPhysicalMeaningAt
      framework.position framework.electronSystem framework.quantumRegime →
    ∃ procedure,
      framework.quantityMeaningFixedByProcedureAt
        framework.position procedure framework.electronSystem
          framework.quantumRegime

/--
The selected gamma-microscope procedure is asserted to fix the meaning of the
selected position concept; this is a sufficiency claim, separate from the
necessity claim above.
-/
def GammaProcedureGroundsPositionMeaning
    (framework : HeisenbergFramework T) : Prop :=
  framework.quantityMeaningFixedByProcedureAt
      framework.position framework.gammaProcedure
        framework.electronSystem framework.quantumRegime →
    framework.quantityHasPhysicalMeaningAt
      framework.position framework.electronSystem framework.quantumRegime

/--
The concrete first gamma-microscope intervention used by the paper.

Source anchor: Heisenberg 1927, pp. 174-175. Observation of the scattered
light quantum fixes the electron position only through a Compton interaction
that discontinuously changes its momentum; the change grows as the wavelength
and position uncertainty decrease.
-/
def GammaMicroscopeMeasurementRun
    (framework : HeisenbergFramework T) : Prop :=
  framework.prepares
      framework.selectedPreparation framework.electronSystem
        framework.initialState framework.quantumRegime ∧
    framework.performs
        framework.gammaProcedure framework.gammaApparatus
          framework.gammaIntervention framework.electronSystem
            framework.initialState framework.firstLocalizedState
              framework.firstRecord framework.quantumRegime ∧
      framework.recordIndicates
          framework.firstRecord framework.position
            framework.firstPositionValue framework.quantumRegime ∧
        ¬framework.stateEquivalent
          framework.initialState framework.firstLocalizedState
            framework.quantumRegime

/--
The paper-local run realizes the neutral philosophical notion of measurement
disturbance. This says only that the selected intervention changes the state.
-/
theorem gamma_microscope_realizes_measurement_disturbance
    (framework : HeisenbergFramework T)
    (run : framework.GammaMicroscopeMeasurementRun) :
    framework.stateChangeMeasurementContext.DisturbsAt
      framework.gammaProcedure framework.electronSystem
        framework.quantumRegime := by
  rcases run with ⟨prepared, performed, indicated, changed⟩
  exact
    ⟨framework.gammaApparatus, framework.gammaIntervention,
      framework.initialState, framework.firstLocalizedState,
      framework.firstRecord, performed, changed⟩

def GammaMicroscopeSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.quantumRegime ∧
    framework.GammaMicroscopeMeasurementRun ∧
      framework.quantityMeaningFixedByProcedureAt
          framework.position framework.gammaProcedure
            framework.electronSystem framework.quantumRegime ∧
        framework.lightQuantumScattersFromElectronAt
            framework.gammaIntervention framework.electronSystem
              framework.quantumRegime ∧
          framework.wavelengthFixesPositionResolutionAt
              framework.gammaProcedure framework.positionAccuracy
                framework.quantumRegime ∧
            framework.scatteringChangesElectronMomentumAt
              framework.gammaIntervention framework.electronSystem
                framework.momentumAccuracy framework.quantumRegime ∧
              framework.PositionMeaningRequiresSpecifiedProcedure ∧
                framework.GammaProcedureGroundsPositionMeaning

theorem gamma_microscope_setup_realizes_procedure_grounded_position_meaning
    (framework : HeisenbergFramework T)
    (setup : framework.GammaMicroscopeSetup) :
    framework.operationalQuantityMeaningContext.ProcedureGroundedMeaningAt
      framework.position framework.electronSystem framework.quantumRegime := by
  rcases setup with
    ⟨_valid, _run, specified, _scattering, _wavelength, _recoil,
      _necessity, grounding⟩
  exact ⟨grounding specified, ⟨framework.gammaProcedure, specified⟩⟩

theorem gamma_microscope_setup_realizes_position_meaning_necessity
    (framework : HeisenbergFramework T)
    (setup : framework.GammaMicroscopeSetup) :
    framework.quantityHasPhysicalMeaningAt
        framework.position framework.electronSystem framework.quantumRegime →
      ∃ procedure,
        framework.quantityMeaningFixedByProcedureAt
          framework.position procedure framework.electronSystem
        framework.quantumRegime :=
  setup.2.2.2.2.2.2.1

/--
The gamma-microscope record represents only the position of the actual
postmeasurement electron state. A physical value is defined by a performed
intervention and its indicated record, not by a preexisting sharp position.
-/
def toPostMeasurementOperationalValueContext
    (framework : HeisenbergFramework T) :
    OperationalValueContext
      T.System T.State T.Record T.Quantity T.Quantity T.Value T.Value
        T.Procedure T.Apparatus T.Apparatus T.Regime where
  quantityRepresentation := {
    physicallyHasValueAt := fun quantity state system value regime =>
      ∃ procedure apparatus intervention preState record,
        framework.performs procedure apparatus intervention system preState
            state record regime ∧
          framework.recordIndicates record quantity value regime
    mathematicalStateAdmissibleAt := fun record regime =>
      ∃ quantity value, framework.recordIndicates record quantity value regime
    mathematicalQuantityAdmissibleAt := fun quantity regime =>
      framework.quantityHasPhysicalMeaningAt
        quantity framework.electronSystem regime
    representsStateAt := fun record state system regime =>
      ∃ procedure apparatus intervention preState,
        framework.performs procedure apparatus intervention system preState
          state record regime
    representsQuantityAt := fun mathematical physical system regime =>
      mathematical = physical ∧
        framework.quantityMeaningFixedByProcedureAt
          physical framework.gammaProcedure system regime
    assignsValueAt := fun quantity record value regime =>
      framework.recordIndicates record quantity value regime
    representsValueAt := fun mathematical physical mathematicalQuantity
        physicalQuantity _ =>
      mathematical = physical ∧ mathematicalQuantity = physicalQuantity
  }
  measurementAccess := {
    procedureMeasures := fun procedure quantity system regime =>
      framework.quantityMeaningFixedByProcedureAt
        quantity procedure system regime
    apparatusImplements := fun apparatus procedure regime =>
      ∃ intervention system preState postState record,
        framework.performs procedure apparatus intervention system preState
          postState record regime
    accessibleTo := fun agent apparatus _ => agent = apparatus
  }
  measurementPerformance := {
    procedureMeasures := fun procedure quantity system regime =>
      framework.quantityMeaningFixedByProcedureAt
        quantity procedure system regime
    procedurePerformedBy := fun agent procedure system regime =>
      ∃ intervention preState postState record,
        framework.performs procedure agent intervention system preState
          postState record regime
  }
  procedureRecordsMathematicalStateAt := fun procedure record system regime =>
    ∃ apparatus intervention preState postState,
      framework.performs procedure apparatus intervention system preState
        postState record regime

/-- The actual microscope run establishes its selected postmeasurement value. -/
theorem gamma_microscope_establishes_postmeasurement_operational_position
    (framework : HeisenbergFramework T)
    (setup : framework.GammaMicroscopeSetup) :
    framework.toPostMeasurementOperationalValueContext
      |>.OperationallyEstablishedValueAt
        framework.gammaApparatus framework.firstRecord
          framework.firstLocalizedState framework.position framework.position
            framework.firstPositionValue framework.firstPositionValue
              framework.electronSystem framework.quantumRegime := by
  rcases setup with
    ⟨_valid, ⟨_prepared, performed, indicated, _changed⟩, specified,
      _scattering, _resolution, _recoil, _necessity, grounding⟩
  have meaningful := grounding specified
  have represented :
      framework.toPostMeasurementOperationalValueContext.quantityRepresentation
        |>.RepresentationalSetupAt
          framework.firstRecord framework.firstLocalizedState
            framework.position framework.position framework.electronSystem
              framework.quantumRegime := by
    refine
      ⟨⟨framework.position, framework.firstPositionValue, indicated⟩,
        meaningful, ?_, ⟨rfl, specified⟩⟩
    exact
      ⟨framework.gammaProcedure, framework.gammaApparatus,
        framework.gammaIntervention, framework.initialState, performed⟩
  have assigned :
      framework.toPostMeasurementOperationalValueContext.quantityRepresentation
        |>.AssignedRepresentedValueAt
          framework.firstRecord framework.firstLocalizedState
            framework.position framework.position framework.firstPositionValue
              framework.firstPositionValue framework.electronSystem
                framework.quantumRegime :=
    ⟨represented, indicated, rfl, rfl⟩
  constructor
  · exact
      ⟨framework.gammaProcedure, framework.gammaApparatus, specified,
        ⟨framework.gammaIntervention, framework.electronSystem,
          framework.initialState, framework.firstLocalizedState,
          framework.firstRecord, performed⟩,
        rfl, specified,
        ⟨framework.gammaIntervention, framework.initialState,
          framework.firstLocalizedState, framework.firstRecord, performed⟩,
        ⟨framework.gammaApparatus, framework.gammaIntervention,
          framework.initialState, framework.firstLocalizedState, performed⟩,
        assigned⟩
  · exact
      ⟨framework.gammaProcedure, framework.gammaApparatus,
        framework.gammaIntervention, framework.initialState,
        framework.firstRecord, performed, indicated⟩

/--
Original journal p. 175, equation (1): q1 is the mean position error fixed by
the optical resolution, p1 is the uncontrolled momentum change, and their
product is of order h. The source leaves the order relation qualitative, so
the paper-local relation remains primitive; unlike the former label-only
field, this definition exposes the two magnitudes, their product, the
Planck-scale role, and the operational position/recoil roles that make the
estimate applicable.
-/
def operationalAccuracyProductOfOrderAt
    (framework : HeisenbergFramework T)
    (positionError momentumError : T.Accuracy)
    (scale : T.Scale) (procedure : T.Procedure)
    (system : T.System) (regime : T.Regime) : Prop :=
  framework.positionAccuracyRepresentsResolutionAt
      positionError procedure system regime ∧
    framework.momentumAccuracyRepresentsUncontrolledRecoilAt
        momentumError framework.gammaIntervention system regime ∧
      framework.scaleRepresentsPlanckConstantAt scale regime ∧
        0 < framework.accuracyMagnitude positionError ∧
          0 < framework.accuracyMagnitude momentumError ∧
            framework.sameOrderOfMagnitudeAt
              (framework.accuracyMagnitude positionError *
                framework.accuracyMagnitude momentumError)
              (framework.scaleMagnitude scale) regime

theorem operational_accuracy_product_retains_explicit_p1_q1_of_order_h
    (framework : HeisenbergFramework T)
    (product :
      framework.operationalAccuracyProductOfOrderAt
        framework.positionAccuracy framework.momentumAccuracy
          framework.planckScale framework.gammaProcedure
            framework.electronSystem framework.quantumRegime) :
    framework.scaleRepresentsPlanckConstantAt
        framework.planckScale framework.quantumRegime ∧
      framework.sameOrderOfMagnitudeAt
        (framework.accuracyMagnitude framework.positionAccuracy *
          framework.accuracyMagnitude framework.momentumAccuracy)
        (framework.scaleMagnitude framework.planckScale)
        framework.quantumRegime :=
  ⟨product.2.2.1, product.2.2.2.2.2⟩

theorem operational_accuracy_product_retains_positive_p1_q1_and_h
    (framework : HeisenbergFramework T)
    (product :
      framework.operationalAccuracyProductOfOrderAt
        framework.positionAccuracy framework.momentumAccuracy
          framework.planckScale framework.gammaProcedure
            framework.electronSystem framework.quantumRegime) :
    0 < framework.accuracyMagnitude framework.positionAccuracy ∧
      0 < framework.accuracyMagnitude framework.momentumAccuracy ∧
        0 <
          framework.accuracyMagnitude framework.positionAccuracy *
            framework.accuracyMagnitude framework.momentumAccuracy ∧
          0 < framework.scaleMagnitude framework.planckScale := by
  have positiveOrder :=
    framework.sameOrderOfMagnitudeOnlyForPositiveAt
      (framework.accuracyMagnitude framework.positionAccuracy *
        framework.accuracyMagnitude framework.momentumAccuracy)
      (framework.scaleMagnitude framework.planckScale)
      framework.quantumRegime product.2.2.2.2.2
  exact
    ⟨product.2.2.2.1, product.2.2.2.2.1,
      mul_pos product.2.2.2.1 product.2.2.2.2.1, positiveOrder.2⟩

/--
The proof-stage correction to the original microscope story.  The final
equation-(1) mechanism is not discontinuous recoil alone: it also needs the
joint wave/corpuscular requirements and the beam divergence that limits the
known recoil direction.
-/
def CorrectedGammaMicroscopeMechanism
    (framework : HeisenbergFramework T) : Prop :=
  ¬framework.uncertaintyDueOnlyToDiscontinuousRecoilAt
      framework.gammaIntervention framework.quantumRegime ∧
    framework.waveAndCorpuscularRequirementsJointlyNeededAt
        framework.gammaProcedure framework.quantumRegime ∧
      framework.beamDivergenceEssentialAt
          framework.gammaApparatus framework.quantumRegime ∧
        framework.recoilDirectionLimitedByBeamDivergenceAt
          framework.gammaIntervention framework.gammaApparatus
            framework.momentumAccuracy framework.quantumRegime

/--
Exact logical output imported from the microscope resolution, diffraction,
and corrected recoil estimate. The optical and Compton calculations are not
proved locally.
-/
def GammaMicroscopeCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.GammaMicroscopeSetup →
    framework.CorrectedGammaMicroscopeMechanism →
      framework.positionAccuracyRepresentsResolutionAt
          framework.positionAccuracy framework.gammaProcedure
            framework.electronSystem framework.quantumRegime ∧
        framework.momentumAccuracyRepresentsUncontrolledRecoilAt
            framework.momentumAccuracy framework.gammaIntervention
              framework.electronSystem framework.quantumRegime ∧
          framework.operationalAccuracyProductOfOrderAt
            framework.positionAccuracy framework.momentumAccuracy
              framework.planckScale framework.gammaProcedure
                framework.electronSystem framework.quantumRegime

def EstablishedOperationalUncertainty
    (framework : HeisenbergFramework T) : Prop :=
  framework.GammaMicroscopeSetup ∧
    framework.CorrectedGammaMicroscopeMechanism ∧
      framework.GammaMicroscopeCalculation ∧
        framework.stateChangeMeasurementContext.DisturbsAt
            framework.gammaProcedure framework.electronSystem
              framework.quantumRegime ∧
          framework.positionAccuracyRepresentsResolutionAt
              framework.positionAccuracy framework.gammaProcedure
                framework.electronSystem framework.quantumRegime ∧
            framework.momentumAccuracyRepresentsUncontrolledRecoilAt
                framework.momentumAccuracy framework.gammaIntervention
                  framework.electronSystem framework.quantumRegime ∧
              framework.operationalAccuracyProductOfOrderAt
                framework.positionAccuracy framework.momentumAccuracy
                  framework.planckScale framework.gammaProcedure
                    framework.electronSystem framework.quantumRegime

theorem microscope_accuracy_and_recoil_establish_operational_uncertainty
    (framework : HeisenbergFramework T)
    (setup : framework.GammaMicroscopeSetup)
    (correction : framework.CorrectedGammaMicroscopeMechanism)
    (calculation : framework.GammaMicroscopeCalculation) :
    framework.EstablishedOperationalUncertainty := by
  rcases calculation setup correction with
    ⟨positionAccuracy, momentumAccuracy, product⟩
  exact
    ⟨setup, correction, calculation,
      framework.gamma_microscope_realizes_measurement_disturbance setup.2.1,
      positionAccuracy, momentumAccuracy, product⟩

/--
Exact route-level composition of the microscope inputs. The disturbance is
kept as an explicit premise so source-mapped coverage cannot silently
recompute it while claiming to consume the disturbance step.
-/
theorem microscope_inputs_and_disturbance_establish_operational_uncertainty
    (framework : HeisenbergFramework T)
    (setup : framework.GammaMicroscopeSetup)
    (correction : framework.CorrectedGammaMicroscopeMechanism)
    (calculation : framework.GammaMicroscopeCalculation)
    (disturbance :
      framework.stateChangeMeasurementContext.DisturbsAt
        framework.gammaProcedure framework.electronSystem
          framework.quantumRegime) :
    framework.EstablishedOperationalUncertainty := by
  rcases calculation setup correction with
    ⟨positionAccuracy, momentumAccuracy, product⟩
  exact
    ⟨setup, correction, calculation, disturbance,
      positionAccuracy, momentumAccuracy, product⟩

/--
The final operational result still contains the proof-stage mechanism
correction; the correction is not merely adjacent commentary.
-/
theorem operational_uncertainty_retains_corrected_microscope_mechanism
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty) :
    framework.CorrectedGammaMicroscopeMechanism :=
  operational.2.1

/-! ## Operational kinematics and energy -/

/--
Printed pp. 174-178: position, trajectory, and velocity receive meaning from
specified interventions. The same interventions prevent an undisturbed orbit
or instantaneous momentum function from being attributed to a stationary
atomic state, while ensemble position and momentum distributions remain
available.
-/
def OperationalKinematicsSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.stationaryStateRegime ∧
    framework.nonrelativisticScopeAt
        framework.selectedDescription framework.stationaryStateRegime ∧
      framework.massAndInteractionsDetermineHamiltonianAt
          framework.stationaryAtomSystem framework.selectedHamiltonian
            framework.stationaryStateRegime ∧
        framework.quantityMeaningFixedByProcedureAt
            framework.position framework.collisionPositionProcedure
              framework.electronSystem framework.stationaryStateRegime ∧
          framework.quantityMeaningFixedByProcedureAt
              framework.velocity framework.dopplerVelocityProcedure
                framework.electronSystem framework.stationaryStateRegime

def OperationalKinematicsCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.OperationalKinematicsSetup ->
    framework.collisionPositionMeasurementCalculatedAt
        framework.collisionPositionProcedure framework.electronSystem
          framework.positionAccuracy framework.stationaryStateRegime ∧
      framework.successiveCollisionLocalizationBoundsSizeAt
          framework.collisionPositionProcedure framework.electronSystem
            framework.electronSizeBound framework.stationaryStateRegime ∧
        framework.stationaryOrbitMeasurementDisruptsStateAt
            framework.collisionPositionProcedure framework.stationaryOneSState
              framework.stationaryAtomSystem framework.stationaryStateRegime ∧
          ¬framework.undisturbedTrajectoryDefinedForStateAt
              framework.highExcitationTrajectory framework.stationaryOneSState
                framework.stationaryAtomSystem framework.stationaryStateRegime ∧
            framework.ensemblePositionProbabilityCalculatedAt
                framework.stationaryPositionProbability
                  framework.stationaryPositionAmplitude
                    framework.stationaryOneSState framework.position
                      framework.stationaryStateRegime ∧
              framework.dopplerVelocityMeasurementCalculatedAt
                  framework.dopplerVelocityProcedure framework.electronSystem
                    framework.velocity framework.momentumAccuracy
                      framework.stationaryStateRegime ∧
                framework.boundForcesRemovedBeforeVelocityMeasurementAt
                    framework.dopplerVelocityProcedure
                      framework.stationaryOneSState framework.stationaryAtomSystem
                        framework.stationaryStateRegime ∧
                  ¬framework.instantaneousMomentumFunctionDefinedForStateAt
                      framework.stationaryOneSState framework.stationaryAtomSystem
                        framework.stationaryStateRegime ∧
                    framework.ensembleMomentumProbabilityCalculatedAt
                      framework.stationaryMomentumProbability
                        framework.stationaryMomentumAmplitude
                          framework.stationaryOneSState framework.momentum
                            framework.stationaryStateRegime

def EstablishedOperationalKinematics
    (framework : HeisenbergFramework T) : Prop :=
  framework.OperationalKinematicsSetup ∧
    framework.OperationalKinematicsCalculation ∧
      framework.collisionPositionMeasurementCalculatedAt
          framework.collisionPositionProcedure framework.electronSystem
            framework.positionAccuracy framework.stationaryStateRegime ∧
        framework.successiveCollisionLocalizationBoundsSizeAt
            framework.collisionPositionProcedure framework.electronSystem
              framework.electronSizeBound framework.stationaryStateRegime ∧
          framework.stationaryOrbitMeasurementDisruptsStateAt
              framework.collisionPositionProcedure framework.stationaryOneSState
                framework.stationaryAtomSystem framework.stationaryStateRegime ∧
            ¬framework.undisturbedTrajectoryDefinedForStateAt
                framework.highExcitationTrajectory framework.stationaryOneSState
                  framework.stationaryAtomSystem framework.stationaryStateRegime ∧
              framework.ensemblePositionProbabilityCalculatedAt
                  framework.stationaryPositionProbability
                    framework.stationaryPositionAmplitude
                      framework.stationaryOneSState framework.position
                        framework.stationaryStateRegime ∧
                framework.dopplerVelocityMeasurementCalculatedAt
                    framework.dopplerVelocityProcedure framework.electronSystem
                      framework.velocity framework.momentumAccuracy
                        framework.stationaryStateRegime ∧
                  framework.boundForcesRemovedBeforeVelocityMeasurementAt
                      framework.dopplerVelocityProcedure
                        framework.stationaryOneSState framework.stationaryAtomSystem
                          framework.stationaryStateRegime ∧
                    ¬framework.instantaneousMomentumFunctionDefinedForStateAt
                        framework.stationaryOneSState framework.stationaryAtomSystem
                          framework.stationaryStateRegime ∧
                      framework.ensembleMomentumProbabilityCalculatedAt
                        framework.stationaryMomentumProbability
                          framework.stationaryMomentumAmplitude
                            framework.stationaryOneSState framework.momentum
                              framework.stationaryStateRegime

theorem specified_position_and_velocity_procedures_establish_qualified_kinematics
    (framework : HeisenbergFramework T)
    (setup : framework.OperationalKinematicsSetup)
    (calculation : framework.OperationalKinematicsCalculation) :
    framework.EstablishedOperationalKinematics :=
  ⟨setup, calculation, calculation setup⟩

theorem stationary_state_kinematics_retains_ensemble_without_undisturbed_orbit
    (framework : HeisenbergFramework T)
    (kinematics : framework.EstablishedOperationalKinematics) :
    (¬framework.undisturbedTrajectoryDefinedForStateAt
        framework.highExcitationTrajectory framework.stationaryOneSState
          framework.stationaryAtomSystem framework.stationaryStateRegime) ∧
      framework.ensemblePositionProbabilityCalculatedAt
        framework.stationaryPositionProbability
          framework.stationaryPositionAmplitude framework.stationaryOneSState
            framework.position framework.stationaryStateRegime ∧
      (¬framework.instantaneousMomentumFunctionDefinedForStateAt
        framework.stationaryOneSState framework.stationaryAtomSystem
          framework.stationaryStateRegime) ∧
      framework.ensembleMomentumProbabilityCalculatedAt
        framework.stationaryMomentumProbability
          framework.stationaryMomentumAmplitude framework.stationaryOneSState
            framework.momentum framework.stationaryStateRegime := by
  rcases kinematics with
    ⟨_setup, _calculation, _collision, _size, _disruption, noOrbit,
      positionDistribution, _doppler, _forceRemoval, noMomentumFunction,
      momentumDistribution⟩
  exact ⟨noOrbit, positionDistribution, noMomentumFunction, momentumDistribution⟩

/--
Printed pp. 178-179: Franck-Hertz and Stern-Gerlach procedures define atomic
energy or action-variable data while leaving phase unavailable. The beam
deflection and diffraction estimate yields the paper's energy-time accuracy
product.
-/
def EnergyTimeMeasurementSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.energyMeasurementRegime ∧
    framework.quantityMeaningFixedByProcedureAt
        framework.energy framework.franckHertzEnergyProcedure
          framework.stationaryAtomSystem framework.energyMeasurementRegime ∧
      framework.quantityMeaningFixedByProcedureAt
          framework.actionVariable framework.sternGerlachEnergyProcedure
            framework.stationaryAtomSystem framework.energyMeasurementRegime

def EnergyTimeMeasurementCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EnergyTimeMeasurementSetup ->
    framework.franckHertzReducesAtomicEnergyMeasurementAt
        framework.franckHertzEnergyProcedure framework.stationaryAtomSystem
          framework.freeParticleSystem framework.energyMeasurementRegime ∧
      framework.sternGerlachMeasuresActionDependentMomentAt
          framework.sternGerlachEnergyProcedure framework.stationaryAtomSystem
            framework.actionVariable framework.energyMeasurementRegime ∧
        ¬framework.phaseRemainsDeterminateAfterEnergyMeasurementAt
            framework.sternGerlachEnergyProcedure framework.stationaryAtomSystem
              framework.energyMeasurementRegime ∧
          framework.energyAccuracyTimeProductOfOrderAt
            framework.energyAccuracy framework.energyMeasurementDuration
              framework.planckScale framework.sternGerlachEnergyProcedure
                framework.stationaryAtomSystem framework.energyMeasurementRegime

def EstablishedEnergyTimeMeasurement
    (framework : HeisenbergFramework T) : Prop :=
  framework.EnergyTimeMeasurementSetup ∧
    framework.EnergyTimeMeasurementCalculation ∧
      framework.franckHertzReducesAtomicEnergyMeasurementAt
          framework.franckHertzEnergyProcedure framework.stationaryAtomSystem
            framework.freeParticleSystem framework.energyMeasurementRegime ∧
        framework.sternGerlachMeasuresActionDependentMomentAt
            framework.sternGerlachEnergyProcedure framework.stationaryAtomSystem
              framework.actionVariable framework.energyMeasurementRegime ∧
          ¬framework.phaseRemainsDeterminateAfterEnergyMeasurementAt
              framework.sternGerlachEnergyProcedure framework.stationaryAtomSystem
                framework.energyMeasurementRegime ∧
            framework.energyAccuracyTimeProductOfOrderAt
              framework.energyAccuracy framework.energyMeasurementDuration
                framework.planckScale framework.sternGerlachEnergyProcedure
                  framework.stationaryAtomSystem framework.energyMeasurementRegime

theorem energy_procedures_and_diffraction_establish_energy_time_resolution
    (framework : HeisenbergFramework T)
    (setup : framework.EnergyTimeMeasurementSetup)
    (calculation : framework.EnergyTimeMeasurementCalculation) :
    framework.EstablishedEnergyTimeMeasurement :=
  ⟨setup, calculation, calculation setup⟩

theorem energy_time_result_retains_phase_loss_and_measurement_duration
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedEnergyTimeMeasurement) :
    (¬framework.phaseRemainsDeterminateAfterEnergyMeasurementAt
        framework.sternGerlachEnergyProcedure framework.stationaryAtomSystem
          framework.energyMeasurementRegime) ∧
      framework.energyAccuracyTimeProductOfOrderAt
        framework.energyAccuracy framework.energyMeasurementDuration
          framework.planckScale framework.sternGerlachEnergyProcedure
            framework.stationaryAtomSystem framework.energyMeasurementRegime :=
  ⟨result.2.2.2.2.1, result.2.2.2.2.2⟩

def SelectedGaussianSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.amplitudeRepresentsPositionDeterminationAt
      framework.selectedGaussianAmplitude framework.position
        framework.firstPositionValue framework.positionAccuracy
          framework.electronSystem framework.quantumRegime ∧
    framework.amplitudeNormalizedAt
        framework.selectedGaussianAmplitude framework.quantumRegime ∧
      framework.gaussianLocalizedAroundAt
          framework.selectedGaussianAmplitude framework.firstPositionValue
            framework.positionAccuracy framework.quantumRegime ∧
        framework.jordanTransformationApplicableAt
          framework.selectedGaussianAmplitude framework.position
            framework.momentum framework.quantumRegime

/--
The positive widths and Planck scale needed to read equations (3)-(6)
literally. They remain selected-Gaussian data, not a universal dispersion
domain.
-/
def SelectedGaussianFormulaDomainAt
    (framework : HeisenbergFramework T) : Prop :=
  0 < framework.accuracyMagnitude framework.positionAccuracy ∧
    0 < framework.accuracyMagnitude framework.momentumAccuracy ∧
      0 < framework.scaleMagnitude framework.planckScale

/-- Original journal p. 180, equation (3), position-amplitude Gaussian. -/
noncomputable def equationThreePositionGaussianValueAt
    (framework : HeisenbergFramework T) (positionValue : Real) : Complex :=
  Complex.exp
    (Complex.ofReal
        (-((positionValue -
              framework.valueMagnitude framework.firstPositionValue) ^ 2) /
          (2 * framework.accuracyMagnitude framework.positionAccuracy ^ 2)) +
      Complex.I *
        Complex.ofReal
          (2 * Real.pi *
              framework.valueMagnitude framework.selectedMomentumValue *
              (positionValue -
                framework.valueMagnitude framework.firstPositionValue) /
            framework.scaleMagnitude framework.planckScale))

/-- Original journal p. 180, equation (3), position probability profile. -/
noncomputable def equationThreePositionDensityValueAt
    (framework : HeisenbergFramework T) (positionValue : Real) : Real :=
  Real.exp
    (-((positionValue -
          framework.valueMagnitude framework.firstPositionValue) ^ 2) /
      framework.accuracyMagnitude framework.positionAccuracy ^ 2)

/--
Original journal p. 180, equation (3): the selected position amplitude and
its squared modulus have the printed Gaussian shapes, up to normalization.
-/
def EquationThreeGaussianPositionFormulaAt
    (framework : HeisenbergFramework T) : Prop :=
  framework.complexFunctionsProportionalAt
      (framework.amplitudeValueAt
        framework.selectedGaussianAmplitude framework.position)
      framework.equationThreePositionGaussianValueAt
      framework.quantumRegime ∧
    framework.realFunctionsProportionalAt
      (fun positionValue =>
        Complex.normSq
          (framework.amplitudeValueAt
            framework.selectedGaussianAmplitude framework.position
              positionValue))
      framework.equationThreePositionDensityValueAt
      framework.quantumRegime

/--
Original journal p. 180, equation (4): the momentum amplitude is the
Dirac-Jordan integral of the position amplitude against the q-p kernel.
-/
def EquationFourJordanTransformFormulaAt
    (framework : HeisenbergFramework T) : Prop :=
  ∀ momentumValue,
    framework.amplitudeValueAt
        framework.selectedGaussianAmplitude framework.momentum
          momentumValue =
      framework.complexIntegralValueAt
        (fun positionValue =>
          framework.amplitudeValueAt
              framework.selectedGaussianAmplitude framework.position
                positionValue *
            framework.jordanKernelValueAt positionValue momentumValue)

/-- Original journal p. 180, equation (5), Jordan's q-p kernel. -/
noncomputable def equationFiveJordanKernelValueAt
    (framework : HeisenbergFramework T)
    (positionValue momentumValue : Real) : Complex :=
  Complex.exp
    (Complex.I *
      Complex.ofReal
        (2 * Real.pi * momentumValue * positionValue /
          framework.scaleMagnitude framework.planckScale))

/--
Original journal p. 180, equation (5): the selected transform kernel is the
printed exponential phase.
-/
def EquationFiveJordanKernelFormulaAt
    (framework : HeisenbergFramework T) : Prop :=
  ∀ positionValue momentumValue,
    framework.jordanKernelValueAt positionValue momentumValue =
      framework.equationFiveJordanKernelValueAt positionValue momentumValue

/-- Original journal p. 180, equation (6), momentum-amplitude Gaussian. -/
noncomputable def equationSixMomentumGaussianValueAt
    (framework : HeisenbergFramework T) (momentumValue : Real) : Complex :=
  Complex.exp
    (Complex.ofReal
        (-((momentumValue -
              framework.valueMagnitude framework.selectedMomentumValue) ^ 2) /
          (2 * framework.accuracyMagnitude framework.momentumAccuracy ^ 2)) +
      Complex.I *
        Complex.ofReal
          (2 * Real.pi *
              framework.valueMagnitude framework.firstPositionValue *
              (momentumValue -
                framework.valueMagnitude framework.selectedMomentumValue) /
            framework.scaleMagnitude framework.planckScale))

/-- Original journal p. 180, equation (6), momentum probability profile. -/
noncomputable def equationSixMomentumDensityValueAt
    (framework : HeisenbergFramework T) (momentumValue : Real) : Real :=
  Real.exp
    (-((momentumValue -
          framework.valueMagnitude framework.selectedMomentumValue) ^ 2) /
      framework.accuracyMagnitude framework.momentumAccuracy ^ 2)

/--
Original journal p. 180, equation (6): the transformed amplitude has the
printed momentum Gaussian shape and the selected widths obey p1 q1 = h/2pi.
-/
def EquationSixGaussianMomentumFormulaAt
    (framework : HeisenbergFramework T) : Prop :=
  framework.complexFunctionsProportionalAt
      (framework.amplitudeValueAt
        framework.selectedGaussianAmplitude framework.momentum)
      framework.equationSixMomentumGaussianValueAt
      framework.quantumRegime ∧
    framework.realFunctionsProportionalAt
      (fun momentumValue =>
        Complex.normSq
          (framework.amplitudeValueAt
            framework.selectedGaussianAmplitude framework.momentum
              momentumValue))
      framework.equationSixMomentumDensityValueAt
      framework.quantumRegime ∧
      framework.accuracyMagnitude framework.momentumAccuracy *
          framework.accuracyMagnitude framework.positionAccuracy =
        framework.scaleMagnitude framework.planckScale / (2 * Real.pi) ∧
        framework.scaleMagnitude framework.exactGaussianScale =
          framework.scaleMagnitude framework.planckScale / (2 * Real.pi)

/--
Literal equations (3)-(6) for the selected Gaussian/Jordan calculation. The
integral evaluation remains imported mathematics, while the formulas and
their selected exact product are visible propositions.
-/
def EquationsThreeThroughSixGaussianFormulaAt
    (framework : HeisenbergFramework T) : Prop :=
  framework.SelectedGaussianFormulaDomainAt ∧
    framework.EquationThreeGaussianPositionFormulaAt ∧
      framework.EquationFourJordanTransformFormulaAt ∧
        framework.EquationFiveJordanKernelFormulaAt ∧
          framework.EquationSixGaussianMomentumFormulaAt

/--
Exact output of equations (3)-(6) for the selected Gaussian convention. It is
not a universal state-dispersion theorem.
-/
def SelectedGaussianTransformCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.SelectedGaussianSetup →
    framework.jordanTransformCalculatedAt
        framework.selectedGaussianAmplitude framework.position
          framework.momentum framework.quantumRegime ∧
      framework.transformedAmplitudeHasMomentumAccuracyAt
          framework.selectedGaussianAmplitude framework.momentumAccuracy
            framework.quantumRegime ∧
        framework.selectedGaussianAccuracyProductEqualsAt
            framework.positionAccuracy framework.momentumAccuracy
              framework.exactGaussianScale
                framework.selectedGaussianAmplitude framework.quantumRegime ∧
          framework.exactGaussianScaleIsPlanckOverTwoPiAt
            framework.exactGaussianScale framework.planckScale
              framework.quantumRegime ∧
            framework.EquationsThreeThroughSixGaussianFormulaAt

def EstablishedSelectedGaussianRelation
    (framework : HeisenbergFramework T) : Prop :=
  framework.SelectedGaussianSetup ∧
    framework.SelectedGaussianTransformCalculation ∧
      framework.jordanTransformCalculatedAt
          framework.selectedGaussianAmplitude framework.position
            framework.momentum framework.quantumRegime ∧
        framework.transformedAmplitudeHasMomentumAccuracyAt
            framework.selectedGaussianAmplitude framework.momentumAccuracy
              framework.quantumRegime ∧
          framework.selectedGaussianAccuracyProductEqualsAt
              framework.positionAccuracy framework.momentumAccuracy
                framework.exactGaussianScale
                  framework.selectedGaussianAmplitude
                    framework.quantumRegime ∧
            framework.exactGaussianScaleIsPlanckOverTwoPiAt
              framework.exactGaussianScale framework.planckScale
                framework.quantumRegime ∧
              framework.EquationsThreeThroughSixGaussianFormulaAt

theorem jordan_transform_establishes_selected_gaussian_relation
    (framework : HeisenbergFramework T)
    (setup : framework.SelectedGaussianSetup)
    (calculation : framework.SelectedGaussianTransformCalculation) :
    framework.EstablishedSelectedGaussianRelation := by
  rcases calculation setup with
    ⟨transform, momentumWidth, product, scale, formulas⟩
  exact
    ⟨setup, calculation, transform, momentumWidth, product, scale, formulas⟩

/--
The selected Gaussian result keeps the literal source formulas rather than
only the name of a Jordan-transform calculation.
-/
theorem selected_gaussian_relation_retains_equations_three_through_six
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedSelectedGaussianRelation) :
    framework.EquationsThreeThroughSixGaussianFormulaAt := by
  rcases result with
    ⟨_setup, _calculation, _transform, _momentumWidth, _product, _scale,
      formulas⟩
  exact formulas

/--
Equation (6)'s selected exact product is exposed independently of the opaque
accuracy-product relation used by the older route boundary.
-/
theorem equations_three_through_six_retain_exact_accuracy_product
    (framework : HeisenbergFramework T)
    (formulas : framework.EquationsThreeThroughSixGaussianFormulaAt) :
    framework.accuracyMagnitude framework.momentumAccuracy *
        framework.accuracyMagnitude framework.positionAccuracy =
      framework.scaleMagnitude framework.planckScale / (2 * Real.pi) :=
  formulas.2.2.2.2.2.2.1

/-! ## Experiment-relative values and sequential transitions -/

/--
Printed pp. 181-182: an experiment selects a representation in which one
quantity is exact and partitions quantities into known and unknown sectors.
Results are exactly interderivable only for the same partition; changing the
partition leaves a statistical relation.
-/
def ExperimentalValueContextSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.transitionRegime ∧
    framework.experimentSelectsValueRepresentationAt
        framework.referenceValueProcedure framework.position
          framework.selectedDescription framework.transitionRegime ∧
      framework.selectedQuantityExactInExperimentAt
          framework.position framework.referenceValueProcedure
            framework.transitionRegime ∧
        framework.experimentPartitionsKnownAndUnknownAt
            framework.referenceValueProcedure framework.selectedDescription
              framework.transitionRegime ∧
          framework.experimentPartitionsKnownAndUnknownAt
              framework.samePartitionProcedure framework.selectedDescription
                framework.transitionRegime ∧
            framework.experimentPartitionsKnownAndUnknownAt
                framework.differentPartitionProcedure framework.selectedDescription
                  framework.transitionRegime ∧
              framework.sameKnownUnknownPartitionAt
                  framework.referenceValueProcedure
                    framework.samePartitionProcedure framework.transitionRegime ∧
                framework.differentKnownUnknownPartitionAt
                  framework.referenceValueProcedure
                    framework.differentPartitionProcedure framework.transitionRegime

def ExperimentalValueContextCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.ExperimentalValueContextSetup ->
    framework.experimentResultsExactlyInterderivableAt
        framework.referenceValueProcedure framework.samePartitionProcedure
          framework.transitionRegime ∧
      framework.experimentResultsOnlyStatisticallyRelatedAt
        framework.referenceValueProcedure framework.differentPartitionProcedure
          framework.transitionRegime

def EstablishedExperimentalValueContext
    (framework : HeisenbergFramework T) : Prop :=
  framework.ExperimentalValueContextSetup ∧
    framework.ExperimentalValueContextCalculation ∧
      framework.experimentResultsExactlyInterderivableAt
          framework.referenceValueProcedure framework.samePartitionProcedure
            framework.transitionRegime ∧
        framework.experimentResultsOnlyStatisticallyRelatedAt
          framework.referenceValueProcedure framework.differentPartitionProcedure
            framework.transitionRegime

theorem selected_experimental_partition_controls_exact_or_statistical_relation
    (framework : HeisenbergFramework T)
    (setup : framework.ExperimentalValueContextSetup)
    (calculation : framework.ExperimentalValueContextCalculation) :
    framework.EstablishedExperimentalValueContext :=
  ⟨setup, calculation, calculation setup⟩

theorem changed_known_unknown_partition_retains_only_statistical_relation
    (framework : HeisenbergFramework T)
    (context : framework.EstablishedExperimentalValueContext) :
    framework.differentKnownUnknownPartitionAt
        framework.referenceValueProcedure framework.differentPartitionProcedure
          framework.transitionRegime ∧
      framework.experimentResultsOnlyStatisticallyRelatedAt
        framework.referenceValueProcedure framework.differentPartitionProcedure
          framework.transitionRegime :=
  ⟨context.1.2.2.2.2.2.2.2, context.2.2.2⟩

/--
Printed pp. 182-184: two transition fields compose amplitudes coherently when
no intermediate state determination is made. An intermediate determination
selects a state and randomizes phase, so the later probability is an
incoherent sum. These are physically different experimental sequences.
-/
def SequentialTransitionSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.transitionRegime ∧
    framework.transitionFieldActsOnStateAt
        framework.firstTransitionField framework.initialState
          framework.stationaryAtomSystem framework.transitionRegime ∧
      framework.transitionAmplitudeCalculatedAt
          framework.firstFieldAmplitude framework.firstTransitionField
            framework.initialState framework.coherentAfterFirstFieldState
              framework.transitionRegime ∧
        framework.transitionFieldActsOnStateAt
            framework.secondTransitionField framework.coherentAfterFirstFieldState
              framework.stationaryAtomSystem framework.transitionRegime ∧
          framework.transitionAmplitudeCalculatedAt
              framework.secondFieldAmplitude framework.secondTransitionField
                framework.coherentAfterFirstFieldState
                  framework.unmeasuredFinalTransitionState
                    framework.transitionRegime ∧
            framework.intermediateMeasurementSelectsStateAt
                framework.intermediateStateProcedure
                  framework.intermediateMeasuredState
                    framework.stationaryAtomSystem framework.transitionRegime

def SequentialTransitionCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedExperimentalValueContext ->
    framework.SequentialTransitionSetup ->
    framework.coherentSequentialAmplitudeComposedAt
        framework.firstFieldAmplitude framework.secondFieldAmplitude
          framework.coherentCompositeAmplitude framework.transitionRegime ∧
      framework.transitionProbabilityFromAmplitudeAt
          framework.coherentTransitionProbability
            framework.coherentCompositeAmplitude framework.transitionRegime ∧
        framework.transitionSequenceProducesStateAt
            framework.uninterruptedTransitionProcedure
              framework.unmeasuredFinalTransitionState
                framework.stationaryAtomSystem framework.transitionRegime ∧
          framework.intermediateMeasurementDestroysPhaseRelationsAt
              framework.intermediateStateProcedure framework.stationaryAtomSystem
                framework.transitionRegime ∧
            framework.intermediateMeasurementRandomizesAmplitudeAt
                framework.intermediateStateProcedure
                  framework.phaseRandomizedAmplitude
                    framework.intermediateMeasuredState framework.transitionRegime ∧
              framework.incoherentSequentialProbabilityCalculatedAt
                  framework.measuredTransitionProbability
                    framework.firstFieldAmplitude framework.secondFieldAmplitude
                      framework.transitionRegime ∧
                framework.transitionSequenceProducesStateAt
                    framework.intermediateStateProcedure
                      framework.measuredFinalTransitionState
                        framework.stationaryAtomSystem framework.transitionRegime ∧
                  framework.phaseAverageMatchesIncoherentProbabilityAt
                      framework.phaseAveragedTransitionProbability
                        framework.measuredTransitionProbability
                          framework.transitionRegime ∧
                    framework.measurementSequencesPhysicallyDistinctAt
                        framework.uninterruptedTransitionProcedure
                          framework.intermediateStateProcedure
                            framework.transitionRegime ∧
                      framework.schrodingerLinearitySupportsSuperpositionAt
                          framework.linearSchrodingerLaw framework.transitionRegime ∧
                        framework.nonlinearReplacementRejectedByAuthorAt
                          framework.selectedDescription framework.transitionRegime

def EstablishedSequentialTransition
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedExperimentalValueContext ∧
    framework.SequentialTransitionSetup ∧
    framework.SequentialTransitionCalculation ∧
      framework.coherentSequentialAmplitudeComposedAt
          framework.firstFieldAmplitude framework.secondFieldAmplitude
            framework.coherentCompositeAmplitude framework.transitionRegime ∧
        framework.transitionProbabilityFromAmplitudeAt
            framework.coherentTransitionProbability
              framework.coherentCompositeAmplitude framework.transitionRegime ∧
          framework.transitionSequenceProducesStateAt
              framework.uninterruptedTransitionProcedure
                framework.unmeasuredFinalTransitionState
                  framework.stationaryAtomSystem framework.transitionRegime ∧
            framework.intermediateMeasurementDestroysPhaseRelationsAt
                framework.intermediateStateProcedure framework.stationaryAtomSystem
                  framework.transitionRegime ∧
              framework.intermediateMeasurementRandomizesAmplitudeAt
                  framework.intermediateStateProcedure
                    framework.phaseRandomizedAmplitude
                      framework.intermediateMeasuredState framework.transitionRegime ∧
                framework.incoherentSequentialProbabilityCalculatedAt
                    framework.measuredTransitionProbability
                      framework.firstFieldAmplitude framework.secondFieldAmplitude
                        framework.transitionRegime ∧
                  framework.transitionSequenceProducesStateAt
                      framework.intermediateStateProcedure
                        framework.measuredFinalTransitionState
                          framework.stationaryAtomSystem framework.transitionRegime ∧
                    framework.phaseAverageMatchesIncoherentProbabilityAt
                        framework.phaseAveragedTransitionProbability
                          framework.measuredTransitionProbability
                            framework.transitionRegime ∧
                      framework.measurementSequencesPhysicallyDistinctAt
                          framework.uninterruptedTransitionProcedure
                            framework.intermediateStateProcedure
                              framework.transitionRegime ∧
                        framework.schrodingerLinearitySupportsSuperpositionAt
                            framework.linearSchrodingerLaw framework.transitionRegime ∧
                          framework.nonlinearReplacementRejectedByAuthorAt
                            framework.selectedDescription framework.transitionRegime

theorem coherent_and_intermediately_measured_transition_sequences_remain_distinct
    (framework : HeisenbergFramework T)
    (valueContext : framework.EstablishedExperimentalValueContext)
    (setup : framework.SequentialTransitionSetup)
    (calculation : framework.SequentialTransitionCalculation) :
    framework.EstablishedSequentialTransition :=
  ⟨valueContext, setup, calculation, calculation valueContext setup⟩

theorem intermediate_state_determination_retains_phase_loss_and_incoherent_sum
    (framework : HeisenbergFramework T)
    (transition : framework.EstablishedSequentialTransition) :
    framework.intermediateMeasurementDestroysPhaseRelationsAt
        framework.intermediateStateProcedure framework.stationaryAtomSystem
          framework.transitionRegime ∧
      framework.incoherentSequentialProbabilityCalculatedAt
          framework.measuredTransitionProbability framework.firstFieldAmplitude
            framework.secondFieldAmplitude framework.transitionRegime ∧
        framework.measurementSequencesPhysicallyDistinctAt
          framework.uninterruptedTransitionProcedure
            framework.intermediateStateProcedure framework.transitionRegime := by
  rcases transition with
    ⟨_valueContext, _setup, _calculation, _coherent, _coherentProbability,
      _unmeasuredState, phaseLoss, _randomized, incoherent,
      _measuredState, _phaseAverage, distinct, _linearity, _expectation⟩
  exact ⟨phaseLoss, incoherent, distinct⟩

/--
The microscope estimate and the selected Gaussian calculation have different
physical roles. This explicit interpretive premise prevents their shared
symbols from identifying apparatus accuracy with prepared-state dispersion.
-/
def OperationalGaussianRoleAssessment
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ->
    framework.EstablishedSelectedGaussianRelation ->
      ¬framework.operationalAccuracyIdentifiedWithPreparedStateDispersionAt
        framework.positionAccuracy framework.momentumAccuracy
          framework.initialState framework.quantumRegime

def EstablishedOperationalGaussianRoleDistinction
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ∧
    framework.EstablishedSelectedGaussianRelation ∧
      framework.OperationalGaussianRoleAssessment ∧
        ¬framework.operationalAccuracyIdentifiedWithPreparedStateDispersionAt
          framework.positionAccuracy framework.momentumAccuracy
            framework.initialState framework.quantumRegime

theorem operational_and_gaussian_routes_establish_role_distinction
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (gaussian : framework.EstablishedSelectedGaussianRelation)
    (assessment : framework.OperationalGaussianRoleAssessment) :
    framework.EstablishedOperationalGaussianRoleDistinction :=
  ⟨operational, gaussian, assessment, assessment operational gaussian⟩

/-! ## The qualified micro-to-macro route -/

/--
Printed pp. 184-185: a high-excitation superposition does not by itself yield
a permanent classical orbit. Except for the harmonic-oscillator case, the
emission spectrum is not a harmonic series and the packet eventually spreads;
the paper therefore makes observation essential to the trajectory route.
-/
def HighExcitationClassicalLimitSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.highExcitationRegime ∧
    framework.highExcitationPacketProposedAsClassicalTrajectoryAt
        framework.highExcitationPacketState framework.highExcitationTrajectory
          framework.stationaryAtomSystem framework.highExcitationRegime ∧
      (framework.permanentPeriodicPacketAt
          framework.highExcitationPacketState framework.highExcitationPeriod
            framework.highExcitationRegime →
        framework.packetEmittedSpectrumHarmonicAt
          framework.highExcitationPacketState framework.emittedSpectrum
            framework.highExcitationRegime)

def HighExcitationClassicalLimitAssessment
    (framework : HeisenbergFramework T) : Prop :=
  framework.HighExcitationClassicalLimitSetup ->
    ¬framework.genericQuantumSpectrumHarmonicAt
        framework.stationaryAtomSystem framework.emittedSpectrum
          framework.highExcitationRegime ∧
      framework.harmonicOscillatorIsExceptionAt
          framework.harmonicOscillatorSystem framework.highExcitationRegime ∧
        ¬framework.permanentPeriodicPacketAt
            framework.highExcitationPacketState framework.highExcitationPeriod
              framework.highExcitationRegime ∧
          framework.highExcitationPacketEventuallySpreadsAt
              framework.highExcitationPacketState framework.highExcitationPeriod
                framework.highExcitationRegime ∧
            ¬framework.directHighExcitationClassicalReplacementAt
                framework.highExcitationState framework.stationaryAtomSystem
                  framework.highExcitationRegime ∧
              framework.observationRequiredForClassicalTrajectoryAt
                framework.highExcitationTrajectory framework.stationaryAtomSystem
                  framework.highExcitationRegime

def EstablishedHighExcitationClassicalLimit
    (framework : HeisenbergFramework T) : Prop :=
  framework.HighExcitationClassicalLimitSetup ∧
    framework.HighExcitationClassicalLimitAssessment ∧
      ¬framework.genericQuantumSpectrumHarmonicAt
          framework.stationaryAtomSystem framework.emittedSpectrum
            framework.highExcitationRegime ∧
        framework.harmonicOscillatorIsExceptionAt
            framework.harmonicOscillatorSystem framework.highExcitationRegime ∧
          ¬framework.permanentPeriodicPacketAt
              framework.highExcitationPacketState framework.highExcitationPeriod
                framework.highExcitationRegime ∧
            framework.highExcitationPacketEventuallySpreadsAt
                framework.highExcitationPacketState framework.highExcitationPeriod
                  framework.highExcitationRegime ∧
              ¬framework.directHighExcitationClassicalReplacementAt
                  framework.highExcitationState framework.stationaryAtomSystem
                    framework.highExcitationRegime ∧
                framework.observationRequiredForClassicalTrajectoryAt
                  framework.highExcitationTrajectory framework.stationaryAtomSystem
                    framework.highExcitationRegime

theorem nonharmonic_spectrum_and_packet_spreading_block_direct_classical_limit
    (framework : HeisenbergFramework T)
    (setup : framework.HighExcitationClassicalLimitSetup)
    (assessment : framework.HighExcitationClassicalLimitAssessment) :
    framework.EstablishedHighExcitationClassicalLimit :=
  ⟨setup, assessment, assessment setup⟩

theorem high_excitation_result_retains_harmonic_exception_and_observation_need
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedHighExcitationClassicalLimit) :
    framework.harmonicOscillatorIsExceptionAt
        framework.harmonicOscillatorSystem framework.highExcitationRegime ∧
      (¬framework.directHighExcitationClassicalReplacementAt
        framework.highExcitationState framework.stationaryAtomSystem
          framework.highExcitationRegime) ∧
      framework.observationRequiredForClassicalTrajectoryAt
        framework.highExcitationTrajectory framework.stationaryAtomSystem
          framework.highExcitationRegime :=
  ⟨result.2.2.2.1, result.2.2.2.2.2.2.1,
    result.2.2.2.2.2.2.2⟩

theorem high_excitation_result_rejects_permanent_periodic_packet
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedHighExcitationClassicalLimit) :
    (¬framework.permanentPeriodicPacketAt
      framework.highExcitationPacketState framework.highExcitationPeriod
        framework.highExcitationRegime) ∧
      framework.highExcitationPacketEventuallySpreadsAt
        framework.highExcitationPacketState framework.highExcitationPeriod
          framework.highExcitationRegime :=
  ⟨result.2.2.2.2.1, result.2.2.2.2.2.1⟩

/-!
Printed pp. 185-186: the repeated-observation construction uses the
equation-(1) operational accuracy relation when assigning finite position and
momentum precision. The selected Gaussian calculation of equations (3)-(6)
re-enters only in the later free-packet calculation.
-/
def RepeatedObservationSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.probabilityPacketAssignedAfterObservationAt
      framework.firstLocalizedState framework.firstRecord
        framework.firstObservationTime framework.quantumRegime ∧
    framework.performs
        framework.gammaProcedure framework.gammaApparatus
          framework.gammaIntervention framework.electronSystem
            framework.evolvedPacketState framework.secondLocalizedState
              framework.secondRecord framework.quantumRegime ∧
      framework.recordIndicates
        framework.secondRecord framework.position
          framework.secondPositionValue framework.quantumRegime

def RepeatedObservationCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ->
    framework.EstablishedHighExcitationClassicalLimit ->
      framework.RepeatedObservationSetup ->
        framework.packetSpreadsFromToAt
          framework.firstLocalizedState framework.evolvedPacketState
            framework.firstObservationTime framework.secondObservationTime
              framework.quantumRegime ∧
          framework.secondOutcomeProbabilityCalculatedFromAt
              framework.secondPositionProbability framework.evolvedPacketState
                framework.secondPositionValue framework.quantumRegime ∧
            framework.futurePositionKnownOnlyStatisticallyAt
                framework.secondPositionProbability framework.electronSystem
                  framework.quantumRegime ∧
              framework.observationSelectsOutcomeAt
                  framework.secondRecord framework.secondPositionValue
                    framework.secondLocalizedState framework.quantumRegime ∧
                framework.subsequentPossibilitiesRestrictedByAt
                    framework.secondRecord framework.quantumRegime ∧
                  framework.observationRelocalizesPacketAt
                      framework.gammaProcedure framework.evolvedPacketState
                        framework.secondLocalizedState framework.positionAccuracy
                          framework.quantumRegime ∧
                    framework.trajectoryPassesRecordedPositionsAt
                        framework.observedTrajectory framework.firstPositionValue
                          framework.secondPositionValue
                            framework.firstObservationTime
                              framework.secondObservationTime
                                framework.quantumRegime ∧
                      ¬framework.trajectoryBetweenObservationsEmpiricallyDefinedAt
                        framework.observedTrajectory framework.electronSystem
                          framework.firstObservationTime
                            framework.secondObservationTime framework.quantumRegime ∧
                        framework.positionMomentumFollowClassicalEquationsWithinAccuracyAt
                            framework.observedTrajectory framework.hamiltonEquationsLaw
                              framework.positionAccuracy framework.momentumAccuracy
                                framework.microMacroRegime ∧
                          ¬framework.quantumAndClassicalStatisticalLawsIdenticalAt
                            framework.electronSystem framework.microMacroRegime

def EstablishedRepeatedObservationTrajectoryLimit
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ∧
    framework.EstablishedHighExcitationClassicalLimit ∧
      framework.RepeatedObservationSetup ∧
        framework.RepeatedObservationCalculation ∧
          framework.packetSpreadsFromToAt
            framework.firstLocalizedState framework.evolvedPacketState
              framework.firstObservationTime framework.secondObservationTime
                framework.quantumRegime ∧
          framework.secondOutcomeProbabilityCalculatedFromAt
              framework.secondPositionProbability framework.evolvedPacketState
                framework.secondPositionValue framework.quantumRegime ∧
            framework.futurePositionKnownOnlyStatisticallyAt
                framework.secondPositionProbability framework.electronSystem
                  framework.quantumRegime ∧
              framework.observationSelectsOutcomeAt
                  framework.secondRecord framework.secondPositionValue
                    framework.secondLocalizedState framework.quantumRegime ∧
                framework.subsequentPossibilitiesRestrictedByAt
                    framework.secondRecord framework.quantumRegime ∧
                  framework.observationRelocalizesPacketAt
                      framework.gammaProcedure framework.evolvedPacketState
                        framework.secondLocalizedState
                          framework.positionAccuracy framework.quantumRegime ∧
                    framework.trajectoryPassesRecordedPositionsAt
                        framework.observedTrajectory
                          framework.firstPositionValue
                            framework.secondPositionValue
                              framework.firstObservationTime
                                framework.secondObservationTime
                                  framework.quantumRegime ∧
                      ¬framework.trajectoryBetweenObservationsEmpiricallyDefinedAt
                        framework.observedTrajectory framework.electronSystem
                          framework.firstObservationTime
                            framework.secondObservationTime
                              framework.quantumRegime ∧
                        framework.positionMomentumFollowClassicalEquationsWithinAccuracyAt
                            framework.observedTrajectory framework.hamiltonEquationsLaw
                              framework.positionAccuracy framework.momentumAccuracy
                                framework.microMacroRegime ∧
                          ¬framework.quantumAndClassicalStatisticalLawsIdenticalAt
                            framework.electronSystem framework.microMacroRegime

theorem repeated_observation_establishes_trajectory_limit
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (highExcitation : framework.EstablishedHighExcitationClassicalLimit)
    (setup : framework.RepeatedObservationSetup)
    (calculation : framework.RepeatedObservationCalculation) :
    framework.EstablishedRepeatedObservationTrajectoryLimit := by
  rcases calculation operational highExcitation setup with
    ⟨spread, probability, statistical, selected, restricted, relocalized,
      observedPath, noIntermediatePath, classicalEquations,
      differentStatistics⟩
  exact
    ⟨operational, highExcitation, setup, calculation, spread, probability,
      statistical, selected, restricted, relocalized, observedPath,
      noIntermediatePath, classicalEquations, differentStatistics⟩

/--
Printed pp. 186-188, equations (10)-(17): the exact free-particle calculation
separates an exact-position idealization from a finite-width packet. The
finite packet remains centered on the classical solution while its probability
width grows with time and depends on mass and initial width.
-/
def FreePacketSpreadingSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.freePacketRegime ∧
    framework.freeParticleHamiltonianAt
        framework.freeParticleHamiltonian framework.freeParticleSystem
          framework.freePacketRegime ∧
      framework.freeParticleHamiltonEquationsAt
          framework.hamiltonEquationsLaw framework.freeParticleHamiltonian
            framework.freeParticleSystem framework.freePacketRegime ∧
        framework.exactPositionStatePreparedAt
            framework.exactPositionState framework.freeParticleSystem
              framework.freePacketRegime ∧
          framework.finiteWidthPacketPreparedAt
              framework.finiteFreePacketState framework.freeInitialAmplitude
                framework.finitePositionWidth framework.finiteMomentumWidth
                  framework.freeParticleSystem framework.freePacketRegime

def FreePacketSpreadingCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedSelectedGaussianRelation ->
    framework.EstablishedRepeatedObservationTrajectoryLimit ->
      framework.FreePacketSpreadingSetup ->
      framework.freeParticleSolutionCalculatedAt
          framework.freeParticleTrajectory framework.hamiltonEquationsLaw
            framework.freeParticleSystem framework.freePacketRegime ∧
        ¬framework.exactPositionFiniteRegionProbabilityAt
            framework.freePacketProbability framework.exactPositionState
              framework.freeParticleSystem framework.freePacketRegime ∧
          framework.freePacketEvolutionCalculatedAt
              framework.finiteFreePacketState framework.evolvedFreePacketState
                framework.freeInitialAmplitude framework.freeEvolvedAmplitude
                  framework.secondObservationTime framework.freeParticleSystem
                    framework.freePacketRegime ∧
            framework.freePacketClassicalCentreCalculatedAt
                framework.freePacketProbability framework.freeParticleTrajectory
                  framework.freePacketRegime ∧
              framework.freePacketBroadeningCalculatedAt
                  framework.freePacketProbability framework.packetBroadeningScale
                    framework.freePacketRegime ∧
                framework.packetBroadeningDependsOnTimeMassAndWidthAt
                  framework.packetBroadeningScale framework.secondObservationTime
                    framework.selectedMassScale framework.finitePositionWidth
                      framework.freePacketRegime

def EstablishedFreePacketSpreading
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedSelectedGaussianRelation ∧
    framework.EstablishedRepeatedObservationTrajectoryLimit ∧
      framework.FreePacketSpreadingSetup ∧
      framework.FreePacketSpreadingCalculation ∧
        framework.freeParticleSolutionCalculatedAt
            framework.freeParticleTrajectory framework.hamiltonEquationsLaw
              framework.freeParticleSystem framework.freePacketRegime ∧
          ¬framework.exactPositionFiniteRegionProbabilityAt
              framework.freePacketProbability framework.exactPositionState
                framework.freeParticleSystem framework.freePacketRegime ∧
            framework.freePacketEvolutionCalculatedAt
                framework.finiteFreePacketState framework.evolvedFreePacketState
                  framework.freeInitialAmplitude framework.freeEvolvedAmplitude
                    framework.secondObservationTime framework.freeParticleSystem
                      framework.freePacketRegime ∧
              framework.freePacketClassicalCentreCalculatedAt
                  framework.freePacketProbability framework.freeParticleTrajectory
                    framework.freePacketRegime ∧
                framework.freePacketBroadeningCalculatedAt
                    framework.freePacketProbability framework.packetBroadeningScale
                      framework.freePacketRegime ∧
                  framework.packetBroadeningDependsOnTimeMassAndWidthAt
                    framework.packetBroadeningScale framework.secondObservationTime
                      framework.selectedMassScale framework.finitePositionWidth
                        framework.freePacketRegime

theorem finite_free_packet_retains_classical_centre_and_quantum_broadening
    (framework : HeisenbergFramework T)
    (gaussian : framework.EstablishedSelectedGaussianRelation)
    (trajectory : framework.EstablishedRepeatedObservationTrajectoryLimit)
    (setup : framework.FreePacketSpreadingSetup)
    (calculation : framework.FreePacketSpreadingCalculation) :
    framework.EstablishedFreePacketSpreading :=
  ⟨gaussian, trajectory, setup, calculation,
    calculation gaussian trajectory setup⟩

theorem exact_position_and_finite_packet_cases_remain_distinct
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedFreePacketSpreading) :
    (¬framework.exactPositionFiniteRegionProbabilityAt
        framework.freePacketProbability framework.exactPositionState
          framework.freeParticleSystem framework.freePacketRegime) ∧
      framework.freePacketClassicalCentreCalculatedAt
          framework.freePacketProbability framework.freeParticleTrajectory
            framework.freePacketRegime ∧
      framework.freePacketBroadeningCalculatedAt
          framework.freePacketProbability framework.packetBroadeningScale
            framework.freePacketRegime := by
  rcases result with
    ⟨_gaussian, _trajectory, _setup, _calculation, _solution,
      noFiniteRegionProbability, _evolution, classicalCentre, broadening,
      _dependence⟩
  exact ⟨noFiniteRegionProbability, classicalCentre, broadening⟩

/--
Printed pp. 188-189: grating reflection differs macroscopically from the
classical ensemble prediction, but an attempted localization of one impact
increases momentum uncertainty, shortens the wavelength, and returns that
localized experiment to the classically directed regime.
-/
def GratingClassicalitySetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.gratingRegime ∧
    framework.gratingSpacingComparableToWavelengthAt
        framework.gratingSpacing framework.electronWavelength
          framework.gratingRegime ∧
      framework.quantumGratingReflectionCalculatedAt
          framework.gratingQuantumProbability framework.gratingElectronSystem
            framework.gratingRegime ∧
        framework.classicalAndQuantumGratingPredictionsDifferMacroscopicallyAt
          framework.gratingQuantumProbability framework.gratingElectronSystem
            framework.gratingRegime

def GratingClassicalityCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ->
    framework.EstablishedRepeatedObservationTrajectoryLimit ->
      framework.GratingClassicalitySetup ->
      ¬framework.singleElectronTrajectoryContradictsClassicalPredictionAt
          framework.gratingElectronSystem framework.gratingRegime ∧
        framework.localizationIdentifiesGratingImpactAt
            framework.gratingLocalizationProcedure framework.gratingElectronSystem
              framework.positionAccuracy framework.gratingRegime ∧
          framework.localizationIncreasesMomentumUncertaintyAt
              framework.gratingLocalizationProcedure framework.momentumAccuracy
                framework.gratingRegime ∧
            framework.increasedMomentumShortensWavelengthAt
                framework.momentumAccuracy framework.electronWavelength
                  framework.shortenedWavelength framework.gratingRegime ∧
              framework.shortWavelengthReflectionApproachesClassicalAt
                framework.gratingLocalizedProbability framework.shortenedWavelength
                  framework.gratingElectronSystem framework.gratingRegime

def EstablishedGratingClassicality
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ∧
    framework.EstablishedRepeatedObservationTrajectoryLimit ∧
      framework.GratingClassicalitySetup ∧
      framework.GratingClassicalityCalculation ∧
        ¬framework.singleElectronTrajectoryContradictsClassicalPredictionAt
            framework.gratingElectronSystem framework.gratingRegime ∧
          framework.localizationIdentifiesGratingImpactAt
              framework.gratingLocalizationProcedure framework.gratingElectronSystem
                framework.positionAccuracy framework.gratingRegime ∧
            framework.localizationIncreasesMomentumUncertaintyAt
                framework.gratingLocalizationProcedure framework.momentumAccuracy
                  framework.gratingRegime ∧
              framework.increasedMomentumShortensWavelengthAt
                  framework.momentumAccuracy framework.electronWavelength
                    framework.shortenedWavelength framework.gratingRegime ∧
                framework.shortWavelengthReflectionApproachesClassicalAt
                  framework.gratingLocalizedProbability
                    framework.shortenedWavelength framework.gratingElectronSystem
                      framework.gratingRegime

theorem grating_localization_changes_the_regime_before_classical_comparison
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (trajectory : framework.EstablishedRepeatedObservationTrajectoryLimit)
    (setup : framework.GratingClassicalitySetup)
    (calculation : framework.GratingClassicalityCalculation) :
    framework.EstablishedGratingClassicality :=
  ⟨operational, trajectory, setup, calculation,
    calculation operational trajectory setup⟩

theorem macroscopic_grating_difference_does_not_supply_single_path_refutation
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedGratingClassicality) :
    framework.classicalAndQuantumGratingPredictionsDifferMacroscopicallyAt
        framework.gratingQuantumProbability framework.gratingElectronSystem
          framework.gratingRegime ∧
      ¬framework.singleElectronTrajectoryContradictsClassicalPredictionAt
        framework.gratingElectronSystem framework.gratingRegime := by
  rcases result with
    ⟨_operational, _trajectory, setup, _calculation, noPathRefutation,
      _localization, _momentum, _wavelength, _classicalApproach⟩
  exact ⟨setup.2.2.2, noPathRefutation⟩

/-! ## Transition-time resolution -/

/--
Printed pp. 189-190: repeated energy determinations divide a radiative decay
into time bins. Each determination selects a stationary state for subsequent
calculation, and the energy-time resolution prevents the bin from being made
smaller while the two energies remain distinguishable.
-/
def JumpTimeResolutionSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.jumpTimingRegime ∧
    framework.radiativeTransitionBetweenStatesAt
        framework.excitedAtomState framework.groundAtomState
          framework.stationaryAtomSystem framework.jumpTimingRegime ∧
      framework.timeBinnedEnergyMeasurementAt
          framework.jumpTimeProcedure framework.transitionTimeWindow
            framework.stationaryAtomSystem framework.jumpTimingRegime

def JumpTimeResolutionCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedEnergyTimeMeasurement ->
    framework.JumpTimeResolutionSetup ->
      framework.transitionTimeResolutionProductOfOrderAt
          framework.energyAccuracy framework.transitionTimeWindow
            framework.planckScale framework.stationaryAtomSystem
              framework.jumpTimingRegime ∧
        framework.stateFindingResetsTransitionAssignmentAt
            framework.jumpTimeProcedure framework.excitedAtomState
              framework.stationaryAtomSystem framework.jumpTimingRegime ∧
          framework.stateFindingResetsTransitionAssignmentAt
              framework.jumpTimeProcedure framework.groundAtomState
                framework.stationaryAtomSystem framework.jumpTimingRegime ∧
            framework.transitionTimeLocalizedWithinWindowAt
                framework.transitionTime framework.transitionTimeWindow
                  framework.stationaryAtomSystem framework.jumpTimingRegime ∧
              framework.smallerWindowCannotDistinguishEnergyStatesAt
                framework.transitionTimeWindow framework.excitedAtomState
                  framework.groundAtomState framework.jumpTimingRegime

def EstablishedJumpTimeResolution
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedEnergyTimeMeasurement ∧
    framework.JumpTimeResolutionSetup ∧
      framework.JumpTimeResolutionCalculation ∧
        framework.transitionTimeResolutionProductOfOrderAt
            framework.energyAccuracy framework.transitionTimeWindow
              framework.planckScale framework.stationaryAtomSystem
                framework.jumpTimingRegime ∧
          framework.stateFindingResetsTransitionAssignmentAt
              framework.jumpTimeProcedure framework.excitedAtomState
                framework.stationaryAtomSystem framework.jumpTimingRegime ∧
            framework.stateFindingResetsTransitionAssignmentAt
                framework.jumpTimeProcedure framework.groundAtomState
                  framework.stationaryAtomSystem framework.jumpTimingRegime ∧
              framework.transitionTimeLocalizedWithinWindowAt
                  framework.transitionTime framework.transitionTimeWindow
                    framework.stationaryAtomSystem framework.jumpTimingRegime ∧
                framework.smallerWindowCannotDistinguishEnergyStatesAt
                  framework.transitionTimeWindow framework.excitedAtomState
                    framework.groundAtomState framework.jumpTimingRegime

theorem repeated_energy_determinations_localize_jump_only_within_resolution
    (framework : HeisenbergFramework T)
    (energyTime : framework.EstablishedEnergyTimeMeasurement)
    (setup : framework.JumpTimeResolutionSetup)
    (calculation : framework.JumpTimeResolutionCalculation) :
    framework.EstablishedJumpTimeResolution :=
  ⟨energyTime, setup, calculation, calculation energyTime setup⟩

theorem transition_time_window_retains_state_selection_and_resolution_limit
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedJumpTimeResolution) :
    framework.transitionTimeLocalizedWithinWindowAt
        framework.transitionTime framework.transitionTimeWindow
          framework.stationaryAtomSystem framework.jumpTimingRegime ∧
      framework.smallerWindowCannotDistinguishEnergyStatesAt
        framework.transitionTimeWindow framework.excitedAtomState
          framework.groundAtomState framework.jumpTimingRegime :=
  ⟨result.2.2.2.2.2.2.1, result.2.2.2.2.2.2.2⟩

def CausalInterpretationSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.exactRelationRetainedWhenTermsPreciselyMeasurableAt
    framework.selectedConservationLaw framework.quantumRegime

def CausalInterpretationAssessment
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty →
    framework.EstablishedSequentialTransition →
      framework.EstablishedRepeatedObservationTrajectoryLimit →
        framework.CausalInterpretationSetup →
          ¬framework.completePresentKnowledgeAvailableAt
              framework.electronSystem framework.quantumRegime ∧
            ¬framework.classicalCausalPremiseApplicableAt
                framework.selectedConservationLaw framework.electronSystem
                  framework.quantumRegime ∧
              framework.observationSelectsAndRestrictsPossibilitiesAt
                  framework.secondRecord framework.electronSystem
                    framework.quantumRegime ∧
                ¬framework.hiddenCausalWorldSpeculationPhysicallyProductiveAt
                    framework.selectedDescription framework.quantumRegime ∧
                  framework.physicsFormallyDescribesObservationRelationsAt
                    framework.selectedDescription framework.quantumRegime

def EstablishedCausalObservationInterpretation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ∧
    framework.EstablishedSequentialTransition ∧
      framework.EstablishedRepeatedObservationTrajectoryLimit ∧
        framework.CausalInterpretationSetup ∧
          framework.CausalInterpretationAssessment ∧
            ¬framework.completePresentKnowledgeAvailableAt
            framework.electronSystem framework.quantumRegime ∧
          ¬framework.classicalCausalPremiseApplicableAt
              framework.selectedConservationLaw framework.electronSystem
                framework.quantumRegime ∧
            framework.observationSelectsAndRestrictsPossibilitiesAt
                framework.secondRecord framework.electronSystem
                  framework.quantumRegime ∧
              ¬framework.hiddenCausalWorldSpeculationPhysicallyProductiveAt
                  framework.selectedDescription framework.quantumRegime ∧
                framework.physicsFormallyDescribesObservationRelationsAt
                  framework.selectedDescription framework.quantumRegime

theorem incomplete_present_knowledge_blocks_classical_causal_premise
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (transition : framework.EstablishedSequentialTransition)
    (trajectory : framework.EstablishedRepeatedObservationTrajectoryLimit)
    (setup : framework.CausalInterpretationSetup)
    (assessment : framework.CausalInterpretationAssessment) :
    framework.EstablishedCausalObservationInterpretation := by
  rcases assessment operational transition trajectory setup with
    ⟨incomplete, causalInapplicable, observation, hiddenWorld,
      formalDescription⟩
  exact
    ⟨operational, transition, trajectory, setup, assessment, incomplete,
      causalInapplicable, observation, hiddenWorld, formalDescription⟩

def ScopeAndAddendumSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.equationOneQualitativeAt
      framework.planckScale framework.quantumRegime ∧
    framework.freeElectronAt
        framework.electronSystem framework.freeElectronRegime ∧
      framework.boundElectronAt
          framework.boundElectronSystem framework.boundElectronRegime

/--
The author's remaining final scope assessment after the corrected microscope
mechanism has been made an explicit input to the operational result.  These
scope qualifications are not silently folded into the original Compton story.
-/
def ScopeAndAddendumAssessment
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty →
    framework.ScopeAndAddendumSetup →
      ¬framework.allQuantitativeQuantumLawsDerivedFromEquationOneAloneAt
          framework.planckScale framework.quantumRegime ∧
        framework.matrixRepresentationAdoptedBySimplicityAt
            framework.selectedDescription framework.quantumRegime ∧
          ¬framework.mathematicalRepresentationForcesLiteralOntologyAt
              framework.selectedDescription framework.quantumRegime ∧
            framework.simpleComptonTheoryStrictlyApplicableAt
                framework.electronSystem framework.freeElectronRegime ∧
              framework.uncertaintyApplicationRequiresAdditionalCareAt
                  framework.boundElectronSystem
                    framework.boundElectronRegime ∧
                ¬(framework.microscopicArgumentAutomaticallyTransfersToMacroscopicAt
                  framework.electronSystem framework.macroscopicSystem
                    framework.microMacroRegime) ∧
                  ¬(framework.resonanceFluorescenceDiscussionFullyCorrectAt
                    framework.selectedDescription
                      framework.quantumRegime)

def EstablishedQualifiedScopeAndAddendum
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ∧
    framework.ScopeAndAddendumSetup ∧
      framework.ScopeAndAddendumAssessment ∧
        ¬framework.allQuantitativeQuantumLawsDerivedFromEquationOneAloneAt
            framework.planckScale framework.quantumRegime ∧
          framework.matrixRepresentationAdoptedBySimplicityAt
              framework.selectedDescription framework.quantumRegime ∧
            ¬framework.mathematicalRepresentationForcesLiteralOntologyAt
                framework.selectedDescription framework.quantumRegime ∧
              framework.simpleComptonTheoryStrictlyApplicableAt
                  framework.electronSystem framework.freeElectronRegime ∧
                framework.uncertaintyApplicationRequiresAdditionalCareAt
                    framework.boundElectronSystem
                      framework.boundElectronRegime ∧
                  ¬(framework.microscopicArgumentAutomaticallyTransfersToMacroscopicAt
                    framework.electronSystem
                      framework.macroscopicSystem framework.microMacroRegime) ∧
                    ¬(framework.resonanceFluorescenceDiscussionFullyCorrectAt
                      framework.selectedDescription framework.quantumRegime)

theorem addendum_corrects_mechanism_and_limits_scope
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (setup : framework.ScopeAndAddendumSetup)
    (assessment : framework.ScopeAndAddendumAssessment) :
    framework.EstablishedQualifiedScopeAndAddendum := by
  rcases assessment operational setup with
    ⟨notQuantitativeFoundation, matrixSimplicity, notLiteralOntology,
      freeElectronScope, boundElectronCare, noAutomaticTransfer,
      fluorescenceCorrection⟩
  exact
    ⟨operational, setup, assessment, notQuantitativeFoundation, matrixSimplicity,
      notLiteralOntology, freeElectronScope, boundElectronCare,
      noAutomaticTransfer, fluorescenceCorrection⟩

/-! ## Qualified resonance fluorescence -/

/--
Printed pp. 191-193: the incoming radiation fixes an atomic phase while energy
is not definite. A separating magnetic field then determines energy, destroys
the phase relation, removes the periodic interference term, and leaves only
the upper-state beam radiating incoherently.
-/
def ResonanceFluorescenceSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.resonanceRegime ∧
    framework.quantityMeaningFixedByProcedureAt
        framework.phase framework.resonancePhaseProcedure
          framework.stationaryAtomSystem framework.resonanceRegime ∧
      framework.resonanceFieldFixesAtomicPhaseAt
          framework.resonanceRadiationField framework.resonanceCoherentState
            framework.stationaryAtomSystem framework.resonanceRegime ∧
        framework.resonanceAmplitudeRepresentsPhaseSuperpositionAt
            framework.resonanceAmplitude framework.resonanceCoherentState
              framework.resonanceRegime ∧
          ¬framework.atomicEnergyDefiniteAt
            framework.resonanceCoherentState framework.stationaryAtomSystem
              framework.resonanceRegime ∧
            framework.coherentRadiationBeforeEnergyMeasurementAt
              framework.resonanceCoherentState framework.resonanceRadiationField
                framework.resonanceRegime

def ResonanceFluorescenceCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.ResonanceFluorescenceSetup ->
    framework.magneticFieldMeasuresEnergyAt
        framework.separatingMagneticField framework.stationaryAtomSystem
          framework.resonanceRegime ∧
      framework.magneticFieldSeparatesEnergyStatesAt
          framework.separatingMagneticField framework.resonanceCoherentState
            framework.excitedAtomState framework.groundAtomState
              framework.resonanceRegime ∧
        framework.magneticFieldDestroysPhaseRelationAt
            framework.separatingMagneticField framework.resonanceCoherentState
              framework.resonanceRegime ∧
          framework.postMeasurementRadiationOnlyFromUpperStateAt
              framework.excitedAtomState framework.resonanceRadiationField
                framework.resonanceRegime ∧
            ¬framework.postMeasurementRadiationCoherentAt
                framework.energySeparatedState framework.resonanceRadiationField
                  framework.resonanceRegime ∧
              ¬framework.periodicInterferenceTermSurvivesAt
                  framework.separatedResonanceAmplitude
                    framework.resonanceRegime ∧
                framework.measuredEnergyConservationRetainedAt
                  framework.energyConservationLaw framework.stationaryAtomSystem
                    framework.resonanceRegime

def EstablishedQualifiedResonanceFluorescence
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedQualifiedScopeAndAddendum ∧
    framework.ResonanceFluorescenceSetup ∧
      framework.ResonanceFluorescenceCalculation ∧
        framework.magneticFieldMeasuresEnergyAt
            framework.separatingMagneticField framework.stationaryAtomSystem
              framework.resonanceRegime ∧
          framework.magneticFieldSeparatesEnergyStatesAt
              framework.separatingMagneticField framework.resonanceCoherentState
                framework.excitedAtomState framework.groundAtomState
                  framework.resonanceRegime ∧
            framework.magneticFieldDestroysPhaseRelationAt
                framework.separatingMagneticField framework.resonanceCoherentState
                  framework.resonanceRegime ∧
              framework.postMeasurementRadiationOnlyFromUpperStateAt
                  framework.excitedAtomState framework.resonanceRadiationField
                    framework.resonanceRegime ∧
                ¬framework.postMeasurementRadiationCoherentAt
                    framework.energySeparatedState
                      framework.resonanceRadiationField
                        framework.resonanceRegime ∧
                  ¬framework.periodicInterferenceTermSurvivesAt
                      framework.separatedResonanceAmplitude
                        framework.resonanceRegime ∧
                    framework.measuredEnergyConservationRetainedAt
                        framework.energyConservationLaw
                          framework.stationaryAtomSystem
                            framework.resonanceRegime ∧
                      ¬framework.resonanceFluorescenceDiscussionFullyCorrectAt
                        framework.selectedDescription framework.quantumRegime

theorem magnetic_energy_determination_removes_phase_coherence_with_qualification
    (framework : HeisenbergFramework T)
    (scope : framework.EstablishedQualifiedScopeAndAddendum)
    (setup : framework.ResonanceFluorescenceSetup)
    (calculation : framework.ResonanceFluorescenceCalculation) :
    framework.EstablishedQualifiedResonanceFluorescence := by
  rcases calculation setup with
    ⟨energyMeasurement, separation, phaseLoss, upperRadiation,
      incoherent, noPeriodicTerm, conservation⟩
  exact
    ⟨scope, setup, calculation, energyMeasurement, separation, phaseLoss,
      upperRadiation, incoherent, noPeriodicTerm, conservation,
      scope.2.2.2.2.2.2.2.2.2⟩

theorem resonance_result_retains_calculation_and_proof_stage_correction
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedQualifiedResonanceFluorescence) :
    framework.magneticFieldDestroysPhaseRelationAt
        framework.separatingMagneticField framework.resonanceCoherentState
          framework.resonanceRegime ∧
      (¬framework.periodicInterferenceTermSurvivesAt
        framework.separatedResonanceAmplitude framework.resonanceRegime) ∧
      ¬framework.resonanceFluorescenceDiscussionFullyCorrectAt
        framework.selectedDescription framework.quantumRegime :=
  ⟨result.2.2.2.2.2.1, result.2.2.2.2.2.2.2.2.1,
    result.2.2.2.2.2.2.2.2.2.2⟩

/-! ## Weak quantization and the coupled rotor -/

/--
Printed pp. 193-194: external interruptions bound the available interval for
an unambiguous energy determination. When that interval is shorter than the
system period, discrete stationary energies lose operational meaning; the
paper also rejects a further fact of the matter between intrinsic off-level
energy and measurement inaccuracy.
-/
def WeakQuantizationSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.interruptedRegime ∧
    framework.disturbancesInterruptPeriodicSystemAt
        framework.interruptedPeriodicSystem framework.disturbanceInterval
          framework.interruptedRegime ∧
      framework.unambiguousEnergyMeasurementFitsBetweenDisturbancesAt
          framework.jumpTimeProcedure framework.disturbanceInterval
            framework.interruptedPeriodicSystem framework.interruptedRegime ∧
        framework.intervalShorterThanPeriodAt
          framework.disturbanceInterval framework.interruptedSystemPeriod
            framework.interruptedRegime

def WeakQuantizationCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedEnergyTimeMeasurement ->
    framework.WeakQuantizationSetup ->
      framework.finiteIntervalEnergyAccuracyCalculatedAt
          framework.energyAccuracy framework.disturbanceInterval
            framework.planckScale framework.interruptedRegime ∧
        ¬framework.discreteStationaryEnergyMeaningfulAt
            framework.interruptedPeriodicSystem framework.interruptedRegime ∧
          ¬framework.onticEnergyDeviationQuestionMeaningfulAt
            framework.interruptedPeriodicSystem framework.interruptedRegime

def EstablishedWeakQuantization
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedEnergyTimeMeasurement ∧
    framework.WeakQuantizationSetup ∧
      framework.WeakQuantizationCalculation ∧
        framework.finiteIntervalEnergyAccuracyCalculatedAt
            framework.energyAccuracy framework.disturbanceInterval
              framework.planckScale framework.interruptedRegime ∧
          ¬framework.discreteStationaryEnergyMeaningfulAt
              framework.interruptedPeriodicSystem framework.interruptedRegime ∧
            ¬framework.onticEnergyDeviationQuestionMeaningfulAt
              framework.interruptedPeriodicSystem framework.interruptedRegime

theorem finite_measurement_interval_establishes_weak_quantization_scope
    (framework : HeisenbergFramework T)
    (energyTime : framework.EstablishedEnergyTimeMeasurement)
    (setup : framework.WeakQuantizationSetup)
    (calculation : framework.WeakQuantizationCalculation) :
    framework.EstablishedWeakQuantization :=
  ⟨energyTime, setup, calculation, calculation energyTime setup⟩

theorem subperiod_energy_measurement_retains_loss_of_discrete_energy_meaning
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedWeakQuantization) :
    (¬framework.discreteStationaryEnergyMeaningfulAt
        framework.interruptedPeriodicSystem framework.interruptedRegime) ∧
      ¬framework.onticEnergyDeviationQuestionMeaningfulAt
        framework.interruptedPeriodicSystem framework.interruptedRegime :=
  ⟨result.2.2.2.2.1, result.2.2.2.2.2⟩

/--
Printed pp. 194-195: the rotor-rack compound has its own period and energy
spectrum. Even for a light rack the interaction energy is not erased; measuring
the rotor alone requires decoupling, which can change its energy and restores
the rotor's own quantized values.
-/
def CoupledRotorSetup
    (framework : HeisenbergFramework T) : Prop :=
  framework.validDescriptionAt
      framework.selectedDescription framework.coupledSystemRegime ∧
    framework.coupledSystemComposedOfAt
        framework.coupledRotatorRackSystem framework.rotatorSystem
          framework.rackSystem framework.rotorRackCoupling
            framework.coupledSystemRegime ∧
      framework.coupledSystemPeriodDiffersFromRotorPeriodAt
        framework.coupledSystemPeriod framework.rotatorPeriod
          framework.coupledRotatorRackSystem framework.coupledSystemRegime ∧
        framework.massAndInteractionsDetermineHamiltonianAt
          framework.coupledRotatorRackSystem framework.coupledSystemHamiltonian
            framework.coupledSystemRegime

def CoupledRotorCalculation
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedWeakQuantization ->
    framework.CoupledRotorSetup ->
      framework.interactionEnergyAtLeastRotorSpacingAt
          framework.rotorRackCoupling framework.interactionEnergyScale
            framework.rotatorLevelSpacing framework.coupledSystemRegime ∧
        ¬framework.coupledTotalEnergyEqualsRotorEnergyAt
            framework.coupledRotatorRackSystem framework.rotatorSystem
              framework.coupledSystemRegime ∧
          framework.subsystemEnergyMeasurementRequiresDecouplingAt
              framework.rotatorEnergyProcedure framework.coupledRotatorRackSystem
                framework.rotatorSystem framework.rotorRackCoupling
                  framework.coupledSystemRegime ∧
            framework.decouplingCanChangeSubsystemEnergyAt
                framework.rotorRackCoupling framework.rotatorSystem
                  framework.coupledSystemRegime ∧
              framework.decoupledRotorHasQuantizedEnergyAt
                  framework.rotatorState framework.rotatorSystem
                    framework.rotatorHamiltonian framework.coupledSystemRegime ∧
                framework.coupledSystemAllowsDenseEnergyValuesAt
                  framework.coupledRotatorRackSystem
                    framework.coupledSystemHamiltonian
                      framework.coupledSystemRegime

def EstablishedCoupledRotorDistinction
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedWeakQuantization ∧
    framework.CoupledRotorSetup ∧
      framework.CoupledRotorCalculation ∧
        framework.interactionEnergyAtLeastRotorSpacingAt
            framework.rotorRackCoupling framework.interactionEnergyScale
              framework.rotatorLevelSpacing framework.coupledSystemRegime ∧
          ¬framework.coupledTotalEnergyEqualsRotorEnergyAt
              framework.coupledRotatorRackSystem framework.rotatorSystem
                framework.coupledSystemRegime ∧
            framework.subsystemEnergyMeasurementRequiresDecouplingAt
                framework.rotatorEnergyProcedure framework.coupledRotatorRackSystem
                  framework.rotatorSystem framework.rotorRackCoupling
                    framework.coupledSystemRegime ∧
              framework.decouplingCanChangeSubsystemEnergyAt
                  framework.rotorRackCoupling framework.rotatorSystem
                    framework.coupledSystemRegime ∧
                framework.decoupledRotorHasQuantizedEnergyAt
                    framework.rotatorState framework.rotatorSystem
                      framework.rotatorHamiltonian framework.coupledSystemRegime ∧
                  framework.coupledSystemAllowsDenseEnergyValuesAt
                    framework.coupledRotatorRackSystem
                      framework.coupledSystemHamiltonian
                        framework.coupledSystemRegime

theorem coupled_system_and_decoupled_rotor_retain_distinct_energy_problems
    (framework : HeisenbergFramework T)
    (weak : framework.EstablishedWeakQuantization)
    (setup : framework.CoupledRotorSetup)
    (calculation : framework.CoupledRotorCalculation) :
    framework.EstablishedCoupledRotorDistinction :=
  ⟨weak, setup, calculation, calculation weak setup⟩

theorem vanishing_rack_mass_does_not_erase_coupling_or_identify_energies
    (framework : HeisenbergFramework T)
    (result : framework.EstablishedCoupledRotorDistinction) :
    framework.interactionEnergyAtLeastRotorSpacingAt
        framework.rotorRackCoupling framework.interactionEnergyScale
          framework.rotatorLevelSpacing framework.coupledSystemRegime ∧
      (¬framework.coupledTotalEnergyEqualsRotorEnergyAt
        framework.coupledRotatorRackSystem framework.rotatorSystem
          framework.coupledSystemRegime) ∧
      framework.subsystemEnergyMeasurementRequiresDecouplingAt
        framework.rotatorEnergyProcedure framework.coupledRotatorRackSystem
          framework.rotatorSystem framework.rotorRackCoupling
            framework.coupledSystemRegime :=
  ⟨result.2.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2.1⟩

/-! ## Complete paper result -/

def CompletePaperResult
    (framework : HeisenbergFramework T) : Prop :=
  framework.EstablishedOperationalUncertainty ∧
    framework.EstablishedOperationalKinematics ∧
      framework.EstablishedEnergyTimeMeasurement ∧
        framework.EstablishedSelectedGaussianRelation ∧
          framework.EstablishedExperimentalValueContext ∧
            framework.EstablishedSequentialTransition ∧
              framework.EstablishedOperationalGaussianRoleDistinction ∧
                framework.EstablishedHighExcitationClassicalLimit ∧
                  framework.EstablishedRepeatedObservationTrajectoryLimit ∧
                    framework.EstablishedFreePacketSpreading ∧
                      framework.EstablishedGratingClassicality ∧
                        framework.EstablishedJumpTimeResolution ∧
                          framework.EstablishedCausalObservationInterpretation ∧
                            framework.EstablishedQualifiedScopeAndAddendum ∧
                              framework.EstablishedQualifiedResonanceFluorescence ∧
                                framework.EstablishedWeakQuantization ∧
                                  framework.EstablishedCoupledRotorDistinction

theorem paper_conclusions_from_distinct_routes
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (kinematics : framework.EstablishedOperationalKinematics)
    (energyTime : framework.EstablishedEnergyTimeMeasurement)
    (gaussian : framework.EstablishedSelectedGaussianRelation)
    (valueContext : framework.EstablishedExperimentalValueContext)
    (transition : framework.EstablishedSequentialTransition)
    (roleDistinction : framework.EstablishedOperationalGaussianRoleDistinction)
    (highExcitation : framework.EstablishedHighExcitationClassicalLimit)
    (trajectory : framework.EstablishedRepeatedObservationTrajectoryLimit)
    (freePacket : framework.EstablishedFreePacketSpreading)
    (grating : framework.EstablishedGratingClassicality)
    (jumpTime : framework.EstablishedJumpTimeResolution)
    (causal : framework.EstablishedCausalObservationInterpretation)
    (scope : framework.EstablishedQualifiedScopeAndAddendum)
    (resonance : framework.EstablishedQualifiedResonanceFluorescence)
    (weakQuantization : framework.EstablishedWeakQuantization)
    (rotor : framework.EstablishedCoupledRotorDistinction) :
    framework.CompletePaperResult :=
  ⟨operational, kinematics, energyTime, gaussian, valueContext, transition,
    roleDistinction, highExcitation, trajectory, freePacket, grating, jumpTime,
    causal, scope, resonance, weakQuantization, rotor⟩

/-! ## Shared operational error-disturbance adapter -/

def toOperationalErrorDisturbanceContext
    (framework : HeisenbergFramework T) :
    OperationalErrorDisturbanceContext
      T.Description T.System T.State T.Preparation T.Intervention T.Procedure
        T.Apparatus T.Quantity T.Record T.Accuracy T.Accuracy T.Scale
          T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.electronSystem
  selectedPreparedState := framework.initialState
  selectedInteractionInputState := framework.initialState
  selectedPostState := framework.firstLocalizedState
  selectedPreparation := framework.selectedPreparation
  selectedIntervention := framework.gammaIntervention
  selectedProcedure := framework.gammaProcedure
  selectedApparatus := framework.gammaApparatus
  selectedMeasuredObservable := framework.position
  selectedDisturbedObservable := framework.momentum
  selectedRecord := framework.firstRecord
  selectedError := framework.positionAccuracy
  selectedDisturbance := framework.momentumAccuracy
  selectedBound := framework.planckScale
  selectedRegime := framework.quantumRegime
  validity := { validAt := framework.validDescriptionAt }
  preparesAt := framework.prepares
  preparationSuppliesInteractionInputAt :=
    fun preparation system preparedState interactionInputState regime =>
      preparation = framework.selectedPreparation ∧
        system = framework.electronSystem ∧
          preparedState = framework.initialState ∧
            interactionInputState = framework.initialState ∧
              regime = framework.quantumRegime ∧
                framework.prepares
                  framework.selectedPreparation framework.electronSystem
                    framework.initialState framework.quantumRegime
  performsAt := framework.performs
  measuredObservableSelectedAt := fun observable system regime =>
    observable = framework.position ∧
      system = framework.electronSystem ∧
        regime = framework.quantumRegime ∧
          framework.quantityMeaningFixedByProcedureAt
            framework.position framework.gammaProcedure
              framework.electronSystem framework.quantumRegime
  disturbedObservableSelectedAt := fun observable system regime =>
    observable = framework.momentum ∧
      system = framework.electronSystem ∧
        regime = framework.quantumRegime ∧
          framework.scatteringChangesElectronMomentumAt
            framework.gammaIntervention framework.electronSystem
              framework.momentumAccuracy framework.quantumRegime
  errorRepresentsOutputDeviationAt :=
    fun error observable procedure apparatus state regime =>
      error = framework.positionAccuracy ∧
        observable = framework.position ∧
          procedure = framework.gammaProcedure ∧
            apparatus = framework.gammaApparatus ∧
              state = framework.initialState ∧
                regime = framework.quantumRegime ∧
                  framework.positionAccuracyRepresentsResolutionAt
                    framework.positionAccuracy framework.gammaProcedure
                      framework.electronSystem framework.quantumRegime
  disturbanceRepresentsObservableChangeAt :=
    fun disturbance observable intervention state regime =>
      disturbance = framework.momentumAccuracy ∧
        observable = framework.momentum ∧
          intervention = framework.gammaIntervention ∧
            state = framework.initialState ∧
              regime = framework.quantumRegime ∧
                framework.momentumAccuracyRepresentsUncontrolledRecoilAt
                  framework.momentumAccuracy framework.gammaIntervention
                    framework.electronSystem framework.quantumRegime
  operationalTradeoffCalculatedAt :=
    fun error disturbance bound procedure apparatus system state regime =>
      error = framework.positionAccuracy ∧
        disturbance = framework.momentumAccuracy ∧
          bound = framework.planckScale ∧
            procedure = framework.gammaProcedure ∧
              apparatus = framework.gammaApparatus ∧
                system = framework.electronSystem ∧
                  state = framework.initialState ∧
                    regime = framework.quantumRegime ∧
                      framework.operationalAccuracyProductOfOrderAt
                        framework.positionAccuracy framework.momentumAccuracy
                          framework.planckScale framework.gammaProcedure
                            framework.electronSystem framework.quantumRegime ∧
                        framework.CorrectedGammaMicroscopeMechanism
  operationalScopeRetainedAt :=
    fun procedure apparatus system regime =>
      procedure = framework.gammaProcedure ∧
        apparatus = framework.gammaApparatus ∧
          system = framework.electronSystem ∧
            regime = framework.quantumRegime ∧
              framework.equationOneQualitativeAt
                  framework.planckScale framework.quantumRegime ∧
                ¬framework.allQuantitativeQuantumLawsDerivedFromEquationOneAloneAt
                    framework.planckScale framework.quantumRegime ∧
                  ¬framework.microscopicArgumentAutomaticallyTransfersToMacroscopicAt
                    framework.electronSystem framework.macroscopicSystem
                      framework.microMacroRegime
  identifiedWithPreparedStateDispersionAt :=
    fun error disturbance state regime =>
      error = framework.positionAccuracy ∧
        disturbance = framework.momentumAccuracy ∧
          state = framework.initialState ∧
            regime = framework.quantumRegime ∧
              framework.operationalAccuracyIdentifiedWithPreparedStateDispersionAt
                framework.positionAccuracy framework.momentumAccuracy
                  framework.initialState framework.quantumRegime

def sharedOperationalErrorDisturbanceModel
    (framework : HeisenbergFramework T) :
    OperationalErrorDisturbanceModel
      T.Description T.System T.State T.Preparation T.Intervention T.Procedure
        T.Apparatus T.Quantity T.Record T.Accuracy T.Accuracy T.Scale
          T.Regime :=
  framework.toOperationalErrorDisturbanceContext.selectedModel

theorem operational_error_disturbance_model_retains_paper_semantics
    (framework : HeisenbergFramework T) :
    framework.toOperationalErrorDisturbanceContext
      |>.SelectedOperationalErrorDisturbanceSemanticsAt
        framework.sharedOperationalErrorDisturbanceModel :=
  rfl

/--
For Heisenberg's selected gamma-microscope run, the state prepared for the
electron is exactly the state supplied to the microscope interaction.  This
identity is easy to miss because the paper does not introduce a separate
probe input state.
-/
theorem gamma_preparation_supplies_microscope_input
    (framework : HeisenbergFramework T)
    (setup : framework.GammaMicroscopeSetup) :
    framework.toOperationalErrorDisturbanceContext
      |>.preparationSuppliesInteractionInputAt
        framework.selectedPreparation framework.electronSystem
          framework.initialState framework.initialState
            framework.quantumRegime := by
  rcases setup with
    ⟨_valid, ⟨prepared, _performed, _indication, _changed⟩,
      _meaning, _scattering, _resolution, _momentumChange,
      _meaningNecessity, _meaningGrounding⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, prepared⟩

def toOperationalErrorDisturbanceInterpretation
    (framework : HeisenbergFramework T) :
    OperationalErrorDisturbanceInterpretation
      HeisenbergTheory HeisenbergWorld T.Description T.System T.State
        T.Preparation T.Intervention T.Procedure T.Apparatus T.Quantity
          T.Record T.Accuracy T.Accuracy T.Scale T.Regime where
  theoryUsesOperationalErrorDisturbanceModel := fun theory model =>
    framework.theoryUsesSharedOperationalErrorDisturbanceModelAt theory model
  operationalErrorDisturbanceModelRepresentsWorld := fun model world =>
    framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
      model world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
      theory model claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
      world model claim

/--
The exact paper-local inputs that constitute Heisenberg's source derivation.
The proposition retains the corrected optical mechanism, the independently
calculated Gaussian relation, their non-identification, and the addendum's
scope limits; it contains no shared established-result wrapper.
-/
def HeisenbergOperationalTradeoffDerivationObtains
    (framework : HeisenbergFramework T) :
    HeisenbergOperationalTradeoffDerivation -> Prop
  | .gammaMicroscopeCorrectedRecoilSelectedGaussianRoleAndQualifiedScope =>
      framework.GammaMicroscopeSetup ∧
        framework.CorrectedGammaMicroscopeMechanism ∧
          framework.GammaMicroscopeCalculation ∧
            framework.SelectedGaussianSetup ∧
              framework.SelectedGaussianTransformCalculation ∧
                framework.OperationalGaussianRoleAssessment ∧
                  framework.ScopeAndAddendumSetup ∧
                    framework.ScopeAndAddendumAssessment

theorem microscope_and_scope_make_shared_operational_route_applicable
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (qualified : framework.EstablishedQualifiedScopeAndAddendum)
    (distinction : framework.EstablishedOperationalGaussianRoleDistinction) :
    framework.toOperationalErrorDisturbanceContext
      |>.OperationalErrorDisturbanceRouteApplicableAt
        framework.sharedOperationalErrorDisturbanceModel := by
  have inputBridge :=
    framework.gamma_preparation_supplies_microscope_input operational.1
  rcases operational with
    ⟨microscopeSetup, correctedMechanism, microscopeCalculation, disturbed,
      errorRepresentation, disturbanceRepresentation, product⟩
  rcases microscopeSetup with
    ⟨valid, run, meaning, scattering, resolution, momentumChange,
      _meaningNecessity, _meaningGrounding⟩
  rcases run with ⟨prepared, performed, indication, changed⟩
  rcases qualified with
    ⟨_qualifiedOperational, scopeSetup, scopeAssessment, notAllLaws, matrixSimplicity,
      notLiteralOntology, freeElectronScope, boundElectronCare,
      noAutomaticTransfer, fluorescenceCorrection⟩
  rcases distinction with
    ⟨distinctionOperational, distinctionGaussian, roleAssessment,
      notStateDispersion⟩
  apply framework.toOperationalErrorDisturbanceContext
    |>.setup_calculation_and_scope_make_route_applicable
  · exact framework.operational_error_disturbance_model_retains_paper_semantics
  · exact
      ⟨valid, prepared, inputBridge, performed,
        ⟨rfl, rfl, rfl, meaning⟩,
        ⟨rfl, rfl, rfl, momentumChange⟩⟩
  · intro _
    exact
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, errorRepresentation⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, disturbanceRepresentation⟩⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, product,
          correctedMechanism⟩⟩
  · intro _
    refine
      ⟨⟨rfl, rfl, rfl, rfl, scopeSetup.1, notAllLaws,
          noAutomaticTransfer⟩, ?_⟩
    intro identified
    exact notStateDispersion identified.2.2.2.2

/--
Heisenberg's source-ordered microscope, Gaussian, and addendum inputs make the
shared route applicable without accepting a shared established or nonvacuous
endpoint.
-/
theorem microscope_source_inputs_make_shared_operational_route_applicable
    (framework : HeisenbergFramework T)
    (microscopeSetup : framework.GammaMicroscopeSetup)
    (correctedMechanism : framework.CorrectedGammaMicroscopeMechanism)
    (microscopeCalculation : framework.GammaMicroscopeCalculation)
    (gaussianSetup : framework.SelectedGaussianSetup)
    (gaussianCalculation : framework.SelectedGaussianTransformCalculation)
    (roleAssessment : framework.OperationalGaussianRoleAssessment)
    (scopeSetup : framework.ScopeAndAddendumSetup)
    (scopeAssessment : framework.ScopeAndAddendumAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.OperationalErrorDisturbanceRouteApplicableAt
        framework.sharedOperationalErrorDisturbanceModel := by
  have operational :=
    framework.microscope_accuracy_and_recoil_establish_operational_uncertainty
      microscopeSetup correctedMechanism microscopeCalculation
  have gaussian :=
    framework.jordan_transform_establishes_selected_gaussian_relation
      gaussianSetup gaussianCalculation
  have distinction :=
    framework.operational_and_gaussian_routes_establish_role_distinction
      operational gaussian roleAssessment
  have qualified :=
    framework.addendum_corrects_mechanism_and_limits_scope
      operational scopeSetup scopeAssessment
  exact
    framework.microscope_and_scope_make_shared_operational_route_applicable
      operational qualified distinction

/--
The corrected gamma-microscope setup, apparatus-level accuracy/recoil
calculation, and qualified non-dispersion scope directly realize the shared
structural explanation.

Primary-source anchors: journal pp. 174-175 and 196-198, including the p. 198
correction; the distinct Gaussian calculation is on p. 180.
-/
theorem microscope_route_realizes_structural_operational_tradeoff_explanation
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (qualified : framework.EstablishedQualifiedScopeAndAddendum)
    (distinction : framework.EstablishedOperationalGaussianRoleDistinction) :
    framework.toOperationalErrorDisturbanceContext
      |>.RouteStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_realizes_structural_operational_tradeoff_explanation
      (framework.microscope_and_scope_make_shared_operational_route_applicable
        operational qualified distinction)

/--
The raw source stages realize the ordinary structural explanation without
using any packaged Heisenberg result as a theorem premise.
-/
theorem microscope_source_inputs_realize_structural_operational_tradeoff_explanation
    (framework : HeisenbergFramework T)
    (microscopeSetup : framework.GammaMicroscopeSetup)
    (correctedMechanism : framework.CorrectedGammaMicroscopeMechanism)
    (microscopeCalculation : framework.GammaMicroscopeCalculation)
    (gaussianSetup : framework.SelectedGaussianSetup)
    (gaussianCalculation : framework.SelectedGaussianTransformCalculation)
    (roleAssessment : framework.OperationalGaussianRoleAssessment)
    (scopeSetup : framework.ScopeAndAddendumSetup)
    (scopeAssessment : framework.ScopeAndAddendumAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.RouteStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_realizes_structural_operational_tradeoff_explanation
      (framework.microscope_source_inputs_make_shared_operational_route_applicable
        microscopeSetup correctedMechanism microscopeCalculation gaussianSetup
          gaussianCalculation roleAssessment scopeSetup scopeAssessment)

/--
Heisenberg's corrected optical-recoil and selected-Gaussian route realizes a
source-sensitive explanation without identifying it with Ozawa's later
system-probe operator derivation.

Primary-source anchors: journal pp. 174-175 for the microscope calculation,
p. 180 for the separate Gaussian transform, and pp. 196-198 for the final
scope and corrected recoil mechanism.
-/
theorem
    microscope_source_inputs_realize_source_structural_operational_tradeoff_explanation
    (framework : HeisenbergFramework T)
    (microscopeSetup : framework.GammaMicroscopeSetup)
    (correctedMechanism : framework.CorrectedGammaMicroscopeMechanism)
    (microscopeCalculation : framework.GammaMicroscopeCalculation)
    (gaussianSetup : framework.SelectedGaussianSetup)
    (gaussianCalculation : framework.SelectedGaussianTransformCalculation)
    (roleAssessment : framework.OperationalGaussianRoleAssessment)
    (scopeSetup : framework.ScopeAndAddendumSetup)
    (scopeAssessment : framework.ScopeAndAddendumAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.SourceStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel
          .gammaMicroscopeCorrectedRecoilSelectedGaussianRoleAndQualifiedScope
            framework.HeisenbergOperationalTradeoffDerivationObtains := by
  have route :=
    framework.microscope_source_inputs_make_shared_operational_route_applicable
      microscopeSetup correctedMechanism microscopeCalculation gaussianSetup
        gaussianCalculation roleAssessment scopeSetup scopeAssessment
  exact
    framework.toOperationalErrorDisturbanceContext
      |>.source_derivation_and_applicable_route_realize_structural_operational_tradeoff_explanation
        .gammaMicroscopeCorrectedRecoilSelectedGaussianRoleAndQualifiedScope
          framework.HeisenbergOperationalTradeoffDerivationObtains
            ⟨microscopeSetup, correctedMechanism, microscopeCalculation,
              gaussianSetup, gaussianCalculation, roleAssessment, scopeSetup,
              scopeAssessment⟩ route

theorem microscope_realizes_shared_operational_error_disturbance
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (qualified : framework.EstablishedQualifiedScopeAndAddendum)
    (distinction : framework.EstablishedOperationalGaussianRoleDistinction) :
    framework.toOperationalErrorDisturbanceContext
      |>.EstablishedOperationalErrorDisturbanceAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_establishes_operational_error_disturbance
      (framework.microscope_and_scope_make_shared_operational_route_applicable
        operational qualified distinction)

/--
Heisenberg's journal pp. 174-175 fix the microscope preparation,
position-resolution readout, recoil disturbance, and equation-(1) tradeoff.
The distinct Gaussian calculation on p. 180 and the qualified addendum on
pp. 196-198 keep that apparatus claim separate from prepared-state
dispersion.  These paper routes therefore realize every physical relation in
the shared apparatus-level proposition.
-/
theorem microscope_realizes_nonvacuous_shared_operational_route
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (qualified : framework.EstablishedQualifiedScopeAndAddendum)
    (distinction : framework.EstablishedOperationalGaussianRoleDistinction) :
    framework.sharedOperationalErrorDisturbanceModel
      |>.NonvacuousOperationalErrorDisturbanceAt :=
  framework.toOperationalErrorDisturbanceContext
    |>.established_result_exhibits_nonvacuous_operational_route
      (framework.microscope_realizes_shared_operational_error_disturbance
        operational qualified distinction)

theorem operational_model_inputs_establish_theory_model_grounding
    (framework : HeisenbergFramework T)
    (setup : framework.GammaMicroscopeSetup)
    (theoryUse :
      framework.theoryUsesSharedOperationalErrorDisturbanceModelAt
        .operationalQuantumKinematics
          framework.sharedOperationalErrorDisturbanceModel)
    (worldRepresentation :
      framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
        framework.sharedOperationalErrorDisturbanceModel
          .gammaMicroscopeElectron)
    (theoryTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
            .operationalQuantumKinematics
              framework.sharedOperationalErrorDisturbanceModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
            .gammaMicroscopeElectron
              framework.sharedOperationalErrorDisturbanceModel claim) :
    framework.toOperationalErrorDisturbanceContext
      |>.TheoryModelGroundingAt
        framework.toOperationalErrorDisturbanceInterpretation
          .operationalQuantumKinematics .gammaMicroscopeElectron
            framework.sharedOperationalErrorDisturbanceModel := by
  have inputBridge :=
    framework.gamma_preparation_supplies_microscope_input setup
  rcases setup with
    ⟨valid, run, meaning, _scattering, _resolution, momentumChange,
      _meaningNecessity, _meaningGrounding⟩
  rcases run with ⟨prepared, performed, _indication, _changed⟩
  apply framework.toOperationalErrorDisturbanceContext
    |>.theory_model_inputs_establish_grounding
      framework.toOperationalErrorDisturbanceInterpretation
  · exact framework.operational_error_disturbance_model_retains_paper_semantics
  · exact
      ⟨valid, prepared, inputBridge, performed,
        ⟨rfl, rfl, rfl, meaning⟩,
        ⟨rfl, rfl, rfl, momentumChange⟩⟩
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem paper_routes_establish_grounded_operational_error_disturbance
    (framework : HeisenbergFramework T)
    (operational : framework.EstablishedOperationalUncertainty)
    (qualified : framework.EstablishedQualifiedScopeAndAddendum)
    (distinction : framework.EstablishedOperationalGaussianRoleDistinction)
    (theoryUse :
      framework.theoryUsesSharedOperationalErrorDisturbanceModelAt
        .operationalQuantumKinematics
          framework.sharedOperationalErrorDisturbanceModel)
    (worldRepresentation :
      framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
        framework.sharedOperationalErrorDisturbanceModel
          .gammaMicroscopeElectron)
    (theoryTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
            .operationalQuantumKinematics
              framework.sharedOperationalErrorDisturbanceModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
            .gammaMicroscopeElectron
              framework.sharedOperationalErrorDisturbanceModel claim) :
    framework.toOperationalErrorDisturbanceContext
      |>.TheoryModelGroundedOperationalErrorDisturbanceAt
        framework.toOperationalErrorDisturbanceInterpretation
          .operationalQuantumKinematics .gammaMicroscopeElectron
            framework.sharedOperationalErrorDisturbanceModel := by
  apply framework.toOperationalErrorDisturbanceContext
    |>.established_result_and_grounding_establish_grounded_result
      framework.toOperationalErrorDisturbanceInterpretation
  · exact framework.microscope_realizes_shared_operational_error_disturbance
      operational qualified distinction
  · exact framework.operational_model_inputs_establish_theory_model_grounding
      operational.1 theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_operational_route_transfers_every_shared_claim
    (framework : HeisenbergFramework T)
    (grounded :
      framework.toOperationalErrorDisturbanceContext
        |>.TheoryModelGroundedOperationalErrorDisturbanceAt
          framework.toOperationalErrorDisturbanceInterpretation
            .operationalQuantumKinematics .gammaMicroscopeElectron
              framework.sharedOperationalErrorDisturbanceModel) :
    ∀ claim,
      (framework.toOperationalErrorDisturbanceContext
        |>.toTheoryModelContext
          framework.toOperationalErrorDisturbanceInterpretation).theoryEntails
            (OperationalErrorDisturbanceContext.measurementTheoryAt
              HeisenbergTheory.operationalQuantumKinematics
                framework.sharedOperationalErrorDisturbanceModel)
            claim () ∧
        (framework.toOperationalErrorDisturbanceContext
          |>.toTheoryModelContext
            framework.toOperationalErrorDisturbanceInterpretation).trueIn
              (OperationalErrorDisturbanceContext.measurementWorldAt
                HeisenbergWorld.gammaMicroscopeElectron
                  framework.sharedOperationalErrorDisturbanceModel)
              claim () :=
  framework.toOperationalErrorDisturbanceContext
    |>.grounded_result_transfers_all_claims_to_theory_and_world
      framework.toOperationalErrorDisturbanceInterpretation grounded

namespace Countermodels

structure MicroscopeMechanismReadout where
  illuminationWavelengthValue : Real
  recoilMagnitudeValue : Real
  beamDivergenceValue : Real
  recoilDirectionUncertaintyValue : Real

def MicroscopeMechanismReadout.DiscontinuousRecoilPresent
    (readout : MicroscopeMechanismReadout) : Prop :=
  0 < readout.illuminationWavelengthValue ∧
    0 < readout.recoilMagnitudeValue

def MicroscopeMechanismReadout.CorrectedBeamDirectionMechanismPresent
    (readout : MicroscopeMechanismReadout) : Prop :=
  0 < readout.beamDivergenceValue ∧
    0 < readout.recoilDirectionUncertaintyValue

def discontinuityWithoutBeamCorrection : MicroscopeMechanismReadout where
  illuminationWavelengthValue := 1
  recoilMagnitudeValue := 1
  beamDivergenceValue := 0
  recoilDirectionUncertaintyValue := 0

/--
A discontinuous recoil event does not by itself provide the final
wave-and-beam-divergence mechanism retained by the proof-stage addendum.
-/
theorem discontinuous_recoil_alone_does_not_supply_corrected_microscope_mechanism :
    discontinuityWithoutBeamCorrection.DiscontinuousRecoilPresent ∧
      ¬discontinuityWithoutBeamCorrection.CorrectedBeamDirectionMechanismPresent := by
  norm_num [MicroscopeMechanismReadout.DiscontinuousRecoilPresent,
    MicroscopeMechanismReadout.CorrectedBeamDirectionMechanismPresent,
    discontinuityWithoutBeamCorrection]

structure DisturbanceAccuracyReadout where
  positionAccuracyValue : Real
  momentumDisturbanceValue : Real
  planckScaleValue : Real

def DisturbanceAccuracyReadout.DisturbancePresent
    (readout : DisturbanceAccuracyReadout) : Prop :=
  0 < readout.momentumDisturbanceValue

def DisturbanceAccuracyReadout.AccuracyProductOfOrderPlanck
    (readout : DisturbanceAccuracyReadout) : Prop :=
  0 < readout.positionAccuracyValue ∧
    0 < readout.planckScaleValue ∧
      readout.momentumDisturbanceValue * readout.positionAccuracyValue ≤
          2 * readout.planckScaleValue ∧
        readout.planckScaleValue ≤
          2 * (readout.momentumDisturbanceValue *
            readout.positionAccuracyValue)

def disturbanceWithoutAccuracyProduct : DisturbanceAccuracyReadout where
  positionAccuracyValue := 1
  momentumDisturbanceValue := 1
  planckScaleValue := 10

/-- A state change by itself contains no numerical accuracy estimate. -/
theorem disturbance_alone_does_not_imply_accuracy_product :
    disturbanceWithoutAccuracyProduct.DisturbancePresent ∧
      ¬disturbanceWithoutAccuracyProduct.AccuracyProductOfOrderPlanck := by
  norm_num [DisturbanceAccuracyReadout.DisturbancePresent,
    DisturbanceAccuracyReadout.AccuracyProductOfOrderPlanck,
    disturbanceWithoutAccuracyProduct]

/--
A positive q1, positive p1, and positive h do not by themselves establish
the paper's qualitative comparison. This finite test interpretation uses a
factor-two order window and separates magnitude data from the extra relation
asserted by equation (1).
-/
def testSameOrderWithinFactorTwo (first second : Real) : Prop :=
  0 < first ∧
    0 < second ∧
      first ≤ 2 * second ∧
        second ≤ 2 * first

theorem positive_magnitudes_do_not_supply_selected_order_relation :
    0 < (1 : Real) ∧
      0 < (1 : Real) ∧
        0 < (10 : Real) ∧
          ¬testSameOrderWithinFactorTwo ((1 : Real) * 1) 10 := by
  norm_num [testSameOrderWithinFactorTwo]

/--
The microscope tradeoff and the selected packet transform are independent
inputs. Their later comparison needs both rather than deriving either from
the other.
-/
structure MeasurementPacketRouteReadout where
  operationalPositionAccuracyValue : Real
  operationalMomentumDisturbanceValue : Real
  operationalPlanckScaleValue : Real
  gaussianPositionAccuracyValue : Real
  gaussianMomentumAccuracyValue : Real
  gaussianPlanckScaleValue : Real

def MeasurementPacketRouteReadout.OperationalResultAvailable
    (readout : MeasurementPacketRouteReadout) : Prop :=
  testSameOrderWithinFactorTwo
    (readout.operationalMomentumDisturbanceValue *
      readout.operationalPositionAccuracyValue)
    readout.operationalPlanckScaleValue

def MeasurementPacketRouteReadout.SelectedGaussianResultAvailable
    (readout : MeasurementPacketRouteReadout) : Prop :=
  0 < readout.gaussianPositionAccuracyValue ∧
    0 < readout.gaussianMomentumAccuracyValue ∧
      0 < readout.gaussianPlanckScaleValue ∧
        readout.gaussianMomentumAccuracyValue *
            readout.gaussianPositionAccuracyValue =
          readout.gaussianPlanckScaleValue / (2 * Real.pi)

noncomputable def microscopeWithoutSelectedGaussian :
    MeasurementPacketRouteReadout where
  operationalPositionAccuracyValue := 1
  operationalMomentumDisturbanceValue := 1
  operationalPlanckScaleValue := 1
  gaussianPositionAccuracyValue := 1
  gaussianMomentumAccuracyValue := 2
  gaussianPlanckScaleValue := 2 * Real.pi

noncomputable def selectedGaussianWithoutMicroscope :
    MeasurementPacketRouteReadout where
  operationalPositionAccuracyValue := 1
  operationalMomentumDisturbanceValue := 1
  operationalPlanckScaleValue := 10
  gaussianPositionAccuracyValue := 1
  gaussianMomentumAccuracyValue := 1
  gaussianPlanckScaleValue := 2 * Real.pi

theorem microscope_and_selected_gaussian_results_are_logically_independent :
    (microscopeWithoutSelectedGaussian.OperationalResultAvailable ∧
      ¬microscopeWithoutSelectedGaussian.SelectedGaussianResultAvailable) ∧
      (selectedGaussianWithoutMicroscope.SelectedGaussianResultAvailable ∧
        ¬selectedGaussianWithoutMicroscope.OperationalResultAvailable) := by
  have piNonzero : (Real.pi : Real) ≠ 0 := ne_of_gt Real.pi_pos
  norm_num [MeasurementPacketRouteReadout.OperationalResultAvailable,
    MeasurementPacketRouteReadout.SelectedGaussianResultAvailable,
    testSameOrderWithinFactorTwo, microscopeWithoutSelectedGaussian,
    selectedGaussianWithoutMicroscope, Real.pi_pos, piNonzero]

/--
A finite readout of equation (6)'s selected accuracy product. Keeping the
three positive magnitudes visible makes the label-versus-formula boundary
about the printed physics rather than about a bare truth-status field.
-/
structure ReducedEquationSixAccuracyReadout where
  positionAccuracy : Real
  momentumAccuracy : Real
  planckScale : Real

def hasNamedSelectedGaussianRelation
    (readout : ReducedEquationSixAccuracyReadout) : Prop :=
  0 < readout.positionAccuracy ∧
    0 < readout.momentumAccuracy ∧
      0 < readout.planckScale

def retainsEquationSixAccuracyProduct
    (readout : ReducedEquationSixAccuracyReadout) : Prop :=
  readout.momentumAccuracy * readout.positionAccuracy =
    readout.planckScale / (2 * Real.pi)

noncomputable def wrongNamedSelectedGaussianRelation :
    ReducedEquationSixAccuracyReadout where
  positionAccuracy := 1
  momentumAccuracy := 2
  planckScale := 2 * Real.pi

/--
Naming the selected Gaussian relation does not retain equation (6)'s printed
value-level product. The source route must project the literal formula
package from the established calculation.
-/
theorem named_selected_gaussian_relation_does_not_supply_equation_six_accuracy_product :
    hasNamedSelectedGaussianRelation wrongNamedSelectedGaussianRelation ∧
      0 < wrongNamedSelectedGaussianRelation.positionAccuracy ∧
        0 < wrongNamedSelectedGaussianRelation.momentumAccuracy ∧
          0 < wrongNamedSelectedGaussianRelation.planckScale ∧
            ¬retainsEquationSixAccuracyProduct
              wrongNamedSelectedGaussianRelation := by
  constructor
  · norm_num [hasNamedSelectedGaussianRelation,
      wrongNamedSelectedGaussianRelation, Real.pi_pos]
  constructor
  · norm_num [wrongNamedSelectedGaussianRelation]
  constructor
  · norm_num [wrongNamedSelectedGaussianRelation]
  constructor
  · exact mul_pos (by norm_num) Real.pi_pos
  · intro product
    have pi_ne_zero : (Real.pi : Real) ≠ 0 := ne_of_gt Real.pi_pos
    norm_num [retainsEquationSixAccuracyProduct,
      wrongNamedSelectedGaussianRelation, pi_ne_zero] at product

inductive TestPacketState where
  | selectedGaussian
  | otherState
deriving DecidableEq

structure GaussianStateFamilyReadout where
  positionAccuracyAt : TestPacketState → Real
  momentumAccuracyAt : TestPacketState → Real
  planckScaleValue : Real

def GaussianStateFamilyReadout.EquationSixAt
    (readout : GaussianStateFamilyReadout) (state : TestPacketState) : Prop :=
  0 < readout.positionAccuracyAt state ∧
    0 < readout.momentumAccuracyAt state ∧
      0 < readout.planckScaleValue ∧
        readout.momentumAccuracyAt state * readout.positionAccuracyAt state =
          readout.planckScaleValue / (2 * Real.pi)

noncomputable def selectedGaussianNotUniversal : GaussianStateFamilyReadout where
  positionAccuracyAt := fun _ => 1
  momentumAccuracyAt
    | .selectedGaussian => 1
    | .otherState => 2
  planckScaleValue := 2 * Real.pi

/-- Equality for one selected packet does not quantify over all states. -/
theorem selected_gaussian_equality_does_not_imply_universal_state_theorem :
    selectedGaussianNotUniversal.EquationSixAt .selectedGaussian ∧
      ¬∀ state, selectedGaussianNotUniversal.EquationSixAt state := by
  have piNonzero : (Real.pi : Real) ≠ 0 := ne_of_gt Real.pi_pos
  constructor
  · norm_num [GaussianStateFamilyReadout.EquationSixAt,
      selectedGaussianNotUniversal, Real.pi_pos, piNonzero]
  · intro allStates
    have other := allStates .otherState
    norm_num [GaussianStateFamilyReadout.EquationSixAt,
      selectedGaussianNotUniversal, piNonzero] at other

structure ConservationKnowledgeReadout where
  initialEnergyValue : Real
  finalEnergyValue : Real
  initialMomentumValue : Real
  finalMomentumValue : Real
  presentPositionSpreadValue : Real

def ConservationKnowledgeReadout.ExactConservation
    (readout : ConservationKnowledgeReadout) : Prop :=
  readout.initialEnergyValue = readout.finalEnergyValue ∧
    readout.initialMomentumValue = readout.finalMomentumValue

def ConservationKnowledgeReadout.CompletePresentKnowledge
    (readout : ConservationKnowledgeReadout) : Prop :=
  readout.presentPositionSpreadValue = 0

def conservedButPositionUnknown : ConservationKnowledgeReadout where
  initialEnergyValue := 1
  finalEnergyValue := 1
  initialMomentumValue := 1
  finalMomentumValue := 1
  presentPositionSpreadValue := 1

/-- Conservation laws do not manufacture complete present-state knowledge. -/
theorem exact_conservation_does_not_supply_complete_present_knowledge :
    conservedButPositionUnknown.ExactConservation ∧
      ¬conservedButPositionUnknown.CompletePresentKnowledge := by
  norm_num [ConservationKnowledgeReadout.ExactConservation,
    ConservationKnowledgeReadout.CompletePresentKnowledge,
    conservedButPositionUnknown]

structure StatisticalPredictionReadout where
  predictedProbabilityValue : Real
  observedFrequencyValue : Real
  admissibleOnticAccountCount : Nat

def StatisticalPredictionReadout.StatisticalPrediction
    (readout : StatisticalPredictionReadout) : Prop :=
  0 ≤ readout.predictedProbabilityValue ∧
    readout.predictedProbabilityValue ≤ 1 ∧
      readout.observedFrequencyValue = readout.predictedProbabilityValue

def StatisticalPredictionReadout.ObjectiveChanceEstablished
    (readout : StatisticalPredictionReadout) : Prop :=
  readout.admissibleOnticAccountCount = 1

noncomputable def statisticsWithoutUniqueOnticAccount :
    StatisticalPredictionReadout where
  predictedProbabilityValue := 1 / 2
  observedFrequencyValue := 1 / 2
  admissibleOnticAccountCount := 2

/--
A probability prediction is compatible with leaving the ontological status
of chance open.
-/
theorem statistical_prediction_does_not_establish_objective_chance :
    statisticsWithoutUniqueOnticAccount.StatisticalPrediction ∧
      ¬statisticsWithoutUniqueOnticAccount.ObjectiveChanceEstablished := by
  norm_num [StatisticalPredictionReadout.StatisticalPrediction,
    StatisticalPredictionReadout.ObjectiveChanceEstablished,
    statisticsWithoutUniqueOnticAccount]

structure ScaleTransferReadout where
  microscopicScaleValue : Real
  macroscopicScaleValue : Real
  microscopicDerivationResidualValue : Real
  macroscopicTransferResidualValue : Real

def ScaleTransferReadout.MicroscopicArgumentEstablished
    (readout : ScaleTransferReadout) : Prop :=
  0 < readout.microscopicScaleValue ∧
    readout.microscopicScaleValue < readout.macroscopicScaleValue ∧
      readout.microscopicDerivationResidualValue = 0

def ScaleTransferReadout.AutomaticMacroscopicTransfer
    (readout : ScaleTransferReadout) : Prop :=
  readout.macroscopicTransferResidualValue = 0

def microscopicArgumentWithoutScaleTransfer : ScaleTransferReadout where
  microscopicScaleValue := 1
  macroscopicScaleValue := 10
  microscopicDerivationResidualValue := 0
  macroscopicTransferResidualValue := 1

/-- A microscopic route does not automatically establish a macroscopic one. -/
theorem microscopic_argument_does_not_automatically_transfer_to_macroscopic :
    microscopicArgumentWithoutScaleTransfer.MicroscopicArgumentEstablished ∧
      ¬microscopicArgumentWithoutScaleTransfer.AutomaticMacroscopicTransfer := by
  norm_num [ScaleTransferReadout.MicroscopicArgumentEstablished,
    ScaleTransferReadout.AutomaticMacroscopicTransfer,
    microscopicArgumentWithoutScaleTransfer]

structure StationaryEnsembleReadout where
  firstOutcomeWeightValue : Real
  secondOutcomeWeightValue : Real
  orbitDisturbanceValue : Real

def StationaryEnsembleReadout.EnsembleDistribution
    (readout : StationaryEnsembleReadout) : Prop :=
  0 ≤ readout.firstOutcomeWeightValue ∧
    0 ≤ readout.secondOutcomeWeightValue ∧
      readout.firstOutcomeWeightValue + readout.secondOutcomeWeightValue = 1

def StationaryEnsembleReadout.UndisturbedStationaryOrbit
    (readout : StationaryEnsembleReadout) : Prop :=
  readout.orbitDisturbanceValue = 0

noncomputable def ensembleWithoutOrbit : StationaryEnsembleReadout where
  firstOutcomeWeightValue := 1 / 2
  secondOutcomeWeightValue := 1 / 2
  orbitDisturbanceValue := 1

theorem ensemble_distribution_does_not_supply_undisturbed_stationary_orbit :
    ensembleWithoutOrbit.EnsembleDistribution ∧
      ¬ensembleWithoutOrbit.UndisturbedStationaryOrbit := by
  norm_num [StationaryEnsembleReadout.EnsembleDistribution,
    StationaryEnsembleReadout.UndisturbedStationaryOrbit,
    ensembleWithoutOrbit]

structure QuantityAccuracyReadout where
  firstQuantityErrorValue : Real
  secondQuantityErrorValue : Real

def QuantityAccuracyReadout.OneExactQuantity
    (readout : QuantityAccuracyReadout) : Prop :=
  readout.firstQuantityErrorValue = 0

def QuantityAccuracyReadout.AllQuantitiesExact
    (readout : QuantityAccuracyReadout) : Prop :=
  readout.firstQuantityErrorValue = 0 ∧
    readout.secondQuantityErrorValue = 0

def oneQuantityExact : QuantityAccuracyReadout where
  firstQuantityErrorValue := 0
  secondQuantityErrorValue := 1

theorem one_exact_quantity_does_not_make_every_quantity_exact :
    oneQuantityExact.OneExactQuantity ∧
      ¬oneQuantityExact.AllQuantitiesExact := by
  norm_num [QuantityAccuracyReadout.OneExactQuantity,
    QuantityAccuracyReadout.AllQuantitiesExact, oneQuantityExact]

structure TransitionCompositionReadout where
  firstPathAmplitudeValue : Real
  secondPathAmplitudeValue : Real
  coherentProbabilityValue : Real
  incoherentProbabilityValue : Real
  phaseAveragingResidualValue : Real

def TransitionCompositionReadout.CoherentComposition
    (readout : TransitionCompositionReadout) : Prop :=
  readout.coherentProbabilityValue =
    (readout.firstPathAmplitudeValue + readout.secondPathAmplitudeValue) ^ 2

def TransitionCompositionReadout.IntermediateMeasurementPhaseLoss
    (readout : TransitionCompositionReadout) : Prop :=
  readout.phaseAveragingResidualValue = 0 ∧
    readout.incoherentProbabilityValue =
      readout.firstPathAmplitudeValue ^ 2 +
        readout.secondPathAmplitudeValue ^ 2

def coherentWithoutIntermediateMeasurement : TransitionCompositionReadout where
  firstPathAmplitudeValue := 1
  secondPathAmplitudeValue := 1
  coherentProbabilityValue := 4
  incoherentProbabilityValue := 4
  phaseAveragingResidualValue := 1

theorem coherent_composition_does_not_supply_intermediate_measurement_phase_loss :
    coherentWithoutIntermediateMeasurement.CoherentComposition ∧
      ¬coherentWithoutIntermediateMeasurement.IntermediateMeasurementPhaseLoss := by
  norm_num [TransitionCompositionReadout.CoherentComposition,
    TransitionCompositionReadout.IntermediateMeasurementPhaseLoss,
    coherentWithoutIntermediateMeasurement]

structure HighExcitationPacketReadout where
  excitationLevelValue : Nat
  highExcitationThresholdValue : Nat
  spectralAnharmonicityValue : Real
  packetSpreadingValue : Real

def HighExcitationPacketReadout.HighExcitation
    (readout : HighExcitationPacketReadout) : Prop :=
  0 < readout.highExcitationThresholdValue ∧
    readout.highExcitationThresholdValue ≤ readout.excitationLevelValue

def HighExcitationPacketReadout.DirectClassicalOrbit
    (readout : HighExcitationPacketReadout) : Prop :=
  readout.spectralAnharmonicityValue = 0 ∧
    readout.packetSpreadingValue = 0

def excitationWithoutClassicalOrbit : HighExcitationPacketReadout where
  excitationLevelValue := 100
  highExcitationThresholdValue := 10
  spectralAnharmonicityValue := 1
  packetSpreadingValue := 1

theorem high_excitation_does_not_supply_direct_classical_orbit :
    excitationWithoutClassicalOrbit.HighExcitation ∧
      ¬excitationWithoutClassicalOrbit.DirectClassicalOrbit := by
  norm_num [HighExcitationPacketReadout.HighExcitation,
    HighExcitationPacketReadout.DirectClassicalOrbit,
    excitationWithoutClassicalOrbit]

structure FreePacketReadout where
  classicalCentreResidualValue : Real
  initialWidthValue : Real
  finalWidthValue : Real

def FreePacketReadout.ClassicalPacketCentre
    (readout : FreePacketReadout) : Prop :=
  readout.classicalCentreResidualValue = 0 ∧
    0 < readout.initialWidthValue

def FreePacketReadout.NoPacketSpreading
    (readout : FreePacketReadout) : Prop :=
  readout.finalWidthValue ≤ readout.initialWidthValue

def classicalCentreWithSpreading : FreePacketReadout where
  classicalCentreResidualValue := 0
  initialWidthValue := 1
  finalWidthValue := 2

theorem classical_packet_centre_does_not_eliminate_packet_spreading :
    classicalCentreWithSpreading.ClassicalPacketCentre ∧
      ¬classicalCentreWithSpreading.NoPacketSpreading := by
  norm_num [FreePacketReadout.ClassicalPacketCentre,
    FreePacketReadout.NoPacketSpreading, classicalCentreWithSpreading]

structure GratingComparisonReadout where
  quantumReflectionProbabilityValue : Real
  classicalReflectionProbabilityValue : Real
  observedPathResidualValue : Real

def GratingComparisonReadout.MacroscopicDistributionDifference
    (readout : GratingComparisonReadout) : Prop :=
  0 ≤ readout.quantumReflectionProbabilityValue ∧
    readout.quantumReflectionProbabilityValue ≤ 1 ∧
      0 ≤ readout.classicalReflectionProbabilityValue ∧
        readout.classicalReflectionProbabilityValue ≤ 1 ∧
          readout.quantumReflectionProbabilityValue ≠
            readout.classicalReflectionProbabilityValue

def GratingComparisonReadout.SingleTrajectoryRefutation
    (readout : GratingComparisonReadout) : Prop :=
  readout.observedPathResidualValue ≠ 0

def ensembleDifferenceWithoutPathRefutation : GratingComparisonReadout where
  quantumReflectionProbabilityValue := 1
  classicalReflectionProbabilityValue := 0
  observedPathResidualValue := 0

theorem macroscopic_distribution_difference_does_not_refute_one_classical_path :
    ensembleDifferenceWithoutPathRefutation.MacroscopicDistributionDifference ∧
      ¬ensembleDifferenceWithoutPathRefutation.SingleTrajectoryRefutation := by
  norm_num [GratingComparisonReadout.MacroscopicDistributionDifference,
    GratingComparisonReadout.SingleTrajectoryRefutation,
    ensembleDifferenceWithoutPathRefutation]

structure TransitionTimeReadout where
  energyResolutionValue : Real
  timeResolutionValue : Real
  planckScaleValue : Real
  recordedTransitionCount : Nat

def TransitionTimeReadout.EnergyTimeResolution
    (readout : TransitionTimeReadout) : Prop :=
  0 < readout.energyResolutionValue ∧
    0 < readout.timeResolutionValue ∧
      0 < readout.planckScaleValue ∧
        readout.energyResolutionValue * readout.timeResolutionValue ≤
            2 * readout.planckScaleValue ∧
          readout.planckScaleValue ≤
            2 * (readout.energyResolutionValue * readout.timeResolutionValue)

def TransitionTimeReadout.ObservedTransitionTime
    (readout : TransitionTimeReadout) : Prop :=
  0 < readout.recordedTransitionCount

def resolutionWithoutObservedTime : TransitionTimeReadout where
  energyResolutionValue := 1
  timeResolutionValue := 1
  planckScaleValue := 1
  recordedTransitionCount := 0

theorem energy_time_resolution_does_not_supply_an_observed_transition_time :
    resolutionWithoutObservedTime.EnergyTimeResolution ∧
      ¬resolutionWithoutObservedTime.ObservedTransitionTime := by
  norm_num [TransitionTimeReadout.EnergyTimeResolution,
    TransitionTimeReadout.ObservedTransitionTime,
    resolutionWithoutObservedTime]

structure PhaseEnergyReadout where
  phaseSpreadValue : Real
  energySpreadValue : Real

def PhaseEnergyReadout.FixedPhase
    (readout : PhaseEnergyReadout) : Prop :=
  readout.phaseSpreadValue = 0

def PhaseEnergyReadout.DefiniteEnergy
    (readout : PhaseEnergyReadout) : Prop :=
  readout.energySpreadValue = 0

def fixedPhaseWithoutEnergy : PhaseEnergyReadout where
  phaseSpreadValue := 0
  energySpreadValue := 1

theorem fixed_phase_does_not_supply_definite_energy :
    fixedPhaseWithoutEnergy.FixedPhase ∧
      ¬fixedPhaseWithoutEnergy.DefiniteEnergy := by
  norm_num [PhaseEnergyReadout.FixedPhase, PhaseEnergyReadout.DefiniteEnergy,
    fixedPhaseWithoutEnergy]

structure EnergyMeasurementIntervalReadout where
  measurementIntervalValue : Real
  characteristicPeriodValue : Real

def EnergyMeasurementIntervalReadout.FiniteSubperiodMeasurement
    (readout : EnergyMeasurementIntervalReadout) : Prop :=
  0 < readout.measurementIntervalValue ∧
    readout.measurementIntervalValue < readout.characteristicPeriodValue

def EnergyMeasurementIntervalReadout.DiscreteEnergyMeaning
    (readout : EnergyMeasurementIntervalReadout) : Prop :=
  readout.characteristicPeriodValue ≤ readout.measurementIntervalValue

def finiteIntervalWithoutDiscreteMeaning :
    EnergyMeasurementIntervalReadout where
  measurementIntervalValue := 1
  characteristicPeriodValue := 2

theorem finite_measurement_interval_does_not_supply_discrete_energy_meaning :
    finiteIntervalWithoutDiscreteMeaning.FiniteSubperiodMeasurement ∧
      ¬finiteIntervalWithoutDiscreteMeaning.DiscreteEnergyMeaning := by
  norm_num [EnergyMeasurementIntervalReadout.FiniteSubperiodMeasurement,
    EnergyMeasurementIntervalReadout.DiscreteEnergyMeaning,
    finiteIntervalWithoutDiscreteMeaning]

structure RotorRackReadout where
  rackMassValue : Real
  rotorMassValue : Real
  couplingValue : Real
  interactionEnergyValue : Real

def RotorRackReadout.LightRack
    (readout : RotorRackReadout) : Prop :=
  0 < readout.rackMassValue ∧
    readout.rackMassValue < readout.rotorMassValue ∧
      readout.couplingValue ≠ 0

def RotorRackReadout.AbsentInteractionEnergy
    (readout : RotorRackReadout) : Prop :=
  readout.interactionEnergyValue = 0

def lightRackWithInteraction : RotorRackReadout where
  rackMassValue := 1
  rotorMassValue := 10
  couplingValue := 1
  interactionEnergyValue := 1

theorem light_rack_does_not_erase_rotor_rack_interaction_energy :
    lightRackWithInteraction.LightRack ∧
      ¬lightRackWithInteraction.AbsentInteractionEnergy := by
  norm_num [RotorRackReadout.LightRack,
    RotorRackReadout.AbsentInteractionEnergy, lightRackWithInteraction]

structure ResonanceQualificationReadout where
  resonanceCalculationResidualValue : Real
  proofStageCorrectionResidualValue : Real

def ResonanceQualificationReadout.ResonanceCalculation
    (readout : ResonanceQualificationReadout) : Prop :=
  readout.resonanceCalculationResidualValue = 0

def ResonanceQualificationReadout.FullyCorrectResonanceAccount
    (readout : ResonanceQualificationReadout) : Prop :=
  readout.proofStageCorrectionResidualValue = 0

def unqualifiedResonanceCalculation : ResonanceQualificationReadout where
  resonanceCalculationResidualValue := 0
  proofStageCorrectionResidualValue := 1

theorem resonance_calculation_does_not_override_proof_stage_correction :
    unqualifiedResonanceCalculation.ResonanceCalculation ∧
      ¬unqualifiedResonanceCalculation.FullyCorrectResonanceAccount := by
  norm_num [ResonanceQualificationReadout.ResonanceCalculation,
    ResonanceQualificationReadout.FullyCorrectResonanceAccount,
    unqualifiedResonanceCalculation]

end Countermodels

end HeisenbergFramework

end PhysicsLogic.Papers.Heisenberg1927
