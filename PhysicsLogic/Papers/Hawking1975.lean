import PhysicsLogic.Paradigm.ParticleContent
import PhysicsLogic.Paradigm.EntropyAndIrreversibility
import PhysicsLogic.Framework.BogoliubovParticleProduction
import PhysicsLogic.Framework.GeneralizedEntropyBalance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Hawking's Black-Hole Particle-Creation Paper

This module parses the logical organization of S. W. Hawking,
*Particle Creation by Black Holes* (`Communications in Mathematical
Physics` 43, 199-220, 1975).

Wave-equation solutions, geometric-optics propagation, Fourier transforms,
Bogoliubov coefficients, greybody factors, renormalized fluxes, and lifetime
estimates remain explicit proposition-valued inputs. Lean checks their
consequences while preserving Hawking's distinction between the mathematical
emission calculation, the heuristic pair picture, the quasi-stationary
approximation, and the speculative Planck-scale endpoint.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hawking1975

open PhysicsLogic.Paradigm.ParticleContent

universe u

inductive Statistics where
  | bose
  | fermi
deriving DecidableEq, Repr

inductive MassRegime where
  | massless
  | massive
deriving DecidableEq, Repr

inductive BlackHoleRegime where
  | schwarzschild
  | rotating
  | charged
  | rotatingCharged
deriving DecidableEq, Repr

inductive HawkingParticleDescription where
  | incoming
  | outgoing
deriving DecidableEq, Repr

/-- Hawking's typed source for the shared mode-mixing production inference. -/
inductive HawkingBogoliubovParticleProductionDerivation where
  | asymptoticModeExpansionVacuumAndBetaRowOccupation
deriving DecidableEq, Repr

/-- Hawking's typed source for the generalized-entropy balance route. -/
inductive HawkingGeneralizedEntropyBalanceDerivation where
  | steadyThermalEmissionTemperatureAreaEntropyCompensation
deriving DecidableEq, Repr

structure HawkingTypes where
  Spacetime : Type u
  Metric : Type u
  Field : Type u
  Mode : Type u
  RayTrace : Type u
  WavePacket : Type u
  State : Type u
  Operator : Type u
  MixingData : Type u
  Occupation : Type u
  BlackHole : Type u
  Horizon : Type u
  Surface : Type u
  Spectrum : Type u
  Flux : Type u
  Temperature : Type u
  Entropy : Type u
  Process : Type u
  Renormalization : Type u
  Species : Type u
  Endpoint : Type u

/--
Paper-local scalar readout for Hawking's backward ray trace on journal
pp. 208-209. The geometric-optics propagation and Fourier transform remain
imported calculations; this readout retains the exponential affine relation,
the logarithmic pre-escape phase, and the support cutoff at the last escaping
advanced time.
-/
structure HorizonRayTraceFormulaReadout (T : HawkingTypes) where
  rayTrace : T.RayTrace
  outgoingMode : T.Mode
  lateWavePacket : T.WavePacket
  blackHole : T.BlackHole
  horizon : T.Horizon
  selectedFrequencyValue : Real
  surfaceGravityValue : Real
  retardedTimeValue : Real
  affineParameterValue : Real
  affineScaleValue : Real
  lastEscapingAdvancedTimeValue : Real
  selectedAdvancedTimeValue : Real
  phaseScaleValue : Real
  logarithmicPhaseValue : Real
  tracedModeValueAt : Real -> Complex

namespace HorizonRayTraceFormulaReadout

variable {T : HawkingTypes}

/-- Positive frequency, surface gravity, and logarithm scales, with the
selected advanced time strictly before the last escaping ray. -/
def FormulaDomainAt
    (readout : HorizonRayTraceFormulaReadout T) : Prop :=
  0 < readout.selectedFrequencyValue /\
    0 < readout.surfaceGravityValue /\
      0 < readout.affineScaleValue /\
        0 < readout.phaseScaleValue /\
          readout.selectedAdvancedTimeValue <
            readout.lastEscapingAdvancedTimeValue

/--
Journal p. 208, equation (2.16):
`lambda = -C exp(-kappa u)`.
-/
def EquationTwoSixteenAffineRetardedFormulaAt
    (readout : HorizonRayTraceFormulaReadout T) : Prop :=
  readout.affineParameterValue =
    -readout.affineScaleValue *
      Real.exp
        (-readout.surfaceGravityValue * readout.retardedTimeValue)

/--
Journal p. 209, equation (2.17): before the last escape, the traced outgoing
mode has the logarithmic phase inherited from equation (2.16).
-/
def EquationTwoSeventeenLogarithmicPhaseFormulaAt
    (readout : HorizonRayTraceFormulaReadout T) : Prop :=
  readout.logarithmicPhaseValue =
    -(readout.selectedFrequencyValue / readout.surfaceGravityValue) *
      (Real.log
          (readout.lastEscapingAdvancedTimeValue -
            readout.selectedAdvancedTimeValue) -
        Real.log readout.phaseScaleValue -
          Real.log readout.affineScaleValue)

/--
Journal p. 209, equation (2.18): the traced component is zero after the last
escaping advanced time. The full complex pre-escape amplitude and Fourier
integral stay imported rather than being faked by scalar arithmetic.
-/
def EquationTwoEighteenSupportFormulaAt
    (readout : HorizonRayTraceFormulaReadout T) : Prop :=
  forall advancedTime,
    readout.lastEscapingAdvancedTimeValue < advancedTime ->
      readout.tracedModeValueAt advancedTime = 0

def SourceFormulaAt
    (readout : HorizonRayTraceFormulaReadout T) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwoSixteenAffineRetardedFormulaAt /\
      readout.EquationTwoSeventeenLogarithmicPhaseFormulaAt /\
        readout.EquationTwoEighteenSupportFormulaAt

theorem selected_log_argument_is_positive
    (readout : HorizonRayTraceFormulaReadout T)
    (domain : readout.FormulaDomainAt) :
    0 <
      readout.lastEscapingAdvancedTimeValue -
        readout.selectedAdvancedTimeValue := by
  linarith [domain.2.2.2.2]

theorem equation_two_sixteen_keeps_affine_parameter_negative
    (readout : HorizonRayTraceFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (formula : readout.EquationTwoSixteenAffineRetardedFormulaAt) :
    readout.affineParameterValue < 0 := by
  rw [formula]
  have exponentialPositive :
      0 <
        Real.exp
          (-readout.surfaceGravityValue * readout.retardedTimeValue) :=
    Real.exp_pos _
  nlinarith [domain.2.2.1]

theorem equation_two_eighteen_vanishes_after_last_escape
    (readout : HorizonRayTraceFormulaReadout T)
    (formula : readout.EquationTwoEighteenSupportFormulaAt)
    (advancedTime : Real)
    (afterEscape :
      readout.lastEscapingAdvancedTimeValue < advancedTime) :
    readout.tracedModeValueAt advancedTime = 0 :=
  formula advancedTime afterEscape

namespace Countermodels

def rayTraceFormulaTestTypes : HawkingTypes where
  Spacetime := Unit
  Metric := Unit
  Field := Unit
  Mode := Unit
  RayTrace := Unit
  WavePacket := Unit
  State := Unit
  Operator := Unit
  MixingData := Unit
  Occupation := Unit
  BlackHole := Unit
  Horizon := Unit
  Surface := Unit
  Spectrum := Unit
  Flux := Unit
  Temperature := Unit
  Entropy := Unit
  Process := Unit
  Renormalization := Unit
  Species := Unit
  Endpoint := Unit

def wrongNamedHorizonRayTraceFormulaReadout :
    HorizonRayTraceFormulaReadout rayTraceFormulaTestTypes where
  rayTrace := ()
  outgoingMode := ()
  lateWavePacket := ()
  blackHole := ()
  horizon := ()
  selectedFrequencyValue := 1
  surfaceGravityValue := 1
  retardedTimeValue := 0
  affineParameterValue := 0
  affineScaleValue := 1
  lastEscapingAdvancedTimeValue := 1
  selectedAdvancedTimeValue := 0
  phaseScaleValue := 1
  logarithmicPhaseValue := 0
  tracedModeValueAt := fun _ => 0

def NamedHorizonRayTraceOutputAt
    (readout : HorizonRayTraceFormulaReadout rayTraceFormulaTestTypes) :
    Prop :=
  readout.FormulaDomainAt /\ readout.EquationTwoEighteenSupportFormulaAt

/-- Naming an exponential horizon ray trace does not supply Hawking's
equation-(2.16) affine relation or the rest of the printed trace package. -/
theorem named_horizon_ray_trace_does_not_supply_printed_formulas :
    NamedHorizonRayTraceOutputAt wrongNamedHorizonRayTraceFormulaReadout /\
      Not wrongNamedHorizonRayTraceFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedHorizonRayTraceOutputAt,
      wrongNamedHorizonRayTraceFormulaReadout, FormulaDomainAt,
      EquationTwoEighteenSupportFormulaAt]
  · intro formulas
    have affine := formulas.2.1
    norm_num [wrongNamedHorizonRayTraceFormulaReadout,
      EquationTwoSixteenAffineRetardedFormulaAt] at affine

end Countermodels

end HorizonRayTraceFormulaReadout

/--
Paper-local physical vocabulary. It contains physical data and
proposition-valued relations, but no proofs of calculations or conclusions.
-/
structure CollapseFramework (T : HawkingTypes) where
  collapseSpacetime : T.Spacetime
  classicalMetric : T.Metric
  quantumField : T.Field
  incomingMode : T.Mode
  outgoingMode : T.Mode
  horizonMode : T.Mode
  selectedRayTrace : T.RayTrace
  selectedLateWavePacket : T.WavePacket
  initialVacuum : T.State
  outgoingNumberOperator : T.Operator
  selectedAlphaRow : T.MixingData
  selectedBetaRow : T.MixingData
  outgoingModeOccupation : T.Occupation
  finalBlackHole : T.BlackHole
  eventHorizon : T.Horizon
  exteriorSurface : T.Surface
  emittedSpectrum : T.Spectrum
  outwardFlux : T.Flux
  inwardFlux : T.Flux
  hawkingTemperature : T.Temperature
  blackHoleEntropy : T.Entropy
  generalizedEntropyProcess : T.Process
  regularRenormalization : T.Renormalization
  scalarSpecies : T.Species
  photonSpecies : T.Species
  gravitonSpecies : T.Species
  neutrinoSpecies : T.Species
  massiveSpecies : T.Species
  disappearanceEndpoint : T.Endpoint

  selectedFrequencyValue : Real
  surfaceGravityValueAt : T.BlackHole → Real
  highIncomingFrequencyFor : Real → T.WavePacket → Prop
  mixingNormValueAt : T.MixingData → Real → Real
  greybodyAbsorptionFractionValueAt :
    T.WavePacket → T.BlackHole → Real
  spectrumOccupationValueAt :
    T.Spectrum → T.WavePacket → T.BlackHole → Real
  temperatureValueAt : T.Temperature → Real
  horizonRayTraceFormulaReadout : HorizonRayTraceFormulaReadout T

  metricTreatedClassically : T.Metric → Prop
  matterFieldTreatedQuantumMechanically : T.Field → Prop
  fieldObeysCovariantWaveEquation : T.Field → T.Metric → Prop
  metricSourcedByExpectedStressEnergy : T.Metric → T.Field → Prop
  exteriorCurvatureBelowPlanckScale : T.Spacetime → Prop
  highCurvatureRegionHiddenByEventHorizon :
    T.Spacetime → T.Horizon → Prop
  shortWavelengthFrequencySplitApproximatelyUnique :
    T.Field → T.Spacetime → Prop
  longWavelengthParticleNumberLocallyAmbiguous :
    T.Field → T.Spacetime → Prop
  localEnergyDensityAmbiguitySmallRelativeToCurvature :
    T.Field → T.Spacetime → Prop
  semiclassicalApproximationValidOutsidePlanckRegion :
    T.Spacetime → Prop

  collapseHasAsymptoticallyFlatPast : T.Spacetime → Prop
  collapseSettlesToBlackHole :
    T.Spacetime → T.BlackHole → BlackHoleRegime → Prop
  fieldDataCompleteOnPastNullInfinity : T.Field → Prop
  incomingModePositiveFrequencyAtPastNullInfinity : T.Mode → Prop
  outgoingModePositiveFrequencyAtFutureNullInfinity : T.Mode → Prop
  horizonAndOutgoingModesCompleteOutsideHorizon :
    T.Mode → T.Mode → T.Horizon → Prop
  stateIsIncomingVacuum : T.State → T.Mode → Prop
  stateIsOutgoingVacuum : T.State → T.Mode → Prop
  outgoingModeHasBogoliubovExpansion :
    T.Mode → T.Mode → T.MixingData → Prop
  negativeFrequencyCoefficientNonzero :
    T.MixingData → Prop
  outgoingNumberExpectationRepresentedBy :
    T.State → T.Operator → T.Mode → T.Occupation → Prop
  outgoingOccupationEqualsBetaNorm :
    T.Occupation → T.MixingData → Prop
  outgoingOccupationPositive : T.Occupation → Prop
  particlesEmittedToFutureNullInfinity :
    T.State → T.Mode → T.Occupation → Prop

  horizonAffineParameterDependsExponentiallyOnRetardedTime :
    T.RayTrace → T.BlackHole → T.Horizon → Prop
  geometricOpticsCarriesLateOutgoingModeThroughCollapse :
    T.Mode → T.RayTrace → T.Spacetime → Prop
  tracedOutgoingModeHasLastEscapingAdvancedTime :
    T.RayTrace → Prop
  tracedOutgoingModeHasLogarithmicPhaseBeforeLastEscape :
    T.RayTrace → T.BlackHole → Prop
  fourierContinuationRelatesPositiveAndNegativeParts :
    T.RayTrace → T.Mode → Prop
  lateTimeWavePacketBuiltFromOutgoingMode :
    T.WavePacket → T.Mode → Prop
  lateTimeWavePacketDominatedByHighIncomingFrequencies :
    T.WavePacket → T.RayTrace → Prop
  greybodyFactorEqualsAbsorptionFraction :
    T.Mode → T.BlackHole → Prop
  spectrumHasBosonicThermalFactor :
    T.Spectrum → T.Mode → T.BlackHole → Prop
  temperatureEqualsSurfaceGravityOverTwoPi :
    T.Temperature → T.BlackHole → Prop
  lateTimeEmissionIndependentOfCollapseDetails :
    T.Spectrum → T.Spacetime → T.BlackHole → Prop

  speciesHasStatistics : T.Species → Statistics → Prop
  speciesHasMassRegime : T.Species → MassRegime → Prop
  electromagneticAndGravitationalCalculationsShareAsymptotics :
    T.Species → T.Species → Prop
  fermionicFluxChangesThermalDenominatorSign : T.Species → Prop
  massiveAsymptoticStatesWellDefined : T.Species → Prop
  massiveEmissionSuppressedBelowRestMass :
    T.Species → T.Temperature → Prop
  speciesEmittedThermally :
    T.Species → T.BlackHole → Prop

  finalBlackHoleHasRegime :
    T.BlackHole → BlackHoleRegime → Prop
  classicalBlackHoleFirstLawHolds : T.BlackHole → Prop
  bosonicWeakEnergyConditionGivesSuperradiance :
    T.BlackHole → Prop
  fermionicPositiveProbabilityFluxExcludesSuperradiance :
    T.BlackHole → Prop
  horizonFrequencyShiftedByAngularVelocity :
    T.Mode → T.BlackHole → Prop
  horizonFrequencyShiftedByElectrostaticPotential :
    T.Mode → T.BlackHole → Prop
  rotatingChargedSpectrumHasChemicalPotentialShift :
    T.Spectrum → T.BlackHole → Prop
  emissionCarriesAwayAngularMomentumAndCharge :
    T.Spectrum → T.BlackHole → Prop

  freelyFallingObserverSeesNoDivergentHighFrequencyPopulation :
    T.State → T.Horizon → Prop
  particleCreationIsGlobalNotLocalizedAtCollapse :
    T.Spacetime → Prop
  heuristicPairTunnellingPictureOffered : T.Horizon → Prop
  heuristicPairPictureNotMathematicalJustification : T.Horizon → Prop
  renormalizationConserved :
    T.Renormalization → Prop
  renormalizationStationaryInFinalRegion :
    T.Renormalization → T.BlackHole → Prop
  renormalizationAgreesWithNormalOrderingNearFutureInfinity :
    T.Renormalization → Prop
  renormalizationRegularAtHorizon :
    T.Renormalization → T.Horizon → Prop
  integratedFluxIndependentOfAdmissibleRenormalization :
    T.Renormalization → T.Surface → Prop
  outwardFluxEqualsThermalEmission :
    T.Flux → T.Spectrum → Prop
  inwardFluxIsNegativeBalance :
    T.Flux → T.Flux → Prop
  negativeInwardFluxDecreasesHorizonArea :
    T.Flux → T.Horizon → Prop

  blackHoleMassLargeComparedToPlanckMass : T.BlackHole → Prop
  evaporationSlowComparedToLightCrossingTime : T.BlackHole → Prop
  quasiStationarySequenceApproximationValid : T.BlackHole → Prop
  positiveOutwardFluxDecreasesMass : T.Flux → T.BlackHole → Prop
  decreasingMassRaisesTemperature :
    T.BlackHole → T.Temperature → Prop
  higherTemperatureRaisesEmissionRate :
    T.Temperature → T.Spectrum → Prop
  lifetimeEstimateScalesCubicallyWithMass : T.BlackHole → Prop
  primordialThresholdWouldHaveEvaporatedByPresent : T.BlackHole → Prop
  classicalMetricDescriptionBreaksAtPlanckMass : T.BlackHole → Prop
  noNegativeMassNakedSingularityEndpoint : T.Endpoint → Prop
  endpointExpectedToBeDisappearance :
    T.BlackHole → T.Endpoint → Prop
  baryonToPhotonExplanationSpeculated : T.Endpoint → Prop

  blackHoleMechanicalFirstLawAnalogousToThermodynamicFirstLaw :
    T.BlackHole → Prop
  classicalAreaIncreaseAnalogousToSecondLaw :
    T.Horizon → Prop
  steadyEmissionNeededForGeneralizedSecondLaw :
    T.BlackHole → Prop
  areaQuarterIdentifiedAsBlackHoleEntropy :
    T.Horizon → T.Entropy → Prop
  exteriorEntropyChange : T.Process → Real
  blackHoleEntropyChange : T.Process → Real
  blackHoleThermodynamicProcess : T.Process → Prop
  processActsOnBlackHole : T.Process → T.BlackHole → Prop
  exteriorEntropyAccountDefined : T.Process → Prop
  blackHoleEntropyAccountDefined : T.Process → Prop
  entropyExchangeAcrossHorizon : T.Process → Prop
  statisticalFluctuationsNegligible : T.Process → Prop
  thermalEmissionCalculatesEntropyCompensation :
    T.Process → Prop
  generalizedEntropyNeverDecreases :
    T.Entropy → T.Horizon → Prop

namespace CollapseFramework

variable {T : HawkingTypes}

def SemiclassicalSetup (framework : CollapseFramework T) : Prop :=
  framework.metricTreatedClassically framework.classicalMetric ∧
    framework.matterFieldTreatedQuantumMechanically framework.quantumField ∧
    framework.fieldObeysCovariantWaveEquation
      framework.quantumField framework.classicalMetric ∧
    framework.metricSourcedByExpectedStressEnergy
      framework.classicalMetric framework.quantumField ∧
    framework.exteriorCurvatureBelowPlanckScale framework.collapseSpacetime ∧
    framework.highCurvatureRegionHiddenByEventHorizon
      framework.collapseSpacetime framework.eventHorizon

def SemiclassicalCalculation (framework : CollapseFramework T) : Prop :=
  framework.SemiclassicalSetup →
    framework.shortWavelengthFrequencySplitApproximatelyUnique
        framework.quantumField framework.collapseSpacetime ∧
      framework.longWavelengthParticleNumberLocallyAmbiguous
        framework.quantumField framework.collapseSpacetime ∧
      framework.localEnergyDensityAmbiguitySmallRelativeToCurvature
        framework.quantumField framework.collapseSpacetime ∧
      framework.semiclassicalApproximationValidOutsidePlanckRegion
        framework.collapseSpacetime

def SemiclassicalResult (framework : CollapseFramework T) : Prop :=
  framework.shortWavelengthFrequencySplitApproximatelyUnique
      framework.quantumField framework.collapseSpacetime ∧
    framework.longWavelengthParticleNumberLocallyAmbiguous
      framework.quantumField framework.collapseSpacetime ∧
    framework.localEnergyDensityAmbiguitySmallRelativeToCurvature
      framework.quantumField framework.collapseSpacetime ∧
    framework.semiclassicalApproximationValidOutsidePlanckRegion
      framework.collapseSpacetime

theorem curvature_scale_controls_the_semiclassical_approximation
    (framework : CollapseFramework T)
    (setup : framework.SemiclassicalSetup)
    (calculation : framework.SemiclassicalCalculation) :
    framework.SemiclassicalResult :=
  calculation setup

def CollapseSetup (framework : CollapseFramework T) : Prop :=
  framework.collapseHasAsymptoticallyFlatPast framework.collapseSpacetime ∧
    framework.collapseSettlesToBlackHole
      framework.collapseSpacetime framework.finalBlackHole .schwarzschild ∧
    framework.fieldDataCompleteOnPastNullInfinity framework.quantumField ∧
    framework.incomingModePositiveFrequencyAtPastNullInfinity
      framework.incomingMode ∧
    framework.outgoingModePositiveFrequencyAtFutureNullInfinity
      framework.outgoingMode ∧
    framework.horizonAndOutgoingModesCompleteOutsideHorizon
      framework.horizonMode framework.outgoingMode framework.eventHorizon ∧
    framework.stateIsIncomingVacuum
      framework.initialVacuum framework.incomingMode

def BogoliubovCalculation (framework : CollapseFramework T) : Prop :=
  framework.SemiclassicalResult →
    framework.CollapseSetup →
      framework.outgoingModeHasBogoliubovExpansion
          framework.outgoingMode framework.incomingMode
            framework.selectedBetaRow ∧
        framework.negativeFrequencyCoefficientNonzero
          framework.selectedBetaRow ∧
        framework.outgoingNumberExpectationRepresentedBy
            framework.initialVacuum framework.outgoingNumberOperator
              framework.outgoingMode framework.outgoingModeOccupation ∧
          framework.outgoingOccupationEqualsBetaNorm
              framework.outgoingModeOccupation framework.selectedBetaRow ∧
            (framework.negativeFrequencyCoefficientNonzero
                  framework.selectedBetaRow →
              framework.outgoingOccupationEqualsBetaNorm
                  framework.outgoingModeOccupation framework.selectedBetaRow →
                framework.outgoingOccupationPositive
                  framework.outgoingModeOccupation)

def ParticleCreationResult (framework : CollapseFramework T) : Prop :=
  framework.outgoingModeHasBogoliubovExpansion
      framework.outgoingMode framework.incomingMode
        framework.selectedBetaRow ∧
    framework.negativeFrequencyCoefficientNonzero
      framework.selectedBetaRow ∧
    framework.outgoingNumberExpectationRepresentedBy
        framework.initialVacuum framework.outgoingNumberOperator
          framework.outgoingMode framework.outgoingModeOccupation ∧
      framework.outgoingOccupationEqualsBetaNorm
          framework.outgoingModeOccupation framework.selectedBetaRow ∧
        framework.outgoingOccupationPositive
            framework.outgoingModeOccupation ∧
          framework.particlesEmittedToFutureNullInfinity
            framework.initialVacuum framework.outgoingMode
              framework.outgoingModeOccupation

def ParticleInterpretation (framework : CollapseFramework T) : Prop :=
  framework.outgoingNumberExpectationRepresentedBy
        framework.initialVacuum framework.outgoingNumberOperator
          framework.outgoingMode framework.outgoingModeOccupation →
    framework.outgoingOccupationPositive
        framework.outgoingModeOccupation →
    framework.particlesEmittedToFutureNullInfinity
      framework.initialVacuum framework.outgoingMode
        framework.outgoingModeOccupation

/--
The exact Hawking-local premises realizing his typed shared-production source.
The token stops at the asymptotic in/out expansion, incoming vacuum, beta-row
occupation, and emission interpretation. The later backward ray trace,
thermality, greybody, and evaporation routes are not inputs.
-/
def HawkingBogoliubovParticleProductionDerivationObtains
    (framework : CollapseFramework T) :
    HawkingBogoliubovParticleProductionDerivation → Prop
  | .asymptoticModeExpansionVacuumAndBetaRowOccupation =>
      framework.SemiclassicalResult ∧
        framework.CollapseSetup ∧
          framework.BogoliubovCalculation ∧
            framework.ParticleInterpretation

theorem collapse_bogoliubov_mixing_creates_outgoing_particles
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation) :
    framework.ParticleCreationResult := by
  rcases calculation semiclassical setup with
    ⟨expansion, nonzero, number, norm, positivityCalculation⟩
  have positive := positivityCalculation nonzero norm
  exact
    ⟨expansion, nonzero, number, norm, positive,
      interpretation number positive⟩

def toParticleContentContext
    (framework : CollapseFramework T) :
    ParticleContentContext
      HawkingParticleDescription T.Field T.State T.Occupation where
  stateOfSystem := fun state field =>
    state = framework.initialVacuum ∧ field = framework.quantumField
  descriptionAppliesTo := fun _ field => field = framework.quantumField
  vacuumAccordingTo
    | .incoming, state =>
        framework.stateIsIncomingVacuum state framework.incomingMode
    | .outgoing, state =>
        framework.stateIsOutgoingVacuum state framework.outgoingMode
  occupationAccordingTo
    | .incoming, _, _ => False
    | .outgoing, state, occupation =>
        framework.outgoingNumberExpectationRepresentedBy
          state framework.outgoingNumberOperator
            framework.outgoingMode occupation
  positiveOccupation := framework.outgoingOccupationPositive

/--
Hawking's interpretation that emitted outgoing particles make the incoming
vacuum nonvacuum relative to the future-outgoing particle description.
-/
def ParticleContentInterpretationBridge
    (framework : CollapseFramework T) : Prop :=
  framework.particlesEmittedToFutureNullInfinity
      framework.initialVacuum framework.outgoingMode
        framework.outgoingModeOccupation →
    ¬framework.stateIsOutgoingVacuum
      framework.initialVacuum framework.outgoingMode

theorem collapse_result_realizes_description_relative_particle_content
    (framework : CollapseFramework T)
    (setup : framework.CollapseSetup)
    (result : framework.ParticleCreationResult)
    (bridge : framework.ParticleContentInterpretationBridge) :
    framework.toParticleContentContext
      |>.DescriptionRelativeParticleContent := by
  rcases result with
    ⟨_expansion, _nonzero, number, _norm, positive, emitted⟩
  exact
    ⟨.incoming, .outgoing, framework.quantumField,
      framework.initialVacuum, framework.outgoingModeOccupation,
      by decide, ⟨rfl, rfl⟩, rfl, rfl, setup.2.2.2.2.2.2,
      number, positive, bridge emitted⟩

theorem hawking_particle_vacuum_status_is_not_description_invariant
    (framework : CollapseFramework T)
    (setup : framework.CollapseSetup)
    (result : framework.ParticleCreationResult)
    (bridge : framework.ParticleContentInterpretationBridge) :
    ¬framework.toParticleContentContext.ParticleVacuumStatusInvariant :=
  description_relative_particle_content_refutes_vacuum_status_invariance
    framework.toParticleContentContext
      (framework
        |>.collapse_result_realizes_description_relative_particle_content
          setup result bridge)

def ParticleContentRelativityResult
    (framework : CollapseFramework T) : Prop :=
  framework.toParticleContentContext.DescriptionRelativeParticleContent ∧
    ¬framework.toParticleContentContext.ParticleVacuumStatusInvariant

theorem collapse_result_establishes_particle_content_relativity
    (framework : CollapseFramework T)
    (setup : framework.CollapseSetup)
    (result : framework.ParticleCreationResult)
    (bridge : framework.ParticleContentInterpretationBridge) :
    framework.ParticleContentRelativityResult := by
  have relative :=
    framework
      |>.collapse_result_realizes_description_relative_particle_content
        setup result bridge
  exact
    ⟨relative,
      description_relative_particle_content_refutes_vacuum_status_invariance
        framework.toParticleContentContext relative⟩

def toBogoliubovParticleProductionContext
    (framework : CollapseFramework T) :
    PhysicsLogic.Framework.BogoliubovParticleProductionContext
      T.State T.Mode T.Operator T.MixingData T.Occupation where
  selectedIncomingState := framework.initialVacuum
  selectedIncomingMode := framework.incomingMode
  selectedOutgoingMode := framework.outgoingMode
  selectedOutgoingNumberOperator := framework.outgoingNumberOperator
  selectedNegativeFrequencyMixing := framework.selectedBetaRow
  selectedOutgoingOccupation := framework.outgoingModeOccupation
  incomingVacuumFor := fun state mode =>
    state = framework.initialVacuum ∧
      mode = framework.incomingMode ∧
        framework.stateIsIncomingVacuum
          framework.initialVacuum framework.incomingMode
  outgoingModeHasBogoliubovExpansionFrom := fun outgoing incoming mixing =>
    outgoing = framework.outgoingMode ∧
      incoming = framework.incomingMode ∧
        mixing = framework.selectedBetaRow ∧
          framework.outgoingModeHasBogoliubovExpansion
            framework.outgoingMode framework.incomingMode
              framework.selectedBetaRow
  negativeFrequencyMixingNonzero := fun mixing =>
    mixing = framework.selectedBetaRow ∧
      framework.negativeFrequencyCoefficientNonzero
        framework.selectedBetaRow
  outgoingNumberExpectationRepresentedBy :=
    fun state numberOperator outgoing occupation =>
      state = framework.initialVacuum ∧
        numberOperator = framework.outgoingNumberOperator ∧
        outgoing = framework.outgoingMode ∧
        occupation = framework.outgoingModeOccupation ∧
        framework.outgoingNumberExpectationRepresentedBy
          framework.initialVacuum framework.outgoingNumberOperator
            framework.outgoingMode framework.outgoingModeOccupation
  outgoingOccupationEqualsMixingNorm := fun occupation mixing =>
    occupation = framework.outgoingModeOccupation ∧
      mixing = framework.selectedBetaRow ∧
        framework.outgoingOccupationEqualsBetaNorm
          framework.outgoingModeOccupation framework.selectedBetaRow
  outgoingOccupationPositive := fun occupation =>
    occupation = framework.outgoingModeOccupation ∧
      framework.outgoingOccupationPositive framework.outgoingModeOccupation
  particlesProducedInOutgoingMode := fun state outgoing occupation =>
    state = framework.initialVacuum ∧
      outgoing = framework.outgoingMode ∧
      occupation = framework.outgoingModeOccupation ∧
      framework.particlesEmittedToFutureNullInfinity
        framework.initialVacuum framework.outgoingMode
          framework.outgoingModeOccupation

def selectedBogoliubovProductionModel
    (framework : CollapseFramework T) :
    PhysicsLogic.Framework.BogoliubovParticleProductionModel
      T.State T.Mode T.Operator T.MixingData T.Occupation :=
  framework.toBogoliubovParticleProductionContext.selectedModel

theorem bogoliubov_particle_production_model_retains_paper_semantics
    (framework : CollapseFramework T) :
    framework.toBogoliubovParticleProductionContext
      |>.SelectedBogoliubovParticleProductionSemanticsAt
        framework.selectedBogoliubovProductionModel :=
  rfl

theorem collapse_setup_realizes_shared_incoming_vacuum
    (framework : CollapseFramework T)
    (setup : framework.CollapseSetup) :
    framework.toBogoliubovParticleProductionContext
      |>.IncomingVacuumSetupAt
        framework.selectedBogoliubovProductionModel := by
  rcases setup with
    ⟨_, _, _, _, _, _, incomingVacuum⟩
  exact ⟨rfl, rfl, incomingVacuum⟩

theorem collapse_calculation_realizes_shared_mode_mixing
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.ModeMixingCalculationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, rfl, rfl, (calculation semiclassical setup).1⟩

theorem collapse_calculation_realizes_shared_nonzero_mixing
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.NonzeroMixingCalculationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, (calculation semiclassical setup).2.1⟩

theorem collapse_calculation_realizes_shared_number_expectation
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.NumberExpectationRepresentationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, rfl, rfl, rfl, (calculation semiclassical setup).2.2.1⟩

theorem collapse_calculation_realizes_shared_occupation_norm
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.OccupationNormCalculationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, rfl, (calculation semiclassical setup).2.2.2.1⟩

theorem collapse_calculation_realizes_shared_positive_occupation
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.PositiveOccupationCalculationAt
        framework.selectedBogoliubovProductionModel := by
  intro nonzero norm
  exact
    ⟨rfl,
      (calculation semiclassical setup).2.2.2.2 nonzero.2 norm.2.2⟩

theorem collapse_interpretation_realizes_shared_particle_interpretation
    (framework : CollapseFramework T)
    (interpretation : framework.ParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.ParticleProductionInterpretationAt
        framework.selectedBogoliubovProductionModel := by
  intro number positive
  exact
    ⟨rfl, rfl, rfl,
      interpretation number.2.2.2.2 positive.2⟩

theorem hawking_inputs_make_shared_bogoliubov_route_applicable
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.BogoliubovParticleProductionRouteApplicableAt
        framework.selectedBogoliubovProductionModel :=
  framework.toBogoliubovParticleProductionContext
    |>.inputs_make_bogoliubov_production_route_applicable
      framework.bogoliubov_particle_production_model_retains_paper_semantics
      (framework.collapse_setup_realizes_shared_incoming_vacuum setup)
      (framework
        |>.collapse_calculation_realizes_shared_mode_mixing
          semiclassical setup calculation)
      (framework
        |>.collapse_calculation_realizes_shared_nonzero_mixing
          semiclassical setup calculation)
      (framework
        |>.collapse_calculation_realizes_shared_number_expectation
          semiclassical setup calculation)
      (framework
        |>.collapse_calculation_realizes_shared_occupation_norm
          semiclassical setup calculation)
      (framework
        |>.collapse_calculation_realizes_shared_positive_occupation
          semiclassical setup calculation)
      (framework
        |>.collapse_interpretation_realizes_shared_particle_interpretation
          interpretation)

theorem hawking_collapse_route_realizes_shared_particle_production
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.EstablishedBogoliubovParticleProductionAt
        framework.selectedBogoliubovProductionModel :=
  framework.toBogoliubovParticleProductionContext
    |>.applicable_route_establishes_particle_production
      (framework
        |>.hawking_inputs_make_shared_bogoliubov_route_applicable
          semiclassical setup calculation interpretation)

/--
Hawking, journal pp. 206-207, defines the asymptotic in/out mode expansion in
equations (2.5)-(2.8), the incoming vacuum in (2.9), and the outgoing
occupation as the squared beta-row sum in (2.10). This projection exposes the
realized incoming vacuum, nonzero beta row, represented positive occupation,
and emitted-particle conclusion at Hawking's exact retained model. Collapse,
future-null-infinity interpretation, and the beta-row calculation remain
Hawking-local.
-/
theorem hawking_collapse_route_exhibits_nonvacuous_shared_particle_production
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation) :
    framework.selectedBogoliubovProductionModel
      |>.NonvacuousBogoliubovParticleProductionAt :=
  framework.toBogoliubovParticleProductionContext
    |>.established_production_exhibits_nonvacuous_bogoliubov_particle_production
      (framework.hawking_collapse_route_realizes_shared_particle_production
        semiclassical setup calculation interpretation)

/--
Hawking's incoming-vacuum, nonzero beta-row, occupation-norm, and emission-
interpretation route realizes the shared structural explanation. This
projection is anchored in journal pp. 206-207, equations (2.5)-(2.10). It does
not import the ray-tracing derivation, horizon geometry, thermality, greybody
factors, collapse-detail independence, or generalized-entropy argument.
-/
theorem
    hawking_inputs_realize_structural_bogoliubov_particle_production_explanation
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.DirectStructuralBogoliubovParticleProductionExplanationAt
        framework.selectedBogoliubovProductionModel :=
  framework.toBogoliubovParticleProductionContext
    |>.applicable_route_realizes_structural_bogoliubov_particle_production_explanation
      (framework
        |>.hawking_inputs_make_shared_bogoliubov_route_applicable
          semiclassical setup calculation interpretation)

/--
Hawking's raw asymptotic-mode, incoming-vacuum, beta-row, occupation, and
emission premises realize a source-sensitive explanation with a token
distinct from Parker's canonical expanding-universe calculation.
-/
theorem
    hawking_inputs_realize_source_structural_bogoliubov_particle_production_explanation
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.DirectSourceStructuralBogoliubovParticleProductionExplanationAt
        framework.selectedBogoliubovProductionModel
          .asymptoticModeExpansionVacuumAndBetaRowOccupation
            framework.HawkingBogoliubovParticleProductionDerivationObtains := by
  have route :=
    framework.hawking_inputs_make_shared_bogoliubov_route_applicable
      semiclassical setup calculation interpretation
  exact
    framework.toBogoliubovParticleProductionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_bogoliubov_particle_production_explanation
        .asymptoticModeExpansionVacuumAndBetaRowOccupation
          framework.HawkingBogoliubovParticleProductionDerivationObtains
            ⟨semiclassical, setup, calculation, interpretation⟩ route

/--
The completed shared production route reaches Hawking's own particle-content
semantics only through the source-local asymptotic incoming/outgoing
descriptions and the bridge from emitted quanta to outgoing nonvacuum status.
No conscious-observer or arbitrary-time particle notion is introduced.

Primary-source anchors: journal pp. 206-207, equations (2.5)-(2.10).
-/
theorem hawking_shared_production_realizes_description_relative_particle_content
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation)
    (bridge : framework.ParticleContentInterpretationBridge) :
    framework.toParticleContentContext
      |>.DescriptionRelativeParticleContent := by
  apply
    framework.toBogoliubovParticleProductionContext
      |>.established_production_with_particle_content_semantics_realizes_description_relative_particle_content
        framework.toParticleContentContext .incoming .outgoing
          framework.quantumField
          (framework.hawking_collapse_route_realizes_shared_particle_production
            semiclassical setup calculation interpretation)
  · decide
  · exact ⟨rfl, rfl⟩
  · rfl
  · rfl
  · intro vacuum
    exact vacuum.2.2
  · intro number
    exact number.2.2.2.2
  · intro positive
    exact positive.2
  · intro produced
    exact bridge produced.2.2.2

def toBogoliubovParticleProductionInterpretation
    (framework : CollapseFramework T) :
    PhysicsLogic.Framework.BogoliubovParticleProductionInterpretation
      (CollapseFramework T) T.Spacetime T.State T.Mode T.Operator
        T.MixingData T.Occupation where
  theoryUsesProductionModel := fun theory model =>
    theory = framework ∧
      model = framework.selectedBogoliubovProductionModel
  productionModelRepresentsWorld := fun model world =>
    model = framework.selectedBogoliubovProductionModel ∧
      world = framework.collapseSpacetime
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toBogoliubovParticleProductionContext.claimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.collapseSpacetime ∧
      framework.toBogoliubovParticleProductionContext.claimHoldsAt model claim

/--
The paper-local bridge from Hawking's selected model to the semiclassical
collapse theory and represented collapse spacetime. It is kept separate from
the coefficient calculation and future-null-infinity particle interpretation.
-/
def BogoliubovProductionGrounding
    (framework : CollapseFramework T) : Prop :=
  ∀ claim,
    framework.toBogoliubovParticleProductionContext.claimHoldsAt
        framework.selectedBogoliubovProductionModel claim →
      framework.toBogoliubovParticleProductionInterpretation.theoryClaim
          framework framework.selectedBogoliubovProductionModel claim ∧
        framework.toBogoliubovParticleProductionInterpretation.physicalClaim
          framework.collapseSpacetime
            framework.selectedBogoliubovProductionModel claim

theorem hawking_grounding_establishes_theory_model_grounding
    (framework : CollapseFramework T)
    (setup : framework.CollapseSetup)
    (grounding : framework.BogoliubovProductionGrounding) :
    framework.toBogoliubovParticleProductionContext.TheoryModelGroundingAt
      framework.toBogoliubovParticleProductionInterpretation
        framework framework.collapseSpacetime
          framework.selectedBogoliubovProductionModel := by
  exact
    framework.toBogoliubovParticleProductionContext
      |>.theory_model_inputs_establish_grounding
        framework.toBogoliubovParticleProductionInterpretation
        framework framework.collapseSpacetime
        framework.selectedBogoliubovProductionModel
        ⟨framework.bogoliubov_particle_production_model_retains_paper_semantics,
          framework.collapse_setup_realizes_shared_incoming_vacuum setup⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (fun claim modelClaim => (grounding claim modelClaim).1)
        (fun claim modelClaim => (grounding claim modelClaim).2)

theorem hawking_collapse_route_establishes_grounded_particle_production
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (setup : framework.CollapseSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.ParticleInterpretation)
    (grounding : framework.BogoliubovProductionGrounding) :
    framework.toBogoliubovParticleProductionContext
      |>.TheoryModelGroundedBogoliubovParticleProductionAt
        framework.toBogoliubovParticleProductionInterpretation
          framework framework.collapseSpacetime
            framework.selectedBogoliubovProductionModel := by
  have established :=
    framework.hawking_collapse_route_realizes_shared_particle_production
      semiclassical setup calculation interpretation
  exact
    framework.toBogoliubovParticleProductionContext
      |>.established_production_and_grounding_establish_grounded_production
        framework.toBogoliubovParticleProductionInterpretation
        established
        (framework
          |>.hawking_grounding_establishes_theory_model_grounding
            setup grounding)

theorem grounded_hawking_production_transfers_every_shared_claim
    (framework : CollapseFramework T)
    (grounded :
      framework.toBogoliubovParticleProductionContext
        |>.TheoryModelGroundedBogoliubovParticleProductionAt
          framework.toBogoliubovParticleProductionInterpretation
          framework framework.collapseSpacetime
            framework.selectedBogoliubovProductionModel) :
    ∀ claim,
      (framework.toBogoliubovParticleProductionContext
        |>.toTheoryModelContext
          framework.toBogoliubovParticleProductionInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.BogoliubovParticleProductionContext.productionTheoryAt framework
            framework.selectedBogoliubovProductionModel)
          claim ()) ∧
        (framework.toBogoliubovParticleProductionContext
          |>.toTheoryModelContext
            framework.toBogoliubovParticleProductionInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.BogoliubovParticleProductionContext.productionWorldAt framework.collapseSpacetime
              framework.selectedBogoliubovProductionModel)
            claim ()) :=
  framework.toBogoliubovParticleProductionContext
    |>.grounded_production_transfers_all_claims_to_theory_and_world
      framework.toBogoliubovParticleProductionInterpretation grounded

/--
The ray-trace readout is attached to the exact selected trace, outgoing mode,
late packet, final black hole, event horizon, frequency, and surface gravity
used by this paper-local framework.
-/
def HorizonRayTraceFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : CollapseFramework T) : Prop :=
  let readout := framework.horizonRayTraceFormulaReadout
  readout.rayTrace = framework.selectedRayTrace /\
    readout.outgoingMode = framework.outgoingMode /\
      readout.lateWavePacket = framework.selectedLateWavePacket /\
        readout.blackHole = framework.finalBlackHole /\
          readout.horizon = framework.eventHorizon /\
            readout.selectedFrequencyValue =
              framework.selectedFrequencyValue /\
              readout.surfaceGravityValue =
                framework.surfaceGravityValueAt framework.finalBlackHole

def SelectedHorizonRayTraceFormulaPackageAt
    (framework : CollapseFramework T) : Prop :=
  framework.HorizonRayTraceFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.horizonRayTraceFormulaReadout.SourceFormulaAt

def HorizonRayTracingSetup (framework : CollapseFramework T) : Prop :=
  framework.horizonAffineParameterDependsExponentiallyOnRetardedTime
      framework.selectedRayTrace framework.finalBlackHole
        framework.eventHorizon ∧
    framework.geometricOpticsCarriesLateOutgoingModeThroughCollapse
      framework.outgoingMode framework.selectedRayTrace
        framework.collapseSpacetime ∧
      framework.tracedOutgoingModeHasLastEscapingAdvancedTime
        framework.selectedRayTrace ∧
        framework.tracedOutgoingModeHasLogarithmicPhaseBeforeLastEscape
          framework.selectedRayTrace framework.finalBlackHole ∧
          framework.SelectedHorizonRayTraceFormulaPackageAt

def LateTimeWavePacketSetup (framework : CollapseFramework T) : Prop :=
  framework.lateTimeWavePacketBuiltFromOutgoingMode
      framework.selectedLateWavePacket framework.outgoingMode ∧
    framework.lateTimeWavePacketDominatedByHighIncomingFrequencies
      framework.selectedLateWavePacket framework.selectedRayTrace

def ThermalSetup (framework : CollapseFramework T) : Prop :=
  framework.HorizonRayTracingSetup ∧
    framework.LateTimeWavePacketSetup

theorem thermal_setup_retains_horizon_ray_trace_and_late_packet
    (framework : CollapseFramework T)
    (setup : framework.ThermalSetup) :
    framework.HorizonRayTracingSetup ∧
      framework.LateTimeWavePacketSetup :=
  setup

theorem horizon_ray_tracing_setup_retains_printed_formula_package
    (framework : CollapseFramework T)
    (setup : framework.HorizonRayTracingSetup) :
    framework.SelectedHorizonRayTraceFormulaPackageAt :=
  setup.2.2.2.2

/-- Hawking's journal p. 210 equation (2.28), specialized to the selected
late outgoing packet: the positive- and negative-frequency coefficient norms
are related by exp(pi omega / kappa). -/
def EquationTwoTwentyEightCoefficientRatioFormulaAt
    (framework : CollapseFramework T) : Prop :=
  0 < framework.selectedFrequencyValue ∧
    0 < framework.surfaceGravityValueAt framework.finalBlackHole ∧
      ∀ incomingFrequency,
        framework.highIncomingFrequencyFor
            incomingFrequency framework.selectedLateWavePacket ->
          0 < incomingFrequency ∧
            0 ≤ framework.mixingNormValueAt
              framework.selectedAlphaRow incomingFrequency ∧
            0 ≤ framework.mixingNormValueAt
              framework.selectedBetaRow incomingFrequency ∧
            framework.mixingNormValueAt
                framework.selectedAlphaRow incomingFrequency =
              Real.exp
                  (Real.pi * framework.selectedFrequencyValue /
                    framework.surfaceGravityValueAt
                      framework.finalBlackHole) *
                framework.mixingNormValueAt
                  framework.selectedBetaRow incomingFrequency

/-- Hawking's journal p. 211 equation (2.29): the emitted occupation of the
selected late packet is the absorbed fraction times the Bose-Einstein factor
with exponent 2 pi omega / kappa. -/
def EquationTwoTwentyNineBosonicOccupationFormulaAt
    (framework : CollapseFramework T) : Prop :=
  0 ≤ framework.greybodyAbsorptionFractionValueAt
      framework.selectedLateWavePacket framework.finalBlackHole ∧
    framework.greybodyAbsorptionFractionValueAt
        framework.selectedLateWavePacket framework.finalBlackHole ≤ 1 ∧
      framework.spectrumOccupationValueAt
          framework.emittedSpectrum framework.selectedLateWavePacket
            framework.finalBlackHole =
        framework.greybodyAbsorptionFractionValueAt
            framework.selectedLateWavePacket framework.finalBlackHole /
          (Real.exp
              (2 * Real.pi * framework.selectedFrequencyValue /
                framework.surfaceGravityValueAt framework.finalBlackHole) -
            1)

/-- The temperature statement immediately following equation (2.29):
T_H = kappa / (2 pi), retained as a positive selected temperature value. -/
def HawkingTemperatureFormulaAt
    (framework : CollapseFramework T) : Prop :=
  0 < framework.temperatureValueAt framework.hawkingTemperature ∧
    framework.temperatureValueAt framework.hawkingTemperature =
      framework.surfaceGravityValueAt framework.finalBlackHole /
        (2 * Real.pi)

/-- The value-level late-time thermality bundle retained by the selected
Fourier/wave-packet calculation. -/
def EquationsTwoTwentyEightAndTwentyNineThermalFormulaAt
    (framework : CollapseFramework T) : Prop :=
  framework.EquationTwoTwentyEightCoefficientRatioFormulaAt ∧
    framework.EquationTwoTwentyNineBosonicOccupationFormulaAt ∧
      framework.HawkingTemperatureFormulaAt

/-- Complete selected value-level spine from the exponential backward trace
through the printed thermal coefficient and occupation formulas. -/
def EquationsTwoSixteenThroughTwentyNineThermalFormulaAt
    (framework : CollapseFramework T) : Prop :=
  framework.SelectedHorizonRayTraceFormulaPackageAt ∧
    framework.EquationsTwoTwentyEightAndTwentyNineThermalFormulaAt

def ThermalCalculation (framework : CollapseFramework T) : Prop :=
  framework.ParticleCreationResult →
    framework.ThermalSetup →
      framework.fourierContinuationRelatesPositiveAndNegativeParts
          framework.selectedRayTrace framework.outgoingMode ∧
        framework.greybodyFactorEqualsAbsorptionFraction
          framework.outgoingMode framework.finalBlackHole ∧
        framework.spectrumHasBosonicThermalFactor
          framework.emittedSpectrum framework.outgoingMode
            framework.finalBlackHole ∧
        framework.temperatureEqualsSurfaceGravityOverTwoPi
          framework.hawkingTemperature framework.finalBlackHole ∧
        framework.lateTimeEmissionIndependentOfCollapseDetails
          framework.emittedSpectrum framework.collapseSpacetime
            framework.finalBlackHole ∧
          framework.EquationsTwoSixteenThroughTwentyNineThermalFormulaAt

def ThermalResult (framework : CollapseFramework T) : Prop :=
  framework.fourierContinuationRelatesPositiveAndNegativeParts
      framework.selectedRayTrace framework.outgoingMode ∧
    framework.greybodyFactorEqualsAbsorptionFraction
      framework.outgoingMode framework.finalBlackHole ∧
    framework.spectrumHasBosonicThermalFactor
      framework.emittedSpectrum framework.outgoingMode framework.finalBlackHole ∧
    framework.temperatureEqualsSurfaceGravityOverTwoPi
      framework.hawkingTemperature framework.finalBlackHole ∧
    framework.lateTimeEmissionIndependentOfCollapseDetails
      framework.emittedSpectrum framework.collapseSpacetime
        framework.finalBlackHole ∧
      framework.EquationsTwoSixteenThroughTwentyNineThermalFormulaAt

/-- The imported Fourier/wave-packet calculation retains Hawking's actual
coefficient ratio, greybody-weighted Bose occupation, and temperature value. -/
theorem thermal_calculation_retains_equations_two_twenty_eight_and_twenty_nine
    (framework : CollapseFramework T)
    (creation : framework.ParticleCreationResult)
    (setup : framework.ThermalSetup)
    (calculation : framework.ThermalCalculation) :
    framework.EquationsTwoTwentyEightAndTwentyNineThermalFormulaAt :=
  (calculation creation setup).2.2.2.2.2.2

theorem thermal_calculation_retains_complete_ray_trace_and_thermal_formula
    (framework : CollapseFramework T)
    (creation : framework.ParticleCreationResult)
    (setup : framework.ThermalSetup)
    (calculation : framework.ThermalCalculation) :
    framework.EquationsTwoSixteenThroughTwentyNineThermalFormulaAt :=
  (calculation creation setup).2.2.2.2.2

theorem horizon_ray_tracing_gives_universal_late_time_thermality
    (framework : CollapseFramework T)
    (creation : framework.ParticleCreationResult)
    (setup : framework.ThermalSetup)
    (formula :
      framework.EquationsTwoSixteenThroughTwentyNineThermalFormulaAt)
    (calculation : framework.ThermalCalculation) :
    framework.ThermalResult := by
  have thermal := calculation creation setup
  exact
    ⟨thermal.1, thermal.2.1, thermal.2.2.1, thermal.2.2.2.1,
      thermal.2.2.2.2.1, formula⟩

def SpeciesSetup (framework : CollapseFramework T) : Prop :=
  framework.speciesHasStatistics framework.scalarSpecies .bose ∧
    framework.speciesHasStatistics framework.photonSpecies .bose ∧
    framework.speciesHasStatistics framework.gravitonSpecies .bose ∧
    framework.speciesHasStatistics framework.neutrinoSpecies .fermi ∧
    framework.speciesHasMassRegime framework.massiveSpecies .massive

def SpeciesCalculation (framework : CollapseFramework T) : Prop :=
  framework.ThermalResult →
    framework.SpeciesSetup →
      framework.electromagneticAndGravitationalCalculationsShareAsymptotics
          framework.photonSpecies framework.gravitonSpecies ∧
        framework.fermionicFluxChangesThermalDenominatorSign
          framework.neutrinoSpecies ∧
        framework.massiveAsymptoticStatesWellDefined framework.massiveSpecies ∧
        framework.massiveEmissionSuppressedBelowRestMass
          framework.massiveSpecies framework.hawkingTemperature ∧
        framework.speciesEmittedThermally
          framework.photonSpecies framework.finalBlackHole ∧
        framework.speciesEmittedThermally
          framework.gravitonSpecies framework.finalBlackHole ∧
        framework.speciesEmittedThermally
          framework.neutrinoSpecies framework.finalBlackHole

def SpeciesResult (framework : CollapseFramework T) : Prop :=
  framework.electromagneticAndGravitationalCalculationsShareAsymptotics
      framework.photonSpecies framework.gravitonSpecies ∧
    framework.fermionicFluxChangesThermalDenominatorSign
      framework.neutrinoSpecies ∧
    framework.massiveAsymptoticStatesWellDefined framework.massiveSpecies ∧
    framework.massiveEmissionSuppressedBelowRestMass
      framework.massiveSpecies framework.hawkingTemperature ∧
    framework.speciesEmittedThermally
      framework.photonSpecies framework.finalBlackHole ∧
    framework.speciesEmittedThermally
      framework.gravitonSpecies framework.finalBlackHole ∧
    framework.speciesEmittedThermally
      framework.neutrinoSpecies framework.finalBlackHole

theorem spin_statistics_and_rest_mass_extend_the_thermal_result
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.SpeciesSetup)
    (calculation : framework.SpeciesCalculation) :
    framework.SpeciesResult :=
  calculation thermal setup

def RotationChargeSetup (framework : CollapseFramework T) : Prop :=
  framework.finalBlackHoleHasRegime
      framework.finalBlackHole .rotatingCharged ∧
    framework.classicalBlackHoleFirstLawHolds framework.finalBlackHole

def RotationChargeCalculation (framework : CollapseFramework T) : Prop :=
  framework.ThermalResult →
    framework.RotationChargeSetup →
      framework.bosonicWeakEnergyConditionGivesSuperradiance
          framework.finalBlackHole ∧
        framework.fermionicPositiveProbabilityFluxExcludesSuperradiance
          framework.finalBlackHole ∧
        framework.horizonFrequencyShiftedByAngularVelocity
          framework.outgoingMode framework.finalBlackHole ∧
        framework.horizonFrequencyShiftedByElectrostaticPotential
          framework.outgoingMode framework.finalBlackHole ∧
        framework.rotatingChargedSpectrumHasChemicalPotentialShift
          framework.emittedSpectrum framework.finalBlackHole ∧
        framework.emissionCarriesAwayAngularMomentumAndCharge
          framework.emittedSpectrum framework.finalBlackHole

def RotationChargeResult (framework : CollapseFramework T) : Prop :=
  framework.bosonicWeakEnergyConditionGivesSuperradiance
      framework.finalBlackHole ∧
    framework.fermionicPositiveProbabilityFluxExcludesSuperradiance
      framework.finalBlackHole ∧
    framework.horizonFrequencyShiftedByAngularVelocity
      framework.outgoingMode framework.finalBlackHole ∧
    framework.horizonFrequencyShiftedByElectrostaticPotential
      framework.outgoingMode framework.finalBlackHole ∧
    framework.rotatingChargedSpectrumHasChemicalPotentialShift
      framework.emittedSpectrum framework.finalBlackHole ∧
    framework.emissionCarriesAwayAngularMomentumAndCharge
      framework.emittedSpectrum framework.finalBlackHole

theorem angular_momentum_and_charge_shift_the_emission_spectrum
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.RotationChargeSetup)
    (calculation : framework.RotationChargeCalculation) :
    framework.RotationChargeResult :=
  calculation thermal setup

def HeuristicPictureSetup (framework : CollapseFramework T) : Prop :=
  framework.heuristicPairTunnellingPictureOffered framework.eventHorizon

def HeuristicPictureResult (framework : CollapseFramework T) : Prop :=
  framework.heuristicPairTunnellingPictureOffered framework.eventHorizon ∧
    framework.heuristicPairPictureNotMathematicalJustification
      framework.eventHorizon

theorem virtual_pair_tunnelling_is_a_heuristic_picture_not_the_derivation
    (framework : CollapseFramework T)
    (picture : framework.HeuristicPictureSetup)
    (qualification :
      framework.heuristicPairPictureNotMathematicalJustification
        framework.eventHorizon) :
    framework.HeuristicPictureResult :=
  ⟨picture, qualification⟩

def BackreactionSetup (framework : CollapseFramework T) : Prop :=
  framework.freelyFallingObserverSeesNoDivergentHighFrequencyPopulation
      framework.initialVacuum framework.eventHorizon ∧
    framework.renormalizationConserved framework.regularRenormalization ∧
    framework.renormalizationStationaryInFinalRegion
      framework.regularRenormalization framework.finalBlackHole ∧
    framework.renormalizationAgreesWithNormalOrderingNearFutureInfinity
      framework.regularRenormalization ∧
    framework.renormalizationRegularAtHorizon
      framework.regularRenormalization framework.eventHorizon

def BackreactionCalculation (framework : CollapseFramework T) : Prop :=
  framework.ThermalResult →
    framework.BackreactionSetup →
      framework.particleCreationIsGlobalNotLocalizedAtCollapse
          framework.collapseSpacetime ∧
        framework.integratedFluxIndependentOfAdmissibleRenormalization
          framework.regularRenormalization framework.exteriorSurface ∧
        framework.outwardFluxEqualsThermalEmission
          framework.outwardFlux framework.emittedSpectrum ∧
        framework.inwardFluxIsNegativeBalance
          framework.inwardFlux framework.outwardFlux ∧
        framework.negativeInwardFluxDecreasesHorizonArea
          framework.inwardFlux framework.eventHorizon

def BackreactionResult (framework : CollapseFramework T) : Prop :=
  framework.particleCreationIsGlobalNotLocalizedAtCollapse
      framework.collapseSpacetime ∧
    framework.integratedFluxIndependentOfAdmissibleRenormalization
      framework.regularRenormalization framework.exteriorSurface ∧
    framework.outwardFluxEqualsThermalEmission
      framework.outwardFlux framework.emittedSpectrum ∧
    framework.inwardFluxIsNegativeBalance
      framework.inwardFlux framework.outwardFlux ∧
    framework.negativeInwardFluxDecreasesHorizonArea
      framework.inwardFlux framework.eventHorizon

theorem conserved_integrated_flux_gives_negative_horizon_energy
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.BackreactionSetup)
    (calculation : framework.BackreactionCalculation) :
    framework.BackreactionResult :=
  calculation thermal setup

def EvaporationSetup (framework : CollapseFramework T) : Prop :=
  framework.blackHoleMassLargeComparedToPlanckMass framework.finalBlackHole

def EvaporationCalculation (framework : CollapseFramework T) : Prop :=
  framework.BackreactionResult →
    framework.EvaporationSetup →
      framework.evaporationSlowComparedToLightCrossingTime
          framework.finalBlackHole ∧
        framework.quasiStationarySequenceApproximationValid
          framework.finalBlackHole ∧
        framework.positiveOutwardFluxDecreasesMass
          framework.outwardFlux framework.finalBlackHole ∧
        framework.decreasingMassRaisesTemperature
          framework.finalBlackHole framework.hawkingTemperature ∧
        framework.higherTemperatureRaisesEmissionRate
          framework.hawkingTemperature framework.emittedSpectrum ∧
        framework.lifetimeEstimateScalesCubicallyWithMass
          framework.finalBlackHole ∧
        framework.primordialThresholdWouldHaveEvaporatedByPresent
          framework.finalBlackHole ∧
        framework.classicalMetricDescriptionBreaksAtPlanckMass
          framework.finalBlackHole

def EvaporationResult (framework : CollapseFramework T) : Prop :=
  framework.evaporationSlowComparedToLightCrossingTime
      framework.finalBlackHole ∧
    framework.quasiStationarySequenceApproximationValid
      framework.finalBlackHole ∧
    framework.positiveOutwardFluxDecreasesMass
      framework.outwardFlux framework.finalBlackHole ∧
    framework.decreasingMassRaisesTemperature
      framework.finalBlackHole framework.hawkingTemperature ∧
    framework.higherTemperatureRaisesEmissionRate
      framework.hawkingTemperature framework.emittedSpectrum ∧
    framework.lifetimeEstimateScalesCubicallyWithMass
      framework.finalBlackHole ∧
    framework.primordialThresholdWouldHaveEvaporatedByPresent
      framework.finalBlackHole ∧
    framework.classicalMetricDescriptionBreaksAtPlanckMass
      framework.finalBlackHole

theorem quasi_stationary_backreaction_drives_evaporation_to_planck_breakdown
    (framework : CollapseFramework T)
    (backreaction : framework.BackreactionResult)
    (setup : framework.EvaporationSetup)
    (calculation : framework.EvaporationCalculation) :
    framework.EvaporationResult :=
  calculation backreaction setup

/--
The p. 203 thermodynamic identification uses steady thermal emission together
with black-hole mechanics and entropy interpretation.  The later p. 219
renormalized-flux calculation remains a separate backreaction route.
-/
def ThermodynamicSetup (framework : CollapseFramework T) : Prop :=
  framework.blackHoleMechanicalFirstLawAnalogousToThermodynamicFirstLaw
      framework.finalBlackHole ∧
    framework.classicalAreaIncreaseAnalogousToSecondLaw framework.eventHorizon ∧
    framework.blackHoleThermodynamicProcess
      framework.generalizedEntropyProcess ∧
    framework.processActsOnBlackHole
      framework.generalizedEntropyProcess framework.finalBlackHole ∧
    framework.exteriorEntropyAccountDefined
      framework.generalizedEntropyProcess ∧
    framework.blackHoleEntropyAccountDefined
      framework.generalizedEntropyProcess ∧
    framework.entropyExchangeAcrossHorizon
      framework.generalizedEntropyProcess ∧
    framework.statisticalFluctuationsNegligible
      framework.generalizedEntropyProcess

def ThermodynamicInterpretation (framework : CollapseFramework T) : Prop :=
  framework.ThermalResult →
    framework.ThermodynamicSetup →
      framework.steadyEmissionNeededForGeneralizedSecondLaw
          framework.finalBlackHole ∧
        framework.areaQuarterIdentifiedAsBlackHoleEntropy
          framework.eventHorizon framework.blackHoleEntropy ∧
        framework.thermalEmissionCalculatesEntropyCompensation
          framework.generalizedEntropyProcess

def toGeneralizedEntropyBalanceContext
    (framework : CollapseFramework T) :
    PhysicsLogic.Framework.GeneralizedEntropyBalanceContext T.Process where
  selectedProcess := framework.generalizedEntropyProcess
  exteriorEntropyChange := framework.exteriorEntropyChange
  blackHoleEntropyChange := framework.blackHoleEntropyChange
  selectedBlackHoleProcess := fun process =>
    process = framework.generalizedEntropyProcess ∧
      framework.blackHoleThermodynamicProcess process ∧
      framework.processActsOnBlackHole process framework.finalBlackHole
  exteriorEntropyAccountDefined := framework.exteriorEntropyAccountDefined
  blackHoleEntropyAccountDefined := framework.blackHoleEntropyAccountDefined
  entropyExchangeAcrossHorizon := framework.entropyExchangeAcrossHorizon
  statisticalFluctuationsNegligible :=
    framework.statisticalFluctuationsNegligible

def selectedGeneralizedEntropyModel
    (framework : CollapseFramework T) :
    PhysicsLogic.Framework.GeneralizedEntropyBalanceModel T.Process :=
  framework.toGeneralizedEntropyBalanceContext.selectedModel

theorem generalized_entropy_balance_model_retains_paper_semantics
    (framework : CollapseFramework T) :
    framework.toGeneralizedEntropyBalanceContext
      |>.SelectedGeneralizedEntropyBalanceSemanticsAt
        framework.selectedGeneralizedEntropyModel :=
  rfl

def ThermalEntropyCompensationBridge
    (framework : CollapseFramework T) : Prop :=
  framework.thermalEmissionCalculatesEntropyCompensation
      framework.generalizedEntropyProcess →
    (framework.toGeneralizedEntropyBalanceContext
      |>.CompensationInequalityAt
        framework.selectedGeneralizedEntropyModel)

def SharedGeneralizedEntropyConclusionBridge
    (framework : CollapseFramework T) : Prop :=
  (framework.toGeneralizedEntropyBalanceContext
      |>.GeneralizedEntropyNondecreaseAt
        framework.selectedGeneralizedEntropyModel) →
    framework.generalizedEntropyNeverDecreases
      framework.blackHoleEntropy framework.eventHorizon

/-!
The p. 203 thermodynamic identification uses steady late-time thermal emission,
announced on pp. 201-203 and derived by the mode and ray-tracing calculation on
pp. 206-213, before identifying its temperature and the quarter-area black-hole
entropy.  The raw source below retains that logical order.  The heuristic pair
picture is deliberately absent: Hawking presents it as a picture, not the
mathematical justification.  The source contains neither the shared applicable
route nor its nondecrease.
-/
def hawkingGeneralizedEntropyBalanceDerivationObtains
    (framework : CollapseFramework T) :
    HawkingGeneralizedEntropyBalanceDerivation → Prop
  | .steadyThermalEmissionTemperatureAreaEntropyCompensation =>
      framework.SemiclassicalSetup ∧
        framework.SemiclassicalCalculation ∧
          framework.CollapseSetup ∧
            framework.BogoliubovCalculation ∧
              framework.ParticleInterpretation ∧
                framework.ThermalSetup ∧
                  framework.ThermalCalculation ∧
                    framework.ThermodynamicSetup ∧
                      framework.ThermodynamicInterpretation ∧
                        framework.ThermalEntropyCompensationBridge ∧
                          framework.SharedGeneralizedEntropyConclusionBridge

/--
The raw Hawking source derives the thermal spectrum and the paper-local
temperature/area-entropy/generalized-law result without using the heuristic
pair picture as a premise.
-/
theorem
    hawking_source_derivation_exposes_steady_thermal_result
    (framework : CollapseFramework T)
    (source : framework.hawkingGeneralizedEntropyBalanceDerivationObtains
      .steadyThermalEmissionTemperatureAreaEntropyCompensation) :
    framework.ThermalResult := by
  rcases source with
    ⟨semiclassicalSetup, semiclassicalCalculation, collapseSetup,
      bogoliubovCalculation, particleInterpretation, thermalSetup,
      thermalCalculation, _thermodynamicSetup, _thermodynamicInterpretation,
      _compensationBridge, _conclusionBridge⟩
  have semiclassical :=
    framework.curvature_scale_controls_the_semiclassical_approximation
      semiclassicalSetup semiclassicalCalculation
  have creation :=
    framework.collapse_bogoliubov_mixing_creates_outgoing_particles
      semiclassical collapseSetup bogoliubovCalculation particleInterpretation
  have formula :=
    framework
      |>.thermal_calculation_retains_complete_ray_trace_and_thermal_formula
        creation thermalSetup thermalCalculation
  exact
    framework.horizon_ray_tracing_gives_universal_late_time_thermality
      creation thermalSetup formula thermalCalculation

theorem hawking_thermodynamic_setup_realizes_shared_entropy_setup
    (framework : CollapseFramework T)
    (setup : framework.ThermodynamicSetup) :
    framework.toGeneralizedEntropyBalanceContext
      |>.SelectedProcessSetupAt
        framework.selectedGeneralizedEntropyModel := by
  exact
    ⟨⟨rfl, setup.2.2.1, setup.2.2.2.1⟩,
      setup.2.2.2.2.1,
      setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.2⟩

theorem hawking_thermodynamic_setup_realizes_shared_selected_entropy_setup
    (framework : CollapseFramework T)
    (setup : framework.ThermodynamicSetup) :
    framework.toGeneralizedEntropyBalanceContext
      |>.SelectedGeneralizedEntropyBalanceSetupAt
        framework.selectedGeneralizedEntropyModel :=
  ⟨framework.generalized_entropy_balance_model_retains_paper_semantics,
    framework.hawking_thermodynamic_setup_realizes_shared_entropy_setup setup⟩

theorem hawking_thermal_interpretation_realizes_shared_compensation
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.ThermodynamicSetup)
    (interpretation : framework.ThermodynamicInterpretation)
    (bridge : framework.ThermalEntropyCompensationBridge) :
    framework.toGeneralizedEntropyBalanceContext
      |>.CompensationCalculationAt
        framework.selectedGeneralizedEntropyModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨selectedProcess, exterior, blackHoleEntropy, exchange, fluctuations⟩
  rcases selectedProcess with
    ⟨_selectedProcess, thermodynamicProcess, actsOnBlackHole⟩
  rcases setup with
    ⟨mechanicalFirstLaw, areaSecondLaw, _cachedProcess,
      _cachedActsOnBlackHole, _cachedExterior, _cachedBlackHoleEntropy,
      _cachedExchange, _cachedFluctuations⟩
  have localSetup : framework.ThermodynamicSetup :=
    ⟨mechanicalFirstLaw, areaSecondLaw, thermodynamicProcess,
      actsOnBlackHole, exterior, blackHoleEntropy, exchange, fluctuations⟩
  exact bridge (interpretation thermal localSetup).2.2

theorem hawking_inputs_make_shared_generalized_entropy_route_applicable
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.ThermodynamicSetup)
    (interpretation : framework.ThermodynamicInterpretation)
    (bridge : framework.ThermalEntropyCompensationBridge) :
    framework.toGeneralizedEntropyBalanceContext
      |>.GeneralizedEntropyBalanceRouteApplicableAt
        framework.selectedGeneralizedEntropyModel :=
  framework.toGeneralizedEntropyBalanceContext
    |>.inputs_make_generalized_entropy_route_applicable
      framework.generalized_entropy_balance_model_retains_paper_semantics
      (framework
        |>.hawking_thermodynamic_setup_realizes_shared_entropy_setup setup)
      (framework
        |>.hawking_thermal_interpretation_realizes_shared_compensation
          thermal setup interpretation bridge)

/-- The raw steady-emission source constructs the shared compensation route. -/
theorem
    hawking_source_derivation_makes_shared_generalized_entropy_route_applicable
    (framework : CollapseFramework T)
    (source : framework.hawkingGeneralizedEntropyBalanceDerivationObtains
      .steadyThermalEmissionTemperatureAreaEntropyCompensation) :
    framework.toGeneralizedEntropyBalanceContext
      |>.GeneralizedEntropyBalanceRouteApplicableAt
        framework.selectedGeneralizedEntropyModel := by
  have thermal :=
    framework.hawking_source_derivation_exposes_steady_thermal_result source
  rcases source with
    ⟨_semiclassicalSetup, _semiclassicalCalculation, _collapseSetup,
      _bogoliubovCalculation, _particleInterpretation, _thermalSetup,
      _thermalCalculation, thermodynamicSetup, thermodynamicInterpretation,
      compensationBridge, _conclusionBridge⟩
  exact
    framework.hawking_inputs_make_shared_generalized_entropy_route_applicable
      thermal thermodynamicSetup thermodynamicInterpretation compensationBridge

/--
Hawking's calculated steady thermal emission and temperature/area-entropy
identification source-sensitively explain the selected generalized nondecrease.
-/
theorem
    hawking_source_derivation_realizes_source_structural_generalized_entropy_balance_explanation
    (framework : CollapseFramework T)
    (source : framework.hawkingGeneralizedEntropyBalanceDerivationObtains
      .steadyThermalEmissionTemperatureAreaEntropyCompensation) :
    framework.toGeneralizedEntropyBalanceContext
      |>.DirectSourceStructuralGeneralizedEntropyBalanceExplanationAt
        framework.selectedGeneralizedEntropyModel
          .steadyThermalEmissionTemperatureAreaEntropyCompensation
            framework.hawkingGeneralizedEntropyBalanceDerivationObtains :=
  framework.toGeneralizedEntropyBalanceContext
    |>.source_derivation_and_applicable_route_realize_source_structural_generalized_entropy_balance_explanation
      .steadyThermalEmissionTemperatureAreaEntropyCompensation
      framework.hawkingGeneralizedEntropyBalanceDerivationObtains
      source
      (framework
        |>.hawking_source_derivation_makes_shared_generalized_entropy_route_applicable
          source)

theorem hawking_thermodynamic_route_establishes_shared_entropy_balance
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.ThermodynamicSetup)
    (interpretation : framework.ThermodynamicInterpretation)
    (bridge : framework.ThermalEntropyCompensationBridge) :
    framework.toGeneralizedEntropyBalanceContext
      |>.EstablishedGeneralizedEntropyBalanceAt
        framework.selectedGeneralizedEntropyModel :=
  framework.toGeneralizedEntropyBalanceContext
    |>.applicable_route_establishes_generalized_entropy_balance
      (framework
        |>.hawking_inputs_make_shared_generalized_entropy_route_applicable
          thermal setup interpretation bridge)

/--
Hawking's selected thermodynamic process directly realizes the shared
generalized-entropy balance: the process setup, entropy accounts, steady
emission compensation, and checked nondecrease all hold at one named paper
model.

Primary-source anchor: journal p. 203, where steady thermal emission together
with the temperature and quarter-area entropy identifications confirms the
generalized second law.
-/
theorem hawking_thermodynamic_route_exhibits_nonvacuous_shared_entropy_balance
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.ThermodynamicSetup)
    (interpretation : framework.ThermodynamicInterpretation)
    (bridge : framework.ThermalEntropyCompensationBridge) :
    framework.selectedGeneralizedEntropyModel
      |>.NonvacuousGeneralizedEntropyBalanceAt :=
  framework.toGeneralizedEntropyBalanceContext
    |>.established_balance_exhibits_nonvacuous_generalized_entropy_balance
      (framework.hawking_thermodynamic_route_establishes_shared_entropy_balance
        thermal setup interpretation bridge)

/--
Hawking's steady-emission balance realizes the same neutral foundation claim
for the selected thermodynamic process: admissibility, defined entropy
accounts, statistical scope, and nonnegative combined entropy change all hold.
This does not manufacture an ensemble or all-trajectory law.

Primary-source anchor: journal p. 203.
-/
theorem hawking_emission_realizes_nonvacuous_statistical_second_law
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.ThermodynamicSetup)
    (interpretation : framework.ThermodynamicInterpretation)
    (bridge : framework.ThermalEntropyCompensationBridge) :
    framework.selectedGeneralizedEntropyModel
      |>.toStatisticalEntropyChangeContext
      |>.NonvacuousStatisticalSecondLawAt
        framework.generalizedEntropyProcess () := by
  have law :=
    framework.toGeneralizedEntropyBalanceContext
      |>.established_balance_realizes_nonvacuous_statistical_second_law
        (framework.hawking_thermodynamic_route_establishes_shared_entropy_balance
          thermal setup interpretation bridge)
  simpa [selectedGeneralizedEntropyModel,
    PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.selectedModel,
    PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.modelAt,
    toGeneralizedEntropyBalanceContext] using law

def toGeneralizedEntropyInterpretation
    (framework : CollapseFramework T) :
    PhysicsLogic.Framework.GeneralizedEntropyBalanceInterpretation
      (CollapseFramework T) T.Process T.Process where
  theoryUsesBalanceModel := fun theory model =>
    theory = framework ∧
      model = framework.selectedGeneralizedEntropyModel
  balanceModelRepresentsWorld := fun model world =>
    model = framework.selectedGeneralizedEntropyModel ∧
      world = framework.generalizedEntropyProcess
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toGeneralizedEntropyBalanceContext.claimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.generalizedEntropyProcess ∧
      framework.toGeneralizedEntropyBalanceContext.claimHoldsAt model claim

def GeneralizedEntropyGrounding
    (framework : CollapseFramework T) : Prop :=
  ∀ claim,
    framework.toGeneralizedEntropyBalanceContext.claimHoldsAt
        framework.selectedGeneralizedEntropyModel claim →
      framework.toGeneralizedEntropyInterpretation.theoryClaim
          framework framework.selectedGeneralizedEntropyModel claim ∧
        framework.toGeneralizedEntropyInterpretation.physicalClaim
          framework.generalizedEntropyProcess
            framework.selectedGeneralizedEntropyModel claim

theorem hawking_entropy_model_inputs_establish_theory_model_grounding
    (framework : CollapseFramework T)
    (setup : framework.ThermodynamicSetup)
    (grounding : framework.GeneralizedEntropyGrounding) :
    framework.toGeneralizedEntropyBalanceContext.TheoryModelGroundingAt
      framework.toGeneralizedEntropyInterpretation
        framework framework.generalizedEntropyProcess
          framework.selectedGeneralizedEntropyModel := by
  apply
    framework.toGeneralizedEntropyBalanceContext
      |>.theory_model_inputs_establish_grounding
        framework.toGeneralizedEntropyInterpretation
  · exact
      framework
        |>.hawking_thermodynamic_setup_realizes_shared_selected_entropy_setup
          setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro claim modelClaim
    exact (grounding claim modelClaim).1
  · intro claim modelClaim
    exact (grounding claim modelClaim).2

theorem hawking_thermodynamic_route_establishes_grounded_entropy_balance
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.ThermodynamicSetup)
    (interpretation : framework.ThermodynamicInterpretation)
    (bridge : framework.ThermalEntropyCompensationBridge)
    (grounding : framework.GeneralizedEntropyGrounding) :
    framework.toGeneralizedEntropyBalanceContext
      |>.TheoryModelGroundedGeneralizedEntropyBalanceAt
        framework.toGeneralizedEntropyInterpretation
          framework framework.generalizedEntropyProcess
            framework.selectedGeneralizedEntropyModel := by
  have established :=
    framework.hawking_thermodynamic_route_establishes_shared_entropy_balance
      thermal setup interpretation bridge
  exact
    framework.toGeneralizedEntropyBalanceContext
      |>.established_balance_and_grounding_establish_grounded_balance
        framework.toGeneralizedEntropyInterpretation
        established
        (framework
          |>.hawking_entropy_model_inputs_establish_theory_model_grounding
            setup grounding)

theorem grounded_hawking_balance_transfers_every_shared_claim
    (framework : CollapseFramework T)
    (grounded :
      framework.toGeneralizedEntropyBalanceContext
        |>.TheoryModelGroundedGeneralizedEntropyBalanceAt
          framework.toGeneralizedEntropyInterpretation
          framework framework.generalizedEntropyProcess
            framework.selectedGeneralizedEntropyModel) :
    ∀ claim,
      (framework.toGeneralizedEntropyBalanceContext.toTheoryModelContext
        framework.toGeneralizedEntropyInterpretation).theoryEntails
          (PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.balanceTheoryAt
            framework framework.selectedGeneralizedEntropyModel)
          claim () ∧
        (framework.toGeneralizedEntropyBalanceContext.toTheoryModelContext
          framework.toGeneralizedEntropyInterpretation).trueIn
          (PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.balanceWorldAt
            framework.generalizedEntropyProcess
              framework.selectedGeneralizedEntropyModel)
          claim () :=
  framework.toGeneralizedEntropyBalanceContext
    |>.grounded_balance_transfers_all_claims_to_theory_and_world
      framework.toGeneralizedEntropyInterpretation grounded

def ThermodynamicResult (framework : CollapseFramework T) : Prop :=
  framework.steadyEmissionNeededForGeneralizedSecondLaw
      framework.finalBlackHole ∧
    framework.areaQuarterIdentifiedAsBlackHoleEntropy
      framework.eventHorizon framework.blackHoleEntropy ∧
    framework.thermalEmissionCalculatesEntropyCompensation
      framework.generalizedEntropyProcess ∧
    framework.generalizedEntropyNeverDecreases
      framework.blackHoleEntropy framework.eventHorizon

theorem thermal_emission_supports_black_hole_entropy_and_generalized_second_law
    (framework : CollapseFramework T)
    (thermal : framework.ThermalResult)
    (setup : framework.ThermodynamicSetup)
    (interpretation : framework.ThermodynamicInterpretation)
    (compensationBridge : framework.ThermalEntropyCompensationBridge)
    (conclusionBridge : framework.SharedGeneralizedEntropyConclusionBridge) :
    framework.ThermodynamicResult := by
  have interpreted := interpretation thermal setup
  have shared :=
    framework.hawking_thermodynamic_route_establishes_shared_entropy_balance
      thermal setup interpretation compensationBridge
  exact
    ⟨interpreted.1, interpreted.2.1, interpreted.2.2,
      conclusionBridge
        (framework.toGeneralizedEntropyBalanceContext
          |>.established_balance_exposes_nondecrease shared)⟩

/--
The complete typed source exposes both Hawking's calculated thermal result and
his paper-local thermodynamic conclusion.  This theorem is downstream of the
shared source explanation; neither result is stored inside the source token.
-/
theorem
    hawking_source_derivation_exposes_thermal_and_thermodynamic_results
    (framework : CollapseFramework T)
    (source : framework.hawkingGeneralizedEntropyBalanceDerivationObtains
      .steadyThermalEmissionTemperatureAreaEntropyCompensation) :
    framework.ThermalResult ∧ framework.ThermodynamicResult := by
  have thermal :=
    framework.hawking_source_derivation_exposes_steady_thermal_result source
  rcases source with
    ⟨_semiclassicalSetup, _semiclassicalCalculation, _collapseSetup,
      _bogoliubovCalculation, _particleInterpretation, _thermalSetup,
      _thermalCalculation, thermodynamicSetup, thermodynamicInterpretation,
      compensationBridge, conclusionBridge⟩
  exact
    ⟨thermal,
      framework
        |>.thermal_emission_supports_black_hole_entropy_and_generalized_second_law
          thermal thermodynamicSetup thermodynamicInterpretation
            compensationBridge conclusionBridge⟩

def EndpointSetup (framework : CollapseFramework T) : Prop :=
  framework.noNegativeMassNakedSingularityEndpoint
    framework.disappearanceEndpoint

def EndpointExpectation (framework : CollapseFramework T) : Prop :=
  framework.EvaporationResult →
    framework.EndpointSetup →
      framework.endpointExpectedToBeDisappearance
          framework.finalBlackHole framework.disappearanceEndpoint ∧
        framework.baryonToPhotonExplanationSpeculated
          framework.disappearanceEndpoint

def EndpointAssessment (framework : CollapseFramework T) : Prop :=
  framework.endpointExpectedToBeDisappearance
      framework.finalBlackHole framework.disappearanceEndpoint ∧
    framework.baryonToPhotonExplanationSpeculated
      framework.disappearanceEndpoint

theorem planck_scale_endpoint_remains_a_qualified_expectation
    (framework : CollapseFramework T)
    (evaporation : framework.EvaporationResult)
    (setup : framework.EndpointSetup)
    (expectation : framework.EndpointExpectation) :
    framework.EndpointAssessment :=
  expectation evaporation setup

def CompleteScopedResult (framework : CollapseFramework T) : Prop :=
  framework.SemiclassicalResult ∧
    framework.ParticleCreationResult ∧
    framework.ParticleContentRelativityResult ∧
    framework.ThermalResult ∧
    framework.SpeciesResult ∧
    framework.RotationChargeResult ∧
    framework.HeuristicPictureResult ∧
    framework.BackreactionResult ∧
    framework.EvaporationResult ∧
    framework.ThermodynamicResult ∧
    framework.EndpointAssessment

theorem independent_routes_establish_complete_scoped_result
    (framework : CollapseFramework T)
    (semiclassical : framework.SemiclassicalResult)
    (creation : framework.ParticleCreationResult)
    (particleContent : framework.ParticleContentRelativityResult)
    (thermal : framework.ThermalResult)
    (species : framework.SpeciesResult)
    (rotationCharge : framework.RotationChargeResult)
    (heuristicPicture : framework.HeuristicPictureResult)
    (backreaction : framework.BackreactionResult)
    (evaporation : framework.EvaporationResult)
    (thermodynamics : framework.ThermodynamicResult)
    (endpoint : framework.EndpointAssessment) :
    framework.CompleteScopedResult :=
  ⟨semiclassical, creation, particleContent, thermal, species, rotationCharge,
    heuristicPicture,
    backreaction, evaporation, thermodynamics, endpoint⟩

namespace Countermodels

structure ReducedThermalFormulaReadout where
  selectedFrequencyValue : Real
  surfaceGravityValue : Real
  alphaNormValue : Real
  betaNormValue : Real
  greybodyAbsorptionFractionValue : Real
  claimedOccupationValue : Real

def namedThermalFactorWithoutEquationsTwoTwentyEightAndTwentyNine
    (readout : ReducedThermalFormulaReadout) : Prop :=
  0 < readout.selectedFrequencyValue /\
    0 < readout.surfaceGravityValue /\
      0 ≤ readout.alphaNormValue /\
        0 ≤ readout.betaNormValue /\
          0 ≤ readout.greybodyAbsorptionFractionValue /\
            readout.greybodyAbsorptionFractionValue ≤ 1 /\
              0 ≤ readout.claimedOccupationValue

def retainsEquationsTwoTwentyEightAndTwentyNine
    (readout : ReducedThermalFormulaReadout) : Prop :=
  readout.alphaNormValue =
      Real.exp
          (Real.pi * readout.selectedFrequencyValue /
            readout.surfaceGravityValue) *
        readout.betaNormValue /\
    readout.claimedOccupationValue =
      readout.greybodyAbsorptionFractionValue /
        (Real.exp
            (2 * Real.pi * readout.selectedFrequencyValue /
              readout.surfaceGravityValue) -
          1)

def wrongThermalFactorReadout : ReducedThermalFormulaReadout where
  selectedFrequencyValue := 1
  surfaceGravityValue := 1
  alphaNormValue := 0
  betaNormValue := 1
  greybodyAbsorptionFractionValue := 1
  claimedOccupationValue := 0

theorem
    named_thermal_factor_does_not_supply_equations_two_twenty_eight_and_twenty_nine :
    namedThermalFactorWithoutEquationsTwoTwentyEightAndTwentyNine
        wrongThermalFactorReadout /\
      ¬retainsEquationsTwoTwentyEightAndTwentyNine
        wrongThermalFactorReadout := by
  constructor
  · norm_num [namedThermalFactorWithoutEquationsTwoTwentyEightAndTwentyNine,
      wrongThermalFactorReadout]
  · intro formulas
    have coefficientRatio := formulas.1
    have positiveExponential : 0 < Real.exp Real.pi := Real.exp_pos _
    norm_num [wrongThermalFactorReadout] at coefficientRatio
    linarith

structure ReducedLatePacketReadout where
  selectedFrequencyValue : Real
  surfaceGravityValue : Real
  affineScaleValue : Real
  retardedTimeValue : Real
  affineParameterValue : Real
  packetWidthValue : Real
  incomingFrequencyValue : Real

def ExponentialHorizonRayTraceAt
    (readout : ReducedLatePacketReadout) : Prop :=
  0 < readout.selectedFrequencyValue /\
    0 < readout.surfaceGravityValue /\
      0 < readout.affineScaleValue /\
        readout.affineParameterValue =
          -readout.affineScaleValue *
            Real.exp
              (-readout.surfaceGravityValue * readout.retardedTimeValue)

def LateTimeHighFrequencyWavePacketAt
    (readout : ReducedLatePacketReadout) : Prop :=
  0 < readout.packetWidthValue /\
    readout.selectedFrequencyValue < readout.incomingFrequencyValue

def rayTraceWithoutLatePacket : ReducedLatePacketReadout where
  selectedFrequencyValue := 1
  surfaceGravityValue := 1
  affineScaleValue := 1
  retardedTimeValue := 0
  affineParameterValue := -1
  packetWidthValue := 0
  incomingFrequencyValue := 0

theorem exponential_horizon_ray_trace_does_not_supply_late_time_wave_packet :
    ExponentialHorizonRayTraceAt rayTraceWithoutLatePacket /\
      ¬LateTimeHighFrequencyWavePacketAt rayTraceWithoutLatePacket := by
  norm_num [ExponentialHorizonRayTraceAt,
    LateTimeHighFrequencyWavePacketAt, rayTraceWithoutLatePacket]

structure ReducedCollapseProductionReadout where
  incomingVacuumOccupationValue : Real
  betaNormSquareValue : Real
  outgoingOccupationValue : Real
  finalMetricTimeDerivativeValue : Real
  collapseMixingValue : Real

def BogoliubovExpansionAt
    (readout : ReducedCollapseProductionReadout) : Prop :=
  readout.incomingVacuumOccupationValue = 0 /\
    0 ≤ readout.betaNormSquareValue /\
      readout.outgoingOccupationValue = readout.betaNormSquareValue

def OutgoingParticleCreationAt
    (readout : ReducedCollapseProductionReadout) : Prop :=
  0 < readout.betaNormSquareValue /\
    0 < readout.outgoingOccupationValue

def StationaryFinalGeometryAt
    (readout : ReducedCollapseProductionReadout) : Prop :=
  readout.finalMetricTimeDerivativeValue = 0

def CollapseMixingRouteAt
    (readout : ReducedCollapseProductionReadout) : Prop :=
  0 < readout.collapseMixingValue

def stationaryExpansionWithoutCreation :
    ReducedCollapseProductionReadout where
  incomingVacuumOccupationValue := 0
  betaNormSquareValue := 0
  outgoingOccupationValue := 0
  finalMetricTimeDerivativeValue := 0
  collapseMixingValue := 0

theorem a_bogoliubov_expansion_does_not_by_itself_establish_creation :
    BogoliubovExpansionAt stationaryExpansionWithoutCreation /\
      ¬OutgoingParticleCreationAt stationaryExpansionWithoutCreation := by
  norm_num [BogoliubovExpansionAt, OutgoingParticleCreationAt,
    stationaryExpansionWithoutCreation]

theorem stationary_final_geometry_does_not_remove_the_collapse_route :
    StationaryFinalGeometryAt stationaryExpansionWithoutCreation /\
      ¬CollapseMixingRouteAt stationaryExpansionWithoutCreation := by
  norm_num [StationaryFinalGeometryAt, CollapseMixingRouteAt,
    stationaryExpansionWithoutCreation]

structure ReducedPairThermalReadout where
  positivePairEnergyValue : Real
  negativePairEnergyValue : Real
  pairSeparationValue : Real
  selectedFrequencyValue : Real
  surfaceGravityValue : Real
  greybodyAbsorptionFractionValue : Real
  claimedOccupationValue : Real

def HeuristicPairPictureAt
    (readout : ReducedPairThermalReadout) : Prop :=
  0 < readout.positivePairEnergyValue /\
    readout.negativePairEnergyValue < 0 /\
      readout.positivePairEnergyValue + readout.negativePairEnergyValue =
        0 /\
        0 < readout.pairSeparationValue

def ThermalOccupationCalculationAt
    (readout : ReducedPairThermalReadout) : Prop :=
  0 < readout.selectedFrequencyValue /\
    0 < readout.surfaceGravityValue /\
      0 ≤ readout.greybodyAbsorptionFractionValue /\
        readout.greybodyAbsorptionFractionValue ≤ 1 /\
          readout.claimedOccupationValue =
            readout.greybodyAbsorptionFractionValue /
              (Real.exp
                  (2 * Real.pi * readout.selectedFrequencyValue /
                    readout.surfaceGravityValue) -
                1)

def pairPictureWithoutThermalCalculation : ReducedPairThermalReadout where
  positivePairEnergyValue := 1
  negativePairEnergyValue := -1
  pairSeparationValue := 1
  selectedFrequencyValue := 1
  surfaceGravityValue := 1
  greybodyAbsorptionFractionValue := 1
  claimedOccupationValue := 0

theorem the_heuristic_pair_picture_does_not_supply_the_thermal_calculation :
    HeuristicPairPictureAt pairPictureWithoutThermalCalculation /\
      ¬ThermalOccupationCalculationAt
        pairPictureWithoutThermalCalculation := by
  constructor
  · norm_num [HeuristicPairPictureAt, pairPictureWithoutThermalCalculation]
  · intro thermal
    have occupation := thermal.2.2.2.2
    have exponentialAboveOne : 1 < Real.exp (2 * Real.pi) := by
      exact (Real.one_lt_exp_iff).2 (by positivity)
    have denominatorPositive : 0 < Real.exp (2 * Real.pi) - 1 := by
      linarith
    have positiveOccupation :
        0 < (1 : Real) / (Real.exp (2 * Real.pi) - 1) := by
      positivity
    norm_num [pairPictureWithoutThermalCalculation] at occupation
    linarith

structure ReducedIntegratedFluxReadout where
  outgoingFluxValue : Real
  firstLocalEnergyDensityValue : Real
  secondLocalEnergyDensityValue : Real
  alternativeFirstLocalEnergyDensityValue : Real
  alternativeSecondLocalEnergyDensityValue : Real

def OutgoingThermalFluxAt
    (readout : ReducedIntegratedFluxReadout) : Prop :=
  0 < readout.outgoingFluxValue /\
    readout.firstLocalEnergyDensityValue +
        readout.secondLocalEnergyDensityValue =
      readout.outgoingFluxValue /\
      readout.alternativeFirstLocalEnergyDensityValue +
          readout.alternativeSecondLocalEnergyDensityValue =
        readout.outgoingFluxValue

def LocalStressEnergyFixedAt
    (readout : ReducedIntegratedFluxReadout) : Prop :=
  readout.firstLocalEnergyDensityValue =
      readout.alternativeFirstLocalEnergyDensityValue /\
    readout.secondLocalEnergyDensityValue =
      readout.alternativeSecondLocalEnergyDensityValue

def sameOutgoingFluxWithDifferentLocalStress :
    ReducedIntegratedFluxReadout where
  outgoingFluxValue := 2
  firstLocalEnergyDensityValue := 2
  secondLocalEnergyDensityValue := 0
  alternativeFirstLocalEnergyDensityValue := 1
  alternativeSecondLocalEnergyDensityValue := 1

theorem outgoing_thermal_flux_does_not_by_itself_fix_local_stress_energy :
    OutgoingThermalFluxAt sameOutgoingFluxWithDifferentLocalStress /\
      ¬LocalStressEnergyFixedAt
        sameOutgoingFluxWithDifferentLocalStress := by
  norm_num [OutgoingThermalFluxAt, LocalStressEnergyFixedAt,
    sameOutgoingFluxWithDifferentLocalStress]

structure ReducedEvaporationReadout where
  blackHoleMassValue : Real
  planckMassValue : Real
  dynamicalTimeValue : Real
  evolutionTimeValue : Real
  endpointCurvatureValue : Real
  planckCurvatureValue : Real

def QuasiStationaryEvaporationAt
    (readout : ReducedEvaporationReadout) : Prop :=
  0 < readout.planckMassValue /\
    readout.planckMassValue < readout.blackHoleMassValue /\
      0 < readout.dynamicalTimeValue /\
        readout.dynamicalTimeValue < readout.evolutionTimeValue

def ControlledClassicalEndpointAt
    (readout : ReducedEvaporationReadout) : Prop :=
  0 < readout.planckCurvatureValue /\
    readout.endpointCurvatureValue < readout.planckCurvatureValue

def quasiStationaryWithoutControlledEndpoint : ReducedEvaporationReadout where
  blackHoleMassValue := 2
  planckMassValue := 1
  dynamicalTimeValue := 1
  evolutionTimeValue := 2
  endpointCurvatureValue := 2
  planckCurvatureValue := 1

theorem quasi_stationary_evaporation_does_not_determine_the_planck_endpoint :
    QuasiStationaryEvaporationAt quasiStationaryWithoutControlledEndpoint /\
      ¬ControlledClassicalEndpointAt
        quasiStationaryWithoutControlledEndpoint := by
  norm_num [QuasiStationaryEvaporationAt, ControlledClassicalEndpointAt,
    quasiStationaryWithoutControlledEndpoint]

structure ReducedThermalEntropyReadout where
  hawkingTemperatureValue : Real
  emittedEnergyValue : Real
  exteriorEntropyChangeValue : Real
  blackHoleEntropyChangeValue : Real

def ThermalEmissionAt
    (readout : ReducedThermalEntropyReadout) : Prop :=
  0 < readout.hawkingTemperatureValue /\
    0 < readout.emittedEnergyValue

def GeneralizedEntropyNondecreaseAt
    (readout : ReducedThermalEntropyReadout) : Prop :=
  0 ≤ readout.exteriorEntropyChangeValue +
    readout.blackHoleEntropyChangeValue

def thermalEmissionWithoutEntropyCompensation :
    ReducedThermalEntropyReadout where
  hawkingTemperatureValue := 1
  emittedEnergyValue := 1
  exteriorEntropyChangeValue := 1
  blackHoleEntropyChangeValue := -2

theorem thermal_emission_does_not_by_itself_prove_the_generalized_second_law :
    ThermalEmissionAt thermalEmissionWithoutEntropyCompensation /\
      ¬GeneralizedEntropyNondecreaseAt
        thermalEmissionWithoutEntropyCompensation := by
  norm_num [ThermalEmissionAt, GeneralizedEntropyNondecreaseAt,
    thermalEmissionWithoutEntropyCompensation]

end Countermodels

end CollapseFramework

end PhysicsLogic.Papers.Hawking1975
