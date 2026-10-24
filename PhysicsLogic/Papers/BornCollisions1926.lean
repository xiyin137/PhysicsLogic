import PhysicsLogic.Framework.AmplitudeOutcomeProbability
import PhysicsLogic.Philosophy.Probability
import PhysicsLogic.Philosophy.ProbabilityRoles
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Born's 1926 Collision Paper

This module parses Max Born's full paper *Quantenmechanik der
Stossvorgaenge*. It keeps distinct the discrete-state frequency rule, the
continuum limit, one-dimensional channel and flux calculations,
three-dimensional directional scattering, elastic and inelastic collision
routes, threshold consequences, the qualified dipole approximation,
experimental support, practical indeterminism, and the open radiation
extension.

Fourier analysis, Green-function asymptotics, perturbation series, flux
identities, channel equations, matrix-element formulas, and numerical or
experimental assessments remain explicit proposition-valued hypotheses.
The displayed amplitude-to-weight formulas of equations (4), (19), (9),
(10), and (11) are retained as value-level propositions. Lean checks only
the logical consequences Born draws from those inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BornCollisions1926

open PhysicsLogic.Philosophy.Probability
open PhysicsLogic.Philosophy.ProbabilityRoles
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe u

inductive BornTheory where
  | schrodingerCollisionMechanics

inductive BornWorld where
  | selectedElectronAtomCollision

/-- Typed name for Born's asymptotic elastic-scattering probability route. -/
inductive BornAmplitudeProbabilityDerivation where
  | asymptoticElasticScattering
deriving DecidableEq, Repr

structure BornTypes where
  Description : Type u
  System : Type u
  Ensemble : Type u
  Particle : Type u
  AtomicTarget : Type u
  Field : Type u
  State : Type u
  Basis : Type u
  Mode : Type u
  Amplitude : Type u
  Weight : Type u
  Energy : Type u
  MomentumCell : Type u
  Channel : Type u
  Direction : Type u
  Potential : Type u
  Equation : Type u
  Approximation : Type u
  Coefficient : Type u
  Evidence : Type u
  Parameter : Type u
  Regime : Type u

structure BornFramework (T : BornTypes) where
  selectedDescription : T.Description
  selectedSystem : T.System
  selectedEnsemble : T.Ensemble
  selectedElectron : T.Particle
  selectedAtom : T.AtomicTarget
  guidingField : T.Field
  radiationField : T.Field
  periodicState : T.State
  continuumState : T.State
  initialAtomicState : T.State
  finalAtomicState : T.State
  stationaryBasis : T.Basis
  periodicMode : T.Mode
  continuumMode : T.Mode
  periodicAmplitude : T.Amplitude
  continuumAmplitude : T.Amplitude
  incomingAmplitude : T.Amplitude
  reflectedAmplitude : T.Amplitude
  transmittedAmplitude : T.Amplitude
  directionalAmplitude : T.Amplitude
  elasticAmplitude : T.Amplitude
  inelasticAmplitude : T.Amplitude
  periodicWeight : T.Weight
  continuumWeight : T.Weight
  directionalWeight : T.Weight
  elasticWeight : T.Weight
  inelasticWeight : T.Weight
  initialElectronEnergy : T.Energy
  aboveFirstThresholdElectronEnergy : T.Energy
  finalElectronEnergy : T.Energy
  atomicEnergyJump : T.Energy
  selectedMomentumCell : T.MomentumCell
  incomingChannel : T.Channel
  reflectedChannel : T.Channel
  transmittedChannel : T.Channel
  elasticChannel : T.Channel
  inelasticChannel : T.Channel
  selectedDirection : T.Direction
  interactionPotential : T.Potential
  waveEquation : T.Equation
  channelEquation : T.Equation
  firstBornApproximation : T.Approximation
  dipoleApproximation : T.Approximation
  higherOrderApproximation : T.Approximation
  inducedRadiationCoefficient : T.Coefficient
  selectedEvidence : T.Evidence
  hiddenPhaseParameter : T.Parameter
  periodicRegime : T.Regime
  continuumRegime : T.Regime
  asymptoticRegime : T.Regime
  dipoleRegime : T.Regime
  nonstationaryRegime : T.Regime

  amplitudeValueAt : T.Amplitude -> Complex
  weightValueAt : T.Weight -> Real
  waveNumberValueAt : T.State -> Real
  channelWaveNumberValueAt : T.Channel -> Real
  energyValueAt : T.Energy -> Real
  planckConstantValue : Real
  electronMassValue : Real
  solidAngleElementValueAt : T.Direction -> Real

  validity : ValidityContext T.Description T.Regime
  systemDescribedAt :
    T.System -> T.Description -> T.Regime -> Prop
  ensembleOfSystemsAt :
    T.Ensemble -> T.System -> T.Regime -> Prop
  particleAndAtomInSystemAt :
    T.Particle -> T.AtomicTarget -> T.System -> T.Regime -> Prop
  stateSelectedAt :
    T.State -> T.System -> T.Regime -> Prop

  basisNormalizedAt : T.Basis -> T.Regime -> Prop
  basisCompleteAt : T.Basis -> T.Regime -> Prop
  modeBelongsToBasisAt :
    T.Mode -> T.Basis -> T.Regime -> Prop
  amplitudeIsCoefficientOfModeAt :
    T.Amplitude -> T.Mode -> T.State -> T.Basis -> T.Regime -> Prop
  weightRepresentsStateFrequencyAt :
    T.Weight -> T.State -> T.Ensemble -> T.Regime -> Prop
  stateWeightsAddAt :
    T.Ensemble -> T.Basis -> T.Regime -> Prop
  meanEnergyCalculatedFromWeightsAt :
    T.Ensemble -> T.Basis -> T.Regime -> Prop

  continuumModeAt : T.Mode -> T.Regime -> Prop
  meanNormalizationCalculatedAt :
    T.Mode -> T.Regime -> Prop
  finitePeriodicLimitFixesCellAt :
    T.MomentumCell -> T.Mode -> T.Regime -> Prop
  momentumCellHasUnitWeightAt :
    T.MomentumCell -> T.Regime -> Prop
  continuumWeightRepresentsMomentumFrequencyAt :
    T.Weight -> T.MomentumCell -> T.State -> T.Ensemble ->
      T.Regime -> Prop
  incomingDistributionKnownAt :
    T.Weight -> T.Channel -> T.State -> T.Regime -> Prop
  stationaryParticleCurrentAt :
    T.Ensemble -> T.Regime -> Prop

  waveEquationDescribesPotentialScatteringAt :
    T.Equation -> T.Potential -> T.System -> T.Regime -> Prop
  potentialDecaysFasterThanInverseSquareAt :
    T.Potential -> T.Regime -> Prop
  perturbationSeriesConvergesAt :
    T.Equation -> T.Potential -> T.Regime -> Prop
  incomingChannelAt :
    T.Channel -> T.Amplitude -> T.Regime -> Prop
  outgoingChannelAt :
    T.Channel -> T.Amplitude -> T.Regime -> Prop
  asymptoticChannelDecompositionAt :
    T.Equation -> T.Channel -> T.Channel -> T.Channel ->
      T.Regime -> Prop
  outgoingAmplitudesCalculatedFromIncomingAt :
    T.Amplitude -> T.Amplitude -> T.Amplitude -> T.Regime -> Prop
  waveEnergyFluxCalculatedAt :
    T.Equation -> T.Regime -> Prop
  incomingIntensitySplitsAt :
    T.Amplitude -> T.Amplitude -> T.Amplitude -> T.Regime -> Prop
  particleOutcomeAlternativeAt :
    T.Channel -> T.Channel -> T.Channel -> T.Regime -> Prop
  outcomeProbabilitiesSumToOneAt :
    T.Channel -> T.Channel -> T.Regime -> Prop

  threeDimensionalFreeMotionAt :
    T.State -> T.Regime -> Prop
  directionSelectedAt :
    T.Direction -> T.System -> T.Regime -> Prop
  sphericalAsymptoticCalculatedAt :
    T.State -> T.Direction -> T.Amplitude -> T.Regime -> Prop
  amplitudeDirectionDependentAt :
    T.Amplitude -> T.Direction -> T.Regime -> Prop
  directionalWeightCalculatedAt :
    T.Weight -> T.Amplitude -> T.Direction -> T.Regime -> Prop
  directionalWeightRepresentsParticleFrequencyAt :
    T.Weight -> T.Direction -> T.Ensemble -> T.Regime -> Prop

  elasticCollisionAt :
    T.Particle -> T.AtomicTarget -> T.Channel -> T.Regime -> Prop
  firstBornApproximationAdmissibleAt :
    T.Approximation -> T.Potential -> T.Regime -> Prop
  elasticAmplitudeCalculatedAt :
    T.Amplitude -> T.Approximation -> T.Potential ->
      T.Direction -> T.Regime -> Prop
  elasticWeightCalculatedAt :
    T.Weight -> T.Amplitude -> T.Direction -> T.Regime -> Prop
  elasticWeightRepresentsScatteringProbabilityAt :
    T.Weight -> T.Channel -> T.Direction -> T.Regime -> Prop
  particleNumberConservedAt :
    T.Channel -> T.Regime -> Prop

  atomStationarySpectrumKnownAt :
    T.AtomicTarget -> T.Basis -> T.Regime -> Prop
  atomicStateInBasisAt :
    T.State -> T.AtomicTarget -> T.Basis -> T.Regime -> Prop
  interactionMatrixElementAt :
    T.Potential -> T.State -> T.State -> T.Regime -> Prop
  channelEquationDerivedAt :
    T.Equation -> T.State -> T.State -> T.Potential ->
      T.Regime -> Prop
  channelEquationReducesToScatteringMethodAt :
    T.Equation -> T.Approximation -> T.Regime -> Prop
  channelEnergyBalanceAt :
    T.Energy -> T.Energy -> T.Energy -> T.Channel ->
      T.Regime -> Prop
  inelasticAmplitudeCalculatedAt :
    T.Amplitude -> T.Equation -> T.Channel -> T.Direction ->
      T.Regime -> Prop
  inelasticWeightCalculatedAt :
    T.Weight -> T.Amplitude -> T.Channel -> T.Direction ->
      T.Regime -> Prop
  inelasticWeightRepresentsTransitionProbabilityAt :
    T.Weight -> T.State -> T.State -> T.Channel -> T.Direction ->
      T.Regime -> Prop

  atomicLevelsOrderedAt :
    T.AtomicTarget -> T.Basis -> T.Regime -> Prop
  firstExcitationChannelAt :
    T.Channel -> T.AtomicTarget -> T.Regime -> Prop
  channelEnergeticallyOpenAt :
    T.Channel -> T.Energy -> T.Regime -> Prop
  initialEnergyBelowFirstExcitationAt :
    T.Energy -> T.AtomicTarget -> T.Regime -> Prop
  energyBetweenFirstAndSecondExcitationsAt :
    T.Energy -> T.AtomicTarget -> T.Regime -> Prop
  onlyElasticChannelOpenAt :
    T.Energy -> T.Channel -> T.Regime -> Prop
  excitationRequiresThresholdAt :
    T.Channel -> T.Energy -> T.Energy -> T.Regime -> Prop
  deexcitationTransfersEnergyToElectronAt :
    T.State -> T.State -> T.Energy -> T.Particle -> T.Regime -> Prop

  dipoleApproximationAdmissibleAt :
    T.Approximation -> T.Potential -> T.Regime -> Prop
  noncentralCollisionRestrictionAt :
    T.Approximation -> T.Regime -> Prop
  transitionWeightProportionalToInducedCoefficientAt :
    T.Weight -> T.Coefficient -> T.Regime -> Prop
  transitionWeightIdentifiedWithSpontaneousCoefficientAt :
    T.Weight -> T.Coefficient -> T.Regime -> Prop
  elasticFirstOrderInsufficientAt :
    T.Approximation -> T.Channel -> T.Regime -> Prop
  higherOrderRequiredForElasticAt :
    T.Approximation -> T.Channel -> T.Regime -> Prop
  ramsauerEffectCoveredAt :
    T.Approximation -> T.Regime -> Prop

  directionalDependenceIsDiffractionAt :
    T.Weight -> T.Direction -> T.Regime -> Prop
  interferenceMaximaObservedAt :
    T.Evidence -> T.Particle -> T.AtomicTarget -> T.Regime -> Prop
  evidenceSupportsDiffractionInterpretationAt :
    T.Evidence -> T.Weight -> T.Regime -> Prop
  formulaQuantitativeTestCompletedAt :
    T.Weight -> T.Evidence -> T.Regime -> Prop

  guidingFieldObeysWaveEquationAt :
    T.Field -> T.Equation -> T.Regime -> Prop
  particleCarriesEnergyAndMomentumAt :
    T.Particle -> T.Regime -> Prop
  energyMomentumConservationRestrictsChannelAt :
    T.Particle -> T.Channel -> T.Regime -> Prop
  energyMomentumConservationSelectsIndividualChannelAt :
    T.Particle -> T.Channel -> T.Regime -> Prop
  pathProbabilityAssignedByFieldAt :
    T.Field -> T.Channel -> T.Weight -> T.Regime -> Prop
  probabilityEvolutionCausallyDeterminedAt :
    T.Field -> T.Regime -> Prop
  theoryDeterminesIndividualOutcomeAt :
    T.Description -> T.Channel -> T.Regime -> Prop
  additionalParametersMayDetermineOutcomeAt :
    T.Parameter -> T.Channel -> T.Regime -> Prop
  parameterValuesSpecifiableAt :
    T.Parameter -> T.Regime -> Prop
  practicalIndeterminismAt :
    T.Description -> T.Channel -> T.Regime -> Prop
  positiveWeightForChannelAt :
    T.Weight -> T.Channel -> T.State -> T.Regime -> Prop

  periodicProcessesUnsuitableForInterpretiveTestAt :
    T.Regime -> Prop
  aperiodicStationaryProcessesProvidePartialInterpretiveTestAt :
    T.Regime -> Prop
  presentPaperStudiesAperiodicStationaryProcessesAt :
    T.Regime -> Prop
  nonstationaryProcessesRequiredForDecisiveInterpretiveTestAt :
    T.Regime -> Prop
  apparentSpacetimeFreeCouplingPhenomenaAt :
    T.Regime -> Prop
  dampedProbabilityWaveInterferenceExplanationEstablishedAt :
    T.Field -> T.Regime -> Prop

  radiationAnalogyExpectedAt :
    T.Field -> T.Field -> T.Regime -> Prop
  freeRadiationEmissionIsDecayProcessAt :
    T.Field -> T.Regime -> Prop
  radiationEmissionIsInitialValueProblemAt :
    T.Field -> T.Regime -> Prop
  coupledMatterRadiationEquationsRequiredAt :
    T.Field -> T.Field -> T.Regime -> Prop
  radiationCouplingLawKnownAt :
    T.Field -> T.Field -> T.Regime -> Prop
  radiationLifetimeTheoryAvailableAt :
    T.Field -> T.Regime -> Prop
  radiationTransitionProbabilityTheoryAvailableAt :
    T.Field -> T.Regime -> Prop
  radiationDampingTheoryAvailableAt :
    T.Field -> T.Regime -> Prop
  radiationLinewidthTheoryAvailableAt :
    T.Field -> T.Regime -> Prop

namespace BornFramework

variable {T : BornTypes}

def toValidityContext (framework : BornFramework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

/--
Original p. 805, Eq. (4): the selected mode coefficient contributes the real
weight `|c_n|^2`. The state and regime arguments keep the paper route
indexed even though the mathematical equality itself is value-level.
-/
def weightCalculatedFromAmplitudeAt
    (framework : BornFramework T)
    (weight : T.Weight) (amplitude : T.Amplitude)
    (_state : T.State) (_regime : T.Regime) : Prop :=
  framework.weightValueAt weight =
    Complex.normSq (framework.amplitudeValueAt amplitude)

theorem equation_four_weight_is_squared_coefficient
    (framework : BornFramework T)
    (weight : T.Weight) (amplitude : T.Amplitude)
    (state : T.State) (regime : T.Regime)
    (calculated :
      framework.weightCalculatedFromAmplitudeAt
        weight amplitude state regime) :
    framework.weightValueAt weight =
      Complex.normSq (framework.amplitudeValueAt amplitude) := by
  unfold weightCalculatedFromAmplitudeAt at calculated
  exact calculated

theorem equation_four_weight_is_nonnegative
    (framework : BornFramework T)
    (weight : T.Weight) (amplitude : T.Amplitude)
    (state : T.State) (regime : T.Regime)
    (calculated :
      framework.weightCalculatedFromAmplitudeAt
        weight amplitude state regime) :
    0 <= framework.weightValueAt weight := by
  rw [
    framework.equation_four_weight_is_squared_coefficient
      weight amplitude state regime calculated
  ]
  exact Complex.normSq_nonneg _

/--
Original p. 819, Eq. (11): in first Born approximation, the elastic
probability in the selected solid-angle element is pi^2 k^2 times the squared
asymptotic amplitude. The wave-number and solid-angle conditions keep the
displayed probability weight in its physical domain.
-/
def equationElevenElasticProbabilityValueAt
    (framework : BornFramework T)
    (weight : T.Weight) (amplitude : T.Amplitude)
    (state : T.State) (direction : T.Direction) : Prop :=
  0 < framework.waveNumberValueAt state ∧
    0 <= framework.solidAngleElementValueAt direction ∧
      framework.weightValueAt weight =
        Real.pi ^ 2 * framework.waveNumberValueAt state ^ 2 *
          Complex.normSq (framework.amplitudeValueAt amplitude) *
            framework.solidAngleElementValueAt direction

/--
Original p. 816, Eq. (19): the selected directional weight in the
solid-angle element is the complex norm square of the direction-dependent
asymptotic amplitude times that element. The formula remains distinct from
the later interpretation of the weight as a particle frequency.
-/
def equationNineteenDirectionalFrequencyValueAt
    (framework : BornFramework T)
    (weight : T.Weight) (amplitude : T.Amplitude)
    (direction : T.Direction) : Prop :=
  0 <= framework.solidAngleElementValueAt direction ∧
    framework.weightValueAt weight =
      Complex.normSq (framework.amplitudeValueAt amplitude) *
        framework.solidAngleElementValueAt direction

theorem equation_nineteen_directional_weight_is_nonnegative
    (framework : BornFramework T)
    (weight : T.Weight) (amplitude : T.Amplitude)
    (direction : T.Direction)
    (formula :
      framework.equationNineteenDirectionalFrequencyValueAt
        weight amplitude direction) :
    0 <= framework.weightValueAt weight := by
  rw [formula.2]
  exact mul_nonneg (Complex.normSq_nonneg _) formula.1

/--
Original p. 822, Eq. (9): the selected outgoing electron-channel energy is
both the kinetic energy determined by k_nm and the incoming energy shifted
by the selected atomic transition energy h nu_nm.
-/
def equationNineInelasticChannelEnergyValueAt
    (framework : BornFramework T)
    (initialEnergy finalEnergy atomicEnergyJump : T.Energy)
    (channel : T.Channel) : Prop :=
  0 < framework.planckConstantValue ∧
    0 < framework.electronMassValue ∧
      0 <= framework.channelWaveNumberValueAt channel ∧
        framework.energyValueAt finalEnergy =
          framework.planckConstantValue ^ 2 /
              (8 * Real.pi ^ 2 * framework.electronMassValue) *
            framework.channelWaveNumberValueAt channel ^ 2 ∧
          framework.energyValueAt finalEnergy =
            framework.energyValueAt atomicEnergyJump +
              framework.energyValueAt initialEnergy

/--
Original p. 822, Eq. (10): the selected inelastic probability function is
pi^2 k_nm^2 times the complex norm square of the selected asymptotic
channel amplitude. The direction is already carried by that selected
amplitude and by the surrounding channel calculation.
-/
def equationTenInelasticProbabilityValueAt
    (framework : BornFramework T)
    (weight : T.Weight) (amplitude : T.Amplitude)
    (channel : T.Channel) : Prop :=
  0 <= framework.channelWaveNumberValueAt channel ∧
    framework.weightValueAt weight =
      Real.pi ^ 2 * framework.channelWaveNumberValueAt channel ^ 2 *
        Complex.normSq (framework.amplitudeValueAt amplitude)

def EquationsNineAndTenInelasticFormulaAt
    (framework : BornFramework T) : Prop :=
  framework.equationNineInelasticChannelEnergyValueAt
      framework.initialElectronEnergy framework.finalElectronEnergy
        framework.atomicEnergyJump framework.inelasticChannel ∧
    framework.equationTenInelasticProbabilityValueAt
      framework.inelasticWeight framework.inelasticAmplitude
        framework.inelasticChannel

theorem equation_nine_channel_energy_retains_kinetic_and_jump_values
    (framework : BornFramework T)
    (formula :
      framework.equationNineInelasticChannelEnergyValueAt
        framework.initialElectronEnergy framework.finalElectronEnergy
          framework.atomicEnergyJump framework.inelasticChannel) :
    framework.energyValueAt framework.finalElectronEnergy =
        framework.planckConstantValue ^ 2 /
            (8 * Real.pi ^ 2 * framework.electronMassValue) *
          framework.channelWaveNumberValueAt framework.inelasticChannel ^ 2 ∧
      framework.energyValueAt framework.finalElectronEnergy =
        framework.energyValueAt framework.atomicEnergyJump +
          framework.energyValueAt framework.initialElectronEnergy := by
  rcases formula with ⟨_, _, _, kinetic, shifted⟩
  exact ⟨kinetic, shifted⟩

theorem equation_ten_inelastic_probability_is_nonnegative
    (framework : BornFramework T)
    (formula :
      framework.equationTenInelasticProbabilityValueAt
        framework.inelasticWeight framework.inelasticAmplitude
          framework.inelasticChannel) :
    0 <= framework.weightValueAt framework.inelasticWeight := by
  rw [formula.2]
  exact
    mul_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Complex.normSq_nonneg _)

def PeriodicWeightSetup (framework : BornFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.periodicRegime ∧
    framework.systemDescribedAt
      framework.selectedSystem framework.selectedDescription
        framework.periodicRegime ∧
    framework.ensembleOfSystemsAt
      framework.selectedEnsemble framework.selectedSystem
        framework.periodicRegime ∧
    framework.stateSelectedAt
      framework.periodicState framework.selectedSystem
        framework.periodicRegime ∧
    framework.basisNormalizedAt
      framework.stationaryBasis framework.periodicRegime ∧
    framework.basisCompleteAt
      framework.stationaryBasis framework.periodicRegime ∧
    framework.modeBelongsToBasisAt
      framework.periodicMode framework.stationaryBasis
        framework.periodicRegime

theorem periodic_weight_setup_realizes_regime_validity
    (framework : BornFramework T)
    (setup : framework.PeriodicWeightSetup) :
    framework.toValidityContext.validAt
      framework.selectedDescription framework.periodicRegime :=
  setup.1

def PeriodicWeightCalculation (framework : BornFramework T) : Prop :=
  framework.PeriodicWeightSetup ->
    framework.amplitudeIsCoefficientOfModeAt
        framework.periodicAmplitude framework.periodicMode
          framework.periodicState framework.stationaryBasis
            framework.periodicRegime ∧
      framework.weightCalculatedFromAmplitudeAt
        framework.periodicWeight framework.periodicAmplitude
          framework.periodicState framework.periodicRegime ∧
      framework.weightRepresentsStateFrequencyAt
        framework.periodicWeight framework.periodicState
          framework.selectedEnsemble framework.periodicRegime ∧
      framework.stateWeightsAddAt
        framework.selectedEnsemble framework.stationaryBasis
          framework.periodicRegime ∧
      framework.meanEnergyCalculatedFromWeightsAt
        framework.selectedEnsemble framework.stationaryBasis
          framework.periodicRegime

def EstablishedPeriodicStateFrequencies
    (framework : BornFramework T) : Prop :=
  framework.PeriodicWeightSetup ∧
    framework.amplitudeIsCoefficientOfModeAt
        framework.periodicAmplitude framework.periodicMode
          framework.periodicState framework.stationaryBasis
            framework.periodicRegime ∧
      framework.weightCalculatedFromAmplitudeAt
        framework.periodicWeight framework.periodicAmplitude
          framework.periodicState framework.periodicRegime ∧
      framework.weightRepresentsStateFrequencyAt
        framework.periodicWeight framework.periodicState
          framework.selectedEnsemble framework.periodicRegime ∧
      framework.stateWeightsAddAt
        framework.selectedEnsemble framework.stationaryBasis
          framework.periodicRegime ∧
      framework.meanEnergyCalculatedFromWeightsAt
        framework.selectedEnsemble framework.stationaryBasis
          framework.periodicRegime

theorem normalized_superposition_weights_define_periodic_state_frequencies
    (framework : BornFramework T)
    (setup : framework.PeriodicWeightSetup)
    (calculation : framework.PeriodicWeightCalculation) :
    framework.EstablishedPeriodicStateFrequencies := by
  have valid := framework.periodic_weight_setup_realizes_regime_validity setup
  exact ⟨⟨valid, setup.2⟩, calculation setup⟩

def ContinuumWeightLocalSetup (framework : BornFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.continuumRegime ∧
    framework.stateSelectedAt
      framework.continuumState framework.selectedSystem
        framework.continuumRegime ∧
    framework.continuumModeAt
      framework.continuumMode framework.continuumRegime ∧
    framework.stationaryParticleCurrentAt
      framework.selectedEnsemble framework.continuumRegime

def ContinuumWeightSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedPeriodicStateFrequencies ∧
    framework.ContinuumWeightLocalSetup

def ContinuumWeightCalculation (framework : BornFramework T) : Prop :=
  framework.ContinuumWeightSetup ->
    framework.meanNormalizationCalculatedAt
        framework.continuumMode framework.continuumRegime ∧
      framework.finitePeriodicLimitFixesCellAt
        framework.selectedMomentumCell framework.continuumMode
          framework.continuumRegime ∧
      framework.momentumCellHasUnitWeightAt
        framework.selectedMomentumCell framework.continuumRegime ∧
      framework.amplitudeIsCoefficientOfModeAt
        framework.continuumAmplitude framework.continuumMode
          framework.continuumState framework.stationaryBasis
            framework.continuumRegime ∧
      framework.weightCalculatedFromAmplitudeAt
        framework.continuumWeight framework.continuumAmplitude
          framework.continuumState framework.continuumRegime ∧
      framework.continuumWeightRepresentsMomentumFrequencyAt
        framework.continuumWeight framework.selectedMomentumCell
          framework.continuumState framework.selectedEnsemble
            framework.continuumRegime ∧
      framework.incomingDistributionKnownAt
        framework.continuumWeight framework.incomingChannel
          framework.continuumState framework.continuumRegime

def EstablishedContinuumFrequencies (framework : BornFramework T) : Prop :=
  framework.ContinuumWeightSetup ∧
    framework.meanNormalizationCalculatedAt
        framework.continuumMode framework.continuumRegime ∧
      framework.finitePeriodicLimitFixesCellAt
        framework.selectedMomentumCell framework.continuumMode
          framework.continuumRegime ∧
      framework.momentumCellHasUnitWeightAt
        framework.selectedMomentumCell framework.continuumRegime ∧
      framework.amplitudeIsCoefficientOfModeAt
        framework.continuumAmplitude framework.continuumMode
          framework.continuumState framework.stationaryBasis
            framework.continuumRegime ∧
      framework.weightCalculatedFromAmplitudeAt
        framework.continuumWeight framework.continuumAmplitude
          framework.continuumState framework.continuumRegime ∧
      framework.continuumWeightRepresentsMomentumFrequencyAt
        framework.continuumWeight framework.selectedMomentumCell
          framework.continuumState framework.selectedEnsemble
            framework.continuumRegime ∧
      framework.incomingDistributionKnownAt
        framework.continuumWeight framework.incomingChannel
          framework.continuumState framework.continuumRegime

theorem periodic_limit_and_mean_normalization_define_continuum_frequencies
    (framework : BornFramework T)
    (setup : framework.ContinuumWeightSetup)
    (calculation : framework.ContinuumWeightCalculation) :
    framework.EstablishedContinuumFrequencies :=
  ⟨setup, calculation setup⟩

def OneDimensionalChannelLocalSetup (framework : BornFramework T) : Prop :=
  framework.waveEquationDescribesPotentialScatteringAt
      framework.waveEquation framework.interactionPotential
        framework.selectedSystem framework.asymptoticRegime ∧
    framework.potentialDecaysFasterThanInverseSquareAt
      framework.interactionPotential framework.asymptoticRegime ∧
    framework.incomingChannelAt
      framework.incomingChannel framework.incomingAmplitude
        framework.asymptoticRegime ∧
    framework.outgoingChannelAt
      framework.reflectedChannel framework.reflectedAmplitude
        framework.asymptoticRegime ∧
    framework.outgoingChannelAt
      framework.transmittedChannel framework.transmittedAmplitude
        framework.asymptoticRegime

def OneDimensionalChannelSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedContinuumFrequencies ∧
    framework.OneDimensionalChannelLocalSetup

def OneDimensionalAsymptoticCalculation
    (framework : BornFramework T) : Prop :=
  framework.OneDimensionalChannelSetup ->
    framework.perturbationSeriesConvergesAt
        framework.waveEquation framework.interactionPotential
          framework.asymptoticRegime ∧
      framework.asymptoticChannelDecompositionAt
        framework.waveEquation framework.incomingChannel
          framework.reflectedChannel framework.transmittedChannel
            framework.asymptoticRegime ∧
      framework.outgoingAmplitudesCalculatedFromIncomingAt
        framework.incomingAmplitude framework.reflectedAmplitude
          framework.transmittedAmplitude framework.asymptoticRegime

def FluxBalanceCalculation (framework : BornFramework T) : Prop :=
  framework.OneDimensionalChannelSetup ->
    framework.perturbationSeriesConvergesAt
        framework.waveEquation framework.interactionPotential
          framework.asymptoticRegime ->
    framework.asymptoticChannelDecompositionAt
        framework.waveEquation framework.incomingChannel
          framework.reflectedChannel framework.transmittedChannel
            framework.asymptoticRegime ->
    framework.outgoingAmplitudesCalculatedFromIncomingAt
        framework.incomingAmplitude framework.reflectedAmplitude
          framework.transmittedAmplitude framework.asymptoticRegime ->
      framework.waveEnergyFluxCalculatedAt
          framework.waveEquation framework.asymptoticRegime ∧
        framework.incomingIntensitySplitsAt
          framework.incomingAmplitude framework.reflectedAmplitude
            framework.transmittedAmplitude framework.asymptoticRegime ∧
        framework.particleOutcomeAlternativeAt
          framework.incomingChannel framework.reflectedChannel
            framework.transmittedChannel framework.asymptoticRegime ∧
        framework.outcomeProbabilitiesSumToOneAt
          framework.reflectedChannel framework.transmittedChannel
            framework.asymptoticRegime

def EstablishedOneDimensionalFluxBalance
    (framework : BornFramework T) : Prop :=
  framework.OneDimensionalChannelSetup ∧
    framework.perturbationSeriesConvergesAt
        framework.waveEquation framework.interactionPotential
          framework.asymptoticRegime ∧
      framework.asymptoticChannelDecompositionAt
        framework.waveEquation framework.incomingChannel
          framework.reflectedChannel framework.transmittedChannel
            framework.asymptoticRegime ∧
      framework.outgoingAmplitudesCalculatedFromIncomingAt
        framework.incomingAmplitude framework.reflectedAmplitude
          framework.transmittedAmplitude framework.asymptoticRegime ∧
      framework.waveEnergyFluxCalculatedAt
        framework.waveEquation framework.asymptoticRegime ∧
      framework.incomingIntensitySplitsAt
        framework.incomingAmplitude framework.reflectedAmplitude
          framework.transmittedAmplitude framework.asymptoticRegime ∧
      framework.particleOutcomeAlternativeAt
        framework.incomingChannel framework.reflectedChannel
          framework.transmittedChannel framework.asymptoticRegime ∧
      framework.outcomeProbabilitiesSumToOneAt
        framework.reflectedChannel framework.transmittedChannel
          framework.asymptoticRegime

theorem asymptotic_channels_and_flux_conservation_fix_outcome_balance
    (framework : BornFramework T)
    (setup : framework.OneDimensionalChannelSetup)
    (asymptotics : framework.OneDimensionalAsymptoticCalculation)
    (flux : framework.FluxBalanceCalculation) :
    framework.EstablishedOneDimensionalFluxBalance := by
  rcases asymptotics setup with ⟨converges, decomposition, amplitudes⟩
  exact
    ⟨setup, converges, decomposition, amplitudes,
      flux setup converges decomposition amplitudes⟩

def DirectionalScatteringLocalSetup (framework : BornFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.asymptoticRegime ∧
    framework.threeDimensionalFreeMotionAt
      framework.continuumState framework.asymptoticRegime ∧
    framework.stateSelectedAt
      framework.continuumState framework.selectedSystem
        framework.asymptoticRegime ∧
    framework.directionSelectedAt
      framework.selectedDirection framework.selectedSystem
        framework.asymptoticRegime

def DirectionalScatteringSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedContinuumFrequencies ∧
    framework.DirectionalScatteringLocalSetup

def DirectionalScatteringCalculation
    (framework : BornFramework T) : Prop :=
  framework.DirectionalScatteringSetup ->
    framework.sphericalAsymptoticCalculatedAt
        framework.continuumState framework.selectedDirection
          framework.directionalAmplitude framework.asymptoticRegime ∧
      framework.amplitudeDirectionDependentAt
        framework.directionalAmplitude framework.selectedDirection
          framework.asymptoticRegime ∧
      framework.directionalWeightCalculatedAt
        framework.directionalWeight framework.directionalAmplitude
          framework.selectedDirection framework.asymptoticRegime ∧
      framework.equationNineteenDirectionalFrequencyValueAt
        framework.directionalWeight framework.directionalAmplitude
          framework.selectedDirection ∧
      framework.directionalWeightRepresentsParticleFrequencyAt
        framework.directionalWeight framework.selectedDirection
          framework.selectedEnsemble framework.asymptoticRegime

def EstablishedDirectionalScattering (framework : BornFramework T) : Prop :=
  framework.DirectionalScatteringSetup ∧
    framework.sphericalAsymptoticCalculatedAt
        framework.continuumState framework.selectedDirection
          framework.directionalAmplitude framework.asymptoticRegime ∧
      framework.amplitudeDirectionDependentAt
        framework.directionalAmplitude framework.selectedDirection
          framework.asymptoticRegime ∧
      framework.directionalWeightCalculatedAt
        framework.directionalWeight framework.directionalAmplitude
          framework.selectedDirection framework.asymptoticRegime ∧
      framework.equationNineteenDirectionalFrequencyValueAt
        framework.directionalWeight framework.directionalAmplitude
          framework.selectedDirection ∧
      framework.directionalWeightRepresentsParticleFrequencyAt
        framework.directionalWeight framework.selectedDirection
          framework.selectedEnsemble framework.asymptoticRegime

theorem directional_scattering_calculation_retains_equation_nineteen
    (framework : BornFramework T)
    (setup : framework.DirectionalScatteringSetup)
    (calculation : framework.DirectionalScatteringCalculation) :
    framework.equationNineteenDirectionalFrequencyValueAt
      framework.directionalWeight framework.directionalAmplitude
        framework.selectedDirection := by
  rcases calculation setup with
    ⟨_, _, _, equationNineteen, _⟩
  exact equationNineteen

theorem spherical_asymptotics_assign_directional_particle_frequencies
    (framework : BornFramework T)
    (setup : framework.DirectionalScatteringSetup)
    (calculation : framework.DirectionalScatteringCalculation)
    (formula :
      framework.equationNineteenDirectionalFrequencyValueAt
        framework.directionalWeight framework.directionalAmplitude
          framework.selectedDirection) :
    framework.EstablishedDirectionalScattering := by
  rcases calculation setup with
    ⟨spherical, directionDependent, weightCalculated, _, frequency⟩
  exact
    ⟨setup, spherical, directionDependent, weightCalculated, formula,
      frequency⟩

theorem established_directional_scattering_retains_equation_nineteen
    (framework : BornFramework T)
    (directional : framework.EstablishedDirectionalScattering) :
    framework.equationNineteenDirectionalFrequencyValueAt
      framework.directionalWeight framework.directionalAmplitude
        framework.selectedDirection := by
  rcases directional with ⟨_, _, _, _, equationNineteen, _⟩
  exact equationNineteen

def ElasticScatteringLocalSetup (framework : BornFramework T) : Prop :=
  framework.elasticCollisionAt
      framework.selectedElectron framework.selectedAtom
        framework.elasticChannel framework.asymptoticRegime ∧
    framework.waveEquationDescribesPotentialScatteringAt
      framework.waveEquation framework.interactionPotential
        framework.selectedSystem framework.asymptoticRegime ∧
    framework.firstBornApproximationAdmissibleAt
      framework.firstBornApproximation framework.interactionPotential
        framework.asymptoticRegime

def ElasticScatteringSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedDirectionalScattering ∧
    framework.ElasticScatteringLocalSetup

def ElasticScatteringCalculation (framework : BornFramework T) : Prop :=
  framework.ElasticScatteringSetup ->
    framework.elasticAmplitudeCalculatedAt
        framework.elasticAmplitude framework.firstBornApproximation
          framework.interactionPotential framework.selectedDirection
            framework.asymptoticRegime ∧
      framework.elasticWeightCalculatedAt
        framework.elasticWeight framework.elasticAmplitude
          framework.selectedDirection framework.asymptoticRegime ∧
      framework.equationElevenElasticProbabilityValueAt
        framework.elasticWeight framework.elasticAmplitude
          framework.continuumState framework.selectedDirection ∧
        framework.elasticWeightRepresentsScatteringProbabilityAt
          framework.elasticWeight framework.elasticChannel
            framework.selectedDirection framework.asymptoticRegime ∧
        framework.particleNumberConservedAt
          framework.elasticChannel framework.asymptoticRegime

def EstablishedElasticScattering (framework : BornFramework T) : Prop :=
  framework.ElasticScatteringSetup ∧
    framework.elasticAmplitudeCalculatedAt
        framework.elasticAmplitude framework.firstBornApproximation
          framework.interactionPotential framework.selectedDirection
            framework.asymptoticRegime ∧
      framework.elasticWeightCalculatedAt
        framework.elasticWeight framework.elasticAmplitude
          framework.selectedDirection framework.asymptoticRegime ∧
      framework.equationElevenElasticProbabilityValueAt
        framework.elasticWeight framework.elasticAmplitude
          framework.continuumState framework.selectedDirection ∧
        framework.elasticWeightRepresentsScatteringProbabilityAt
          framework.elasticWeight framework.elasticChannel
            framework.selectedDirection framework.asymptoticRegime ∧
        framework.particleNumberConservedAt
          framework.elasticChannel framework.asymptoticRegime

theorem first_born_asymptotics_assign_elastic_scattering_probability
    (framework : BornFramework T)
    (setup : framework.ElasticScatteringSetup)
    (calculation : framework.ElasticScatteringCalculation) :
    framework.EstablishedElasticScattering :=
  ⟨setup, calculation setup⟩

/--
The completed elastic-scattering route retains Born's displayed first-order
probability formula (11), not merely a named weight calculation.
-/
theorem established_elastic_scattering_retains_equation_eleven
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.equationElevenElasticProbabilityValueAt
      framework.elasticWeight framework.elasticAmplitude
        framework.continuumState framework.selectedDirection :=
  elastic.2.2.2.1

/-- Section 7 reuses the scattering method from section 6, not every
elastic conclusion proved there. -/
def EstablishedScatteringMethod (framework : BornFramework T) : Prop :=
  framework.EstablishedDirectionalScattering ∧
    framework.waveEquationDescribesPotentialScatteringAt
      framework.waveEquation framework.interactionPotential
        framework.selectedSystem framework.asymptoticRegime ∧
    framework.firstBornApproximationAdmissibleAt
      framework.firstBornApproximation framework.interactionPotential
        framework.asymptoticRegime ∧
    framework.elasticAmplitudeCalculatedAt
      framework.elasticAmplitude framework.firstBornApproximation
        framework.interactionPotential framework.selectedDirection
          framework.asymptoticRegime ∧
    framework.elasticWeightCalculatedAt
      framework.elasticWeight framework.elasticAmplitude
        framework.selectedDirection framework.asymptoticRegime

theorem established_elastic_scattering_supplies_scattering_method
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.EstablishedScatteringMethod :=
  ⟨elastic.1.1, elastic.1.2.2.1, elastic.1.2.2.2,
    elastic.2.1, elastic.2.2.1⟩

def InelasticChannelLocalSetup (framework : BornFramework T) : Prop :=
  framework.particleAndAtomInSystemAt
      framework.selectedElectron framework.selectedAtom
        framework.selectedSystem framework.asymptoticRegime ∧
    framework.atomStationarySpectrumKnownAt
      framework.selectedAtom framework.stationaryBasis
        framework.asymptoticRegime ∧
    framework.atomicStateInBasisAt
      framework.initialAtomicState framework.selectedAtom
        framework.stationaryBasis framework.asymptoticRegime ∧
    framework.atomicStateInBasisAt
      framework.finalAtomicState framework.selectedAtom
        framework.stationaryBasis framework.asymptoticRegime ∧
    framework.interactionMatrixElementAt
      framework.interactionPotential framework.initialAtomicState
        framework.finalAtomicState framework.asymptoticRegime

def InelasticChannelSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedScatteringMethod ∧
    framework.InelasticChannelLocalSetup

def InelasticChannelCalculation (framework : BornFramework T) : Prop :=
  framework.InelasticChannelSetup ->
    framework.channelEquationDerivedAt
        framework.channelEquation framework.initialAtomicState
          framework.finalAtomicState framework.interactionPotential
            framework.asymptoticRegime ∧
      framework.channelEquationReducesToScatteringMethodAt
        framework.channelEquation framework.firstBornApproximation
          framework.asymptoticRegime ∧
      framework.channelEnergyBalanceAt
        framework.initialElectronEnergy framework.finalElectronEnergy
          framework.atomicEnergyJump framework.inelasticChannel
            framework.asymptoticRegime ∧
      framework.inelasticAmplitudeCalculatedAt
        framework.inelasticAmplitude framework.channelEquation
          framework.inelasticChannel framework.selectedDirection
            framework.asymptoticRegime ∧
      framework.inelasticWeightCalculatedAt
        framework.inelasticWeight framework.inelasticAmplitude
          framework.inelasticChannel framework.selectedDirection
            framework.asymptoticRegime ∧
      framework.EquationsNineAndTenInelasticFormulaAt ∧
      framework.inelasticWeightRepresentsTransitionProbabilityAt
        framework.inelasticWeight framework.initialAtomicState
          framework.finalAtomicState framework.inelasticChannel
            framework.selectedDirection framework.asymptoticRegime

def EstablishedInelasticTransition (framework : BornFramework T) : Prop :=
  framework.InelasticChannelSetup ∧
    framework.channelEquationDerivedAt
        framework.channelEquation framework.initialAtomicState
          framework.finalAtomicState framework.interactionPotential
            framework.asymptoticRegime ∧
      framework.channelEquationReducesToScatteringMethodAt
        framework.channelEquation framework.firstBornApproximation
          framework.asymptoticRegime ∧
      framework.channelEnergyBalanceAt
        framework.initialElectronEnergy framework.finalElectronEnergy
          framework.atomicEnergyJump framework.inelasticChannel
            framework.asymptoticRegime ∧
      framework.inelasticAmplitudeCalculatedAt
        framework.inelasticAmplitude framework.channelEquation
          framework.inelasticChannel framework.selectedDirection
            framework.asymptoticRegime ∧
      framework.inelasticWeightCalculatedAt
        framework.inelasticWeight framework.inelasticAmplitude
          framework.inelasticChannel framework.selectedDirection
            framework.asymptoticRegime ∧
      framework.EquationsNineAndTenInelasticFormulaAt ∧
      framework.inelasticWeightRepresentsTransitionProbabilityAt
        framework.inelasticWeight framework.initialAtomicState
          framework.finalAtomicState framework.inelasticChannel
            framework.selectedDirection framework.asymptoticRegime

theorem matrix_element_channels_assign_energy_shifted_transition_probabilities
    (framework : BornFramework T)
    (setup : framework.InelasticChannelSetup)
    (calculation : framework.InelasticChannelCalculation)
    (formula : framework.EquationsNineAndTenInelasticFormulaAt) :
    framework.EstablishedInelasticTransition := by
  rcases calculation setup with
    ⟨channelEquation, reduction, energyBalance, amplitude, weight, _,
      probability⟩
  exact
    ⟨setup, channelEquation, reduction, energyBalance, amplitude, weight,
      formula, probability⟩

theorem inelastic_channel_calculation_retains_equations_nine_and_ten
    (framework : BornFramework T)
    (setup : framework.InelasticChannelSetup)
    (calculation : framework.InelasticChannelCalculation) :
    framework.EquationsNineAndTenInelasticFormulaAt := by
  rcases calculation setup with
    ⟨_, _, _, _, _, formula, _⟩
  exact formula

theorem established_inelastic_transition_retains_equations_nine_and_ten
    (framework : BornFramework T)
    (transition : framework.EstablishedInelasticTransition) :
    framework.EquationsNineAndTenInelasticFormulaAt := by
  rcases transition with
    ⟨_, _, _, _, _, _, formula, _⟩
  exact formula

/-- Section 8 descendants consume distinct outputs of the inelastic route. -/
def EstablishedInelasticEnergyBalance (framework : BornFramework T) : Prop :=
  framework.channelEnergyBalanceAt
    framework.initialElectronEnergy framework.finalElectronEnergy
      framework.atomicEnergyJump framework.inelasticChannel
        framework.asymptoticRegime ∧
    framework.equationNineInelasticChannelEnergyValueAt
      framework.initialElectronEnergy framework.finalElectronEnergy
        framework.atomicEnergyJump framework.inelasticChannel

def EstablishedInelasticTransitionWeight
    (framework : BornFramework T) : Prop :=
  framework.inelasticWeightCalculatedAt
      framework.inelasticWeight framework.inelasticAmplitude
        framework.inelasticChannel framework.selectedDirection
          framework.asymptoticRegime ∧
    framework.equationTenInelasticProbabilityValueAt
      framework.inelasticWeight framework.inelasticAmplitude
        framework.inelasticChannel ∧
    framework.inelasticWeightRepresentsTransitionProbabilityAt
      framework.inelasticWeight framework.initialAtomicState
        framework.finalAtomicState framework.inelasticChannel
          framework.selectedDirection framework.asymptoticRegime

theorem established_inelastic_transition_supplies_energy_balance
    (framework : BornFramework T)
    (transition : framework.EstablishedInelasticTransition) :
    framework.EstablishedInelasticEnergyBalance := by
  rcases transition with ⟨_, _, _, energy, _, _, formula, _⟩
  exact ⟨energy, formula.1⟩

theorem established_inelastic_transition_supplies_transition_weight
    (framework : BornFramework T)
    (transition : framework.EstablishedInelasticTransition) :
    framework.EstablishedInelasticTransitionWeight := by
  rcases transition with ⟨_, _, _, _, _, weight, formula, probability⟩
  exact ⟨weight, formula.2, probability⟩

theorem established_inelastic_energy_balance_retains_equation_nine
    (framework : BornFramework T)
    (energy : framework.EstablishedInelasticEnergyBalance) :
    framework.equationNineInelasticChannelEnergyValueAt
      framework.initialElectronEnergy framework.finalElectronEnergy
        framework.atomicEnergyJump framework.inelasticChannel :=
  energy.2

theorem established_inelastic_transition_weight_retains_equation_ten
    (framework : BornFramework T)
    (transitionWeight : framework.EstablishedInelasticTransitionWeight) :
    framework.equationTenInelasticProbabilityValueAt
      framework.inelasticWeight framework.inelasticAmplitude
        framework.inelasticChannel :=
  transitionWeight.2.1

def ThresholdLocalSetup (framework : BornFramework T) : Prop :=
  framework.atomicLevelsOrderedAt
      framework.selectedAtom framework.stationaryBasis
        framework.asymptoticRegime ∧
    framework.firstExcitationChannelAt
      framework.inelasticChannel framework.selectedAtom
        framework.asymptoticRegime

def ThresholdSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedInelasticEnergyBalance ∧
    framework.ThresholdLocalSetup

def ThresholdCalculation (framework : BornFramework T) : Prop :=
  framework.ThresholdSetup ->
    framework.initialEnergyBelowFirstExcitationAt
        framework.initialElectronEnergy framework.selectedAtom
          framework.asymptoticRegime ->
      framework.energyBetweenFirstAndSecondExcitationsAt
          framework.aboveFirstThresholdElectronEnergy framework.selectedAtom
            framework.asymptoticRegime ->
      framework.onlyElasticChannelOpenAt
          framework.initialElectronEnergy framework.elasticChannel
            framework.asymptoticRegime ∧
        framework.channelEnergeticallyOpenAt
          framework.elasticChannel framework.aboveFirstThresholdElectronEnergy
            framework.asymptoticRegime ∧
        framework.channelEnergeticallyOpenAt
          framework.inelasticChannel
            framework.aboveFirstThresholdElectronEnergy
              framework.asymptoticRegime ∧
        framework.excitationRequiresThresholdAt
          framework.inelasticChannel framework.initialElectronEnergy
            framework.atomicEnergyJump framework.asymptoticRegime ∧
        framework.deexcitationTransfersEnergyToElectronAt
          framework.initialAtomicState framework.finalAtomicState
            framework.atomicEnergyJump framework.selectedElectron
              framework.asymptoticRegime

def EstablishedThresholdStructure (framework : BornFramework T) : Prop :=
  framework.ThresholdSetup ∧
    framework.initialEnergyBelowFirstExcitationAt
      framework.initialElectronEnergy framework.selectedAtom
        framework.asymptoticRegime ∧
    framework.energyBetweenFirstAndSecondExcitationsAt
      framework.aboveFirstThresholdElectronEnergy framework.selectedAtom
        framework.asymptoticRegime ∧
    framework.onlyElasticChannelOpenAt
      framework.initialElectronEnergy framework.elasticChannel
        framework.asymptoticRegime ∧
    framework.channelEnergeticallyOpenAt
      framework.elasticChannel framework.aboveFirstThresholdElectronEnergy
        framework.asymptoticRegime ∧
    framework.channelEnergeticallyOpenAt
      framework.inelasticChannel framework.aboveFirstThresholdElectronEnergy
        framework.asymptoticRegime ∧
    framework.excitationRequiresThresholdAt
      framework.inelasticChannel framework.initialElectronEnergy
        framework.atomicEnergyJump framework.asymptoticRegime ∧
    framework.deexcitationTransfersEnergyToElectronAt
      framework.initialAtomicState framework.finalAtomicState
        framework.atomicEnergyJump framework.selectedElectron
          framework.asymptoticRegime

theorem channel_energy_balance_yields_excitation_thresholds
    (framework : BornFramework T)
    (setup : framework.ThresholdSetup)
    (below : framework.initialEnergyBelowFirstExcitationAt
      framework.initialElectronEnergy framework.selectedAtom
        framework.asymptoticRegime)
    (above : framework.energyBetweenFirstAndSecondExcitationsAt
      framework.aboveFirstThresholdElectronEnergy framework.selectedAtom
        framework.asymptoticRegime)
    (calculation : framework.ThresholdCalculation) :
    framework.EstablishedThresholdStructure := by
  exact ⟨setup, below, above, calculation setup below above⟩

/--
Born's journal pp. 822-823 do not stop with the below-threshold statement.
After raising the incident energy between the first and second excitation
levels, the elastic channel remains available and the first selected
inelastic channel becomes available alongside it.
-/
theorem threshold_structure_retains_discrete_channel_opening
    (framework : BornFramework T)
    (thresholds : framework.EstablishedThresholdStructure) :
    framework.firstExcitationChannelAt
        framework.inelasticChannel framework.selectedAtom
          framework.asymptoticRegime ∧
      framework.initialEnergyBelowFirstExcitationAt
        framework.initialElectronEnergy framework.selectedAtom
          framework.asymptoticRegime ∧
      framework.energyBetweenFirstAndSecondExcitationsAt
        framework.aboveFirstThresholdElectronEnergy framework.selectedAtom
          framework.asymptoticRegime ∧
      framework.onlyElasticChannelOpenAt
        framework.initialElectronEnergy framework.elasticChannel
          framework.asymptoticRegime ∧
      framework.channelEnergeticallyOpenAt
        framework.elasticChannel framework.aboveFirstThresholdElectronEnergy
          framework.asymptoticRegime ∧
      framework.channelEnergeticallyOpenAt
        framework.inelasticChannel framework.aboveFirstThresholdElectronEnergy
          framework.asymptoticRegime ∧
      framework.excitationRequiresThresholdAt
        framework.inelasticChannel framework.initialElectronEnergy
          framework.atomicEnergyJump framework.asymptoticRegime ∧
      framework.deexcitationTransfersEnergyToElectronAt
        framework.initialAtomicState framework.finalAtomicState
          framework.atomicEnergyJump framework.selectedElectron
            framework.asymptoticRegime := by
  rcases thresholds with ⟨⟨_inelastic, _levels, firstChannel⟩, rest⟩
  exact ⟨firstChannel, rest⟩

def DipoleAssessmentLocalSetup (framework : BornFramework T) : Prop :=
  framework.dipoleApproximationAdmissibleAt
      framework.dipoleApproximation framework.interactionPotential
        framework.dipoleRegime ∧
    framework.noncentralCollisionRestrictionAt
      framework.dipoleApproximation framework.dipoleRegime

def DipoleAssessmentSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedInelasticTransitionWeight ∧
    framework.DipoleAssessmentLocalSetup

def DipoleAssessmentCalculation (framework : BornFramework T) : Prop :=
  framework.DipoleAssessmentSetup ->
    framework.transitionWeightProportionalToInducedCoefficientAt
        framework.inelasticWeight framework.inducedRadiationCoefficient
          framework.dipoleRegime ∧
      ¬framework.transitionWeightIdentifiedWithSpontaneousCoefficientAt
        framework.inelasticWeight framework.inducedRadiationCoefficient
          framework.dipoleRegime ∧
      framework.elasticFirstOrderInsufficientAt
        framework.dipoleApproximation framework.elasticChannel
          framework.dipoleRegime ∧
      framework.higherOrderRequiredForElasticAt
        framework.higherOrderApproximation framework.elasticChannel
          framework.dipoleRegime ∧
      ¬framework.ramsauerEffectCoveredAt
        framework.dipoleApproximation framework.dipoleRegime

def EstablishedDipoleAssessment (framework : BornFramework T) : Prop :=
  framework.DipoleAssessmentSetup ∧
    framework.transitionWeightProportionalToInducedCoefficientAt
        framework.inelasticWeight framework.inducedRadiationCoefficient
          framework.dipoleRegime ∧
      ¬framework.transitionWeightIdentifiedWithSpontaneousCoefficientAt
        framework.inelasticWeight framework.inducedRadiationCoefficient
          framework.dipoleRegime ∧
      framework.elasticFirstOrderInsufficientAt
        framework.dipoleApproximation framework.elasticChannel
          framework.dipoleRegime ∧
      framework.higherOrderRequiredForElasticAt
        framework.higherOrderApproximation framework.elasticChannel
          framework.dipoleRegime ∧
      ¬framework.ramsauerEffectCoveredAt
        framework.dipoleApproximation framework.dipoleRegime

theorem dipole_approximation_matches_induced_transitions_but_not_elastic_scope
    (framework : BornFramework T)
    (setup : framework.DipoleAssessmentSetup)
    (calculation : framework.DipoleAssessmentCalculation) :
    framework.EstablishedDipoleAssessment :=
  ⟨setup, calculation setup⟩

def EvidenceLocalSetup (framework : BornFramework T) : Prop :=
  framework.directionalDependenceIsDiffractionAt
      framework.directionalWeight framework.selectedDirection
        framework.asymptoticRegime

def EvidenceSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedDirectionalScattering ∧
    framework.EvidenceLocalSetup

def EvidenceAssessment (framework : BornFramework T) : Prop :=
  framework.EvidenceSetup ->
    framework.interferenceMaximaObservedAt
        framework.selectedEvidence framework.selectedElectron
          framework.selectedAtom framework.asymptoticRegime ∧
      framework.evidenceSupportsDiffractionInterpretationAt
        framework.selectedEvidence framework.directionalWeight
          framework.asymptoticRegime ∧
      ¬framework.formulaQuantitativeTestCompletedAt
        framework.directionalWeight framework.selectedEvidence
          framework.asymptoticRegime

def EstablishedQualifiedEvidence (framework : BornFramework T) : Prop :=
  framework.EvidenceSetup ∧
    framework.interferenceMaximaObservedAt
        framework.selectedEvidence framework.selectedElectron
          framework.selectedAtom framework.asymptoticRegime ∧
      framework.evidenceSupportsDiffractionInterpretationAt
        framework.selectedEvidence framework.directionalWeight
          framework.asymptoticRegime ∧
      ¬framework.formulaQuantitativeTestCompletedAt
        framework.directionalWeight framework.selectedEvidence
          framework.asymptoticRegime

theorem interference_evidence_supports_diffraction_without_testing_formula
    (framework : BornFramework T)
    (setup : framework.EvidenceSetup)
    (assessment : framework.EvidenceAssessment) :
    framework.EstablishedQualifiedEvidence :=
  ⟨setup, assessment setup⟩

/--
Journal pp. 804-805: Born calls periodic processes unsuitable for testing the
guiding-field interpretation, treats the aperiodic stationary collisions of
this paper as a partial test, and leaves a decisive nonstationary
interference test open.
-/
def InterpretationTestScope (framework : BornFramework T) : Prop :=
  framework.periodicProcessesUnsuitableForInterpretiveTestAt
      framework.periodicRegime ∧
    framework.aperiodicStationaryProcessesProvidePartialInterpretiveTestAt
        framework.asymptoticRegime ∧
      framework.presentPaperStudiesAperiodicStationaryProcessesAt
        framework.asymptoticRegime ∧
        framework.nonstationaryProcessesRequiredForDecisiveInterpretiveTestAt
          framework.nonstationaryRegime ∧
          framework.apparentSpacetimeFreeCouplingPhenomenaAt
            framework.nonstationaryRegime ∧
            ¬framework.dampedProbabilityWaveInterferenceExplanationEstablishedAt
              framework.guidingField framework.nonstationaryRegime

theorem aperiodic_stationary_scope_retains_open_nonstationary_decisive_test
    (framework : BornFramework T)
    (scope : framework.InterpretationTestScope) :
    framework.periodicProcessesUnsuitableForInterpretiveTestAt
        framework.periodicRegime ∧
      framework.aperiodicStationaryProcessesProvidePartialInterpretiveTestAt
          framework.asymptoticRegime ∧
        framework.presentPaperStudiesAperiodicStationaryProcessesAt
          framework.asymptoticRegime ∧
          framework.nonstationaryProcessesRequiredForDecisiveInterpretiveTestAt
            framework.nonstationaryRegime ∧
            framework.apparentSpacetimeFreeCouplingPhenomenaAt
              framework.nonstationaryRegime ∧
              ¬framework.dampedProbabilityWaveInterferenceExplanationEstablishedAt
                framework.guidingField framework.nonstationaryRegime := by
  simpa [InterpretationTestScope] using scope

/--
Journal p. 804: energy and momentum conservation restrict the admissible
scattering path, but do not select the individual path.  The remaining choice
is the place where Born assigns a probability from the guiding field.
-/
def ConservationRestrictedChannelScope
    (framework : BornFramework T) : Prop :=
  framework.energyMomentumConservationRestrictsChannelAt
      framework.selectedElectron framework.inelasticChannel
        framework.asymptoticRegime ∧
    ¬framework.energyMomentumConservationSelectsIndividualChannelAt
      framework.selectedElectron framework.inelasticChannel
        framework.asymptoticRegime

def ProbabilisticInterpretationLocalSetup
    (framework : BornFramework T) : Prop :=
  framework.guidingFieldObeysWaveEquationAt
      framework.guidingField framework.waveEquation
        framework.asymptoticRegime ∧
    framework.particleCarriesEnergyAndMomentumAt
      framework.selectedElectron framework.asymptoticRegime ∧
    framework.pathProbabilityAssignedByFieldAt
      framework.guidingField framework.inelasticChannel
        framework.inelasticWeight framework.asymptoticRegime ∧
    framework.probabilityEvolutionCausallyDeterminedAt
      framework.guidingField framework.asymptoticRegime ∧
    ¬framework.theoryDeterminesIndividualOutcomeAt
      framework.selectedDescription framework.inelasticChannel
        framework.asymptoticRegime

def ProbabilisticInterpretationSetup (framework : BornFramework T) : Prop :=
  framework.EstablishedInelasticTransitionWeight ∧
    framework.ProbabilisticInterpretationLocalSetup ∧
      framework.ConservationRestrictedChannelScope

/--
The completed interpretation keeps conservation restriction and individual
path selection distinct; the probability law is not a disguised conservation
law.
-/
theorem
    probabilistic_interpretation_retains_conservation_restricted_channel_scope
    (framework : BornFramework T)
    (setup : framework.ProbabilisticInterpretationSetup) :
    framework.ConservationRestrictedChannelScope :=
  setup.2.2

def PracticalIndeterminismAssessment
    (framework : BornFramework T) : Prop :=
  framework.ProbabilisticInterpretationSetup ->
    framework.additionalParametersMayDetermineOutcomeAt
        framework.hiddenPhaseParameter framework.inelasticChannel
          framework.asymptoticRegime ∧
      ¬framework.parameterValuesSpecifiableAt
        framework.hiddenPhaseParameter framework.asymptoticRegime ∧
      framework.practicalIndeterminismAt
        framework.selectedDescription framework.inelasticChannel
          framework.asymptoticRegime

def EstablishedPracticalIndeterminism
    (framework : BornFramework T) : Prop :=
  framework.ProbabilisticInterpretationSetup ∧
    framework.additionalParametersMayDetermineOutcomeAt
        framework.hiddenPhaseParameter framework.inelasticChannel
          framework.asymptoticRegime ∧
      ¬framework.parameterValuesSpecifiableAt
        framework.hiddenPhaseParameter framework.asymptoticRegime ∧
      framework.practicalIndeterminismAt
        framework.selectedDescription framework.inelasticChannel
          framework.asymptoticRegime

theorem causal_probability_evolution_retains_practical_indeterminism
    (framework : BornFramework T)
    (setup : framework.ProbabilisticInterpretationSetup)
    (assessment : framework.PracticalIndeterminismAssessment) :
    framework.EstablishedPracticalIndeterminism :=
  ⟨setup, assessment setup⟩

def toProbabilisticDescription (framework : BornFramework T) :
    ProbabilisticDescription T.Description T.State T.Channel where
  assignsPositiveWeight := fun description state channel =>
    description = framework.selectedDescription ∧
      state = framework.continuumState ∧
        ∃ weight regime,
          framework.positiveWeightForChannelAt weight channel state regime

def toPredictiveProbabilityContext (framework : BornFramework T) :
    PredictiveProbabilityContext
      T.Field T.Channel T.Weight T.Regime where
  predictiveProbability := framework.pathProbabilityAssignedByFieldAt

def toEnsembleFrequencyContext (framework : BornFramework T) :
    EnsembleFrequencyContext
      T.Ensemble T.State T.Weight T.Regime where
  ensembleFrequency := fun ensemble state weight regime =>
    framework.weightRepresentsStateFrequencyAt
      weight state ensemble regime

def DistinctProbabilityRoleResult (framework : BornFramework T) : Prop :=
  framework.toEnsembleFrequencyContext.ensembleFrequency
      framework.selectedEnsemble framework.periodicState
        framework.periodicWeight framework.periodicRegime ∧
    framework.toPredictiveProbabilityContext.predictiveProbability
      framework.guidingField framework.inelasticChannel
        framework.inelasticWeight framework.asymptoticRegime

theorem periodic_frequency_and_collision_prediction_realize_distinct_probability_roles
    (framework : BornFramework T)
    (periodic : framework.EstablishedPeriodicStateFrequencies)
    (interpretation : framework.ProbabilisticInterpretationSetup) :
    framework.DistinctProbabilityRoleResult :=
  ⟨periodic.2.2.2.1, interpretation.2.1.2.2.1⟩

theorem selected_elastic_and_inelastic_weights_predictively_branch
    (framework : BornFramework T)
    (elasticPositive : framework.positiveWeightForChannelAt
      framework.elasticWeight framework.elasticChannel
        framework.continuumState framework.asymptoticRegime)
    (inelasticPositive : framework.positiveWeightForChannelAt
      framework.inelasticWeight framework.inelasticChannel
        framework.continuumState framework.asymptoticRegime)
    (distinct : framework.elasticChannel ≠ framework.inelasticChannel) :
    framework.toProbabilisticDescription.PredictivelyBranchesAt
      framework.selectedDescription framework.continuumState := by
  exact
    ⟨framework.elasticChannel, framework.inelasticChannel,
      ⟨rfl, rfl, framework.elasticWeight, framework.asymptoticRegime,
        elasticPositive⟩,
      ⟨rfl, rfl, framework.inelasticWeight, framework.asymptoticRegime,
        inelasticPositive⟩,
      distinct⟩

def RadiationExtensionSetup (framework : BornFramework T) : Prop :=
  framework.radiationAnalogyExpectedAt
      framework.guidingField framework.radiationField
        framework.asymptoticRegime ∧
    framework.freeRadiationEmissionIsDecayProcessAt
      framework.radiationField framework.asymptoticRegime ∧
    framework.radiationEmissionIsInitialValueProblemAt
      framework.radiationField framework.asymptoticRegime ∧
    framework.coupledMatterRadiationEquationsRequiredAt
      framework.guidingField framework.radiationField
        framework.asymptoticRegime ∧
    ¬framework.radiationCouplingLawKnownAt
      framework.guidingField framework.radiationField
        framework.asymptoticRegime

def RadiationPredictionProgramOpen
    (framework : BornFramework T) : Prop :=
  ¬framework.radiationLifetimeTheoryAvailableAt
      framework.radiationField framework.asymptoticRegime ∧
    ¬framework.radiationTransitionProbabilityTheoryAvailableAt
      framework.radiationField framework.asymptoticRegime ∧
    ¬framework.radiationDampingTheoryAvailableAt
      framework.radiationField framework.asymptoticRegime ∧
    ¬framework.radiationLinewidthTheoryAvailableAt
      framework.radiationField framework.asymptoticRegime

def EstablishedOpenRadiationExtension
    (framework : BornFramework T) : Prop :=
  framework.RadiationExtensionSetup ∧
    framework.RadiationPredictionProgramOpen

theorem expected_radiation_analogy_does_not_close_unknown_coupling
    (framework : BornFramework T)
    (setup : framework.RadiationExtensionSetup)
    (openProgram : framework.RadiationPredictionProgramOpen) :
    framework.EstablishedOpenRadiationExtension :=
  ⟨setup, openProgram⟩

/--
Born's journal p. 827 makes the proposed light-quantum extension more
specific than an analogy: free emission is a decay process and therefore an
initial-value problem for coupled matter and electromagnetic equations. The
coupling law and all four named prediction classes remain open.
-/
theorem open_radiation_extension_retains_initial_value_problem_and_open_predictions
    (framework : BornFramework T)
    (radiation : framework.EstablishedOpenRadiationExtension) :
    framework.freeRadiationEmissionIsDecayProcessAt
        framework.radiationField framework.asymptoticRegime ∧
      framework.radiationEmissionIsInitialValueProblemAt
        framework.radiationField framework.asymptoticRegime ∧
      framework.coupledMatterRadiationEquationsRequiredAt
        framework.guidingField framework.radiationField
          framework.asymptoticRegime ∧
      ¬framework.radiationCouplingLawKnownAt
        framework.guidingField framework.radiationField
          framework.asymptoticRegime ∧
      ¬framework.radiationLifetimeTheoryAvailableAt
        framework.radiationField framework.asymptoticRegime ∧
      ¬framework.radiationTransitionProbabilityTheoryAvailableAt
        framework.radiationField framework.asymptoticRegime ∧
      ¬framework.radiationDampingTheoryAvailableAt
        framework.radiationField framework.asymptoticRegime ∧
      ¬framework.radiationLinewidthTheoryAvailableAt
        framework.radiationField framework.asymptoticRegime := by
  rcases radiation with ⟨setup, openProgram⟩
  rcases setup with
    ⟨_analogy, decay, initialValue, coupled, noCoupling⟩
  rcases openProgram with
    ⟨noLifetime, noTransition, noDamping, noLinewidth⟩
  exact
    ⟨decay, initialValue, coupled, noCoupling, noLifetime,
      noTransition, noDamping, noLinewidth⟩

def CompletePaperResult (framework : BornFramework T) : Prop :=
  framework.InterpretationTestScope ∧
    framework.EstablishedPeriodicStateFrequencies ∧
    framework.EstablishedContinuumFrequencies ∧
    framework.EstablishedOneDimensionalFluxBalance ∧
    framework.EstablishedDirectionalScattering ∧
    framework.EstablishedElasticScattering ∧
    framework.EstablishedInelasticTransition ∧
    framework.EstablishedThresholdStructure ∧
    framework.EstablishedDipoleAssessment ∧
    framework.EstablishedQualifiedEvidence ∧
    framework.EstablishedPracticalIndeterminism ∧
    framework.EstablishedOpenRadiationExtension

theorem paper_conclusions_from_distinct_routes
    (framework : BornFramework T)
    (testScope : framework.InterpretationTestScope)
    (periodic : framework.EstablishedPeriodicStateFrequencies)
    (continuum : framework.EstablishedContinuumFrequencies)
    (flux : framework.EstablishedOneDimensionalFluxBalance)
    (directional : framework.EstablishedDirectionalScattering)
    (elastic : framework.EstablishedElasticScattering)
    (inelastic : framework.EstablishedInelasticTransition)
    (thresholds : framework.EstablishedThresholdStructure)
    (dipole : framework.EstablishedDipoleAssessment)
    (evidence : framework.EstablishedQualifiedEvidence)
    (indeterminism : framework.EstablishedPracticalIndeterminism)
    (radiation : framework.EstablishedOpenRadiationExtension) :
    framework.CompletePaperResult :=
  ⟨testScope, periodic, continuum, flux, directional, elastic, inelastic,
    thresholds, dipole, evidence, indeterminism, radiation⟩

/-! ## Shared amplitude-to-outcome-probability adapter -/

/--
The paper-local inputs needed to ground the shared amplitude-probability model.
Born's elastic amplitude has already been calculated and associated with the
selected collision state, but neither its squared weight nor the probability
interpretation is included.
-/
def ElasticAmplitudeProbabilitySetup (framework : BornFramework T) : Prop :=
  framework.ElasticScatteringSetup ∧
    framework.elasticAmplitudeCalculatedAt
      framework.elasticAmplitude framework.firstBornApproximation
        framework.interactionPotential framework.selectedDirection
          framework.asymptoticRegime

/--
The paper-local derivation obtains exactly when the elastic scattering setup
and Born's implication-valued asymptotic calculation are separately supplied.
-/
def bornAmplitudeProbabilityDerivationObtains
    (framework : BornFramework T) :
    BornAmplitudeProbabilityDerivation -> Prop
  | .asymptoticElasticScattering =>
      framework.ElasticScatteringSetup ∧
        framework.ElasticScatteringCalculation

theorem elastic_source_inputs_supply_amplitude_probability_setup
    (framework : BornFramework T)
    (setup : framework.ElasticScatteringSetup)
    (calculation : framework.ElasticScatteringCalculation) :
    framework.ElasticAmplitudeProbabilitySetup :=
  ⟨setup, (calculation setup).1⟩

theorem established_elastic_scattering_supplies_amplitude_probability_setup
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.ElasticAmplitudeProbabilitySetup :=
  framework.elastic_source_inputs_supply_amplitude_probability_setup
    elastic.1 (fun _setup => elastic.2)

def toSharedAmplitudeOutcomeProbabilityContext
    (framework : BornFramework T) :
    AmplitudeOutcomeProbabilityContext
      T.Description T.System T.State T.Direction T.Amplitude T.Channel
        T.Weight T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedState := framework.continuumState
  selectedRepresentation := framework.selectedDirection
  selectedAmplitude := framework.elasticAmplitude
  selectedOutcome := framework.elasticChannel
  selectedWeight := framework.elasticWeight
  selectedRegime := framework.asymptoticRegime
  validAt := framework.validity.validAt
  stateSelectedAt := fun state description system regime =>
    description = framework.selectedDescription ∧
      framework.stateSelectedAt state system regime
  representationSelectedAt := fun direction description system regime =>
    description = framework.selectedDescription ∧
      framework.directionSelectedAt direction system regime
  outcomeSelectedAt := fun channel system regime =>
    framework.elasticCollisionAt
        framework.selectedElectron framework.selectedAtom channel regime ∧
      system = framework.selectedSystem
  amplitudeForStateAt := fun amplitude state direction regime =>
    state = framework.continuumState ∧
      framework.elasticAmplitudeCalculatedAt amplitude
        framework.firstBornApproximation framework.interactionPotential
          direction regime
  amplitudeAdmissibleAt := fun amplitude direction regime =>
    amplitude = framework.elasticAmplitude ∧
      direction = framework.selectedDirection ∧
      framework.firstBornApproximationAdmissibleAt
        framework.firstBornApproximation framework.interactionPotential regime
  weightCalculatedFromAmplitudeAt :=
    fun weight amplitude channel state direction regime =>
      channel = framework.elasticChannel ∧
        state = framework.continuumState ∧
        framework.elasticWeightCalculatedAt
          weight amplitude direction regime
  weightRepresentsOutcomeProbabilityAt :=
    fun weight channel state description system regime =>
      state = framework.continuumState ∧
        description = framework.selectedDescription ∧
        system = framework.selectedSystem ∧
        framework.elasticWeightRepresentsScatteringProbabilityAt
          weight channel framework.selectedDirection regime

def selectedAmplitudeOutcomeProbabilityModel
    (framework : BornFramework T) :
    AmplitudeOutcomeProbabilityModel
      T.Description T.System T.State T.Direction T.Amplitude T.Channel
        T.Weight T.Regime :=
  framework.toSharedAmplitudeOutcomeProbabilityContext.modelAt

theorem shared_amplitude_probability_model_retains_paper_semantics
    (framework : BornFramework T) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.SelectedAmplitudeOutcomeSemanticsAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  rfl

theorem born_amplitude_probability_inputs_supply_shared_setup
    (framework : BornFramework T)
    (paperSetup : framework.ElasticAmplitudeProbabilitySetup) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.SelectedAmplitudeOutcomeSetupAt
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  let context := framework.toSharedAmplitudeOutcomeProbabilityContext
  let model := framework.selectedAmplitudeOutcomeProbabilityModel
  rcases paperSetup with ⟨elasticSetup, amplitudeCalculation⟩
  rcases elasticSetup with
    ⟨directional, elasticCollision, _waveEquation, approximation⟩
  rcases directional with
    ⟨directionalSetup, _spherical, _directionDependence,
      _directionalWeight, _equationNineteen, _directionalFrequency⟩
  rcases directionalSetup with
    ⟨_continuum, valid, _freeMotion, selectedState, selectedDirection⟩
  have selected : context.SelectedAmplitudeOutcomeSemanticsAt model :=
    framework.shared_amplitude_probability_model_retains_paper_semantics
  exact
    ⟨selected, valid,
      ⟨rfl, selectedState⟩,
      ⟨rfl, selectedDirection⟩,
      ⟨elasticCollision, rfl⟩,
      ⟨rfl, amplitudeCalculation⟩,
      ⟨rfl, rfl, approximation⟩⟩

/--
Born's source-local elastic setup and asymptotic calculation make the shared
route applicable before the completed elastic-scattering endpoint is formed.
-/
theorem
    born_elastic_source_inputs_make_shared_amplitude_probability_route_applicable
    (framework : BornFramework T)
    (elasticSetup : framework.ElasticScatteringSetup)
    (elasticCalculation : framework.ElasticScatteringCalculation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.AmplitudeOutcomeProbabilityRouteApplicableAt
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  let context := framework.toSharedAmplitudeOutcomeProbabilityContext
  let model := framework.selectedAmplitudeOutcomeProbabilityModel
  rcases elasticCalculation elasticSetup with
    ⟨amplitudeCalculation, weightCalculation,
      _equationEleven, probabilityInterpretation, _particleNumber⟩
  have setup : context.SelectedAmplitudeOutcomeSetupAt model :=
    framework.born_amplitude_probability_inputs_supply_shared_setup
      ⟨elasticSetup, amplitudeCalculation⟩
  have calculation : context.AmplitudeWeightCalculationAt model := by
    intro _
    exact ⟨rfl, rfl, weightCalculation⟩
  have bridge : context.ProbabilityInterpretationBridgeAt model := by
    intro _ _
    exact ⟨rfl, rfl, rfl, probabilityInterpretation⟩
  exact
    context.inputs_make_amplitude_probability_route_applicable
      setup calculation bridge

theorem born_elastic_inputs_make_shared_amplitude_probability_route_applicable
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.AmplitudeOutcomeProbabilityRouteApplicableAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework.born_elastic_source_inputs_make_shared_amplitude_probability_route_applicable
    elastic.1 (fun _setup => elastic.2)

/--
The raw elastic setup and calculation realize the ordinary shared structural
explanation without retaining which paper-local derivation supplied them.
-/
theorem
    born_elastic_source_inputs_realize_structural_amplitude_probability_explanation
    (framework : BornFramework T)
    (elasticSetup : framework.ElasticScatteringSetup)
    (elasticCalculation : framework.ElasticScatteringCalculation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.DirectStructuralAmplitudeOutcomeProbabilityExplanationAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.applicable_route_realizes_structural_amplitude_outcome_probability_explanation
      framework.selectedAmplitudeOutcomeProbabilityModel
      (framework
        |>.born_elastic_source_inputs_make_shared_amplitude_probability_route_applicable
          elasticSetup elasticCalculation)

/--
Born's typed asymptotic-scattering derivation reconstructs the raw shared
route without storing an established amplitude-probability endpoint.
-/
theorem
    born_amplitude_probability_source_derivation_makes_shared_route_applicable
    (framework : BornFramework T)
    (source :
      framework.bornAmplitudeProbabilityDerivationObtains
        .asymptoticElasticScattering) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.AmplitudeOutcomeProbabilityRouteApplicableAt
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  rcases source with ⟨elasticSetup, elasticCalculation⟩
  exact
    framework.born_elastic_source_inputs_make_shared_amplitude_probability_route_applicable
      elasticSetup elasticCalculation

/--
Journal p. 819, equations (9)-(11): the asymptotic outgoing wave supplies the
directional amplitude, its squared weight, and the interpretation as
scattering probability into the selected solid angle. The typed source route
realizes the stronger source-sensitive explanation.
-/
theorem
    asymptotic_elastic_scattering_realizes_source_structural_amplitude_probability_explanation
    (framework : BornFramework T)
    (source :
      framework.bornAmplitudeProbabilityDerivationObtains
        .asymptoticElasticScattering) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.DirectSourceStructuralAmplitudeOutcomeProbabilityExplanationAt
        framework.selectedAmplitudeOutcomeProbabilityModel
          .asymptoticElasticScattering
            framework.bornAmplitudeProbabilityDerivationObtains :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.source_derivation_and_applicable_route_realize_source_structural_amplitude_outcome_probability_explanation
      framework.selectedAmplitudeOutcomeProbabilityModel
      BornAmplitudeProbabilityDerivation.asymptoticElasticScattering
      framework.bornAmplitudeProbabilityDerivationObtains
      source
      (framework
        |>.born_amplitude_probability_source_derivation_makes_shared_route_applicable
          source)

theorem born_elastic_probability_realizes_shared_amplitude_outcome_probability
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.EstablishedAmplitudeOutcomeProbabilityAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.applicable_route_establishes_amplitude_outcome_probability
      (framework
        |>.born_elastic_inputs_make_shared_amplitude_probability_route_applicable
          elastic)

/-- Born's elastic collision probability as a selected predictive role. -/
def elasticScatteringPredictiveProbabilityContext
    (framework : BornFramework T) :
    PredictiveProbabilityContext T.State T.Channel T.Weight T.Regime where
  predictiveProbability := fun state channel weight regime =>
    state = framework.continuumState /\
      framework.elasticWeightRepresentsScatteringProbabilityAt
        weight channel framework.selectedDirection regime

/--
Born's original journal p. 819 uses the squared elastic amplitude to predict
scattering into the selected solid angle. The shared technical assignment is
therefore classified as predictive, not as an observed frequency or an
independent objective-chance claim.
-/
theorem born_shared_amplitude_probability_realizes_predictive_probability
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.elasticScatteringPredictiveProbabilityContext
      |>.predictiveProbability
        framework.continuumState framework.elasticChannel
          framework.elasticWeight framework.asymptoticRegime := by
  apply
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.established_amplitude_probability_with_predictive_role_realizes_predictive_probability
        framework.elasticScatteringPredictiveProbabilityContext
        framework.continuumState
        (framework
          |>.born_elastic_probability_realizes_shared_amplitude_outcome_probability
            elastic)
  intro assigned
  exact ⟨assigned.1, assigned.2.2.2⟩

/--
Born's original journal p. 819 derives the direction-dependent elastic
amplitude and immediately identifies its squared weight with the probability
for scattering into the selected solid angle. The completed paper-local
elastic route therefore exhibits one direct shared model where the selected
collision state, amplitude calculation, and probability interpretation all
hold together.
-/
theorem
    born_elastic_probability_exhibits_nonvacuous_shared_amplitude_outcome_probability
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.selectedAmplitudeOutcomeProbabilityModel
      |>.NonvacuousAmplitudeOutcomeProbabilityAt :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.established_amplitude_probability_exhibits_nonvacuous_amplitude_outcome_probability
      (framework
        |>.born_elastic_probability_realizes_shared_amplitude_outcome_probability
          elastic)

def toAmplitudeOutcomeProbabilityInterpretation
    (framework : BornFramework T) :
    AmplitudeOutcomeProbabilityInterpretation
      BornTheory BornWorld
      T.Description T.System T.State T.Direction T.Amplitude T.Channel
        T.Weight T.Regime where
  theoryUsesAmplitudeOutcomeModel := fun theory model =>
    theory = .schrodingerCollisionMechanics ∧
      model = framework.selectedAmplitudeOutcomeProbabilityModel
  amplitudeOutcomeModelRepresentsWorld := fun model world =>
    world = .selectedElectronAtomCollision ∧
      model = framework.selectedAmplitudeOutcomeProbabilityModel
  theoryClaim := fun _ model claim =>
    framework.toSharedAmplitudeOutcomeProbabilityContext.ClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedAmplitudeOutcomeProbabilityContext.ClaimHoldsAt
      model claim

theorem born_amplitude_probability_model_inputs_establish_theory_model_grounding
    (framework : BornFramework T)
    (setup : framework.ElasticAmplitudeProbabilitySetup) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.TheoryModelGroundingAt
        framework.toAmplitudeOutcomeProbabilityInterpretation
        .schrodingerCollisionMechanics
        .selectedElectronAtomCollision
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  apply framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.theory_model_inputs_establish_grounding
      framework.toAmplitudeOutcomeProbabilityInterpretation
  · exact framework.shared_amplitude_probability_model_retains_paper_semantics
  · exact framework.born_amplitude_probability_inputs_supply_shared_setup setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _ claim
    exact claim
  · intro _ claim
    exact claim

theorem born_elastic_probability_establishes_grounded_shared_result
    (framework : BornFramework T)
    (elastic : framework.EstablishedElasticScattering) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
        framework.toAmplitudeOutcomeProbabilityInterpretation
        .schrodingerCollisionMechanics
        .selectedElectronAtomCollision
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.established_and_grounding_establish_grounded_result
      (framework
        |>.born_elastic_probability_realizes_shared_amplitude_outcome_probability
          elastic)
      (framework
        |>.born_amplitude_probability_model_inputs_establish_theory_model_grounding
          (framework
            |>.established_elastic_scattering_supplies_amplitude_probability_setup
              elastic))

theorem grounded_born_amplitude_probability_transfers_every_shared_claim
    (framework : BornFramework T)
    (grounded :
      framework.toSharedAmplitudeOutcomeProbabilityContext
        |>.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
          framework.toAmplitudeOutcomeProbabilityInterpretation
          .schrodingerCollisionMechanics
          .selectedElectronAtomCollision
          framework.selectedAmplitudeOutcomeProbabilityModel) :
    forall claim,
      (framework.toSharedAmplitudeOutcomeProbabilityContext
        |>.toTheoryModelContext
          framework.toAmplitudeOutcomeProbabilityInterpretation
        |>.theoryEntails
          (AmplitudeOutcomeProbabilityContext.amplitudeOutcomeTheoryAt
            BornTheory.schrodingerCollisionMechanics
            framework.selectedAmplitudeOutcomeProbabilityModel)
          claim ()) ∧
      (framework.toSharedAmplitudeOutcomeProbabilityContext
        |>.toTheoryModelContext
          framework.toAmplitudeOutcomeProbabilityInterpretation
        |>.trueIn
          (AmplitudeOutcomeProbabilityContext.amplitudeOutcomeWorldAt
            BornWorld.selectedElectronAtomCollision
            framework.selectedAmplitudeOutcomeProbabilityModel)
          claim ()) :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.grounded_amplitude_probability_transfers_all_claims grounded

end BornFramework

namespace Countermodels

theorem amplitude_label_does_not_supply_equation_four_weight :
    ∃ (amplitude : Complex) (weight : Real),
      weight ≠ Complex.normSq amplitude := by
  exact ⟨0, 1, by norm_num⟩

/--
A named elastic-weight calculation does not supply the first-order p. 819
equation (11). This finite model keeps nonzero wave-number, amplitude-square,
and solid-angle factors while its weight fails their displayed product.
-/
structure ReducedEquationElevenModel where
  weightValue : Nat
  piSquaredWaveNumberSquaredValue : Nat
  amplitudeNormSquareValue : Nat
  solidAngleElementValue : Nat

def hasNamedElasticWeightCalculation
    (model : ReducedEquationElevenModel) : Prop :=
  0 < model.piSquaredWaveNumberSquaredValue ∧
    0 < model.amplitudeNormSquareValue ∧
      0 < model.solidAngleElementValue

def retainsEquationEleven
    (model : ReducedEquationElevenModel) : Prop :=
  model.weightValue =
    model.piSquaredWaveNumberSquaredValue *
      model.amplitudeNormSquareValue *
        model.solidAngleElementValue

def wrongEquationElevenModel : ReducedEquationElevenModel :=
  { weightValue := 0
    piSquaredWaveNumberSquaredValue := 1
    amplitudeNormSquareValue := 1
    solidAngleElementValue := 1 }

theorem elastic_weight_label_does_not_supply_equation_eleven :
    hasNamedElasticWeightCalculation wrongEquationElevenModel ∧
      ¬retainsEquationEleven wrongEquationElevenModel := by
  norm_num [hasNamedElasticWeightCalculation, retainsEquationEleven,
    wrongEquationElevenModel]

/--
A named three-dimensional directional-weight calculation does not by itself
retain p. 816 equation (19). The finite model keeps nonzero amplitude-square
and solid-angle factors but falsifies their displayed product.
-/
structure ReducedEquationNineteenModel where
  directionalWeightValue : Nat
  amplitudeNormSquareValue : Nat
  solidAngleElementValue : Nat

def hasNamedDirectionalWeightCalculation
    (model : ReducedEquationNineteenModel) : Prop :=
  0 < model.amplitudeNormSquareValue ∧
    0 < model.solidAngleElementValue

def retainsEquationNineteen
    (model : ReducedEquationNineteenModel) : Prop :=
  model.directionalWeightValue =
    model.amplitudeNormSquareValue * model.solidAngleElementValue

def wrongEquationNineteenModel : ReducedEquationNineteenModel :=
  { directionalWeightValue := 0
    amplitudeNormSquareValue := 1
    solidAngleElementValue := 1 }

theorem directional_weight_label_does_not_supply_equation_nineteen :
    hasNamedDirectionalWeightCalculation wrongEquationNineteenModel ∧
      ¬retainsEquationNineteen wrongEquationNineteenModel := by
  norm_num [hasNamedDirectionalWeightCalculation,
    retainsEquationNineteen, wrongEquationNineteenModel]

/--
A named inelastic transition calculation does not supply the paired p. 822
equations (9)-(10). This model retains nonzero kinetic-energy and probability
formula data while violating both displayed channel relations.
-/
structure ReducedEquationsNineAndTenModel where
  finalEnergyValue : Nat
  kineticEnergyValue : Nat
  shiftedEnergyValue : Nat
  transitionWeightValue : Nat
  probabilityFormulaValue : Nat

def hasNamedInelasticTransitionCalculation
    (model : ReducedEquationsNineAndTenModel) : Prop :=
  0 < model.kineticEnergyValue ∧
    0 < model.probabilityFormulaValue

def retainsEquationsNineAndTen
    (model : ReducedEquationsNineAndTenModel) : Prop :=
  model.finalEnergyValue = model.kineticEnergyValue ∧
    model.finalEnergyValue = model.shiftedEnergyValue ∧
      model.transitionWeightValue = model.probabilityFormulaValue

def wrongEquationsNineAndTenModel : ReducedEquationsNineAndTenModel :=
  { finalEnergyValue := 0
    kineticEnergyValue := 1
    shiftedEnergyValue := 0
    transitionWeightValue := 0
    probabilityFormulaValue := 1 }

theorem inelastic_transition_label_does_not_supply_equations_nine_and_ten :
    hasNamedInelasticTransitionCalculation wrongEquationsNineAndTenModel ∧
      ¬retainsEquationsNineAndTen wrongEquationsNineAndTenModel := by
  norm_num [hasNamedInelasticTransitionCalculation,
    retainsEquationsNineAndTen, wrongEquationsNineAndTenModel]

/-!
The remaining countermodels use reduced values rather than proposition-valued
labels. Their fields retain the physical distinctions made in the source:
amplitude support, calculated weight, interpretation residual, channel energy,
conservation-compatible paths, thresholds, evidence, test scope, and the open
radiation program.
-/

structure ReducedAmplitudeProbabilityRouteModel where
  amplitudeSupportCount : Nat
  amplitudeNormSquareValue : Nat
  reportedWeightValue : Nat
  probabilityInterpretationResidualValue : Int

def amplitudeRepresentsState
    (model : ReducedAmplitudeProbabilityRouteModel) : Prop :=
  0 < model.amplitudeSupportCount

def weightCalculatedFromAmplitude
    (model : ReducedAmplitudeProbabilityRouteModel) : Prop :=
  model.reportedWeightValue = model.amplitudeNormSquareValue

def weightRepresentsOutcomeProbability
    (model : ReducedAmplitudeProbabilityRouteModel) : Prop :=
  model.probabilityInterpretationResidualValue = 0

def representedWithoutWeight : ReducedAmplitudeProbabilityRouteModel :=
  { amplitudeSupportCount := 1
    amplitudeNormSquareValue := 1
    reportedWeightValue := 0
    probabilityInterpretationResidualValue := 1 }

theorem represented_amplitude_does_not_supply_weight_calculation :
    amplitudeRepresentsState representedWithoutWeight ∧
      ¬weightCalculatedFromAmplitude representedWithoutWeight := by
  norm_num [amplitudeRepresentsState, weightCalculatedFromAmplitude,
    representedWithoutWeight]

def calculatedButUninterpreted : ReducedAmplitudeProbabilityRouteModel :=
  { amplitudeSupportCount := 1
    amplitudeNormSquareValue := 1
    reportedWeightValue := 1
    probabilityInterpretationResidualValue := 1 }

theorem calculated_weight_does_not_supply_probability_interpretation :
    amplitudeRepresentsState calculatedButUninterpreted ∧
      weightCalculatedFromAmplitude calculatedButUninterpreted ∧
        ¬weightRepresentsOutcomeProbability calculatedButUninterpreted := by
  norm_num [amplitudeRepresentsState, weightCalculatedFromAmplitude,
    weightRepresentsOutcomeProbability, calculatedButUninterpreted]

structure ReducedInelasticChannelModel where
  initialElectronEnergyValue : Nat
  outgoingElectronEnergyValue : Nat
  atomicEnergyJumpValue : Nat
  channelAmplitudeCalculationCount : Nat

def energyBalanced (model : ReducedInelasticChannelModel) : Prop :=
  model.initialElectronEnergyValue =
    model.outgoingElectronEnergyValue + model.atomicEnergyJumpValue

def channelAmplitudeCalculated
    (model : ReducedInelasticChannelModel) : Prop :=
  0 < model.channelAmplitudeCalculationCount

def balancedChannelWithoutAmplitude : ReducedInelasticChannelModel :=
  { initialElectronEnergyValue := 2
    outgoingElectronEnergyValue := 1
    atomicEnergyJumpValue := 1
    channelAmplitudeCalculationCount := 0 }

theorem energy_balance_does_not_calculate_channel_amplitude :
    energyBalanced balancedChannelWithoutAmplitude ∧
      ¬channelAmplitudeCalculated balancedChannelWithoutAmplitude := by
  norm_num [energyBalanced, channelAmplitudeCalculated,
    balancedChannelWithoutAmplitude]

structure ReducedConservationPathModel where
  pathDirectionValue : Int
  incomingTotalEnergyValue : Nat
  outgoingTotalEnergyValue : Nat
  incomingTotalMomentumValue : Int
  outgoingTotalMomentumValue : Int
  compatiblePathCount : Nat

def energyMomentumAllowsPath
    (model : ReducedConservationPathModel) : Prop :=
  model.incomingTotalEnergyValue = model.outgoingTotalEnergyValue ∧
    model.incomingTotalMomentumValue = model.outgoingTotalMomentumValue

def energyMomentumSelectsPath
    (model : ReducedConservationPathModel) : Prop :=
  energyMomentumAllowsPath model ∧ model.compatiblePathCount = 1

def firstConservationPath : ReducedConservationPathModel :=
  { pathDirectionValue := 0
    incomingTotalEnergyValue := 1
    outgoingTotalEnergyValue := 1
    incomingTotalMomentumValue := 1
    outgoingTotalMomentumValue := 1
    compatiblePathCount := 2 }

def secondConservationPath : ReducedConservationPathModel :=
  { pathDirectionValue := 1
    incomingTotalEnergyValue := 1
    outgoingTotalEnergyValue := 1
    incomingTotalMomentumValue := 1
    outgoingTotalMomentumValue := 1
    compatiblePathCount := 2 }

/--
Two distinct paths can both satisfy the represented conservation restriction
while neither is selected by conservation alone.  This blocks the shortcut
from energy-momentum conservation to a determined individual collision path.
-/
theorem conservation_restriction_does_not_select_an_individual_path :
    energyMomentumAllowsPath firstConservationPath ∧
      energyMomentumAllowsPath secondConservationPath ∧
        firstConservationPath ≠ secondConservationPath ∧
          ¬energyMomentumSelectsPath firstConservationPath ∧
            ¬energyMomentumSelectsPath secondConservationPath := by
  norm_num [energyMomentumAllowsPath, energyMomentumSelectsPath,
    firstConservationPath, secondConservationPath]

structure ReducedThresholdModel where
  initialElectronEnergyValue : Nat
  firstExcitationEnergyValue : Nat
  raisedElectronEnergyValue : Nat
  secondExcitationEnergyValue : Nat

def belowThresholdElasticOnly (model : ReducedThresholdModel) : Prop :=
  model.initialElectronEnergyValue < model.firstExcitationEnergyValue

def aboveThresholdInelasticOpen (model : ReducedThresholdModel) : Prop :=
  model.firstExcitationEnergyValue ≤ model.raisedElectronEnergyValue ∧
    model.raisedElectronEnergyValue < model.secondExcitationEnergyValue

def elasticBelowWithoutRaisedOpening : ReducedThresholdModel :=
  { initialElectronEnergyValue := 0
    firstExcitationEnergyValue := 2
    raisedElectronEnergyValue := 1
    secondExcitationEnergyValue := 3 }

theorem below_threshold_elasticity_does_not_supply_higher_channel_opening :
    belowThresholdElasticOnly elasticBelowWithoutRaisedOpening ∧
      ¬aboveThresholdInelasticOpen elasticBelowWithoutRaisedOpening := by
  norm_num [belowThresholdElasticOnly, aboveThresholdInelasticOpen,
    elasticBelowWithoutRaisedOpening]

structure ReducedInterferenceEvidenceModel where
  observedInterferenceMaximumCount : Nat
  quantitativeComparisonCount : Nat
  requiredComparisonCount : Nat
  reportedFormulaResidualCount : Nat

def interferenceObserved
    (model : ReducedInterferenceEvidenceModel) : Prop :=
  0 < model.observedInterferenceMaximumCount

def exactFormulaTested
    (model : ReducedInterferenceEvidenceModel) : Prop :=
  model.requiredComparisonCount ≤ model.quantitativeComparisonCount ∧
    0 < model.reportedFormulaResidualCount

def interferenceWithoutFormulaTest : ReducedInterferenceEvidenceModel :=
  { observedInterferenceMaximumCount := 1
    quantitativeComparisonCount := 0
    requiredComparisonCount := 1
    reportedFormulaResidualCount := 0 }

theorem qualitative_interference_evidence_does_not_test_exact_formula :
    interferenceObserved interferenceWithoutFormulaTest ∧
      ¬exactFormulaTested interferenceWithoutFormulaTest := by
  norm_num [interferenceObserved, exactFormulaTested,
    interferenceWithoutFormulaTest]

structure ReducedInterpretiveTestModel where
  stationaryChannelCount : Nat
  stationaryAgreementResidualValue : Int
  nonstationaryObservationCount : Nat
  requiredNonstationaryObservationCount : Nat
  nonstationaryInterferenceComparisonCount : Nat

def partialStationaryTest
    (model : ReducedInterpretiveTestModel) : Prop :=
  0 < model.stationaryChannelCount ∧
    model.stationaryAgreementResidualValue = 0

def decisiveNonstationaryTest
    (model : ReducedInterpretiveTestModel) : Prop :=
  model.requiredNonstationaryObservationCount ≤
      model.nonstationaryObservationCount ∧
    0 < model.nonstationaryInterferenceComparisonCount

def stationarySuccessWithoutNonstationaryTest :
    ReducedInterpretiveTestModel :=
  { stationaryChannelCount := 1
    stationaryAgreementResidualValue := 0
    nonstationaryObservationCount := 0
    requiredNonstationaryObservationCount := 1
    nonstationaryInterferenceComparisonCount := 0 }

theorem aperiodic_stationary_success_does_not_supply_nonstationary_decisive_test :
    partialStationaryTest stationarySuccessWithoutNonstationaryTest ∧
      ¬decisiveNonstationaryTest
        stationarySuccessWithoutNonstationaryTest := by
  norm_num [partialStationaryTest, decisiveNonstationaryTest,
    stationarySuccessWithoutNonstationaryTest]

structure ReducedRadiationExtensionModel where
  matterFieldCount : Nat
  radiationFieldCount : Nat
  analogousTransitionCount : Nat
  decayModeCount : Nat
  suppliedInitialDatumCount : Nat
  suppliedCouplingLawCount : Nat
  lifetimePredictionCount : Nat
  transitionProbabilityPredictionCount : Nat
  dampingPredictionCount : Nat
  linewidthPredictionCount : Nat

def radiationAnalogyExpected
    (model : ReducedRadiationExtensionModel) : Prop :=
  0 < model.matterFieldCount ∧
    0 < model.radiationFieldCount ∧
      0 < model.analogousTransitionCount

def radiationCouplingKnown
    (model : ReducedRadiationExtensionModel) : Prop :=
  0 < model.suppliedCouplingLawCount

def radiationInitialValueStructure
    (model : ReducedRadiationExtensionModel) : Prop :=
  0 < model.matterFieldCount ∧
    0 < model.radiationFieldCount ∧
      0 < model.decayModeCount ∧ 0 < model.suppliedInitialDatumCount

def radiationPredictionProgramComplete
    (model : ReducedRadiationExtensionModel) : Prop :=
  radiationCouplingKnown model ∧
    0 < model.lifetimePredictionCount ∧
      0 < model.transitionProbabilityPredictionCount ∧
        0 < model.dampingPredictionCount ∧
          0 < model.linewidthPredictionCount

def openRadiationExtension : ReducedRadiationExtensionModel :=
  { matterFieldCount := 1
    radiationFieldCount := 1
    analogousTransitionCount := 1
    decayModeCount := 1
    suppliedInitialDatumCount := 1
    suppliedCouplingLawCount := 0
    lifetimePredictionCount := 0
    transitionProbabilityPredictionCount := 0
    dampingPredictionCount := 0
    linewidthPredictionCount := 0 }

theorem expected_radiation_analogy_does_not_supply_coupling_law :
    radiationAnalogyExpected openRadiationExtension ∧
      ¬radiationCouplingKnown openRadiationExtension := by
  norm_num [radiationAnalogyExpected, radiationCouplingKnown,
    openRadiationExtension]

theorem initial_value_structure_does_not_complete_radiation_predictions :
    radiationInitialValueStructure openRadiationExtension ∧
      ¬radiationPredictionProgramComplete openRadiationExtension := by
  norm_num [radiationInitialValueStructure,
    radiationPredictionProgramComplete, radiationCouplingKnown,
    openRadiationExtension]

theorem predictive_branching_does_not_by_itself_imply_ontic_branching :
    ProbabilisticDescription.PredictivelyBranchesAt
        PhysicsLogic.Philosophy.Probability.Countermodels.unsoundBranchingDescription
          .overinclusive .selected ∧
      ¬PossibilityContext.OnticallyBranchesAt
        PhysicsLogic.Philosophy.Probability.Countermodels.deterministicPossibility
          .selected :=
  PhysicsLogic.Philosophy.Probability.Countermodels.stochastic_prediction_does_not_imply_ontic_indeterminism

end Countermodels

end PhysicsLogic.Papers.BornCollisions1926
