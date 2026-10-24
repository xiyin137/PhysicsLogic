import PhysicsLogic.Framework.PlanarExchangeStatistics
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Wilczek 1982

This module parses *Quantum Mechanics of Fractional-Spin Particles*. It keeps
the one-anyon singular-gauge calculation, identical-two-anyon exchange
boundary condition, generalized spin-statistics interpretation, harmonic-well
spectrum, path-winding description, and many-anyon limitation as distinct
logical routes.

The gauge transformations, boundary-condition calculations, oscillator
spectrum, and configuration-space constructions remain explicit
proposition-valued hypotheses. Lean checks how their exact outputs establish
the paper's conclusions without importing later braid-group or topological
field-theory language.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WilczekFractionalSpin1982

open PhysicsLogic.Framework

universe u

structure WilczekTypes where
  System : Type u
  Composite : Type u
  State : Type u
  Coordinate : Type u
  Path : Type u
  FluxTube : Type u
  VectorPotential : Type u
  Gauge : Type u
  BoundaryCondition : Type u
  Hamiltonian : Type u
  Spectrum : Type u
  ConfigurationSpace : Type u
  CoveringSpace : Type u
  Regime : Type u

inductive WilczekExchangeTheory where
  | chargeFluxCompositeQuantumMechanics

inductive WilczekExchangeWorld where
  | selectedPlanarCompositePair

/-- Typed identity of Wilczek's two-anyon singular-gauge derivation. -/
inductive WilczekPlanarExchangeDerivation where
  | regularGaugeExchangeSymmetryAndSingularGaugeBoundaryCondition
deriving DecidableEq, Repr

/-- Distinct charge-flux composites and their two-particle data at each Delta. -/
structure ChargeFluxStatisticsFamily (T : WilczekTypes) where
  compositeAt : Real -> T.Composite
  pairStateAt : Real -> T.State
  fluxTubeAt : Real -> T.FluxTube
  vectorPotentialAt : Real -> T.VectorPotential
  fullWindingPathAt : Real -> T.Path
  exchangePathAt : Real -> T.Path
  chargeAt : Real -> Real
  fluxAt : Real -> Real
  fullWindingPhaseAt : Real -> Real
  exchangePhaseAt : Real -> Real

/--
Paper-local physical vocabulary. It contains physical data and predicates,
but no proof fields supplying the desired conclusions.
-/
structure FractionalSpinFramework (T : WilczekTypes) where
  anyonSystem : T.System
  chargedFluxComposite : T.Composite
  identicalCompositePair : T.Composite
  oneAnyonState : T.State
  twoAnyonState : T.State
  manyAnyonState : T.State
  relativeCoordinate : T.Coordinate
  fullWindingPath : T.Path
  exchangePath : T.Path
  fluxTube : T.FluxTube
  azimuthalPotential : T.VectorPotential
  regularGauge : T.Gauge
  singularGauge : T.Gauge
  oneAnyonBoundaryCondition : T.BoundaryCondition
  fullWindingBoundaryCondition : T.BoundaryCondition
  exchangeBoundaryCondition : T.BoundaryCondition
  harmonicWellHamiltonian : T.Hamiltonian
  oneAnyonSpectrum : T.Spectrum
  centerOfMassSpectrum : T.Spectrum
  relativeSpectrum : T.Spectrum
  twoAnyonSpectrum : T.Spectrum
  threeAnyonConfigurationSpace : T.ConfigurationSpace
  universalCoveringSpace : T.CoveringSpace
  planarRegime : T.Regime
  weakElectrostaticRegime : T.Regime
  harmonicWellRegime : T.Regime
  manyAnyonRegime : T.Regime

  charge : Real
  flux : Real
  anomalousAngularMomentum : Real
  oneAnyonAngularMomentum : Real
  fullWindingPhase : Real
  exchangePhase : Real
  intrinsicSpin : Real
  anyonSpin : Real
  relativeAngularMomentum : Real
  oscillatorSpacing : Real
  centerOfMassGroundEnergy : Real
  relativeLowerBranchGroundEnergy : Real
  relativeUpperBranchGroundEnergy : Real
  oneAnyonModeNumber : Int
  relativeModeNumber : Int

  effectivelyTwoDimensional :
    T.System → T.Regime → Prop
  chargedParticleTightlyBoundToFluxTube :
    T.Composite → T.FluxTube → Prop
  compositeBelongsToSystem :
    T.Composite → T.System → Prop
  stateRepresentsComposite :
    T.State → T.Composite → Prop
  stateRepresentsIdenticalPair :
    T.State → T.Composite → Prop
  pairRestrictedToPlane :
    T.System → T.State → T.Regime → Prop
  electrostaticForcesPerturbativelySmall :
    T.Composite → T.Regime → Prop
  chargeFluxProductHeldFixed :
    Real → Real → T.Regime → Prop

  azimuthalPotentialHasFluxForm :
    T.VectorPotential → T.FluxTube → Real → Prop
  magneticFieldVanishesOutsideFluxTube :
    T.VectorPotential → T.FluxTube → Prop
  potentialAffectsQuantumStateDespiteZeroExteriorField :
    T.VectorPotential → T.State → Prop
  regularGaugeStateSingleValued :
    T.Gauge → T.State → Prop
  singularGaugeEliminatesExteriorPotential :
    T.Gauge → T.VectorPotential → Prop
  singularGaugeFunctionIsMultivalued :
    T.Gauge → Prop
  gaugeTransformationMapsOneAnyonState :
    T.Gauge → T.Gauge → T.State → Prop
  oneAnyonBoundaryConditionAfterFullRotation :
    T.State → T.BoundaryCondition → Real → Prop
  angularWavefunctionObeysBoundaryCondition :
    T.State → T.BoundaryCondition → Prop
  anomalousAngularMomentumFormula :
    Real → Real → Real → Prop
  oneAnyonAngularMomentumShift :
    T.State → Real → Real → Prop
  oneAnyonAngularMomentumSpectrumShifted :
    T.State → Real → Prop

  pairUsesCenterAndRelativeCoordinates :
    T.State → T.Coordinate → Prop
  eachCompositeMovesInPotentialOfOther :
    T.State → T.VectorPotential → Prop
  underlyingCompositeFieldsBosonic :
    T.Composite → Prop
  regularGaugePairWavefunctionExchangeInvariant :
    T.Gauge → T.State → T.Path → Prop
  singularGaugeEliminatesPairLongRangePotential :
    T.Gauge → T.State → T.VectorPotential → Prop
  fullWindingPathForPair :
    T.State → T.Path → Prop
  exchangePathForPair :
    T.State → T.Path → Prop
  twoExchangesTraceFullWinding :
    T.Path → T.Path → Prop
  fullWindingBoundaryConditionForPair :
    T.State → T.BoundaryCondition → T.Path → Real → Prop
  exchangeBoundaryConditionForPair :
    T.State → T.BoundaryCondition → T.Path → Real → Prop
  fullWindingPhaseFormula :
    Real → Real → Prop
  exchangePhaseFormula :
    Real → Real → Prop
  fullWindingPhaseComposedOfTwoExchangePhases :
    Real → Real → Prop
  bosonicStatisticsAtZeroAnomalousMomentum :
    T.State → Prop
  fermionicStatisticsAtHalfAnomalousMomentum :
    T.State → Prop
  statisticsInterpolateBetweenBosonAndFermion :
    T.State → Real → Prop
  continuousStatisticsInterpolationBetweenAt :
    T.State → Real → Real → Prop
  exchangePhaseHasFractionalStatistics :
    T.State → Real → T.Regime → Prop
  relativeAngularMomentumFormula :
    T.State → Real → Real → Prop
  nonzeroAnomalousMomentumProducesCentrifugalBarrier :
    T.State → Real → Prop

  anyonSpinFormula :
    T.Composite → Real → Real → Real → Prop
  interchangePhaseEqualsTwoPiSpinPhase :
    T.State → Real → Real → Prop
  fermionicUnderlyingFieldsAddMinusSign :
    T.Composite → T.State → Prop
  generalizedSpinStatisticsConnection :
    T.Composite → T.State → Real → Prop

  harmonicPotentialSeparatesCenterAndRelativeMotion :
    T.Hamiltonian → T.State → Prop
  oneAnyonOscillatorSpectrum :
    T.Hamiltonian → T.Spectrum → Real → Prop
  centerOfMassOscillatorSpectrum :
    T.Hamiltonian → T.Spectrum → Real → Prop
  relativeOscillatorSpectrumUsesShiftedAngularMomenta :
    T.Hamiltonian → T.Spectrum → Real → Real → Prop
  energyOccursInSpectrum :
    Real → T.Spectrum → Prop
  totalSpectrumReadFromSeparatedSpectra :
    T.Spectrum → T.Spectrum → T.Spectrum → Prop
  twoAnyonLevelsSimplyGeneratedFromOneAnyonLevels :
    T.Spectrum → T.Spectrum → Prop

  pathAmplitudePhaseProportionalToWindingNumber :
    T.State → T.Path → Real → Prop
  windingPhaseCanBeViewedAsTopologicalInteraction :
    T.State → T.Path → Prop
  windingPhaseCanBeIncorporatedIntoStates :
    T.State → T.Path → Prop
  relativeTurningAngleControlsAmplitude :
    T.State → T.Path → Prop
  extendedNonPeriodicStatesRequired :
    T.State → Prop

  threeOrMoreIdenticalAnyons :
    T.System → T.Regime → Prop
  configurationSpaceIdentifiesPermutations :
    T.ConfigurationSpace → Prop
  coincidenceConfigurationsExcluded :
    T.ConfigurationSpace → Prop
  wavefunctionDefinedOnUniversalCover :
    T.State → T.CoveringSpace → T.ConfigurationSpace → Prop
  exchangeBoundaryConditionsLiftToCover :
    T.BoundaryCondition → T.CoveringSpace → Prop
  universalCoverAwkwardToParametrize :
    T.CoveringSpace → Prop
  paperProvidesCompleteManyAnyonSolution :
    T.System → Prop
  manyAnyonStatisticalMechanicsRemainsOpen :
    T.System → Prop

namespace FractionalSpinFramework

variable {T : WilczekTypes}

def OneAnyonSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.effectivelyTwoDimensional
      framework.anyonSystem framework.planarRegime ∧
    framework.chargedParticleTightlyBoundToFluxTube
      framework.chargedFluxComposite framework.fluxTube ∧
    framework.compositeBelongsToSystem
      framework.chargedFluxComposite framework.anyonSystem ∧
    framework.stateRepresentsComposite
      framework.oneAnyonState framework.chargedFluxComposite ∧
    framework.regularGaugeStateSingleValued
      framework.regularGauge framework.oneAnyonState

def OneAnyonGaugeCalculation
    (framework : FractionalSpinFramework T) : Prop :=
  framework.OneAnyonSetup →
    framework.azimuthalPotentialHasFluxForm
        framework.azimuthalPotential framework.fluxTube framework.flux ∧
      framework.magneticFieldVanishesOutsideFluxTube
        framework.azimuthalPotential framework.fluxTube ∧
      framework.potentialAffectsQuantumStateDespiteZeroExteriorField
        framework.azimuthalPotential framework.oneAnyonState ∧
      framework.singularGaugeEliminatesExteriorPotential
        framework.singularGauge framework.azimuthalPotential ∧
      framework.singularGaugeFunctionIsMultivalued
        framework.singularGauge ∧
      framework.gaugeTransformationMapsOneAnyonState
        framework.regularGauge framework.singularGauge
          framework.oneAnyonState ∧
      framework.oneAnyonBoundaryConditionAfterFullRotation
        framework.oneAnyonState framework.oneAnyonBoundaryCondition
          framework.fullWindingPhase ∧
      framework.angularWavefunctionObeysBoundaryCondition
        framework.oneAnyonState framework.oneAnyonBoundaryCondition ∧
      framework.anomalousAngularMomentumFormula
        framework.charge framework.flux framework.anomalousAngularMomentum ∧
      framework.anomalousAngularMomentum =
        framework.charge * framework.flux / (2 * Real.pi) ∧
      framework.oneAnyonAngularMomentumShift
        framework.oneAnyonState framework.anomalousAngularMomentum
          framework.oneAnyonAngularMomentum ∧
      framework.oneAnyonAngularMomentumSpectrumShifted
        framework.oneAnyonState framework.anomalousAngularMomentum ∧
      framework.oneAnyonAngularMomentum =
        (framework.oneAnyonModeNumber : Real) +
          framework.anomalousAngularMomentum

def OneAnyonAngularMomentumResult
    (framework : FractionalSpinFramework T) : Prop :=
  framework.anomalousAngularMomentum =
      framework.charge * framework.flux / (2 * Real.pi) ∧
    framework.oneAnyonAngularMomentumShift
      framework.oneAnyonState framework.anomalousAngularMomentum
        framework.oneAnyonAngularMomentum ∧
    framework.oneAnyonAngularMomentumSpectrumShifted
      framework.oneAnyonState framework.anomalousAngularMomentum ∧
    framework.angularWavefunctionObeysBoundaryCondition
      framework.oneAnyonState framework.oneAnyonBoundaryCondition ∧
    framework.oneAnyonAngularMomentum =
      (framework.oneAnyonModeNumber : Real) +
        framework.anomalousAngularMomentum

theorem singular_gauge_boundary_condition_shifts_one_anyon_angular_momentum
    (framework : FractionalSpinFramework T)
    (setup : framework.OneAnyonSetup)
    (calculation : framework.OneAnyonGaugeCalculation) :
    framework.OneAnyonAngularMomentumResult := by
  have result := calculation setup
  rcases result with
    ⟨_, _, _, _, _, _, _, angularBoundary, _, deltaEquation,
      angularShift, shiftedSpectrum, angularEquation⟩
  exact
    ⟨deltaEquation, angularShift, shiftedSpectrum,
      angularBoundary, angularEquation⟩

def TwoAnyonLocalSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.effectivelyTwoDimensional
      framework.anyonSystem framework.weakElectrostaticRegime ∧
    framework.stateRepresentsIdenticalPair
      framework.twoAnyonState framework.identicalCompositePair ∧
    framework.pairRestrictedToPlane
      framework.anyonSystem framework.twoAnyonState
        framework.weakElectrostaticRegime ∧
    framework.electrostaticForcesPerturbativelySmall
      framework.identicalCompositePair framework.weakElectrostaticRegime ∧
    framework.chargeFluxProductHeldFixed
      framework.charge framework.flux framework.weakElectrostaticRegime ∧
    framework.pairUsesCenterAndRelativeCoordinates
      framework.twoAnyonState framework.relativeCoordinate ∧
    framework.eachCompositeMovesInPotentialOfOther
      framework.twoAnyonState framework.azimuthalPotential ∧
    framework.underlyingCompositeFieldsBosonic
      framework.identicalCompositePair ∧
    framework.fullWindingPathForPair
      framework.twoAnyonState framework.fullWindingPath ∧
    framework.exchangePathForPair
      framework.twoAnyonState framework.exchangePath ∧
    framework.twoExchangesTraceFullWinding
      framework.exchangePath framework.fullWindingPath

def TwoAnyonExchangeSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.OneAnyonAngularMomentumResult ∧
    framework.TwoAnyonLocalSetup

theorem one_anyon_result_and_two_anyon_local_setup_yield_two_anyon_setup
    (framework : FractionalSpinFramework T)
    (oneAnyon : framework.OneAnyonAngularMomentumResult)
    (localSetup : framework.TwoAnyonLocalSetup) :
    framework.TwoAnyonExchangeSetup :=
  ⟨oneAnyon, localSetup⟩

def TwoAnyonPhaseCalculation
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangeSetup →
    framework.regularGaugePairWavefunctionExchangeInvariant
        framework.regularGauge framework.twoAnyonState
          framework.exchangePath ∧
      framework.singularGaugeEliminatesPairLongRangePotential
        framework.singularGauge framework.twoAnyonState
          framework.azimuthalPotential ∧
      framework.fullWindingBoundaryConditionForPair
        framework.twoAnyonState framework.fullWindingBoundaryCondition
          framework.fullWindingPath framework.fullWindingPhase ∧
      framework.exchangeBoundaryConditionForPair
        framework.twoAnyonState framework.exchangeBoundaryCondition
          framework.exchangePath framework.exchangePhase ∧
      framework.fullWindingPhaseFormula
        framework.anomalousAngularMomentum framework.fullWindingPhase ∧
      framework.fullWindingPhase =
        4 * Real.pi * framework.anomalousAngularMomentum ∧
      framework.exchangePhaseFormula
        framework.anomalousAngularMomentum framework.exchangePhase ∧
      framework.exchangePhase =
        2 * Real.pi * framework.anomalousAngularMomentum ∧
      framework.fullWindingPhaseComposedOfTwoExchangePhases
        framework.fullWindingPhase framework.exchangePhase ∧
      framework.fullWindingPhase = 2 * framework.exchangePhase ∧
      framework.relativeAngularMomentumFormula
        framework.twoAnyonState framework.anomalousAngularMomentum
          framework.relativeAngularMomentum ∧
      framework.relativeAngularMomentum =
        2 * (framework.relativeModeNumber : Real) +
          2 * framework.anomalousAngularMomentum

def TwoAnyonExchangePhaseResult
    (framework : FractionalSpinFramework T) : Prop :=
  framework.fullWindingBoundaryConditionForPair
      framework.twoAnyonState framework.fullWindingBoundaryCondition
        framework.fullWindingPath framework.fullWindingPhase ∧
    framework.exchangeBoundaryConditionForPair
      framework.twoAnyonState framework.exchangeBoundaryCondition
        framework.exchangePath framework.exchangePhase ∧
    framework.fullWindingPhase =
      4 * Real.pi * framework.anomalousAngularMomentum ∧
    framework.exchangePhase =
      2 * Real.pi * framework.anomalousAngularMomentum ∧
    framework.fullWindingPhaseComposedOfTwoExchangePhases
      framework.fullWindingPhase framework.exchangePhase ∧
    framework.fullWindingPhase = 2 * framework.exchangePhase

/--
PRL p. 958, equations (5)-(6): regular-gauge exchange symmetry and the
singular-gauge boundary conditions determine the full-winding and exchange
phases. The later relative-angular-momentum and harmonic-well calculations
are excluded.
-/
def SingularGaugeExchangeCalculation
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangeSetup ->
    framework.regularGaugePairWavefunctionExchangeInvariant
        framework.regularGauge framework.twoAnyonState
          framework.exchangePath ∧
      framework.singularGaugeEliminatesPairLongRangePotential
        framework.singularGauge framework.twoAnyonState
          framework.azimuthalPotential ∧
        framework.TwoAnyonExchangePhaseResult

theorem two_anyon_boundary_conditions_identify_exchange_phase
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.TwoAnyonPhaseCalculation) :
    framework.TwoAnyonExchangePhaseResult := by
  have result := calculation setup
  exact
    ⟨result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.2.1, result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.1⟩

/-- The broader phase calculation contains the p. 958 singular-gauge route. -/
theorem two_anyon_phase_calculation_supplies_singular_gauge_exchange_calculation
    (framework : FractionalSpinFramework T)
    (calculation : framework.TwoAnyonPhaseCalculation) :
    framework.SingularGaugeExchangeCalculation :=
  fun setup =>
    ⟨(calculation setup).1, (calculation setup).2.1,
      framework.two_anyon_boundary_conditions_identify_exchange_phase
        setup calculation⟩

/-- The weak-force, fixed-product approximation applies separately to each composite. -/
def ChargeFluxFamilyPhysicalMemberAt
    (framework : FractionalSpinFramework T)
    (family : ChargeFluxStatisticsFamily T)
    (delta : Real) : Prop :=
  framework.chargedParticleTightlyBoundToFluxTube
      (family.compositeAt delta) (family.fluxTubeAt delta) ∧
    framework.compositeBelongsToSystem
      (family.compositeAt delta) framework.anyonSystem ∧
    framework.stateRepresentsIdenticalPair
      (family.pairStateAt delta) (family.compositeAt delta) ∧
    framework.pairRestrictedToPlane
      framework.anyonSystem (family.pairStateAt delta)
        framework.weakElectrostaticRegime ∧
    framework.electrostaticForcesPerturbativelySmall
      (family.compositeAt delta) framework.weakElectrostaticRegime ∧
    framework.chargeFluxProductHeldFixed
      (family.chargeAt delta) (family.fluxAt delta)
        framework.weakElectrostaticRegime ∧
    framework.azimuthalPotentialHasFluxForm
      (family.vectorPotentialAt delta) (family.fluxTubeAt delta)
        (family.fluxAt delta) ∧
    framework.underlyingCompositeFieldsBosonic
      (family.compositeAt delta) ∧
    framework.fullWindingPathForPair
      (family.pairStateAt delta) (family.fullWindingPathAt delta) ∧
    framework.exchangePathForPair
      (family.pairStateAt delta) (family.exchangePathAt delta) ∧
    framework.twoExchangesTraceFullWinding
      (family.exchangePathAt delta) (family.fullWindingPathAt delta)

/-- Source equations (5)-(6), including the physical charge-flux mechanism. -/
def ChargeFluxFamilySourcePhaseLawsAt
    (framework : FractionalSpinFramework T)
    (family : ChargeFluxStatisticsFamily T)
    (delta : Real) : Prop :=
  family.chargeAt delta * family.fluxAt delta =
      2 * Real.pi * delta ∧
    family.exchangePhaseAt delta = 2 * Real.pi * delta ∧
    family.fullWindingPhaseAt delta = 4 * Real.pi * delta ∧
    family.fullWindingPhaseAt delta = 2 * family.exchangePhaseAt delta ∧
    framework.exchangePhaseFormula delta (family.exchangePhaseAt delta) ∧
    framework.fullWindingPhaseFormula delta
      (family.fullWindingPhaseAt delta) ∧
    framework.fullWindingPhaseComposedOfTwoExchangePhases
      (family.fullWindingPhaseAt delta) (family.exchangePhaseAt delta)

/-- The selected calculation is one member, not the entire interpolating family. -/
def ChargeFluxFamilyAgreesWithSelectedPair
    (framework : FractionalSpinFramework T)
    (family : ChargeFluxStatisticsFamily T) : Prop :=
  family.compositeAt framework.anomalousAngularMomentum =
      framework.identicalCompositePair ∧
    family.pairStateAt framework.anomalousAngularMomentum =
      framework.twoAnyonState ∧
    family.fluxTubeAt framework.anomalousAngularMomentum =
      framework.fluxTube ∧
    family.vectorPotentialAt framework.anomalousAngularMomentum =
      framework.azimuthalPotential ∧
    family.fullWindingPathAt framework.anomalousAngularMomentum =
      framework.fullWindingPath ∧
    family.exchangePathAt framework.anomalousAngularMomentum =
      framework.exchangePath ∧
    family.chargeAt framework.anomalousAngularMomentum =
      framework.charge ∧
    family.fluxAt framework.anomalousAngularMomentum =
      framework.flux ∧
    family.fullWindingPhaseAt framework.anomalousAngularMomentum =
      framework.fullWindingPhase ∧
    family.exchangePhaseAt framework.anomalousAngularMomentum =
      framework.exchangePhase

def SourceChargeFluxInterpolationFamilyAt
    (framework : FractionalSpinFramework T)
    (family : ChargeFluxStatisticsFamily T) : Prop :=
  framework.ChargeFluxFamilyAgreesWithSelectedPair family ∧
    ∀ delta : Real, 0 ≤ delta -> delta ≤ (1 / 2 : Real) ->
      framework.ChargeFluxFamilyPhysicalMemberAt family delta ∧
        framework.ChargeFluxFamilySourcePhaseLawsAt family delta

def SourceChargeFluxInterpolationFamily
    (framework : FractionalSpinFramework T) : Prop :=
  ∃ family : ChargeFluxStatisticsFamily T,
    framework.SourceChargeFluxInterpolationFamilyAt family

theorem source_charge_flux_family_has_continuous_exchange_phase
    (framework : FractionalSpinFramework T)
    (family : ChargeFluxStatisticsFamily T)
    (source : framework.SourceChargeFluxInterpolationFamilyAt family) :
    ContinuousOn family.exchangePhaseAt (Set.Icc 0 (1 / 2 : Real)) := by
  have linearContinuous :
      Continuous (fun delta : Real => 2 * Real.pi * delta) :=
    continuous_const.mul continuous_id
  apply linearContinuous.continuousOn.congr
  intro delta deltaIn
  exact (source.2 delta deltaIn.1 deltaIn.2).2.2.1

theorem source_charge_flux_family_recovers_bose_and_fermi_exchange_phases
    (framework : FractionalSpinFramework T)
    (family : ChargeFluxStatisticsFamily T)
    (source : framework.SourceChargeFluxInterpolationFamilyAt family) :
    family.exchangePhaseAt 0 = 0 ∧
      family.exchangePhaseAt (1 / 2 : Real) = Real.pi := by
  have bose := (source.2 0 (by norm_num) (by norm_num)).2.2.1
  have fermi :=
    (source.2 (1 / 2 : Real) (by norm_num) (by norm_num)).2.2.1
  constructor
  · simpa using bose
  · calc
      family.exchangePhaseAt (1 / 2 : Real) =
          2 * Real.pi * (1 / 2 : Real) := fermi
      _ = Real.pi := by ring

theorem source_charge_flux_family_varies_product_between_statistics_endpoints
    (framework : FractionalSpinFramework T)
    (family : ChargeFluxStatisticsFamily T)
    (source : framework.SourceChargeFluxInterpolationFamilyAt family) :
    family.chargeAt 0 * family.fluxAt 0 = 0 ∧
      family.chargeAt (1 / 2 : Real) *
          family.fluxAt (1 / 2 : Real) = Real.pi ∧
        family.chargeAt 0 * family.fluxAt 0 ≠
          family.chargeAt (1 / 2 : Real) *
            family.fluxAt (1 / 2 : Real) := by
  have bose := (source.2 0 (by norm_num) (by norm_num)).2.1
  have fermi :=
    (source.2 (1 / 2 : Real) (by norm_num) (by norm_num)).2.1
  have boseProduct : family.chargeAt 0 * family.fluxAt 0 = 0 := by
    simpa using bose
  have fermiProduct :
      family.chargeAt (1 / 2 : Real) *
        family.fluxAt (1 / 2 : Real) = Real.pi := by
    calc
      family.chargeAt (1 / 2 : Real) *
          family.fluxAt (1 / 2 : Real) =
        2 * Real.pi * (1 / 2 : Real) := fermi
      _ = Real.pi := by ring
  exact ⟨boseProduct, fermiProduct, by
    rw [boseProduct, fermiProduct]
    exact ne_of_lt Real.pi_pos⟩

def IntermediateStatisticsParameter
    (framework : FractionalSpinFramework T) : Prop :=
  0 < framework.anomalousAngularMomentum ∧
    framework.anomalousAngularMomentum < (1 / 2 : Real)

def FractionalStatisticsResult
    (framework : FractionalSpinFramework T) : Prop :=
  framework.bosonicStatisticsAtZeroAnomalousMomentum
      framework.twoAnyonState ∧
    framework.fermionicStatisticsAtHalfAnomalousMomentum
      framework.twoAnyonState ∧
    framework.statisticsInterpolateBetweenBosonAndFermion
      framework.twoAnyonState framework.anomalousAngularMomentum ∧
    framework.continuousStatisticsInterpolationBetweenAt
      framework.twoAnyonState 0 (1 / 2 : Real) ∧
    framework.exchangePhaseHasFractionalStatistics
      framework.twoAnyonState framework.exchangePhase
        framework.weakElectrostaticRegime ∧
    framework.SourceChargeFluxInterpolationFamily

def FractionalStatisticsBridge
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangePhaseResult →
    framework.IntermediateStatisticsParameter →
      framework.FractionalStatisticsResult

/-- Narrow p. 958 classification required by the shared exchange endpoint. -/
def SingularGaugeFractionalStatisticsClassification
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangePhaseResult ->
    framework.IntermediateStatisticsParameter ->
      framework.exchangePhaseHasFractionalStatistics
        framework.twoAnyonState framework.exchangePhase
          framework.weakElectrostaticRegime

theorem intermediate_charge_flux_parameter_yields_fractional_statistics
    (framework : FractionalSpinFramework T)
    (exchange : framework.TwoAnyonExchangePhaseResult)
    (intermediate : framework.IntermediateStatisticsParameter)
    (bridge : framework.FractionalStatisticsBridge) :
    framework.FractionalStatisticsResult :=
  bridge exchange intermediate

/-- The broader interpolation bridge supplies the narrow source classification. -/
theorem fractional_statistics_bridge_supplies_singular_gauge_classification
    (framework : FractionalSpinFramework T)
    (bridge : framework.FractionalStatisticsBridge) :
    framework.SingularGaugeFractionalStatisticsClassification :=
  fun exchange intermediate => (bridge exchange intermediate).2.2.2.2.1

/--
Raw source premises for Wilczek 1982 p. 958. They retain the regular-gauge
exchange premise, singular-gauge boundary-condition calculation, and
intermediate-statistics classification, but no shared route, established
exchange result, harmonic-well spectrum, or many-anyon conclusion.
-/
def WilczekPlanarExchangeDerivationObtains
    (framework : FractionalSpinFramework T) :
    WilczekPlanarExchangeDerivation -> Prop
  | .regularGaugeExchangeSymmetryAndSingularGaugeBoundaryCondition =>
      framework.TwoAnyonExchangeSetup ∧
        framework.SingularGaugeExchangeCalculation ∧
          framework.IntermediateStatisticsParameter ∧
            framework.SingularGaugeFractionalStatisticsClassification

theorem fractional_statistics_result_retains_endpoint_classification
    (framework : FractionalSpinFramework T)
    (result : framework.FractionalStatisticsResult) :
    framework.bosonicStatisticsAtZeroAnomalousMomentum
        framework.twoAnyonState ∧
      framework.fermionicStatisticsAtHalfAnomalousMomentum
        framework.twoAnyonState :=
  ⟨result.1, result.2.1⟩

theorem fractional_statistics_result_retains_continuous_interpolation
    (framework : FractionalSpinFramework T)
    (result : framework.FractionalStatisticsResult) :
    framework.continuousStatisticsInterpolationBetweenAt
      framework.twoAnyonState 0 (1 / 2 : Real) :=
  result.2.2.2.1

theorem fractional_statistics_result_retains_physical_charge_flux_family
    (framework : FractionalSpinFramework T)
    (result : framework.FractionalStatisticsResult) :
    framework.SourceChargeFluxInterpolationFamily :=
  result.2.2.2.2.2

def toPlanarExchangeStatisticsContext
    (framework : FractionalSpinFramework T) :
    PlanarExchangeStatisticsContext
      T.System T.State T.Path Real T.Regime where
  selectedSystem := framework.anyonSystem
  selectedPair := framework.twoAnyonState
  selectedFullWindingPath := framework.fullWindingPath
  selectedExchangePath := framework.exchangePath
  selectedFullWindingPhase := framework.fullWindingPhase
  selectedExchangePhase := framework.exchangePhase
  selectedRegime := framework.weakElectrostaticRegime
  pairConsistsOfIdenticalExcitations :=
    fun system pair regime =>
      system = framework.anyonSystem ∧
        pair = framework.twoAnyonState ∧
          regime = framework.weakElectrostaticRegime ∧
            framework.stateRepresentsIdenticalPair
              pair framework.identicalCompositePair
  pairRestrictedToPlanarConfiguration :=
    fun system pair regime =>
      system = framework.anyonSystem ∧
        pair = framework.twoAnyonState ∧
          regime = framework.weakElectrostaticRegime ∧
            framework.pairRestrictedToPlane system pair regime
  fullWindingPathForPair :=
    fun pair path =>
      pair = framework.twoAnyonState ∧
        path = framework.fullWindingPath ∧
          framework.fullWindingPathForPair pair path
  exchangePathForPair :=
    fun pair path =>
      pair = framework.twoAnyonState ∧
        path = framework.exchangePath ∧
          framework.exchangePathForPair pair path
  twoExchangesTraceFullWinding :=
    fun exchangePath fullWindingPath =>
      exchangePath = framework.exchangePath ∧
        fullWindingPath = framework.fullWindingPath ∧
          framework.twoExchangesTraceFullWinding
            exchangePath fullWindingPath
  fullWindingPhaseObtained :=
    fun system pair path phase regime =>
      system = framework.anyonSystem ∧
        pair = framework.twoAnyonState ∧
          path = framework.fullWindingPath ∧
            phase = framework.fullWindingPhase ∧
              regime = framework.weakElectrostaticRegime ∧
                framework.fullWindingBoundaryConditionForPair
                  pair framework.fullWindingBoundaryCondition path phase
  exchangePhaseObtained :=
    fun system pair path phase regime =>
      system = framework.anyonSystem ∧
        pair = framework.twoAnyonState ∧
          path = framework.exchangePath ∧
            phase = framework.exchangePhase ∧
              regime = framework.weakElectrostaticRegime ∧
                framework.exchangeBoundaryConditionForPair
                  pair framework.exchangeBoundaryCondition path phase
  fullWindingPhaseComposedOfTwoExchangePhases :=
    fun fullWindingPhase exchangePhase =>
      fullWindingPhase = framework.fullWindingPhase ∧
        exchangePhase = framework.exchangePhase ∧
          framework.fullWindingPhaseComposedOfTwoExchangePhases
            fullWindingPhase exchangePhase
  exchangePhaseClassifiedAsFractional :=
    fun pair phase regime =>
      pair = framework.twoAnyonState ∧
        phase = framework.exchangePhase ∧
          regime = framework.weakElectrostaticRegime ∧
            framework.exchangePhaseHasFractionalStatistics
              pair phase regime

def planarExchangeStatisticsModel
    (framework : FractionalSpinFramework T) :
    PlanarExchangeStatisticsModel
      T.System T.State T.Path Real T.Regime :=
  framework.toPlanarExchangeStatisticsContext.modelAt
    framework.anyonSystem framework.twoAnyonState framework.fullWindingPath
      framework.exchangePath framework.fullWindingPhase
        framework.exchangePhase framework.weakElectrostaticRegime

theorem planar_exchange_statistics_model_retains_paper_semantics
    (framework : FractionalSpinFramework T) :
    framework.toPlanarExchangeStatisticsContext
      |>.SelectedPlanarExchangeStatisticsSemanticsAt
        framework.planarExchangeStatisticsModel :=
  rfl

theorem two_anyon_setup_realizes_shared_selected_exchange_setup
    (framework : FractionalSpinFramework T)
    (identical :
      framework.stateRepresentsIdenticalPair
        framework.twoAnyonState framework.identicalCompositePair)
    (planar :
      framework.pairRestrictedToPlane
        framework.anyonSystem framework.twoAnyonState
          framework.weakElectrostaticRegime)
    (fullPath :
      framework.fullWindingPathForPair
        framework.twoAnyonState framework.fullWindingPath)
    (exchangePath :
      framework.exchangePathForPair
        framework.twoAnyonState framework.exchangePath)
    (twice :
      framework.twoExchangesTraceFullWinding
        framework.exchangePath framework.fullWindingPath) :
    framework.toPlanarExchangeStatisticsContext
      |>.SelectedSetupAt framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  apply shared.selected_semantics_and_context_setup_establish_model_setup
    framework.planar_exchange_statistics_model_retains_paper_semantics
  exact
    ⟨⟨rfl, rfl, rfl, identical⟩,
      ⟨rfl, rfl, rfl, planar⟩,
      ⟨rfl, rfl, fullPath⟩,
      ⟨rfl, rfl, exchangePath⟩,
      ⟨rfl, rfl, twice⟩⟩

def toPlanarExchangeStatisticsInterpretation
    (framework : FractionalSpinFramework T) :
    PlanarExchangeStatisticsInterpretation
      WilczekExchangeTheory WilczekExchangeWorld
      T.System T.State T.Path Real T.Regime where
  theoryUsesExchangeModel := fun theory model =>
    theory = .chargeFluxCompositeQuantumMechanics ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.effectivelyTwoDimensional model.system model.regime ∧
          framework.electrostaticForcesPerturbativelySmall
            framework.identicalCompositePair model.regime ∧
            framework.chargeFluxProductHeldFixed
              framework.charge framework.flux model.regime
  exchangeModelRepresentsWorld := fun model world =>
    world = .selectedPlanarCompositePair ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.stateRepresentsIdenticalPair
          model.pair framework.identicalCompositePair ∧
          framework.pairRestrictedToPlane
            model.system model.pair model.regime ∧
            framework.fullWindingPathForPair
              model.pair model.fullWindingPath ∧
              framework.exchangePathForPair
                model.pair model.exchangePath ∧
                framework.twoExchangesTraceFullWinding
                  model.exchangePath model.fullWindingPath
  theoryClaim := fun theory model claim =>
    theory = .chargeFluxCompositeQuantumMechanics ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.toPlanarExchangeStatisticsContext.ClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = .selectedPlanarCompositePair ∧
      model = framework.planarExchangeStatisticsModel ∧
        framework.toPlanarExchangeStatisticsContext.ClaimHoldsAt model claim

theorem two_anyon_inputs_make_shared_planar_exchange_route_applicable
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.TwoAnyonPhaseCalculation)
    (intermediate : framework.IntermediateStatisticsParameter)
    (classification : framework.FractionalStatisticsBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.RouteApplicableAt
        framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  have sharedSetup :
      shared.SelectedSetupAt framework.planarExchangeStatisticsModel :=
    framework.two_anyon_setup_realizes_shared_selected_exchange_setup
      setup.2.2.1 setup.2.2.2.1 setup.2.2.2.2.2.2.2.2.2.1
        setup.2.2.2.2.2.2.2.2.2.2.1
          setup.2.2.2.2.2.2.2.2.2.2.2
  have exchange :=
    framework.two_anyon_boundary_conditions_identify_exchange_phase
      setup calculation
  have phaseCalculation :
      shared.PhaseCalculationAt framework.planarExchangeStatisticsModel := by
    intro _data
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      ⟨⟨rfl, rfl, rfl, rfl, rfl, exchange.1⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, exchange.2.1⟩,
        ⟨rfl, rfl, exchange.2.2.2.2.1⟩⟩
  have fractionalResult :=
    framework.intermediate_charge_flux_parameter_yields_fractional_statistics
      exchange intermediate classification
  have fractional :
      framework.exchangePhaseHasFractionalStatistics
        framework.twoAnyonState framework.exchangePhase
          framework.weakElectrostaticRegime :=
    fractionalResult.2.2.2.2.1
  have classificationBridge :
      shared.FractionalStatisticsBridgeAt
        framework.planarExchangeStatisticsModel := by
    intro _dataAndPhases
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      (⟨rfl, rfl, rfl, fractional⟩)
  exact
    shared.setup_and_calculations_make_route_applicable
      sharedSetup phaseCalculation classificationBridge

theorem two_anyon_route_realizes_shared_planar_exchange_statistics
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.TwoAnyonPhaseCalculation)
    (intermediate : framework.IntermediateStatisticsParameter)
    (classification : framework.FractionalStatisticsBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.EstablishedPlanarExchangeStatisticsAt
        framework.planarExchangeStatisticsModel :=
  framework.toPlanarExchangeStatisticsContext
    |>.applicable_route_establishes_planar_exchange_statistics
      (framework.two_anyon_inputs_make_shared_planar_exchange_route_applicable
        setup calculation intermediate classification)

/--
Wilczek's narrow p. 958 inputs execute directly into the common route without
the relative-angular-momentum or harmonic-well calculations.
-/
theorem singular_gauge_inputs_make_shared_planar_exchange_route_applicable
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.SingularGaugeExchangeCalculation)
    (intermediate : framework.IntermediateStatisticsParameter)
    (classification :
      framework.SingularGaugeFractionalStatisticsClassification) :
    framework.toPlanarExchangeStatisticsContext
      |>.RouteApplicableAt framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  have sharedSetup :
      shared.SelectedSetupAt framework.planarExchangeStatisticsModel :=
    framework.two_anyon_setup_realizes_shared_selected_exchange_setup
      setup.2.2.1 setup.2.2.2.1 setup.2.2.2.2.2.2.2.2.2.1
        setup.2.2.2.2.2.2.2.2.2.2.1
          setup.2.2.2.2.2.2.2.2.2.2.2
  have sourceResult := calculation setup
  have exchange := sourceResult.2.2
  have phaseCalculation :
      shared.PhaseCalculationAt framework.planarExchangeStatisticsModel := by
    intro _data
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      ⟨⟨rfl, rfl, rfl, rfl, rfl, exchange.1⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, exchange.2.1⟩,
        ⟨rfl, rfl, exchange.2.2.2.2.1⟩⟩
  have fractional := classification exchange intermediate
  have classificationBridge :
      shared.FractionalStatisticsBridgeAt
        framework.planarExchangeStatisticsModel := by
    intro _dataAndPhases
    simpa [planarExchangeStatisticsModel,
      PlanarExchangeStatisticsContext.modelAt,
      PlanarExchangeStatisticsContext.calculationModelAt] using
      (⟨rfl, rfl, rfl, fractional⟩)
  exact
    shared.setup_and_calculations_make_route_applicable
      sharedSetup phaseCalculation classificationBridge

theorem two_anyon_route_exhibits_nonvacuous_shared_planar_exchange_statistics
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.TwoAnyonPhaseCalculation)
    (intermediate : framework.IntermediateStatisticsParameter)
    (classification : framework.FractionalStatisticsBridge) :
    framework.planarExchangeStatisticsModel
      |>.NonvacuousPlanarExchangeStatisticsAt :=
  framework.toPlanarExchangeStatisticsContext
    |>.established_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics
      (framework
        |>.two_anyon_route_realizes_shared_planar_exchange_statistics
          setup calculation intermediate classification)

/--
Wilczek's charge-flux winding calculation and separate fractional-
classification bridge realize the shared structural explanation. No generic
anyon, gauge, braid-group, or topological-order ontology is imported.
-/
theorem two_anyon_route_realizes_structural_planar_exchange_statistics_explanation
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.TwoAnyonPhaseCalculation)
    (intermediate : framework.IntermediateStatisticsParameter)
    (classification : framework.FractionalStatisticsBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.DirectStructuralPlanarExchangeStatisticsExplanationAt
        framework.planarExchangeStatisticsModel :=
  framework.toPlanarExchangeStatisticsContext
    |>.applicable_route_realizes_structural_planar_exchange_statistics
      (framework.two_anyon_inputs_make_shared_planar_exchange_route_applicable
        setup calculation intermediate classification)

/--
Wilczek's exact regular-gauge/singular-gauge derivation realizes a
source-sensitive fractional-statistics explanation. It consumes neither the
later spectral calculations nor an established shared endpoint.
-/
theorem
    singular_gauge_inputs_realize_source_structural_planar_exchange_statistics_explanation
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.SingularGaugeExchangeCalculation)
    (intermediate : framework.IntermediateStatisticsParameter)
    (classification :
      framework.SingularGaugeFractionalStatisticsClassification) :
    framework.toPlanarExchangeStatisticsContext
      |>.SourceStructuralPlanarExchangeStatisticsExplanationAt
        framework.planarExchangeStatisticsModel
        .regularGaugeExchangeSymmetryAndSingularGaugeBoundaryCondition
        framework.WilczekPlanarExchangeDerivationObtains := by
  have sourceRealized :
      framework.WilczekPlanarExchangeDerivationObtains
        .regularGaugeExchangeSymmetryAndSingularGaugeBoundaryCondition :=
    ⟨setup, calculation, intermediate, classification⟩
  exact
    framework.toPlanarExchangeStatisticsContext
      |>.source_derivation_and_applicable_route_realize_source_structural_planar_exchange_statistics
        .regularGaugeExchangeSymmetryAndSingularGaugeBoundaryCondition
        framework.WilczekPlanarExchangeDerivationObtains
        sourceRealized
        (framework
          |>.singular_gauge_inputs_make_shared_planar_exchange_route_applicable
            setup calculation intermediate classification)

theorem two_anyon_exchange_model_inputs_establish_theory_model_grounding
    (framework : FractionalSpinFramework T)
    (effective :
      framework.effectivelyTwoDimensional
        framework.anyonSystem framework.weakElectrostaticRegime)
    (weakForces :
      framework.electrostaticForcesPerturbativelySmall
        framework.identicalCompositePair framework.weakElectrostaticRegime)
    (fixedProduct :
      framework.chargeFluxProductHeldFixed
        framework.charge framework.flux framework.weakElectrostaticRegime)
    (identical :
      framework.stateRepresentsIdenticalPair
        framework.twoAnyonState framework.identicalCompositePair)
    (planar :
      framework.pairRestrictedToPlane
        framework.anyonSystem framework.twoAnyonState
          framework.weakElectrostaticRegime)
    (fullPath :
      framework.fullWindingPathForPair
        framework.twoAnyonState framework.fullWindingPath)
    (exchangePath :
      framework.exchangePathForPair
        framework.twoAnyonState framework.exchangePath)
    (twice :
      framework.twoExchangesTraceFullWinding
        framework.exchangePath framework.fullWindingPath) :
    framework.toPlanarExchangeStatisticsContext
      |>.TheoryModelGroundingAt
        framework.toPlanarExchangeStatisticsInterpretation
          .chargeFluxCompositeQuantumMechanics
            .selectedPlanarCompositePair
              framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  apply shared.theory_model_inputs_establish_grounding
    framework.toPlanarExchangeStatisticsInterpretation
  · exact
      framework.two_anyon_setup_realizes_shared_selected_exchange_setup
        identical planar fullPath exchangePath twice
  · exact ⟨rfl, rfl, effective, weakForces, fixedProduct⟩
  · exact
      ⟨rfl, rfl, identical, planar, fullPath, exchangePath, twice⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem two_anyon_route_establishes_theory_model_grounded_exchange_statistics
    (framework : FractionalSpinFramework T)
    (setup : framework.TwoAnyonExchangeSetup)
    (calculation : framework.TwoAnyonPhaseCalculation)
    (intermediate : framework.IntermediateStatisticsParameter)
    (classification : framework.FractionalStatisticsBridge) :
    framework.toPlanarExchangeStatisticsContext
      |>.TheoryModelGroundedPlanarExchangeStatisticsAt
        framework.toPlanarExchangeStatisticsInterpretation
          .chargeFluxCompositeQuantumMechanics
            .selectedPlanarCompositePair
              framework.planarExchangeStatisticsModel := by
  let shared := framework.toPlanarExchangeStatisticsContext
  have established :=
    framework.two_anyon_route_realizes_shared_planar_exchange_statistics
      setup calculation intermediate classification
  rcases setup with
    ⟨_oneAnyon, effective, identical, planar, weakForces, fixedProduct,
      _coordinates, _mutualPotential, _bosonicFields, fullPath, exchangePath,
      twice⟩
  exact
    shared
      |>.established_exchange_statistics_and_grounding_establish_grounded_result
        framework.toPlanarExchangeStatisticsInterpretation
        established
        (framework.two_anyon_exchange_model_inputs_establish_theory_model_grounding
          effective weakForces fixedProduct identical planar fullPath
            exchangePath twice)

theorem grounded_two_anyon_exchange_transfers_every_shared_claim
    (framework : FractionalSpinFramework T)
    (grounded :
      framework.toPlanarExchangeStatisticsContext
        |>.TheoryModelGroundedPlanarExchangeStatisticsAt
          framework.toPlanarExchangeStatisticsInterpretation
          .chargeFluxCompositeQuantumMechanics
          .selectedPlanarCompositePair
          framework.planarExchangeStatisticsModel) :
    ∀ claim : PlanarExchangeStatisticsClaim,
      (framework.toPlanarExchangeStatisticsContext.toTheoryModelContext
        framework.toPlanarExchangeStatisticsInterpretation
        |>.theoryEntails
          (planarExchangeStatisticsTheoryAt
            WilczekExchangeTheory.chargeFluxCompositeQuantumMechanics
              framework.planarExchangeStatisticsModel)
          claim ()) ∧
        (framework.toPlanarExchangeStatisticsContext.toTheoryModelContext
          framework.toPlanarExchangeStatisticsInterpretation
          |>.trueIn
            (planarExchangeStatisticsWorldAt
              WilczekExchangeWorld.selectedPlanarCompositePair
                framework.planarExchangeStatisticsModel)
            claim ()) :=
  framework.toPlanarExchangeStatisticsContext
    |>.grounded_exchange_statistics_transfers_all_claims_to_theory_and_world
      grounded

def GeneralizedSpinStatisticsLocalSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.stateRepresentsComposite
    framework.oneAnyonState framework.chargedFluxComposite

def GeneralizedSpinStatisticsSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangePhaseResult ∧
    framework.GeneralizedSpinStatisticsLocalSetup

theorem exchange_phase_and_spin_local_setup_yield_spin_setup
    (framework : FractionalSpinFramework T)
    (exchange : framework.TwoAnyonExchangePhaseResult)
    (localSetup : framework.GeneralizedSpinStatisticsLocalSetup) :
    framework.GeneralizedSpinStatisticsSetup :=
  ⟨exchange, localSetup⟩

def GeneralizedSpinStatisticsCalculation
    (framework : FractionalSpinFramework T) : Prop :=
  framework.GeneralizedSpinStatisticsSetup →
    framework.anyonSpinFormula
        framework.chargedFluxComposite framework.intrinsicSpin
          framework.anomalousAngularMomentum framework.anyonSpin ∧
      framework.anyonSpin =
        framework.intrinsicSpin + framework.anomalousAngularMomentum ∧
      framework.interchangePhaseEqualsTwoPiSpinPhase
        framework.twoAnyonState framework.exchangePhase
          framework.anyonSpin ∧
      framework.generalizedSpinStatisticsConnection
        framework.chargedFluxComposite framework.twoAnyonState
          framework.anyonSpin

theorem generalized_spin_statistics_matches_exchange_phase
    (framework : FractionalSpinFramework T)
    (setup : framework.GeneralizedSpinStatisticsSetup)
    (calculation : framework.GeneralizedSpinStatisticsCalculation) :
    framework.anyonSpin =
        framework.intrinsicSpin + framework.anomalousAngularMomentum ∧
      framework.interchangePhaseEqualsTwoPiSpinPhase
        framework.twoAnyonState framework.exchangePhase
          framework.anyonSpin ∧
      framework.generalizedSpinStatisticsConnection
        framework.chargedFluxComposite framework.twoAnyonState
          framework.anyonSpin := by
  have result := calculation setup
  exact ⟨result.2.1, result.2.2.1, result.2.2.2⟩

def RelativeMotionAssessment
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangePhaseResult →
    framework.relativeAngularMomentumFormula
        framework.twoAnyonState framework.anomalousAngularMomentum
          framework.relativeAngularMomentum ∧
      framework.relativeAngularMomentum =
        2 * (framework.relativeModeNumber : Real) +
          2 * framework.anomalousAngularMomentum ∧
      (framework.anomalousAngularMomentum ≠ 0 →
        framework.nonzeroAnomalousMomentumProducesCentrifugalBarrier
          framework.twoAnyonState framework.anomalousAngularMomentum)

def RelativeMotionLocalData
    (framework : FractionalSpinFramework T) : Prop :=
  framework.anomalousAngularMomentum ≠ 0

theorem shifted_relative_angular_momentum_produces_centrifugal_barrier
    (framework : FractionalSpinFramework T)
    (exchange : framework.TwoAnyonExchangePhaseResult)
    (nonzero : framework.anomalousAngularMomentum ≠ 0)
    (assessment : framework.RelativeMotionAssessment) :
    framework.relativeAngularMomentumFormula
        framework.twoAnyonState framework.anomalousAngularMomentum
          framework.relativeAngularMomentum ∧
      framework.relativeAngularMomentum =
        2 * (framework.relativeModeNumber : Real) +
          2 * framework.anomalousAngularMomentum ∧
      framework.nonzeroAnomalousMomentumProducesCentrifugalBarrier
        framework.twoAnyonState framework.anomalousAngularMomentum := by
  have result := assessment exchange
  exact ⟨result.1, result.2.1, result.2.2 nonzero⟩

def HarmonicWellLocalSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.harmonicPotentialSeparatesCenterAndRelativeMotion
      framework.harmonicWellHamiltonian framework.twoAnyonState ∧
    0 < framework.oscillatorSpacing

def HarmonicWellSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangePhaseResult ∧
    framework.HarmonicWellLocalSetup

theorem exchange_phase_and_harmonic_local_setup_yield_harmonic_setup
    (framework : FractionalSpinFramework T)
    (exchange : framework.TwoAnyonExchangePhaseResult)
    (localSetup : framework.HarmonicWellLocalSetup) :
    framework.HarmonicWellSetup :=
  ⟨exchange, localSetup⟩

def HarmonicWellSpectrumCalculation
    (framework : FractionalSpinFramework T) : Prop :=
  framework.HarmonicWellSetup →
    framework.oneAnyonOscillatorSpectrum
        framework.harmonicWellHamiltonian framework.oneAnyonSpectrum
          framework.oscillatorSpacing ∧
      framework.centerOfMassOscillatorSpectrum
        framework.harmonicWellHamiltonian framework.centerOfMassSpectrum
          framework.oscillatorSpacing ∧
      framework.relativeOscillatorSpectrumUsesShiftedAngularMomenta
        framework.harmonicWellHamiltonian framework.relativeSpectrum
          framework.oscillatorSpacing framework.anomalousAngularMomentum ∧
      framework.totalSpectrumReadFromSeparatedSpectra
        framework.centerOfMassSpectrum framework.relativeSpectrum
          framework.twoAnyonSpectrum ∧
      framework.centerOfMassGroundEnergy = framework.oscillatorSpacing ∧
      framework.energyOccursInSpectrum
        framework.centerOfMassGroundEnergy framework.centerOfMassSpectrum ∧
      framework.relativeLowerBranchGroundEnergy =
        (1 + 2 * framework.anomalousAngularMomentum) *
          framework.oscillatorSpacing ∧
      framework.energyOccursInSpectrum
        framework.relativeLowerBranchGroundEnergy framework.relativeSpectrum ∧
      framework.relativeUpperBranchGroundEnergy =
        (3 - 2 * framework.anomalousAngularMomentum) *
          framework.oscillatorSpacing ∧
      framework.energyOccursInSpectrum
        framework.relativeUpperBranchGroundEnergy framework.relativeSpectrum ∧
      (framework.IntermediateStatisticsParameter →
        ¬framework.twoAnyonLevelsSimplyGeneratedFromOneAnyonLevels
          framework.oneAnyonSpectrum framework.twoAnyonSpectrum)

theorem harmonic_well_two_anyon_levels_are_not_simple_one_anyon_combinations
    (framework : FractionalSpinFramework T)
    (setup : framework.HarmonicWellSetup)
    (intermediate : framework.IntermediateStatisticsParameter)
    (calculation : framework.HarmonicWellSpectrumCalculation) :
    framework.relativeOscillatorSpectrumUsesShiftedAngularMomenta
        framework.harmonicWellHamiltonian framework.relativeSpectrum
          framework.oscillatorSpacing framework.anomalousAngularMomentum ∧
      framework.totalSpectrumReadFromSeparatedSpectra
        framework.centerOfMassSpectrum framework.relativeSpectrum
          framework.twoAnyonSpectrum ∧
      framework.centerOfMassGroundEnergy = framework.oscillatorSpacing ∧
      framework.energyOccursInSpectrum
        framework.centerOfMassGroundEnergy framework.centerOfMassSpectrum ∧
      framework.relativeLowerBranchGroundEnergy =
        (1 + 2 * framework.anomalousAngularMomentum) *
          framework.oscillatorSpacing ∧
      framework.energyOccursInSpectrum
        framework.relativeLowerBranchGroundEnergy framework.relativeSpectrum ∧
      framework.relativeUpperBranchGroundEnergy =
        (3 - 2 * framework.anomalousAngularMomentum) *
          framework.oscillatorSpacing ∧
      framework.energyOccursInSpectrum
        framework.relativeUpperBranchGroundEnergy framework.relativeSpectrum ∧
      ¬framework.twoAnyonLevelsSimplyGeneratedFromOneAnyonLevels
        framework.oneAnyonSpectrum framework.twoAnyonSpectrum := by
  have result := calculation setup
  rcases result with
    ⟨_, _, relativeSpectrum, totalSpectrum,
      centerEquation, centerOccurs,
      lowerEquation, lowerOccurs,
      upperEquation, upperOccurs, notSimple⟩
  exact
    ⟨relativeSpectrum, totalSpectrum,
      centerEquation, centerOccurs,
      lowerEquation, lowerOccurs,
      upperEquation, upperOccurs, notSimple intermediate⟩

def WindingPathSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.TwoAnyonExchangePhaseResult

theorem exchange_phase_yields_winding_path_setup
    (framework : FractionalSpinFramework T)
    (exchange : framework.TwoAnyonExchangePhaseResult) :
    framework.WindingPathSetup :=
  exchange

def WindingPathCalculation
    (framework : FractionalSpinFramework T) : Prop :=
  framework.WindingPathSetup →
    framework.pathAmplitudePhaseProportionalToWindingNumber
        framework.twoAnyonState framework.fullWindingPath
          framework.fullWindingPhase ∧
      framework.windingPhaseCanBeViewedAsTopologicalInteraction
        framework.twoAnyonState framework.fullWindingPath ∧
      framework.windingPhaseCanBeIncorporatedIntoStates
        framework.twoAnyonState framework.fullWindingPath ∧
      framework.relativeTurningAngleControlsAmplitude
        framework.twoAnyonState framework.fullWindingPath ∧
      framework.extendedNonPeriodicStatesRequired
        framework.twoAnyonState

theorem winding_number_controls_two_anyon_path_phase
    (framework : FractionalSpinFramework T)
    (setup : framework.WindingPathSetup)
    (calculation : framework.WindingPathCalculation) :
    framework.pathAmplitudePhaseProportionalToWindingNumber
        framework.twoAnyonState framework.fullWindingPath
          framework.fullWindingPhase ∧
      framework.windingPhaseCanBeViewedAsTopologicalInteraction
        framework.twoAnyonState framework.fullWindingPath ∧
      framework.windingPhaseCanBeIncorporatedIntoStates
        framework.twoAnyonState framework.fullWindingPath ∧
      framework.extendedNonPeriodicStatesRequired
        framework.twoAnyonState := by
  have result := calculation setup
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.2⟩

def ManyAnyonLocalSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.threeOrMoreIdenticalAnyons
    framework.anyonSystem framework.manyAnyonRegime

def ManyAnyonScopeSetup
    (framework : FractionalSpinFramework T) : Prop :=
  framework.exchangePhaseHasFractionalStatistics
      framework.twoAnyonState framework.exchangePhase
        framework.weakElectrostaticRegime ∧
    framework.ManyAnyonLocalSetup

theorem fractional_statistics_and_many_anyon_local_setup_yield_many_anyon_setup
    (framework : FractionalSpinFramework T)
    (fractional :
      framework.exchangePhaseHasFractionalStatistics
        framework.twoAnyonState framework.exchangePhase
          framework.weakElectrostaticRegime)
    (localSetup : framework.ManyAnyonLocalSetup) :
    framework.ManyAnyonScopeSetup :=
  ⟨fractional, localSetup⟩

def ManyAnyonConfigurationAssessment
    (framework : FractionalSpinFramework T) : Prop :=
  framework.ManyAnyonScopeSetup →
    framework.configurationSpaceIdentifiesPermutations
        framework.threeAnyonConfigurationSpace ∧
      framework.coincidenceConfigurationsExcluded
        framework.threeAnyonConfigurationSpace ∧
      framework.wavefunctionDefinedOnUniversalCover
        framework.manyAnyonState framework.universalCoveringSpace
          framework.threeAnyonConfigurationSpace ∧
      framework.exchangeBoundaryConditionsLiftToCover
        framework.exchangeBoundaryCondition framework.universalCoveringSpace ∧
      framework.universalCoverAwkwardToParametrize
        framework.universalCoveringSpace ∧
      ¬framework.paperProvidesCompleteManyAnyonSolution
        framework.anyonSystem ∧
      framework.manyAnyonStatisticalMechanicsRemainsOpen
        framework.anyonSystem

theorem many_anyon_configuration_space_remains_unsolved
    (framework : FractionalSpinFramework T)
    (setup : framework.ManyAnyonScopeSetup)
    (assessment : framework.ManyAnyonConfigurationAssessment) :
    framework.wavefunctionDefinedOnUniversalCover
        framework.manyAnyonState framework.universalCoveringSpace
          framework.threeAnyonConfigurationSpace ∧
      framework.universalCoverAwkwardToParametrize
        framework.universalCoveringSpace ∧
      ¬framework.paperProvidesCompleteManyAnyonSolution
        framework.anyonSystem ∧
      framework.manyAnyonStatisticalMechanicsRemainsOpen
        framework.anyonSystem := by
  have result := assessment setup
  exact ⟨result.2.2.1, result.2.2.2.2.1, result.2.2.2.2.2.1,
    result.2.2.2.2.2.2⟩

namespace Countermodels
structure ReducedAnyonExchangeReadout where
  bosonicExchangePhaseValue : Real
  fermionicExchangePhaseValue : Real
  fractionalExchangePhaseValue : Real

def testBosonicEndpointAt
    (readout : ReducedAnyonExchangeReadout) : Prop :=
  readout.bosonicExchangePhaseValue = 0

def testFermionicEndpointAt
    (readout : ReducedAnyonExchangeReadout) : Prop :=
  readout.fermionicExchangePhaseValue = 1

def testIntermediateClassificationAt
    (readout : ReducedAnyonExchangeReadout) : Prop :=
  0 < readout.fractionalExchangePhaseValue ∧
    readout.fractionalExchangePhaseValue < 1

def testFractionalExchangePhaseAt
    (readout : ReducedAnyonExchangeReadout) : Prop :=
  readout.fractionalExchangePhaseValue = (1 : Real) / 2

def testContinuousStatisticsInterpolationAt
    (readout : ReducedAnyonExchangeReadout) : Prop :=
  ∀ phase : Real, 0 ≤ phase -> phase ≤ 1 ->
    phase = readout.bosonicExchangePhaseValue ∨
      phase = readout.fermionicExchangePhaseValue ∨
        phase = readout.fractionalExchangePhaseValue

noncomputable def discreteExchangePhasesWithoutContinuousFamily :
    ReducedAnyonExchangeReadout where
  bosonicExchangePhaseValue := 0
  fermionicExchangePhaseValue := 1
  fractionalExchangePhaseValue := (1 : Real) / 2

theorem
    endpoint_intermediate_and_fractional_phase_do_not_supply_continuous_interpolation :
    testBosonicEndpointAt discreteExchangePhasesWithoutContinuousFamily ∧
      testFermionicEndpointAt discreteExchangePhasesWithoutContinuousFamily ∧
        testIntermediateClassificationAt
            discreteExchangePhasesWithoutContinuousFamily ∧
          testFractionalExchangePhaseAt
              discreteExchangePhasesWithoutContinuousFamily ∧
            ¬testContinuousStatisticsInterpolationAt
              discreteExchangePhasesWithoutContinuousFamily := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [testBosonicEndpointAt,
      discreteExchangePhasesWithoutContinuousFamily]
  · norm_num [testFermionicEndpointAt,
      discreteExchangePhasesWithoutContinuousFamily]
  · norm_num [testIntermediateClassificationAt,
      discreteExchangePhasesWithoutContinuousFamily]
  · norm_num [testFractionalExchangePhaseAt,
      discreteExchangePhasesWithoutContinuousFamily]
  · intro interpolation
    have quarter :=
      interpolation ((1 : Real) / 4) (by norm_num) (by norm_num)
    norm_num [discreteExchangePhasesWithoutContinuousFamily] at quarter

structure ReducedChargeFluxStatisticsFamilyReadout where
  chargeValueAt : Real -> Real
  fluxValueAt : Real -> Real
  exchangePhaseValueAt : Real -> Real
  fullWindingPhaseValueAt : Real -> Real
  compositeRealizedAt : Real -> Prop

def ReducedChargeFluxStatisticsFamilyReadout.HasSourceChargeFluxLaw
    (readout : ReducedChargeFluxStatisticsFamilyReadout) : Prop :=
  ∀ delta : Real, 0 ≤ delta -> delta ≤ (1 / 2 : Real) ->
    readout.chargeValueAt delta * readout.fluxValueAt delta =
      2 * Real.pi * delta

def ReducedChargeFluxStatisticsFamilyReadout.HasSourceExchangeAndWindingLaws
    (readout : ReducedChargeFluxStatisticsFamilyReadout) : Prop :=
  ∀ delta : Real, 0 ≤ delta -> delta ≤ (1 / 2 : Real) ->
    readout.exchangePhaseValueAt delta = 2 * Real.pi * delta ∧
      readout.fullWindingPhaseValueAt delta = 4 * Real.pi * delta ∧
        readout.fullWindingPhaseValueAt delta =
          2 * readout.exchangePhaseValueAt delta

def ReducedChargeFluxStatisticsFamilyReadout.HasPhysicalMemberAtEveryParameter
    (readout : ReducedChargeFluxStatisticsFamilyReadout) : Prop :=
  ∀ delta : Real, 0 ≤ delta -> delta ≤ (1 / 2 : Real) ->
    readout.compositeRealizedAt delta

def ReducedChargeFluxStatisticsFamilyReadout.HasBoseFermiAndSelectedMembers
    (readout : ReducedChargeFluxStatisticsFamilyReadout) : Prop :=
  readout.compositeRealizedAt 0 ∧
    readout.compositeRealizedAt (1 / 4 : Real) ∧
      readout.compositeRealizedAt (1 / 2 : Real)

def ReducedChargeFluxStatisticsFamilyReadout.HasTwoExchangeWindingRelation
    (readout : ReducedChargeFluxStatisticsFamilyReadout) : Prop :=
  ∀ delta : Real, 0 ≤ delta -> delta ≤ (1 / 2 : Real) ->
    readout.fullWindingPhaseValueAt delta =
      2 * readout.exchangePhaseValueAt delta

def ReducedChargeFluxStatisticsFamilyReadout.HasOneFixedChargeFluxProduct
    (readout : ReducedChargeFluxStatisticsFamilyReadout) : Prop :=
  ∀ delta epsilon : Real,
    0 ≤ delta -> delta ≤ (1 / 2 : Real) ->
      0 ≤ epsilon -> epsilon ≤ (1 / 2 : Real) ->
        readout.chargeValueAt delta * readout.fluxValueAt delta =
          readout.chargeValueAt epsilon * readout.fluxValueAt epsilon

def ReducedChargeFluxStatisticsFamilyReadout.HasCompleteSourceFamily
    (readout : ReducedChargeFluxStatisticsFamilyReadout) : Prop :=
  readout.HasSourceChargeFluxLaw ∧
    readout.HasSourceExchangeAndWindingLaws ∧
      readout.HasPhysicalMemberAtEveryParameter

noncomputable def physicallyRealizedSourceChargeFluxFamily :
    ReducedChargeFluxStatisticsFamilyReadout where
  chargeValueAt := fun _ => 1
  fluxValueAt := fun delta => 2 * Real.pi * delta
  exchangePhaseValueAt := fun delta => 2 * Real.pi * delta
  fullWindingPhaseValueAt := fun delta => 4 * Real.pi * delta
  compositeRealizedAt := fun _ => True

theorem source_charge_flux_interpolation_family_is_inhabited :
    physicallyRealizedSourceChargeFluxFamily.HasCompleteSourceFamily := by
  refine ⟨?_, ?_, ?_⟩
  · intro delta _ _
    simp [physicallyRealizedSourceChargeFluxFamily]
  · intro delta _ _
    dsimp [physicallyRealizedSourceChargeFluxFamily]
    exact ⟨rfl, rfl, by ring⟩
  · intro _ _ _
    trivial

noncomputable def threeChargeFluxCompositesWithoutFullFamily :
    ReducedChargeFluxStatisticsFamilyReadout where
  chargeValueAt := fun _ => 1
  fluxValueAt := fun delta => 2 * Real.pi * delta
  exchangePhaseValueAt := fun delta => 2 * Real.pi * delta
  fullWindingPhaseValueAt := fun delta => 4 * Real.pi * delta
  compositeRealizedAt := fun delta =>
    delta = 0 ∨ delta = (1 / 4 : Real) ∨ delta = (1 / 2 : Real)

theorem three_physical_charge_flux_composites_do_not_supply_the_full_family :
    threeChargeFluxCompositesWithoutFullFamily.HasSourceChargeFluxLaw ∧
      (threeChargeFluxCompositesWithoutFullFamily
        |>.HasSourceExchangeAndWindingLaws) ∧
        (threeChargeFluxCompositesWithoutFullFamily
          |>.HasBoseFermiAndSelectedMembers) ∧
          ¬(threeChargeFluxCompositesWithoutFullFamily
            |>.HasPhysicalMemberAtEveryParameter) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro delta _ _
    simp [threeChargeFluxCompositesWithoutFullFamily]
  · intro delta _ _
    dsimp [threeChargeFluxCompositesWithoutFullFamily]
    exact ⟨rfl, rfl, by ring⟩
  · norm_num [
      ReducedChargeFluxStatisticsFamilyReadout.HasBoseFermiAndSelectedMembers,
      threeChargeFluxCompositesWithoutFullFamily]
  · intro everyParameter
    have missing :=
      everyParameter (1 / 8 : Real) (by norm_num) (by norm_num)
    norm_num [threeChargeFluxCompositesWithoutFullFamily] at missing

noncomputable def formalPhaseContinuumWithoutPhysicalComposites :
    ReducedChargeFluxStatisticsFamilyReadout where
  chargeValueAt := fun _ => 1
  fluxValueAt := fun delta => 2 * Real.pi * delta
  exchangePhaseValueAt := fun delta => 2 * Real.pi * delta
  fullWindingPhaseValueAt := fun delta => 4 * Real.pi * delta
  compositeRealizedAt := fun _ => False

theorem continuous_phase_formulas_do_not_realize_charge_flux_composites :
    formalPhaseContinuumWithoutPhysicalComposites.HasSourceChargeFluxLaw ∧
      (formalPhaseContinuumWithoutPhysicalComposites
        |>.HasSourceExchangeAndWindingLaws) ∧
        ¬(formalPhaseContinuumWithoutPhysicalComposites
          |>.HasPhysicalMemberAtEveryParameter) := by
  refine ⟨?_, ?_, ?_⟩
  · intro delta _ _
    simp [formalPhaseContinuumWithoutPhysicalComposites]
  · intro delta _ _
    dsimp [formalPhaseContinuumWithoutPhysicalComposites]
    exact ⟨rfl, rfl, by ring⟩
  · intro everyParameter
    exact everyParameter 0 (by norm_num) (by norm_num)

noncomputable def physicalPhaseFamilyWithFixedWrongChargeFluxProduct :
    ReducedChargeFluxStatisticsFamilyReadout where
  chargeValueAt := fun _ => 1
  fluxValueAt := fun _ => 0
  exchangePhaseValueAt := fun delta => 2 * Real.pi * delta
  fullWindingPhaseValueAt := fun delta => 4 * Real.pi * delta
  compositeRealizedAt := fun _ => True

theorem fixed_charge_flux_product_does_not_interpolate_between_statistics :
    (physicalPhaseFamilyWithFixedWrongChargeFluxProduct
        |>.HasPhysicalMemberAtEveryParameter) ∧
      (physicalPhaseFamilyWithFixedWrongChargeFluxProduct
        |>.HasSourceExchangeAndWindingLaws) ∧
        (physicalPhaseFamilyWithFixedWrongChargeFluxProduct
          |>.HasOneFixedChargeFluxProduct) ∧
          ¬(physicalPhaseFamilyWithFixedWrongChargeFluxProduct
            |>.HasSourceChargeFluxLaw) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _
    trivial
  · intro delta _ _
    dsimp [physicalPhaseFamilyWithFixedWrongChargeFluxProduct]
    exact ⟨rfl, rfl, by ring⟩
  · intro _ _ _ _ _ _
    rfl
  · intro sourceLaw
    have atFermi := sourceLaw (1 / 2 : Real) (by norm_num) (by norm_num)
    dsimp [physicalPhaseFamilyWithFixedWrongChargeFluxProduct] at atFermi
    have piPositive := Real.pi_pos
    nlinarith

noncomputable def physicalChargeFluxFamilyWithWrongExchangePhases :
    ReducedChargeFluxStatisticsFamilyReadout where
  chargeValueAt := fun _ => 1
  fluxValueAt := fun delta => 2 * Real.pi * delta
  exchangePhaseValueAt := fun _ => 0
  fullWindingPhaseValueAt := fun _ => 0
  compositeRealizedAt := fun _ => True

theorem charge_flux_and_two_exchange_relation_do_not_fix_source_phases :
    (physicalChargeFluxFamilyWithWrongExchangePhases
        |>.HasSourceChargeFluxLaw) ∧
      (physicalChargeFluxFamilyWithWrongExchangePhases
        |>.HasPhysicalMemberAtEveryParameter) ∧
        (physicalChargeFluxFamilyWithWrongExchangePhases
          |>.HasTwoExchangeWindingRelation) ∧
          ¬(physicalChargeFluxFamilyWithWrongExchangePhases
            |>.HasSourceExchangeAndWindingLaws) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro delta _ _
    simp [physicalChargeFluxFamilyWithWrongExchangePhases]
  · intro _ _ _
    trivial
  · intro _ _ _
    norm_num [physicalChargeFluxFamilyWithWrongExchangePhases]
  · intro sourcePhases
    have atFermi :=
      (sourcePhases (1 / 2 : Real) (by norm_num) (by norm_num)).1
    dsimp [physicalChargeFluxFamilyWithWrongExchangePhases] at atFermi
    have piPositive := Real.pi_pos
    nlinarith

structure ReducedStatisticsParameterReadout where
  anomalousAngularMomentumValue : Real

def ReducedStatisticsParameterReadout.DiffersFromBothStatisticsEndpoints
    (readout : ReducedStatisticsParameterReadout) : Prop :=
  readout.anomalousAngularMomentumValue ≠ 0 ∧
    readout.anomalousAngularMomentumValue ≠ (1 / 2 : Real)

def ReducedStatisticsParameterReadout.IsStrictlyBetweenStatisticsEndpoints
    (readout : ReducedStatisticsParameterReadout) : Prop :=
  0 < readout.anomalousAngularMomentumValue ∧
    readout.anomalousAngularMomentumValue < (1 / 2 : Real)

noncomputable def nonendpointParameterOutsideInterpolationInterval :
    ReducedStatisticsParameterReadout where
  anomalousAngularMomentumValue := 1

theorem differing_from_bose_and_fermi_endpoints_does_not_make_delta_intermediate :
    (nonendpointParameterOutsideInterpolationInterval
        |>.DiffersFromBothStatisticsEndpoints) ∧
      ¬(nonendpointParameterOutsideInterpolationInterval
        |>.IsStrictlyBetweenStatisticsEndpoints) := by
  norm_num [
    ReducedStatisticsParameterReadout.DiffersFromBothStatisticsEndpoints,
    ReducedStatisticsParameterReadout.IsStrictlyBetweenStatisticsEndpoints,
    nonendpointParameterOutsideInterpolationInterval]

structure ReducedExchangeWindingReadout where
  fullWindingPhaseValue : Real
  exchangePhaseValue : Real

def ReducedExchangeWindingReadout.HasMeasuredFullWindingPhase
    (readout : ReducedExchangeWindingReadout) : Prop :=
  readout.fullWindingPhaseValue = (1 : Real) / 2

def ReducedExchangeWindingReadout.HasExchangeBoundaryRelation
    (readout : ReducedExchangeWindingReadout) : Prop :=
  readout.fullWindingPhaseValue = 2 * readout.exchangePhaseValue

noncomputable def fullWindingWithoutExchangeBoundaryCalculation :
    ReducedExchangeWindingReadout where
  fullWindingPhaseValue := (1 : Real) / 2
  exchangePhaseValue := 0

theorem full_winding_phase_does_not_supply_the_exchange_boundary_condition :
    fullWindingWithoutExchangeBoundaryCalculation.HasMeasuredFullWindingPhase ∧
      ¬fullWindingWithoutExchangeBoundaryCalculation.HasExchangeBoundaryRelation := by
  norm_num [
    ReducedExchangeWindingReadout.HasMeasuredFullWindingPhase,
    ReducedExchangeWindingReadout.HasExchangeBoundaryRelation,
    fullWindingWithoutExchangeBoundaryCalculation]

structure ReducedManyAnyonScopeReadout where
  calculatedTwoAnyonEnergyValue : Real
  solvedAnyonCount : Nat
  requiredManyAnyonCount : Nat

def ReducedManyAnyonScopeReadout.HasSolvedTwoAnyonSpectrum
    (readout : ReducedManyAnyonScopeReadout) : Prop :=
  0 < readout.calculatedTwoAnyonEnergyValue ∧
    readout.solvedAnyonCount = 2

def ReducedManyAnyonScopeReadout.HasSolvedManyAnyonDynamics
    (readout : ReducedManyAnyonScopeReadout) : Prop :=
  readout.requiredManyAnyonCount ≤ readout.solvedAnyonCount

noncomputable def twoAnyonSpectrumWithoutManyAnyonSolution :
    ReducedManyAnyonScopeReadout where
  calculatedTwoAnyonEnergyValue := 1
  solvedAnyonCount := 2
  requiredManyAnyonCount := 3

theorem two_anyon_spectrum_does_not_solve_many_anyon_statistical_mechanics :
    twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedTwoAnyonSpectrum ∧
      ¬twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedManyAnyonDynamics := by
  norm_num [
    ReducedManyAnyonScopeReadout.HasSolvedTwoAnyonSpectrum,
    ReducedManyAnyonScopeReadout.HasSolvedManyAnyonDynamics,
    twoAnyonSpectrumWithoutManyAnyonSolution]

theorem complete_charge_flux_family_does_not_solve_many_anyon_dynamics :
    physicallyRealizedSourceChargeFluxFamily.HasCompleteSourceFamily ∧
      twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedTwoAnyonSpectrum ∧
        ¬twoAnyonSpectrumWithoutManyAnyonSolution.HasSolvedManyAnyonDynamics :=
  ⟨source_charge_flux_interpolation_family_is_inhabited,
    two_anyon_spectrum_does_not_solve_many_anyon_statistical_mechanics⟩

end Countermodels

end FractionalSpinFramework

end PhysicsLogic.Papers.WilczekFractionalSpin1982
