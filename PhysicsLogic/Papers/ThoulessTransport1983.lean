import PhysicsLogic.Framework.AdiabaticCycleTransportQuantization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

/-!
# Formal Logic of Thouless 1983

This module parses D. J. Thouless's *Quantization of Particle Transport*.
It separates the adiabatic current formulas, continuously variable transfer
on a finite torus, integer transport for filled bands in an infinite periodic
system, the topological and node-flux interpretations, competing-period gap
classification, and the soliton-charge application.

Schrodinger evolution, Bloch algebra, Green-function formulas, Chern-class
integrality, contour continuation, and soliton arithmetic remain explicit
proposition-valued calculations. Lean checks their logical composition and
the paper's realization of adiabatic-cycle transport quantization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ThoulessTransport1983

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uFamily uParameterSpace uCycle uSector uTransport
  uPotential uCurrent uEnergy uGap uPhase uSoliton uCharge uRegime

inductive ThoulessTheory where
  | adiabaticPeriodicQuantumTransport

inductive ThoulessWorld where
  | selectedInfinitePeriodicSystem

/-- Source-native derivation selected from the filled-band pump argument. -/
inductive ThoulessTransportDerivation where
  | filledBandChernTransportIntegral
deriving DecidableEq, Repr

structure ThoulessTypes where
  Description : Type uDescription
  System : Type uSystem
  Family : Type uFamily
  ParameterSpace : Type uParameterSpace
  Cycle : Type uCycle
  Sector : Type uSector
  Transport : Type uTransport
  Potential : Type uPotential
  Current : Type uCurrent
  Energy : Type uEnergy
  Gap : Type uGap
  Phase : Type uPhase
  Soliton : Type uSoliton
  Charge : Type uCharge
  Regime : Type uRegime

/-- Paper-local objects and relations used by the complete argument. -/
structure ParticleTransportFramework (T : ThoulessTypes) where
  selectedDescription : T.Description
  finiteTorusSystem : T.System
  infinitePeriodicSystem : T.System
  periodicPotentialFamily : T.Family
  competingPotentialFamily : T.Family
  timeSpaceParameterSpace : T.ParameterSpace
  phaseParameterSpace : T.ParameterSpace
  onePeriodCycle : T.Cycle
  phaseShiftCycle : T.Cycle
  wholeTranslationCycle : T.Cycle
  solitonDisplacementCycle : T.Cycle
  filledBandSector : T.Sector
  selectedPotential : T.Potential
  integratedParticleTransport : T.Transport
  oneParticleUnit : T.Transport
  transportIndex : Int
  selectedCommensurateComponents : List Nat
  adiabaticCurrent : T.Current
  selectedFermiEnergy : T.Energy
  selectedBandGap : T.Gap
  selectedSoliton : T.Soliton
  selectedAntisoliton : T.Soliton
  selectedSolitonCharge : T.Charge
  chainChargePerCell : T.Charge
  finiteTorusRegime : T.Regime
  infinitePeriodicRegime : T.Regime
  competingPeriodRegime : T.Regime
  solitonRegime : T.Regime

  spatialPeriodValue : Real
  cyclePeriodValue : Real
  reducedPlanckConstantValue : Real
  particleMassValue : Real
  currentValueAt : T.Current -> T.System -> T.Family -> T.Regime -> Real
  transportValueAt : T.Transport -> T.Regime -> Real
  bandOccupationValueAt : T.Sector -> Nat -> Real
  bandEnergyValueAt : T.Family -> Nat -> Real -> Real
  gapLowerEnergyValueAt : T.Gap -> T.Family -> T.Phase -> T.Regime -> Real
  gapUpperEnergyValueAt : T.Gap -> T.Family -> T.Phase -> T.Regime -> Real
  fermiEnergyAtPhaseValueAt :
    T.Energy -> T.Family -> T.Phase -> T.Regime -> Real
  componentPeriodValueAt : T.Family -> Nat -> T.Regime -> Real
  commonPeriodValueAt : T.Family -> T.Regime -> Real
  componentPeriodMultiplicityValueAt : T.Family -> Nat -> T.Regime -> Nat
  componentTransportIndexValueAt : T.Family -> Nat -> T.Regime -> Int
  phaseDependentComponentTransportIndexValueAt :
    T.Family -> Nat -> T.Phase -> T.Regime -> Int
  particleCountInCommonPeriodValueAt : T.Family -> T.Regime -> Int
  spatialDerivativeBraOverlapValueAt :
    T.Family -> Nat -> Nat -> Real -> Complex
  timeDerivativeKetOverlapValueAt :
    T.Family -> Nat -> Nat -> Real -> Complex
  timeDerivativeBraOverlapValueAt :
    T.Family -> Nat -> Nat -> Real -> Complex
  spatialDerivativeKetOverlapValueAt :
    T.Family -> Nat -> Nat -> Real -> Complex
  bandPairMomentumIntegralValueAt :
    (Nat -> Nat -> Real -> Complex) -> Complex
  timeMomentumDerivativePairingValueAt :
    T.Family -> Nat -> Real -> Real -> Complex
  momentumTimeDerivativePairingValueAt :
    T.Family -> Nat -> Real -> Real -> Complex
  zeroToTimeAndMomentumIntegralValueAt :
    Real -> Real -> (Nat -> Real -> Real -> Complex) -> Complex

  validity : ValidityContext T.Description T.Regime
  familyDescribesSystemAt : T.Family → T.System → T.Regime → Prop
  familyDependsOnParametersAt :
    T.Family → T.ParameterSpace → T.Regime → Prop
  cycleLiesInParameterSpaceAt :
    T.Cycle → T.ParameterSpace → T.Regime → Prop
  phaseBelongsToParameterSpaceAt :
    T.Phase → T.ParameterSpace → T.Regime → Prop
  potentialPeriodicInTimeAndSpaceAt :
    T.Potential → T.Family → T.Regime → Prop
  potentialConfinesParticlesNearAxisAt :
    T.Potential → T.System → T.Regime → Prop
  cycleReturnsPotentialFamilyAt : T.Family → T.Cycle → T.Regime → Prop
  sectorSelectedAt : T.Sector → T.System → T.Regime → Prop
  filledBandsBelowFermiEnergyAt :
    T.Sector → T.Energy → T.System → T.Regime → Prop
  fermiEnergyLiesInBandGapAt :
    T.Energy → T.Gap → T.System → T.Regime → Prop
  bandGapIsolatesSectorAlongCycleAt :
    T.Sector → T.Family → T.Cycle → T.Regime → Prop
  potentialCycleSlowEnoughAt : T.Family → T.Cycle → T.Regime → Prop
  sectorAdiabaticallyFollowedAt :
    T.Sector → T.Family → T.Cycle → T.Regime → Prop
  integratedParticleTransportCalculatedAt :
    T.Family → T.Sector → T.Cycle → T.Transport → T.Regime → Prop
  integerTopologicalIndexCalculatedAt :
    T.Family → T.Sector → T.Cycle → Int → T.Regime → Prop
  transportEqualsParticleUnitsAt :
    T.Transport → T.Transport → Int → T.Regime → Prop

  instantaneousEigenfunctionExpansionCalculatedAt :
    T.Family → T.Cycle → T.Regime → Prop
  firstOrderCurrentDensityCalculatedAt :
    T.Current → T.Family → T.Cycle → T.Regime → Prop
  torusCurrentFormulaCalculatedAt :
    T.Current → T.System → T.Family → T.Regime → Prop
  greenFunctionCurrentFormulaCalculatedAt :
    T.Current → T.System → T.Family → T.Regime → Prop
  blochFilledBandCurrentFormulaCalculatedAt :
    T.Current → T.System → T.Sector → T.Family → T.Regime → Prop

  movingWeakPotentialCounterexampleCalculatedAt :
    T.Potential → T.System → T.Regime → Prop
  finiteTorusTransferVariesContinuouslyAt :
    T.System → T.Family → T.Regime → Prop
  finiteTorusTransferNotGenerallyIntegerAt :
    T.System → T.Family → T.Regime → Prop

  blochDerivativeSubstitutionCalculatedAt :
    T.Family → T.Sector → T.Regime → Prop
  twoParameterTransportIntegralCalculatedAt :
    T.Family → T.Sector → T.Cycle → T.Transport → T.Regime → Prop
  firstChernClassInterpretsIndexAt :
    T.Family → T.Sector → T.Cycle → Int → T.Regime → Prop
  singularitySumCalculatesSameIndexAt :
    T.Family → T.Sector → T.Cycle → Int → T.Regime → Prop
  energyContourContinuationCalculatedAt :
    T.Family → T.Energy → T.Regime → Prop
  transportedParticlesEqualNetNodeFluxAt :
    T.Transport → T.Energy → T.Regime → Prop

  competingPeriodsSelectedAt : T.Family → T.Regime → Prop
  gapClosureAllowsPhaseDependentIndexAt :
    T.Gap → T.Family → T.Regime → Prop
  singleLevelCrossingCanGiveHalfIntegerTransferAt :
    T.Family → T.Cycle → T.Regime → Prop
  incommensurateExtensionIsContinuityExpectationAt :
    T.Family → T.Regime → Prop

  typeASolitonsMustAlternateAt : T.Soliton → T.Soliton → T.Regime → Prop
  typeASolitonChargeUnconstrainedAt : T.Soliton → T.Charge → T.Regime → Prop
  typeBSolitonsCanRepeatAt : T.Soliton → T.Regime → Prop
  periodicSolitonArrayConstructedAt :
    T.Soliton → T.System → T.Regime → Prop
  wholeSystemTranslationHasIntegerTransportAt :
    T.System → T.Cycle → T.Regime → Prop
  solitonRelativeDisplacementHasIntegerTransportAt :
    T.Soliton → T.Cycle → T.Regime → Prop
  prangeSolitonChargeRelationCalculatedAt :
    T.Soliton → T.Charge → T.Charge → T.Regime → Prop
  fractionalTypeBChargeRequiresNetChainChargeAt :
    T.Soliton → T.Charge → T.Regime → Prop

  theoryUsesTransportModel :
    ThoulessTheory →
      AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → Prop
  transportModelRepresentsWorld :
    AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → ThoulessWorld → Prop
  theoryClaim :
    ThoulessTheory →
      AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → AdiabaticCycleTransportClaim → Prop
  physicalClaim :
    ThoulessWorld →
      AdiabaticCycleTransportModel
        T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
          T.Transport T.Regime → AdiabaticCycleTransportClaim → Prop

namespace ParticleTransportFramework

variable {T : ThoulessTypes}

/-- Section V requires an inhabited gap that stays open for every phase. -/
def selectedGapRemainsOpenForAllPhasesAt
    (framework : ParticleTransportFramework T)
    (gap : T.Gap) (family : T.Family) (space : T.ParameterSpace)
    (regime : T.Regime) : Prop :=
  (∃ phase, framework.phaseBelongsToParameterSpaceAt phase space regime) ∧
    ∀ phase,
      framework.phaseBelongsToParameterSpaceAt phase space regime →
        framework.gapLowerEnergyValueAt gap family phase regime <
            framework.fermiEnergyAtPhaseValueAt
              framework.selectedFermiEnergy family phase regime ∧
          framework.fermiEnergyAtPhaseValueAt
              framework.selectedFermiEnergy family phase regime <
            framework.gapUpperEnergyValueAt gap family phase regime

/-- Equation (5.2) assigns the same selected component index at every phase. -/
def phaseShiftTransportIntegerCalculatedAt
    (framework : ParticleTransportFramework T)
    (family : T.Family) (cycle : T.Cycle) (index : Int)
    (regime : T.Regime) : Prop :=
  cycle = framework.phaseShiftCycle ∧
    ∃ component,
      component ∈ framework.selectedCommensurateComponents ∧
        framework.componentTransportIndexValueAt family component regime =
            index ∧
          ∀ phase,
            framework.phaseBelongsToParameterSpaceAt
                phase framework.phaseParameterSpace regime →
              framework.phaseDependentComponentTransportIndexValueAt
                family component phase regime = index

/-- Equation (5.3): a least common period and the weighted integer relation. -/
def commensurateTransportIndexSumAt
    (framework : ParticleTransportFramework T)
    (family : T.Family) (regime : T.Regime) : Int :=
  (framework.selectedCommensurateComponents.map
    (fun component =>
      (framework.componentPeriodMultiplicityValueAt
        family component regime : Int) *
        framework.componentTransportIndexValueAt
          family component regime)).sum

/-- Equation (5.3): a least common period and the weighted integer relation. -/
def commensurateTranslationRelationCalculatedAt
    (framework : ParticleTransportFramework T)
    (family : T.Family) (cycle : T.Cycle) (index : Int)
    (regime : T.Regime) : Prop :=
  cycle = framework.wholeTranslationCycle ∧
    0 < framework.commonPeriodValueAt family regime ∧
      framework.selectedCommensurateComponents ≠ [] ∧
        framework.selectedCommensurateComponents.Nodup ∧
          (∀ component,
            component ∈ framework.selectedCommensurateComponents →
              0 < framework.componentPeriodMultiplicityValueAt
                  family component regime ∧
                0 < framework.componentPeriodValueAt family component regime ∧
                  framework.commonPeriodValueAt family regime =
                    (framework.componentPeriodMultiplicityValueAt
                      family component regime : Real) *
                      framework.componentPeriodValueAt
                        family component regime) ∧
            (∀ candidate : Real,
              0 < candidate →
                (∀ component,
                  component ∈ framework.selectedCommensurateComponents →
                    ∃ multiplicity : Nat,
                      0 < multiplicity ∧
                        candidate = (multiplicity : Real) *
                          framework.componentPeriodValueAt
                            family component regime) →
                  framework.commonPeriodValueAt family regime ≤ candidate) ∧
              (∃ component,
                component ∈ framework.selectedCommensurateComponents ∧
                  framework.componentTransportIndexValueAt
                    family component regime = index) ∧
                0 < framework.particleCountInCommonPeriodValueAt
                    family regime ∧
                  framework.commensurateTransportIndexSumAt
                      family regime =
                    framework.particleCountInCommonPeriodValueAt
                      family regime

def toAdiabaticCycleTransportContext
    (framework : ParticleTransportFramework T) :
    AdiabaticCycleTransportContext
      T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
        T.Transport T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.infinitePeriodicSystem
  selectedFamily := framework.periodicPotentialFamily
  selectedParameterSpace := framework.timeSpaceParameterSpace
  selectedCycle := framework.onePeriodCycle
  selectedSector := framework.filledBandSector
  selectedTransportedAmount := framework.integratedParticleTransport
  selectedTransportUnit := framework.oneParticleUnit
  selectedTransportIndex := framework.transportIndex
  selectedRegime := framework.infinitePeriodicRegime
  validity := framework.validity
  familyDescribesSystemAt := framework.familyDescribesSystemAt
  familyDependsOnParametersAt := framework.familyDependsOnParametersAt
  cycleLiesInParameterSpaceAt := framework.cycleLiesInParameterSpaceAt
  cycleClosedUpToPhysicalEquivalenceAt :=
    framework.cycleReturnsPotentialFamilyAt
  sectorSelectedAt := framework.sectorSelectedAt
  sectorIsolatedAlongCycleAt := framework.bandGapIsolatesSectorAlongCycleAt
  cycleSlowEnoughAt := framework.potentialCycleSlowEnoughAt
  sectorAdiabaticallyFollowedAt := framework.sectorAdiabaticallyFollowedAt
  integratedTransportCalculatedAt :=
    framework.integratedParticleTransportCalculatedAt
  cycleIndexCalculatedAt := framework.integerTopologicalIndexCalculatedAt
  transportEqualsIndexUnitsAt := framework.transportEqualsParticleUnitsAt

def sharedTransportModel
    (framework : ParticleTransportFramework T) :
    AdiabaticCycleTransportModel
      T.Description T.System T.Family T.ParameterSpace T.Cycle T.Sector
        T.Transport T.Regime :=
  framework.toAdiabaticCycleTransportContext.selectedModel

theorem adiabatic_cycle_transport_model_retains_paper_semantics
    (framework : ParticleTransportFramework T) :
    framework.toAdiabaticCycleTransportContext
      |>.SelectedAdiabaticCycleTransportSemanticsAt
        framework.sharedTransportModel :=
  rfl

/-- Sections II and IV: infinite periodic filled-band setup. -/
def InfiniteFilledBandSetup
    (framework : ParticleTransportFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.infinitePeriodicRegime ∧
    framework.familyDescribesSystemAt
        framework.periodicPotentialFamily framework.infinitePeriodicSystem
          framework.infinitePeriodicRegime ∧
      framework.familyDependsOnParametersAt
          framework.periodicPotentialFamily framework.timeSpaceParameterSpace
            framework.infinitePeriodicRegime ∧
        framework.cycleLiesInParameterSpaceAt
            framework.onePeriodCycle framework.timeSpaceParameterSpace
              framework.infinitePeriodicRegime ∧
          framework.potentialPeriodicInTimeAndSpaceAt
              framework.selectedPotential framework.periodicPotentialFamily
                framework.infinitePeriodicRegime ∧
            framework.potentialConfinesParticlesNearAxisAt
                framework.selectedPotential framework.infinitePeriodicSystem
                  framework.infinitePeriodicRegime ∧
              framework.cycleReturnsPotentialFamilyAt
                  framework.periodicPotentialFamily framework.onePeriodCycle
                    framework.infinitePeriodicRegime ∧
                framework.sectorSelectedAt
                    framework.filledBandSector framework.infinitePeriodicSystem
                      framework.infinitePeriodicRegime ∧
                  framework.filledBandsBelowFermiEnergyAt
                      framework.filledBandSector framework.selectedFermiEnergy
                        framework.infinitePeriodicSystem
                          framework.infinitePeriodicRegime ∧
                    framework.fermiEnergyLiesInBandGapAt
                        framework.selectedFermiEnergy framework.selectedBandGap
                          framework.infinitePeriodicSystem
                            framework.infinitePeriodicRegime ∧
                      framework.bandGapIsolatesSectorAlongCycleAt
                          framework.filledBandSector
                            framework.periodicPotentialFamily
                              framework.onePeriodCycle
                                framework.infinitePeriodicRegime ∧
                        framework.potentialCycleSlowEnoughAt
                          framework.periodicPotentialFamily
                            framework.onePeriodCycle
                              framework.infinitePeriodicRegime

theorem infinite_filled_band_setup_realizes_shared_setup
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup) :
    framework.sharedTransportModel.SelectedSetup := by
  rcases setup with
    ⟨valid, familySystem, familyParameters, cycleParameters, _periodic,
      _confined, cycleReturn, selected, _filled, _fermiGap, isolated, slow⟩
  exact
    ⟨valid, familySystem, familyParameters, cycleParameters, cycleReturn,
      selected, isolated, slow⟩

def BandGapAdiabaticFollowingCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.sharedTransportModel.SelectedSetup →
    framework.sectorAdiabaticallyFollowedAt
      framework.filledBandSector framework.periodicPotentialFamily
        framework.onePeriodCycle framework.infinitePeriodicRegime

def FilledBandIntegratedTransportCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.sharedTransportModel.SelectedSetup →
    framework.sectorAdiabaticallyFollowedAt
        framework.filledBandSector framework.periodicPotentialFamily
          framework.onePeriodCycle framework.infinitePeriodicRegime →
      framework.integratedParticleTransportCalculatedAt
        framework.periodicPotentialFamily framework.filledBandSector
          framework.onePeriodCycle framework.integratedParticleTransport
            framework.infinitePeriodicRegime

def ChernIntegerIndexCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.sharedTransportModel.SelectedSetup →
    framework.sectorAdiabaticallyFollowedAt
        framework.filledBandSector framework.periodicPotentialFamily
          framework.onePeriodCycle framework.infinitePeriodicRegime →
      framework.integerTopologicalIndexCalculatedAt
        framework.periodicPotentialFamily framework.filledBandSector
          framework.onePeriodCycle framework.transportIndex
            framework.infinitePeriodicRegime

def ParticleIndexCorrespondenceCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.integratedParticleTransportCalculatedAt
      framework.periodicPotentialFamily framework.filledBandSector
        framework.onePeriodCycle framework.integratedParticleTransport
          framework.infinitePeriodicRegime →
    framework.integerTopologicalIndexCalculatedAt
        framework.periodicPotentialFamily framework.filledBandSector
          framework.onePeriodCycle framework.transportIndex
            framework.infinitePeriodicRegime →
      framework.transportEqualsParticleUnitsAt
        framework.integratedParticleTransport framework.oneParticleUnit
          framework.transportIndex framework.infinitePeriodicRegime

theorem paper_inputs_make_shared_transport_route_applicable
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (following : framework.BandGapAdiabaticFollowingCalculation)
    (transport : framework.FilledBandIntegratedTransportCalculation)
    (index : framework.ChernIntegerIndexCalculation)
    (correspondence : framework.ParticleIndexCorrespondenceCalculation) :
    framework.toAdiabaticCycleTransportContext.RouteApplicableAt
      framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext.inputs_make_route_applicable
    framework.adiabatic_cycle_transport_model_retains_paper_semantics
    (framework.infinite_filled_band_setup_realizes_shared_setup setup)
    following transport index correspondence

theorem infinite_filled_band_cycle_establishes_quantized_particle_transport
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (following : framework.BandGapAdiabaticFollowingCalculation)
    (transport : framework.FilledBandIntegratedTransportCalculation)
    (index : framework.ChernIntegerIndexCalculation)
    (correspondence : framework.ParticleIndexCorrespondenceCalculation) :
    framework.toAdiabaticCycleTransportContext
      |>.EstablishedQuantizedAdiabaticCycleTransportAt
        framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext
    |>.applicable_route_establishes_quantized_transport
      (framework.paper_inputs_make_shared_transport_route_applicable
        setup following transport index correspondence)

/--
Original pp. 6083-6085 reach the model-native stopping point for the infinite
filled-band route: selected setup, adiabatic following, integrated particle
transport, integer index, particle-unit correspondence, and quantization all
hold together. Finite-torus nonquantization remains a separate route.
-/
theorem infinite_filled_band_cycle_exhibits_nonvacuous_shared_quantized_transport
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (following : framework.BandGapAdiabaticFollowingCalculation)
    (transport : framework.FilledBandIntegratedTransportCalculation)
    (index : framework.ChernIntegerIndexCalculation)
    (correspondence : framework.ParticleIndexCorrespondenceCalculation) :
    framework.sharedTransportModel
      |>.NonvacuousQuantizedAdiabaticCycleTransportAt :=
  framework.toAdiabaticCycleTransportContext
    |>.established_transport_exhibits_nonvacuous_quantized_adiabatic_cycle_transport
      (framework
        |>.infinite_filled_band_cycle_establishes_quantized_particle_transport
          setup following transport index correspondence)

theorem established_particle_transport_realizes_every_shared_claim
    (framework : ParticleTransportFramework T)
    (established :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel) :
    ∀ claim,
      framework.toAdiabaticCycleTransportContext.ClaimHoldsAt
        framework.sharedTransportModel claim :=
  framework.toAdiabaticCycleTransportContext
    |>.established_transport_realizes_every_shared_claim established

def toAdiabaticCycleTransportInterpretation
    (framework : ParticleTransportFramework T) :
    AdiabaticCycleTransportInterpretation
      ThoulessTheory ThoulessWorld T.Description T.System T.Family
        T.ParameterSpace T.Cycle T.Sector T.Transport T.Regime where
  theoryUsesAdiabaticCycleTransportModel := framework.theoryUsesTransportModel
  adiabaticCycleTransportModelRepresentsWorld :=
    framework.transportModelRepresentsWorld
  theoryClaim := framework.theoryClaim
  physicalClaim := framework.physicalClaim

theorem thouless_inputs_realize_selected_adiabatic_cycle_transport_setup
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup) :
    framework.toAdiabaticCycleTransportContext
      |>.SelectedAdiabaticCycleTransportSetupAt
        framework.sharedTransportModel :=
  ⟨framework.adiabatic_cycle_transport_model_retains_paper_semantics,
    framework.infinite_filled_band_setup_realizes_shared_setup setup⟩

theorem transport_model_inputs_establish_theory_model_grounding
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (theoryUse : framework.theoryUsesTransportModel
      .adiabaticPeriodicQuantumTransport framework.sharedTransportModel)
    (worldRepresentation : framework.transportModelRepresentsWorld
      framework.sharedTransportModel .selectedInfinitePeriodicSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toAdiabaticCycleTransportContext.ClaimHoldsAt
            framework.sharedTransportModel claim →
          framework.theoryClaim .adiabaticPeriodicQuantumTransport
            framework.sharedTransportModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toAdiabaticCycleTransportContext.ClaimHoldsAt
            framework.sharedTransportModel claim →
          framework.physicalClaim .selectedInfinitePeriodicSystem
            framework.sharedTransportModel claim) :
    framework.toAdiabaticCycleTransportContext
      |>.TheoryModelGroundingAt
        framework.toAdiabaticCycleTransportInterpretation
        .adiabaticPeriodicQuantumTransport .selectedInfinitePeriodicSystem
        framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext
    |>.theory_model_inputs_establish_grounding
      framework.toAdiabaticCycleTransportInterpretation
      (framework
        |>.thouless_inputs_realize_selected_adiabatic_cycle_transport_setup
          setup)
      theoryUse worldRepresentation theoryTransfer worldTransfer

theorem paper_routes_establish_grounded_quantized_particle_transport
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (following : framework.BandGapAdiabaticFollowingCalculation)
    (transport : framework.FilledBandIntegratedTransportCalculation)
    (index : framework.ChernIntegerIndexCalculation)
    (correspondence : framework.ParticleIndexCorrespondenceCalculation)
    (grounding :
      framework.toAdiabaticCycleTransportContext
        |>.TheoryModelGroundingAt
          framework.toAdiabaticCycleTransportInterpretation
          .adiabaticPeriodicQuantumTransport .selectedInfinitePeriodicSystem
          framework.sharedTransportModel) :
    framework.toAdiabaticCycleTransportContext
      |>.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
        framework.toAdiabaticCycleTransportInterpretation
        .adiabaticPeriodicQuantumTransport .selectedInfinitePeriodicSystem
        framework.sharedTransportModel :=
  framework.toAdiabaticCycleTransportContext
    |>.established_and_grounding_establish_grounded_transport
      framework.toAdiabaticCycleTransportInterpretation
      (framework.infinite_filled_band_cycle_establishes_quantized_particle_transport
        setup following transport index correspondence)
      grounding

theorem grounded_particle_transport_transfers_every_shared_claim
    (framework : ParticleTransportFramework T)
    (grounded :
      framework.toAdiabaticCycleTransportContext
        |>.TheoryModelGroundedQuantizedAdiabaticCycleTransportAt
          framework.toAdiabaticCycleTransportInterpretation
          .adiabaticPeriodicQuantumTransport .selectedInfinitePeriodicSystem
          framework.sharedTransportModel) :
    ∀ claim,
      (framework.toAdiabaticCycleTransportContext
        |>.toTheoryModelContext framework.toAdiabaticCycleTransportInterpretation
        |>.theoryEntails
          (AdiabaticCycleTransportContext.adiabaticCycleTransportTheoryAt
            ThoulessTheory.adiabaticPeriodicQuantumTransport
            framework.sharedTransportModel) claim ()) ∧
      (framework.toAdiabaticCycleTransportContext
        |>.toTheoryModelContext framework.toAdiabaticCycleTransportInterpretation
        |>.trueIn
          (AdiabaticCycleTransportContext.adiabaticCycleTransportWorldAt
            ThoulessWorld.selectedInfinitePeriodicSystem
            framework.sharedTransportModel) claim ()) :=
  framework.toAdiabaticCycleTransportContext
    |>.grounded_transport_transfers_all_claims_to_theory_and_world
      framework.toAdiabaticCycleTransportInterpretation grounded

/--
Original journal p. 6084, equation (2.7). The selected Planck constant, mass,
band occupations, band energies, Bloch matrix elements, and band-pair
momentum integral are imported paper-local readouts. This proposition retains
the printed filled-band current formula without claiming that Lean derives
the Bloch algebra or evaluates the momentum integral.
-/
noncomputable def PrintedFilledBandCurrentFormulaTwoSeven
    (framework : ParticleTransportFramework T) : Prop :=
  let hbar := framework.reducedPlanckConstantValue
  let mass := framework.particleMassValue
  0 < hbar ∧
    0 < mass ∧
      Complex.ofReal
          (framework.currentValueAt framework.adiabaticCurrent
            framework.infinitePeriodicSystem framework.periodicPotentialFamily
              framework.infinitePeriodicRegime) =
        Complex.ofReal (hbar ^ 2 / (2 * Real.pi * mass)) *
          framework.bandPairMomentumIntegralValueAt
            (fun band otherBand waveNumber =>
              Complex.ofReal
                  (framework.bandOccupationValueAt
                        framework.filledBandSector band *
                      (1 -
                        framework.bandOccupationValueAt
                          framework.filledBandSector otherBand) /
                    (framework.bandEnergyValueAt
                        framework.periodicPotentialFamily band waveNumber -
                      framework.bandEnergyValueAt
                        framework.periodicPotentialFamily otherBand
                          waveNumber)) *
                (framework.spatialDerivativeBraOverlapValueAt
                    framework.periodicPotentialFamily band otherBand
                      waveNumber *
                    framework.timeDerivativeKetOverlapValueAt
                      framework.periodicPotentialFamily band otherBand
                        waveNumber +
                  framework.timeDerivativeBraOverlapValueAt
                      framework.periodicPotentialFamily band otherBand
                        waveNumber *
                    framework.spatialDerivativeKetOverlapValueAt
                      framework.periodicPotentialFamily band otherBand
                        waveNumber))

/-- Section II: adiabatic expansion and equations (2.4)-(2.7). -/
def AdiabaticCurrentFormulaCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.InfiniteFilledBandSetup →
    framework.instantaneousEigenfunctionExpansionCalculatedAt
        framework.periodicPotentialFamily framework.onePeriodCycle
          framework.infinitePeriodicRegime ∧
      framework.firstOrderCurrentDensityCalculatedAt
          framework.adiabaticCurrent framework.periodicPotentialFamily
            framework.onePeriodCycle framework.infinitePeriodicRegime ∧
        framework.torusCurrentFormulaCalculatedAt
            framework.adiabaticCurrent framework.finiteTorusSystem
              framework.periodicPotentialFamily framework.finiteTorusRegime ∧
          framework.greenFunctionCurrentFormulaCalculatedAt
              framework.adiabaticCurrent framework.finiteTorusSystem
                framework.periodicPotentialFamily framework.finiteTorusRegime ∧
            framework.blochFilledBandCurrentFormulaCalculatedAt
              framework.adiabaticCurrent framework.infinitePeriodicSystem
                framework.filledBandSector framework.periodicPotentialFamily
                  framework.infinitePeriodicRegime ∧
              framework.PrintedFilledBandCurrentFormulaTwoSeven

/-- The selected Section-II current calculation retains equation (2.7),
rather than only a named filled-band current formula. -/
theorem adiabatic_current_calculation_retains_printed_equation_two_seven
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (calculation : framework.AdiabaticCurrentFormulaCalculation) :
    framework.PrintedFilledBandCurrentFormulaTwoSeven :=
  (calculation setup).2.2.2.2.2

/--
Original journal p. 6085, equation (4.5). The selected period, spatial
period, occupation weights, derivative pairings, and zero-to-bound integral
are imported paper-local readouts. This proposition retains the displayed
filled-band transport formula without claiming that Lean constructs the
Bloch functions, differentiates them, or proves Chern integrality.
-/
noncomputable def PrintedFilledBandTransportFormulaFourFive
    (framework : ParticleTransportFramework T) : Prop :=
  let period := framework.cyclePeriodValue
  let spatialPeriod := framework.spatialPeriodValue
  0 < period ∧
    0 < spatialPeriod ∧
      Complex.ofReal
          (framework.transportValueAt
            framework.integratedParticleTransport
              framework.infinitePeriodicRegime) =
        Complex.I / Complex.ofReal (2 * Real.pi) *
          framework.zeroToTimeAndMomentumIntegralValueAt
            period (2 * Real.pi / spatialPeriod)
              (fun band time waveNumber =>
                Complex.ofReal
                    (framework.bandOccupationValueAt
                      framework.filledBandSector band) *
                  (framework.timeMomentumDerivativePairingValueAt
                      framework.periodicPotentialFamily band time waveNumber -
                    framework.momentumTimeDerivativePairingValueAt
                      framework.periodicPotentialFamily band time waveNumber))

def TransportIntegralCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.twoParameterTransportIntegralCalculatedAt
      framework.periodicPotentialFamily framework.filledBandSector
        framework.onePeriodCycle framework.integratedParticleTransport
          framework.infinitePeriodicRegime ∧
    framework.PrintedFilledBandTransportFormulaFourFive

/-- The selected Section-IV transport calculation retains equation (4.5),
rather than only a named two-parameter integral. -/
theorem transport_integral_calculation_retains_printed_equation_four_five
    (framework : ParticleTransportFramework T)
    (calculation : framework.TransportIntegralCalculation) :
    framework.PrintedFilledBandTransportFormulaFourFive :=
  calculation.2

/--
Raw source premises constituting the filled-band argument on original pp.
6083-6085. The adiabatic current calculation, two-parameter integral, and
first-Chern interpretation remain explicit rather than being replaced by the
completed quantization endpoint.
-/
def ThoulessTransportDerivationObtains
    (framework : ParticleTransportFramework T) :
    ThoulessTransportDerivation → Prop
  | .filledBandChernTransportIntegral =>
      framework.InfiniteFilledBandSetup ∧
        framework.AdiabaticCurrentFormulaCalculation ∧
            framework.blochDerivativeSubstitutionCalculatedAt
              framework.periodicPotentialFamily framework.filledBandSector
                framework.infinitePeriodicRegime ∧
            framework.TransportIntegralCalculation ∧
              framework.firstChernClassInterpretsIndexAt
                  framework.periodicPotentialFamily framework.filledBandSector
                    framework.onePeriodCycle framework.transportIndex
                      framework.infinitePeriodicRegime ∧
                framework.BandGapAdiabaticFollowingCalculation ∧
                  framework.FilledBandIntegratedTransportCalculation ∧
                    framework.ChernIntegerIndexCalculation ∧
                      framework.ParticleIndexCorrespondenceCalculation

/--
The original filled-band Chern derivation source-sensitively explains
integer-unit particle transport without consuming the completed transport
endpoint.
-/
theorem filled_band_source_inputs_realize_structural_adiabatic_cycle_transport
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (currentCalculation : framework.AdiabaticCurrentFormulaCalculation)
    (blochSubstitution : framework.blochDerivativeSubstitutionCalculatedAt
      framework.periodicPotentialFamily framework.filledBandSector
        framework.infinitePeriodicRegime)
    (transportIntegral : framework.TransportIntegralCalculation)
    (chernInterpretation : framework.firstChernClassInterpretsIndexAt
      framework.periodicPotentialFamily framework.filledBandSector
        framework.onePeriodCycle framework.transportIndex
          framework.infinitePeriodicRegime)
    (following : framework.BandGapAdiabaticFollowingCalculation)
    (transport : framework.FilledBandIntegratedTransportCalculation)
    (index : framework.ChernIntegerIndexCalculation)
    (correspondence : framework.ParticleIndexCorrespondenceCalculation) :
    framework.sharedTransportModel
      |>.DirectSourceStructuralAdiabaticCycleTransportExplanationAt
        .filledBandChernTransportIntegral
        framework.ThoulessTransportDerivationObtains := by
  have route :=
    framework.paper_inputs_make_shared_transport_route_applicable
      setup following transport index correspondence
  exact
    framework.sharedTransportModel
      |>.source_derivation_and_technical_route_realize_structural_adiabatic_cycle_transport
        ThoulessTransportDerivation.filledBandChernTransportIntegral
        framework.ThoulessTransportDerivationObtains
        ⟨setup, currentCalculation, blochSubstitution, transportIntegral,
          chernInterpretation, following, transport, index, correspondence⟩
        route.2

def EstablishedAdiabaticCurrentFormulas
    (framework : ParticleTransportFramework T) : Prop :=
  framework.instantaneousEigenfunctionExpansionCalculatedAt
      framework.periodicPotentialFamily framework.onePeriodCycle
        framework.infinitePeriodicRegime ∧
    framework.firstOrderCurrentDensityCalculatedAt
        framework.adiabaticCurrent framework.periodicPotentialFamily
          framework.onePeriodCycle framework.infinitePeriodicRegime ∧
      framework.torusCurrentFormulaCalculatedAt
          framework.adiabaticCurrent framework.finiteTorusSystem
            framework.periodicPotentialFamily framework.finiteTorusRegime ∧
          framework.greenFunctionCurrentFormulaCalculatedAt
            framework.adiabaticCurrent framework.finiteTorusSystem
              framework.periodicPotentialFamily framework.finiteTorusRegime ∧
          framework.blochFilledBandCurrentFormulaCalculatedAt
            framework.adiabaticCurrent framework.infinitePeriodicSystem
              framework.filledBandSector framework.periodicPotentialFamily
                framework.infinitePeriodicRegime ∧
            framework.PrintedFilledBandCurrentFormulaTwoSeven

theorem periodic_potential_setup_establishes_adiabatic_current_formulas
    (framework : ParticleTransportFramework T)
    (setup : framework.InfiniteFilledBandSetup)
    (calculation : framework.AdiabaticCurrentFormulaCalculation)
    (printedFormula : framework.PrintedFilledBandCurrentFormulaTwoSeven) :
    framework.EstablishedAdiabaticCurrentFormulas := by
  rcases calculation setup with
    ⟨expansion, density, torus, green, bloch, _calculatedFormula⟩
  exact ⟨expansion, density, torus, green, bloch, printedFormula⟩

/-- Section III: explicit weak moving potential on a finite torus. -/
def FiniteTorusNonquantizationCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.movingWeakPotentialCounterexampleCalculatedAt
      framework.selectedPotential framework.finiteTorusSystem
        framework.finiteTorusRegime →
    framework.finiteTorusTransferVariesContinuouslyAt
        framework.finiteTorusSystem framework.periodicPotentialFamily
          framework.finiteTorusRegime ∧
      framework.finiteTorusTransferNotGenerallyIntegerAt
        framework.finiteTorusSystem framework.periodicPotentialFamily
          framework.finiteTorusRegime

def EstablishedFiniteTorusNonquantization
    (framework : ParticleTransportFramework T) : Prop :=
  framework.finiteTorusTransferVariesContinuouslyAt
      framework.finiteTorusSystem framework.periodicPotentialFamily
        framework.finiteTorusRegime ∧
    framework.finiteTorusTransferNotGenerallyIntegerAt
      framework.finiteTorusSystem framework.periodicPotentialFamily
        framework.finiteTorusRegime

theorem explicit_torus_example_excludes_general_finite_torus_quantization
    (framework : ParticleTransportFramework T)
    (counterexampleCalculation :
      framework.movingWeakPotentialCounterexampleCalculatedAt
      framework.selectedPotential framework.finiteTorusSystem
        framework.finiteTorusRegime)
    (calculation : framework.FiniteTorusNonquantizationCalculation) :
    framework.EstablishedFiniteTorusNonquantization :=
  calculation counterexampleCalculation

/-- Section IV: equivalent Chern, singularity, and node-flux readings. -/
def BlochSubstitutionCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.blochDerivativeSubstitutionCalculatedAt
    framework.periodicPotentialFamily framework.filledBandSector
      framework.infinitePeriodicRegime

def TopologicalIndexInterpretationCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.toAdiabaticCycleTransportContext
      |>.EstablishedQuantizedAdiabaticCycleTransportAt
        framework.sharedTransportModel →
    framework.blochDerivativeSubstitutionCalculatedAt
        framework.periodicPotentialFamily framework.filledBandSector
          framework.infinitePeriodicRegime →
      framework.twoParameterTransportIntegralCalculatedAt
          framework.periodicPotentialFamily framework.filledBandSector
            framework.onePeriodCycle framework.integratedParticleTransport
              framework.infinitePeriodicRegime →
        framework.firstChernClassInterpretsIndexAt
            framework.periodicPotentialFamily framework.filledBandSector
              framework.onePeriodCycle framework.transportIndex
                framework.infinitePeriodicRegime ∧
          framework.singularitySumCalculatesSameIndexAt
              framework.periodicPotentialFamily framework.filledBandSector
                framework.onePeriodCycle framework.transportIndex
                  framework.infinitePeriodicRegime ∧
            framework.energyContourContinuationCalculatedAt
                framework.periodicPotentialFamily framework.selectedFermiEnergy
                  framework.infinitePeriodicRegime ∧
              framework.transportedParticlesEqualNetNodeFluxAt
                framework.integratedParticleTransport
                  framework.selectedFermiEnergy
                    framework.infinitePeriodicRegime

def EstablishedTopologicalInterpretation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.firstChernClassInterpretsIndexAt
      framework.periodicPotentialFamily framework.filledBandSector
        framework.onePeriodCycle framework.transportIndex
          framework.infinitePeriodicRegime ∧
    framework.singularitySumCalculatesSameIndexAt
        framework.periodicPotentialFamily framework.filledBandSector
          framework.onePeriodCycle framework.transportIndex
            framework.infinitePeriodicRegime ∧
      framework.energyContourContinuationCalculatedAt
          framework.periodicPotentialFamily framework.selectedFermiEnergy
            framework.infinitePeriodicRegime ∧
        framework.transportedParticlesEqualNetNodeFluxAt
            framework.integratedParticleTransport framework.selectedFermiEnergy
            framework.infinitePeriodicRegime ∧
          framework.PrintedFilledBandTransportFormulaFourFive

theorem quantized_transport_and_section_iv_calculations_establish_topological_readings
    (framework : ParticleTransportFramework T)
    (transport :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel)
    (substitution : framework.blochDerivativeSubstitutionCalculatedAt
      framework.periodicPotentialFamily framework.filledBandSector
        framework.infinitePeriodicRegime)
    (integral : framework.TransportIntegralCalculation)
    (calculation : framework.TopologicalIndexInterpretationCalculation) :
    framework.EstablishedTopologicalInterpretation := by
  rcases calculation transport substitution integral.1 with
    ⟨chern, singularity, contour, nodes⟩
  exact ⟨chern, singularity, contour, nodes, integral.2⟩

/-- Section V source setup: selected competing periods and a gap open on all phases. -/
def CompetingPeriodSetup
    (framework : ParticleTransportFramework T) : Prop :=
  framework.competingPeriodsSelectedAt
      framework.competingPotentialFamily framework.competingPeriodRegime ∧
    framework.selectedGapRemainsOpenForAllPhasesAt
      framework.selectedBandGap framework.competingPotentialFamily
        framework.phaseParameterSpace framework.competingPeriodRegime

def PhaseShiftIntegerCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.CompetingPeriodSetup →
    framework.phaseShiftTransportIntegerCalculatedAt
      framework.competingPotentialFamily framework.phaseShiftCycle
        framework.transportIndex framework.competingPeriodRegime

def CommensurateTranslationCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.CompetingPeriodSetup →
    framework.phaseShiftTransportIntegerCalculatedAt
      framework.competingPotentialFamily framework.phaseShiftCycle
        framework.transportIndex framework.competingPeriodRegime →
      framework.commensurateTranslationRelationCalculatedAt
        framework.competingPotentialFamily framework.wholeTranslationCycle
          framework.transportIndex framework.competingPeriodRegime

def GapClosureQualificationAssessment
    (framework : ParticleTransportFramework T) : Prop :=
  framework.CompetingPeriodSetup →
    framework.gapClosureAllowsPhaseDependentIndexAt
      framework.selectedBandGap framework.competingPotentialFamily
        framework.competingPeriodRegime

def SingleCrossingHalfIntegerAssessment
    (framework : ParticleTransportFramework T) : Prop :=
  framework.gapClosureAllowsPhaseDependentIndexAt
      framework.selectedBandGap framework.competingPotentialFamily
        framework.competingPeriodRegime →
    framework.singleLevelCrossingCanGiveHalfIntegerTransferAt
      framework.competingPotentialFamily framework.phaseShiftCycle
        framework.competingPeriodRegime

def IncommensurateContinuityExpectationAssessment
    (framework : ParticleTransportFramework T) : Prop :=
  framework.commensurateTranslationRelationCalculatedAt
      framework.competingPotentialFamily framework.wholeTranslationCycle
        framework.transportIndex framework.competingPeriodRegime →
    framework.incommensurateExtensionIsContinuityExpectationAt
      framework.competingPotentialFamily framework.competingPeriodRegime

/-- Section V, with exact and expectational conclusions kept distinct. -/
def CompetingPeriodGapClassification
    (framework : ParticleTransportFramework T) : Prop :=
  framework.competingPeriodsSelectedAt
      framework.competingPotentialFamily framework.competingPeriodRegime ∧
    framework.selectedGapRemainsOpenForAllPhasesAt
        framework.selectedBandGap framework.competingPotentialFamily
          framework.phaseParameterSpace framework.competingPeriodRegime ∧
      framework.phaseShiftTransportIntegerCalculatedAt
          framework.competingPotentialFamily framework.phaseShiftCycle
            framework.transportIndex framework.competingPeriodRegime ∧
        framework.commensurateTranslationRelationCalculatedAt
            framework.competingPotentialFamily framework.wholeTranslationCycle
              framework.transportIndex framework.competingPeriodRegime ∧
          framework.gapClosureAllowsPhaseDependentIndexAt
              framework.selectedBandGap framework.competingPotentialFamily
                framework.competingPeriodRegime ∧
            framework.singleLevelCrossingCanGiveHalfIntegerTransferAt
                framework.competingPotentialFamily framework.phaseShiftCycle
                  framework.competingPeriodRegime ∧
              framework.incommensurateExtensionIsContinuityExpectationAt
                framework.competingPotentialFamily
                  framework.competingPeriodRegime

theorem competing_period_inputs_establish_gap_classification
    (framework : ParticleTransportFramework T)
    (setup : framework.CompetingPeriodSetup)
    (phaseCalculation : framework.PhaseShiftIntegerCalculation)
    (translationCalculation :
      framework.CommensurateTranslationCalculation)
    (gapAssessment : framework.GapClosureQualificationAssessment)
    (halfAssessment : framework.SingleCrossingHalfIntegerAssessment)
    (expectationAssessment :
      framework.IncommensurateContinuityExpectationAssessment) :
    framework.CompetingPeriodGapClassification := by
  have phase := phaseCalculation setup
  have translation := translationCalculation setup phase
  have closure := gapAssessment setup
  have half := halfAssessment closure
  have expectation := expectationAssessment translation
  exact
    ⟨setup.1, setup.2, phase, translation, closure, half, expectation⟩

/-- The Section V open-gap conclusion has an inhabited, quantified phase domain. -/
theorem competing_period_classification_retains_inhabited_all_phase_gap
    (framework : ParticleTransportFramework T)
    (classification : framework.CompetingPeriodGapClassification) :
    (∃ phase,
      framework.phaseBelongsToParameterSpaceAt
        phase framework.phaseParameterSpace framework.competingPeriodRegime) ∧
      ∀ phase,
        framework.phaseBelongsToParameterSpaceAt
            phase framework.phaseParameterSpace
              framework.competingPeriodRegime →
          framework.gapLowerEnergyValueAt
              framework.selectedBandGap framework.competingPotentialFamily
                phase framework.competingPeriodRegime <
            framework.fermiEnergyAtPhaseValueAt
              framework.selectedFermiEnergy framework.competingPotentialFamily
                phase framework.competingPeriodRegime ∧
            framework.fermiEnergyAtPhaseValueAt
                framework.selectedFermiEnergy framework.competingPotentialFamily
                  phase framework.competingPeriodRegime <
              framework.gapUpperEnergyValueAt
                framework.selectedBandGap framework.competingPotentialFamily
                  phase framework.competingPeriodRegime :=
  classification.2.1

/-- The Fermi crossing is inside a strictly positive-width gap at each phase. -/
theorem competing_period_gap_is_strictly_open_at_every_phase
    (framework : ParticleTransportFramework T)
    (classification : framework.CompetingPeriodGapClassification)
    (phase : T.Phase)
    (selected :
      framework.phaseBelongsToParameterSpaceAt
        phase framework.phaseParameterSpace
          framework.competingPeriodRegime) :
    framework.gapLowerEnergyValueAt
        framework.selectedBandGap framework.competingPotentialFamily
          phase framework.competingPeriodRegime <
      framework.gapUpperEnergyValueAt
        framework.selectedBandGap framework.competingPotentialFamily
          phase framework.competingPeriodRegime := by
  obtain ⟨belowFermi, aboveFermi⟩ := classification.2.1.2 phase selected
  exact lt_trans belowFermi aboveFermi

/-- The selected component's integer is unchanged over the complete phase family. -/
theorem competing_period_classification_retains_phase_independent_index
    (framework : ParticleTransportFramework T)
    (classification : framework.CompetingPeriodGapClassification) :
    ∃ component,
      component ∈ framework.selectedCommensurateComponents ∧
        framework.componentTransportIndexValueAt
            framework.competingPotentialFamily component
              framework.competingPeriodRegime = framework.transportIndex ∧
          ∀ phase,
            framework.phaseBelongsToParameterSpaceAt
                phase framework.phaseParameterSpace
                  framework.competingPeriodRegime →
              framework.phaseDependentComponentTransportIndexValueAt
                  framework.competingPotentialFamily component phase
                    framework.competingPeriodRegime =
                framework.transportIndex :=
  classification.2.2.1.2

/-- Equation (5.3) retains actual periods, multiplicities, indices, and count. -/
theorem competing_period_classification_retains_printed_equation_five_three
    (framework : ParticleTransportFramework T)
    (classification : framework.CompetingPeriodGapClassification) :
    0 < framework.commonPeriodValueAt
        framework.competingPotentialFamily framework.competingPeriodRegime ∧
      framework.selectedCommensurateComponents ≠ [] ∧
        (∀ component,
          component ∈ framework.selectedCommensurateComponents →
            0 < framework.componentPeriodMultiplicityValueAt
                framework.competingPotentialFamily component
                  framework.competingPeriodRegime ∧
              0 < framework.componentPeriodValueAt
                  framework.competingPotentialFamily component
                    framework.competingPeriodRegime ∧
                framework.commonPeriodValueAt
                    framework.competingPotentialFamily
                      framework.competingPeriodRegime =
                  (framework.componentPeriodMultiplicityValueAt
                    framework.competingPotentialFamily component
                      framework.competingPeriodRegime : Real) *
                    framework.componentPeriodValueAt
                      framework.competingPotentialFamily component
                        framework.competingPeriodRegime) ∧
          0 < framework.particleCountInCommonPeriodValueAt
              framework.competingPotentialFamily
                framework.competingPeriodRegime ∧
            framework.commensurateTransportIndexSumAt
                framework.competingPotentialFamily
                  framework.competingPeriodRegime =
              framework.particleCountInCommonPeriodValueAt
                framework.competingPotentialFamily
                  framework.competingPeriodRegime := by
  rcases classification.2.2.2.1 with
    ⟨_cycle, positivePeriod, nonempty, _distinct, components,
      _least, _selected, positiveParticles, equation⟩
  exact ⟨positivePeriod, nonempty, components, positiveParticles, equation⟩

/-- Section V's selected common period is the least positive common multiple. -/
theorem competing_period_common_period_is_least_positive_common_multiple
    (framework : ParticleTransportFramework T)
    (classification : framework.CompetingPeriodGapClassification)
    (candidate : Real)
    (positive : 0 < candidate)
    (common :
      ∀ component,
        component ∈ framework.selectedCommensurateComponents →
          ∃ multiplicity : Nat,
            0 < multiplicity ∧
              candidate = (multiplicity : Real) *
                framework.componentPeriodValueAt
                  framework.competingPotentialFamily component
                    framework.competingPeriodRegime) :
    framework.commonPeriodValueAt
        framework.competingPotentialFamily
          framework.competingPeriodRegime ≤ candidate := by
  rcases classification.2.2.2.1 with
    ⟨_cycle, _positive, _nonempty, _distinct, _components,
      least, _selected, _particles, _equation⟩
  exact least candidate positive common

/-- Section VI distinguishes unconstrained type-(a) from type-(b) charge. -/
def TypeASolitonScope
    (framework : ParticleTransportFramework T) : Prop :=
  framework.typeASolitonsMustAlternateAt
      framework.selectedSoliton framework.selectedAntisoliton
        framework.solitonRegime ∧
    framework.typeASolitonChargeUnconstrainedAt
      framework.selectedSoliton framework.selectedSolitonCharge
        framework.solitonRegime

def TypeBSolitonSetup
    (framework : ParticleTransportFramework T) : Prop :=
  framework.typeBSolitonsCanRepeatAt
      framework.selectedSoliton framework.solitonRegime ∧
    framework.periodicSolitonArrayConstructedAt
      framework.selectedSoliton framework.infinitePeriodicSystem
        framework.solitonRegime

def SolitonTranslationCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  (framework.toAdiabaticCycleTransportContext
      |>.EstablishedQuantizedAdiabaticCycleTransportAt
        framework.sharedTransportModel) →
    framework.TypeBSolitonSetup →
      framework.wholeSystemTranslationHasIntegerTransportAt
          framework.infinitePeriodicSystem framework.wholeTranslationCycle
            framework.solitonRegime ∧
        framework.solitonRelativeDisplacementHasIntegerTransportAt
          framework.selectedSoliton framework.solitonDisplacementCycle
            framework.solitonRegime

def PrangeChargeCalculationContract
    (framework : ParticleTransportFramework T) : Prop :=
  framework.TypeBSolitonSetup →
    (framework.wholeSystemTranslationHasIntegerTransportAt
        framework.infinitePeriodicSystem framework.wholeTranslationCycle
          framework.solitonRegime ∧
      framework.solitonRelativeDisplacementHasIntegerTransportAt
        framework.selectedSoliton framework.solitonDisplacementCycle
          framework.solitonRegime) →
      framework.prangeSolitonChargeRelationCalculatedAt
          framework.selectedSoliton framework.selectedSolitonCharge
            framework.chainChargePerCell framework.solitonRegime ∧
        framework.fractionalTypeBChargeRequiresNetChainChargeAt
          framework.selectedSoliton framework.chainChargePerCell
            framework.solitonRegime

def SolitonChargeCalculation
    (framework : ParticleTransportFramework T) : Prop :=
  framework.typeASolitonsMustAlternateAt
      framework.selectedSoliton framework.selectedAntisoliton
        framework.solitonRegime ∧
    framework.typeASolitonChargeUnconstrainedAt
        framework.selectedSoliton framework.selectedSolitonCharge
          framework.solitonRegime ∧
      framework.typeBSolitonsCanRepeatAt
          framework.selectedSoliton framework.solitonRegime ∧
        framework.periodicSolitonArrayConstructedAt
            framework.selectedSoliton framework.infinitePeriodicSystem
              framework.solitonRegime ∧
          framework.wholeSystemTranslationHasIntegerTransportAt
              framework.infinitePeriodicSystem framework.wholeTranslationCycle
                framework.solitonRegime ∧
            framework.solitonRelativeDisplacementHasIntegerTransportAt
                framework.selectedSoliton framework.solitonDisplacementCycle
                  framework.solitonRegime ∧
              framework.prangeSolitonChargeRelationCalculatedAt
                  framework.selectedSoliton framework.selectedSolitonCharge
                    framework.chainChargePerCell framework.solitonRegime ∧
                framework.fractionalTypeBChargeRequiresNetChainChargeAt
                  framework.selectedSoliton framework.chainChargePerCell
                    framework.solitonRegime

theorem transport_and_soliton_inputs_establish_charge_calculation
    (framework : ParticleTransportFramework T)
    (transport :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel)
    (typeA : framework.TypeASolitonScope)
    (typeB : framework.TypeBSolitonSetup)
    (translationCalculation : framework.SolitonTranslationCalculation)
    (prangeCalculation : framework.PrangeChargeCalculationContract) :
    framework.SolitonChargeCalculation := by
  have translations := translationCalculation transport typeB
  have prange := prangeCalculation typeB translations
  exact
    ⟨typeA.1, typeA.2, typeB.1, typeB.2,
      translations.1, translations.2, prange.1, prange.2⟩

def CompletePaperResult
    (framework : ParticleTransportFramework T) : Prop :=
  framework.EstablishedAdiabaticCurrentFormulas ∧
    framework.EstablishedFiniteTorusNonquantization ∧
      (framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel) ∧
        framework.EstablishedTopologicalInterpretation ∧
          framework.CompetingPeriodGapClassification ∧
            framework.SolitonChargeCalculation

/-- The final paper result retains both Section V's actual open gap and (5.3). -/
theorem complete_result_retains_all_phase_gap_and_commensurate_relation
    (framework : ParticleTransportFramework T)
    (complete : framework.CompletePaperResult) :
    (∃ phase,
      framework.phaseBelongsToParameterSpaceAt
        phase framework.phaseParameterSpace framework.competingPeriodRegime) ∧
      (∀ phase,
        framework.phaseBelongsToParameterSpaceAt
            phase framework.phaseParameterSpace
              framework.competingPeriodRegime →
          framework.gapLowerEnergyValueAt
              framework.selectedBandGap framework.competingPotentialFamily
                phase framework.competingPeriodRegime <
            framework.gapUpperEnergyValueAt
              framework.selectedBandGap framework.competingPotentialFamily
                phase framework.competingPeriodRegime) ∧
        framework.commensurateTransportIndexSumAt
            framework.competingPotentialFamily
              framework.competingPeriodRegime =
          framework.particleCountInCommonPeriodValueAt
            framework.competingPotentialFamily
              framework.competingPeriodRegime := by
  have classification := complete.2.2.2.2.1
  have gap :=
    framework.competing_period_classification_retains_inhabited_all_phase_gap
      classification
  have equation :=
    framework.competing_period_classification_retains_printed_equation_five_three
      classification
  refine ⟨gap.1, ?_, equation.2.2.2.2⟩
  intro phase selected
  exact framework.competing_period_gap_is_strictly_open_at_every_phase
    classification phase selected

theorem independent_routes_establish_complete_thouless_result
    (framework : ParticleTransportFramework T)
    (currents : framework.EstablishedAdiabaticCurrentFormulas)
    (torus : framework.EstablishedFiniteTorusNonquantization)
    (transport :
      framework.toAdiabaticCycleTransportContext
        |>.EstablishedQuantizedAdiabaticCycleTransportAt
          framework.sharedTransportModel)
    (topology : framework.EstablishedTopologicalInterpretation)
    (competing : framework.CompetingPeriodGapClassification)
    (soliton : framework.SolitonChargeCalculation) :
    framework.CompletePaperResult :=
  ⟨currents, torus, transport, topology, competing, soliton⟩

namespace Countermodels

structure ReducedPrintedFilledBandCurrentModel where
  hbar : Real
  mass : Real
  current : Complex
  bandPairIntegral : Complex

def hasNamedFilledBandCurrentFormula
    (model : ReducedPrintedFilledBandCurrentModel) : Prop :=
  0 < model.hbar ∧
    0 < model.mass

def realizesPrintedFilledBandCurrentFormula
    (model : ReducedPrintedFilledBandCurrentModel) : Prop :=
  0 < model.hbar ∧
    0 < model.mass ∧
      model.current =
        Complex.ofReal
            (model.hbar ^ 2 / (2 * Real.pi * model.mass)) *
          model.bandPairIntegral

def wrongPrintedFilledBandCurrentModel :
    ReducedPrintedFilledBandCurrentModel where
  hbar := 1
  mass := 1
  current := 1
  bandPairIntegral := 0

/-- Naming a filled-band current does not reconstruct the matrix-element
formula printed as equation (2.7). -/
theorem
    named_filled_band_current_does_not_supply_equation_two_seven :
    hasNamedFilledBandCurrentFormula wrongPrintedFilledBandCurrentModel ∧
      ¬realizesPrintedFilledBandCurrentFormula
        wrongPrintedFilledBandCurrentModel := by
  simp [hasNamedFilledBandCurrentFormula,
    realizesPrintedFilledBandCurrentFormula,
    wrongPrintedFilledBandCurrentModel]

structure ReducedPrintedTransportFormulaModel where
  spatialPeriod : Real
  temporalPeriod : Real
  transportedAmount : Complex
  curvatureIntegral : Complex

def hasNamedFilledBandTransportIntegral
    (model : ReducedPrintedTransportFormulaModel) : Prop :=
  0 < model.spatialPeriod ∧
    0 < model.temporalPeriod

def realizesPrintedFilledBandTransportFormula
    (model : ReducedPrintedTransportFormulaModel) : Prop :=
  model.transportedAmount =
    Complex.I / Complex.ofReal (2 * Real.pi) * model.curvatureIntegral

def wrongPrintedFilledBandTransportFormulaModel :
    ReducedPrintedTransportFormulaModel where
  spatialPeriod := 1
  temporalPeriod := 1
  transportedAmount := 1
  curvatureIntegral := 0

/-- Naming a filled-band transport integral does not supply Thouless's
equation (4.5) curvature formula. -/
theorem
    named_filled_band_transport_integral_does_not_supply_equation_four_five :
    hasNamedFilledBandTransportIntegral
        wrongPrintedFilledBandTransportFormulaModel ∧
      ¬realizesPrintedFilledBandTransportFormula
        wrongPrintedFilledBandTransportFormulaModel := by
  simp [hasNamedFilledBandTransportIntegral,
    realizesPrintedFilledBandTransportFormula,
    wrongPrintedFilledBandTransportFormulaModel]

structure ReducedFiniteTorusTransportReadout where
  spatialPeriodValue : Real
  temporalPeriodValue : Real
  transportedChargeNumerator : Nat
  transportedChargeDenominator : Nat

def ReducedFiniteTorusTransportReadout.HasFiniteTorusAdiabaticCycle
    (readout : ReducedFiniteTorusTransportReadout) : Prop :=
  0 < readout.spatialPeriodValue ∧
    0 < readout.temporalPeriodValue ∧
      0 < readout.transportedChargeDenominator

def ReducedFiniteTorusTransportReadout.HasIntegerTransport
    (readout : ReducedFiniteTorusTransportReadout) : Prop :=
  readout.transportedChargeNumerator %
    readout.transportedChargeDenominator = 0

def finiteTorusWithHalfUnitTransport :
    ReducedFiniteTorusTransportReadout where
  spatialPeriodValue := 1
  temporalPeriodValue := 1
  transportedChargeNumerator := 1
  transportedChargeDenominator := 2

theorem finite_torus_adiabatic_transport_need_not_be_integer :
    finiteTorusWithHalfUnitTransport.HasFiniteTorusAdiabaticCycle ∧
      ¬finiteTorusWithHalfUnitTransport.HasIntegerTransport := by
  norm_num [ReducedFiniteTorusTransportReadout.HasFiniteTorusAdiabaticCycle,
    ReducedFiniteTorusTransportReadout.HasIntegerTransport,
    finiteTorusWithHalfUnitTransport]

/-- A positive gap at one represented phase need not persist at another. -/
structure ReducedAllPhaseGapReadout where
  lowerEdgeAt : Fin 2 -> Real
  fermiCrossingAt : Fin 2 -> Real
  upperEdgeAt : Fin 2 -> Real

def ReducedAllPhaseGapReadout.HasSelectedOpenGap
    (readout : ReducedAllPhaseGapReadout) : Prop :=
  readout.lowerEdgeAt 0 < readout.fermiCrossingAt 0 ∧
    readout.fermiCrossingAt 0 < readout.upperEdgeAt 0

def ReducedAllPhaseGapReadout.HasGapOpenAtEveryPhase
    (readout : ReducedAllPhaseGapReadout) : Prop :=
  ∀ phase,
    readout.lowerEdgeAt phase < readout.fermiCrossingAt phase ∧
      readout.fermiCrossingAt phase < readout.upperEdgeAt phase

def openSelectedGapWithClosedSecondPhase : ReducedAllPhaseGapReadout where
  lowerEdgeAt := fun _ => 0
  fermiCrossingAt := fun _ => 1
  upperEdgeAt := fun phase => if phase = 0 then 2 else 1

theorem selected_open_gap_does_not_supply_gap_at_every_phase :
    openSelectedGapWithClosedSecondPhase.HasSelectedOpenGap ∧
      ¬openSelectedGapWithClosedSecondPhase.HasGapOpenAtEveryPhase := by
  constructor
  · norm_num [ReducedAllPhaseGapReadout.HasSelectedOpenGap,
      openSelectedGapWithClosedSecondPhase]
  · intro openEverywhere
    have closed := openEverywhere (1 : Fin 2)
    norm_num [openSelectedGapWithClosedSecondPhase] at closed

/-- Commensurate positive periods and integer indices do not imply (5.3). -/
structure ReducedCommensurateTranslationReadout where
  commonPeriod : Real
  firstComponentPeriod : Real
  secondComponentPeriod : Real
  firstMultiplicity : Nat
  secondMultiplicity : Nat
  firstTransportIndex : Int
  secondTransportIndex : Int
  particleCount : Int

def ReducedCommensurateTranslationReadout.HasCommensurateIntegerComponents
    (readout : ReducedCommensurateTranslationReadout) : Prop :=
  0 < readout.commonPeriod ∧
    0 < readout.firstComponentPeriod ∧
      0 < readout.secondComponentPeriod ∧
        0 < readout.firstMultiplicity ∧
          0 < readout.secondMultiplicity ∧
            readout.commonPeriod =
                (readout.firstMultiplicity : Real) *
                  readout.firstComponentPeriod ∧
              readout.commonPeriod =
                  (readout.secondMultiplicity : Real) *
                    readout.secondComponentPeriod ∧
                0 < readout.particleCount

def ReducedCommensurateTranslationReadout.SatisfiesEquationFiveThree
    (readout : ReducedCommensurateTranslationReadout) : Prop :=
  (readout.firstMultiplicity : Int) * readout.firstTransportIndex +
      (readout.secondMultiplicity : Int) * readout.secondTransportIndex =
    readout.particleCount

def commensurateIndicesWithoutPrintedTranslationEquation :
    ReducedCommensurateTranslationReadout where
  commonPeriod := 6
  firstComponentPeriod := 3
  secondComponentPeriod := 2
  firstMultiplicity := 2
  secondMultiplicity := 3
  firstTransportIndex := 1
  secondTransportIndex := 1
  particleCount := 4

theorem commensurate_integer_indices_do_not_supply_equation_five_three :
    ReducedCommensurateTranslationReadout.HasCommensurateIntegerComponents
        commensurateIndicesWithoutPrintedTranslationEquation ∧
      ¬ReducedCommensurateTranslationReadout.SatisfiesEquationFiveThree
        commensurateIndicesWithoutPrintedTranslationEquation := by
  norm_num [ReducedCommensurateTranslationReadout.HasCommensurateIntegerComponents,
    ReducedCommensurateTranslationReadout.SatisfiesEquationFiveThree,
    commensurateIndicesWithoutPrintedTranslationEquation]

structure ReducedGapClosureIndexReadout where
  firstPhaseGapValue : Real
  secondPhaseGapValue : Real
  firstPhaseTransportIndex : Int
  secondPhaseTransportIndex : Int

def ReducedGapClosureIndexReadout.HasPhaseDependentGapClosure
    (readout : ReducedGapClosureIndexReadout) : Prop :=
  readout.firstPhaseGapValue = 0 ∧ 0 < readout.secondPhaseGapValue

def ReducedGapClosureIndexReadout.HasPhaseIndependentTransportIndex
    (readout : ReducedGapClosureIndexReadout) : Prop :=
  readout.firstPhaseTransportIndex = readout.secondPhaseTransportIndex

def gapClosureWithDistinctPhaseIndices : ReducedGapClosureIndexReadout where
  firstPhaseGapValue := 0
  secondPhaseGapValue := 1
  firstPhaseTransportIndex := 0
  secondPhaseTransportIndex := 1

theorem gap_closure_does_not_preserve_one_phase_index :
    gapClosureWithDistinctPhaseIndices.HasPhaseDependentGapClosure ∧
      ¬gapClosureWithDistinctPhaseIndices.HasPhaseIndependentTransportIndex := by
  norm_num [ReducedGapClosureIndexReadout.HasPhaseDependentGapClosure,
    ReducedGapClosureIndexReadout.HasPhaseIndependentTransportIndex,
    gapClosureWithDistinctPhaseIndices]

structure ReducedAlternatingSolitonChargeReadout where
  solitonCount : Nat
  antisolitonCount : Nat
  solitonChargeNumerator : Nat
  solitonChargeDenominator : Nat

def ReducedAlternatingSolitonChargeReadout.HasAlternatingSolitons
    (readout : ReducedAlternatingSolitonChargeReadout) : Prop :=
  0 < readout.solitonCount ∧
    readout.solitonCount = readout.antisolitonCount ∧
      0 < readout.solitonChargeDenominator

def ReducedAlternatingSolitonChargeReadout.HasIntegerSolitonCharge
    (readout : ReducedAlternatingSolitonChargeReadout) : Prop :=
  readout.solitonChargeNumerator %
    readout.solitonChargeDenominator = 0

def alternatingSolitonsWithHalfUnitCharge :
    ReducedAlternatingSolitonChargeReadout where
  solitonCount := 1
  antisolitonCount := 1
  solitonChargeNumerator := 1
  solitonChargeDenominator := 2

theorem type_a_alternation_does_not_quantize_soliton_charge :
    alternatingSolitonsWithHalfUnitCharge.HasAlternatingSolitons ∧
      ¬alternatingSolitonsWithHalfUnitCharge.HasIntegerSolitonCharge := by
  norm_num [ReducedAlternatingSolitonChargeReadout.HasAlternatingSolitons,
    ReducedAlternatingSolitonChargeReadout.HasIntegerSolitonCharge,
    alternatingSolitonsWithHalfUnitCharge]

end Countermodels

end ParticleTransportFramework

end PhysicsLogic.Papers.ThoulessTransport1983
