import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.Causality
import PhysicsLogic.Paradigm.CoherenceAndDecoherence
import PhysicsLogic.Framework.FieldFreeMagneticInterference
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Aharonov and Bohm's 1959 Potential Paper

This module parses the original argument of *Significance of Electromagnetic
Potentials in the Quantum Theory*. The scalar-potential experiment,
relativistic closed-loop organization, magnetic two-beam experiment,
shielded grating, practical test, exact fixed-flux scattering solution, and
interpretive discussion remain distinct paper-local routes.

Schrodinger-equation solutions, phase integrals, Bessel-function expansion,
asymptotics, cross-section evaluation, and experimental feasibility estimates
are explicit proposition-valued inputs. Lean checks how their exact outputs
support the paper's conclusions without treating the authors' interpretive
proposal as a mathematical consequence.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AharonovBohm1959

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.Causality
open PhysicsLogic.Paradigm.CoherenceAndDecoherence

universe u

structure AharonovBohmTypes where
  System : Type u
  State : Type u
  Beam : Type u
  Packet : Type u
  Tube : Type u
  Region : Type u
  FieldSupport : Type u
  Path : Type u
  Circuit : Type u
  Potential : Type u
  Field : Type u
  Flux : Type u
  Phase : Type u
  Hamiltonian : Type u
  Experiment : Type u
  Barrier : Type u
  Grating : Type u
  ScatteringSolution : Type u
  CrossSection : Type u
  Interpretation : Type u
  Regime : Type u

inductive PotentialTheory where
  | localQuantumElectromagneticTheory

inductive PotentialWorld where
  | shieldedElectronInterferenceExperiment

inductive MagneticInterferenceOutcome where
  | referencePattern
  | fluxDependentPattern
deriving DecidableEq

/--
Two comparison descriptions used only by the operational-coherence adapter.
The phase-erased mixture is a stipulated comparator, not an additional state
claimed to have been prepared in the 1959 experiment.
-/
inductive MagneticCoherenceDescription where
  | coherentBeam
  | phaseErasedMixture
deriving DecidableEq

/--
Paper-local physical vocabulary. The structure stores objects, values, and
predicates, never proofs of unresolved calculations or desired conclusions.
-/
structure ElectromagneticPotentialFramework (T : AharonovBohmTypes) where
  electronSystem : T.System
  electronState : T.State
  coherentBeam : T.Beam

  scalarPacketOne : T.Packet
  scalarPacketTwo : T.Packet
  scalarTubeOne : T.Tube
  scalarTubeTwo : T.Tube
  scalarRegion : T.Region
  scalarPotentialOne : T.Potential
  scalarPotentialTwo : T.Potential
  scalarHamiltonian : T.Hamiltonian
  scalarPhaseOne : T.Phase
  scalarPhaseTwo : T.Phase
  scalarRelativePhase : T.Phase
  scalarPotentialTimeIntegralValueAt : T.Potential → ℝ
  scalarPhaseActionValueAt : T.Phase → ℝ
  scalarRelativePhaseValueAt : T.Phase → ℝ
  scalarInterferenceExperiment : T.Experiment
  spacetimeCircuit : T.Circuit

  solenoidInterior : T.FieldSupport
  exteriorRegion : T.Region
  upperPath : T.Path
  lowerPath : T.Path
  magneticCircuit : T.Circuit
  vectorPotential : T.Potential
  magneticField : T.Field
  totalFlux : T.Flux
  magneticRelativePhase : T.Phase
  electronChargeValue : ℝ
  reducedPlanckConstantValue : ℝ
  lightSpeedValue : ℝ
  magneticFluxValueAt : T.Flux → ℝ
  vectorPotentialCirculationValueAt :
    T.Potential → T.Circuit → ℝ
  magneticRelativePhaseValueAt : T.Phase → ℝ
  magneticBeamState : T.State
  magneticInterferenceExperiment : T.Experiment
  shieldingBarrier : T.Barrier

  solenoidGrating : T.Grating
  gratingExperiment : T.Experiment
  practicableExperiment : T.Experiment
  fixedFluxRegime : T.Regime
  exactScatteringSolution : T.ScatteringSolution
  exactCrossSection : T.CrossSection

  nonlocalFieldInterpretation : T.Interpretation
  localPotentialInterpretation : T.Interpretation

  classicalEquationsUseFieldsOnly : T.System → Prop
  quantumCanonicalEquationUsesPotentials : T.System → Prop
  chargedQuantumSystem : T.System → Prop
  stateBelongsToSystem : T.State → T.System → Prop
  gaugeInvariantQuantumTheory : T.System → Prop
  electromagneticGaugeRelated : T.Potential → T.Potential → Prop
  gaugeRelatedPotentialsGiveSamePhysicalQuantities :
    T.Potential → T.Potential → Prop
  fieldsObtainedByDifferentiatingPotentials :
    T.Potential → T.Field → Prop

  packetInsideTube : T.Packet → T.Tube → Prop
  tubeActsAsFaradayCage : T.Tube → Prop
  scalarPotentialSpatiallyUniformInside :
    T.Potential → T.Tube → Prop
  scalarPotentialVariesOnlyWhilePacketDeepInside :
    T.Potential → T.Packet → T.Tube → Prop
  scalarPotentialZeroBeforeEntryAndAfterExit :
    T.Potential → T.Packet → T.Tube → Prop
  electricFieldVanishesAlongPacket :
    T.Field → T.Packet → Prop
  scalarPotentialAddsHamiltonianTerm :
    T.Potential → T.Hamiltonian → Prop
  unperturbedSolutionKnown : T.State → T.Hamiltonian → Prop
  timeDependentScalarPhaseSolutionCalculated :
    T.State → T.Potential → T.Phase → Prop
  scalarPhaseIsTimeIntegral :
    T.Phase → T.Potential → Prop
  coherentBeamSplitIntoPackets :
    T.Beam → T.Packet → T.Packet → Prop
  packetsRecombinedCoherently :
    T.Experiment → T.Packet → T.Packet → Prop
  scalarRelativePhaseCalculated :
    T.Phase → T.Phase → T.Phase → Prop
  scalarInterferenceDependsOnPhaseDifference :
    T.Experiment → T.Phase → Prop
  scalarPotentialEffectOccursWithoutForce :
    T.Experiment → Prop

  phaseDifferenceWrittenAsClosedSpacetimeIntegral :
    T.Phase → T.Circuit → Prop
  covariantPotentialIntegralCalculated :
    T.Circuit → T.Potential → T.Potential → T.Phase → Prop
  scalarAndVectorCasesAreCovariantSpecializations :
    T.Circuit → Prop

  coherentBeamSplitsAlong :
    T.State → T.Path → T.Path → Prop
  pathLiesInRegion : T.Path → T.Region → Prop
  fieldSupportExcludedFromRegion :
    T.FieldSupport → T.Region → Prop
  magneticFieldConfinedToSupport :
    T.Field → T.FieldSupport → Prop
  magneticFieldVanishesThroughout :
    T.Field → T.Region → Prop
  alternativesComposeCircuit :
    T.Path → T.Path → T.Circuit → Prop
  circuitEnclosesFieldSupport :
    T.Circuit → T.FieldSupport → Prop
  vectorPotentialDefinedOutsideSupport :
    T.Potential → T.Region → Prop
  vectorPotentialCirculationEqualsFlux :
    T.Potential → T.Circuit → T.Flux → Prop
  magneticClosedLoopPhaseValue :
    T.Potential → T.Circuit → T.Phase
  branchWavefunctionsCalculated :
    T.State → T.Path → T.Path → T.Potential → Prop
  magneticRelativePhaseEqualsFluxCoupling :
    T.Phase → T.Flux → Prop
  closedLoopMagneticPhaseGaugeInvariant :
    T.Potential → T.Circuit → T.Phase → Prop
  localGaugeRemovalPossibleOnEachBranch :
    T.Potential → T.Path → Prop
  globalGaugeRemovalWouldBeMultivaluedUnlessFluxQuantized :
    T.Potential → T.Circuit → T.Flux → Prop
  magneticExperimentRecombinesPaths :
    T.Experiment → T.State → T.Path → T.Path → Prop
  magneticInterferenceDependsOnPhase :
    T.Experiment → T.Phase → Prop
  magneticInterferenceDependsOnFlux :
    T.Experiment → T.Flux → Prop
  barrierPerfectlyExcludesElectrons :
    T.Barrier → T.FieldSupport → Prop
  barrierDoesNotChangeMagneticPhase :
    T.Barrier → T.Phase → Prop

  periodicShieldedSolenoidArray :
    T.Grating → T.FieldSupport → T.Barrier → Prop
  gratingElementsReceiveFluxDependentRelativePhases :
    T.Grating → T.Flux → Prop
  gratingDiffractionDirectionsShift :
    T.Experiment → T.Grating → Prop
  diffractedBeamMomentumChanges :
    T.Experiment → Prop

  coherentElectronSeparationTechnicallyAvailable :
    T.Experiment → Prop
  localizedFluxSourceFitsBetweenBeams :
    T.Experiment → T.FieldSupport → Prop
  practicableExperimentImplementsMagneticInterference :
    T.Experiment → T.Experiment → Prop
  comparingFluxValuesWithinOneExposure :
    T.Experiment → Prop
  varyingFluxChangesBandSharpnessAndForm :
    T.Experiment → T.Flux → Prop
  inducedElectricFieldActsOnlyBriefly :
    T.Experiment → Prop
  inducedFieldContributionCanBeNegligible :
    T.Experiment → Prop
  experimentWouldTestPrediction :
    T.Experiment → Prop

  magneticSupportRadiusTendsToZeroAtFixedFlux :
    T.FieldSupport → T.Flux → T.Regime → Prop
  exteriorWaveEquationDerived :
    T.System → T.Potential → T.Regime → Prop
  regularBesselExpansionConstructed :
    T.ScatteringSolution → T.Regime → Prop
  probabilityInsideSupportTendsToZero :
    T.ScatteringSolution → T.FieldSupport → T.Regime → Prop
  zeroRadiusBarrierLeavesSolutionUnchanged :
    T.Barrier → T.ScatteringSolution → T.Regime → Prop
  correctIncidentCurrentBoundaryConditionImposed :
    T.ScatteringSolution → Prop
  incidentAndScatteredAsymptoticsDerived :
    T.ScatteringSolution → Prop
  fluxPeriodicCrossSectionCalculated :
    T.ScatteringSolution → T.CrossSection → T.Flux → Prop
  integerFluxParameterMakesCrossSectionVanish :
    T.CrossSection → T.Flux → Prop
  halfIntegerFluxParameterMaximizesCrossSection :
    T.CrossSection → T.Flux → Prop
  exactWavefunctionSingleValued :
    T.ScatteringSolution → Prop
  exactSolutionConfirmsOppositeSidePhaseDifference :
    T.ScatteringSolution → T.Phase → Prop
  diffractionNegligibleLimitRecoversTwoBeamPhase :
    T.ScatteringSolution → T.Phase → Prop

  fieldFreeMultiplyConnectedPropertiesDependOnPotential :
    T.System → T.Region → T.Potential → Prop
  physicalEffectDependsOnlyOnGaugeInvariantCirculation :
    T.System → T.Circuit → Prop
  remoteFieldCannotSupplyLocalInteractionExplanation :
    T.System → T.FieldSupport → Prop
  nonlocalFieldInterpretationProposed :
    T.Interpretation → Prop
  localPotentialInterpretationProposed :
    T.Interpretation → Prop
  interpretiveDirectionsDistinctAt :
    T.Interpretation → T.Interpretation → T.Regime → Prop
  paperSelectsUniqueInterpretation : T.Interpretation → Prop
  indefiniteChargeGaugeObservableDeferred :
    T.System → Prop
  superconductivityConnectionDeferred :
    T.System → Prop

namespace ElectromagneticPotentialFramework

variable {T : AharonovBohmTypes}

structure MagneticFluxIntervention (T : AharonovBohmTypes) where
  selectedFlux : T.Flux

def ScalarPotentialSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.chargedQuantumSystem framework.electronSystem ∧
    framework.packetInsideTube
      framework.scalarPacketOne framework.scalarTubeOne ∧
    framework.packetInsideTube
      framework.scalarPacketTwo framework.scalarTubeTwo ∧
    framework.tubeActsAsFaradayCage framework.scalarTubeOne ∧
    framework.tubeActsAsFaradayCage framework.scalarTubeTwo ∧
    framework.scalarPotentialSpatiallyUniformInside
      framework.scalarPotentialOne framework.scalarTubeOne ∧
    framework.scalarPotentialSpatiallyUniformInside
      framework.scalarPotentialTwo framework.scalarTubeTwo ∧
    framework.scalarPotentialVariesOnlyWhilePacketDeepInside
      framework.scalarPotentialOne framework.scalarPacketOne
        framework.scalarTubeOne ∧
    framework.scalarPotentialVariesOnlyWhilePacketDeepInside
      framework.scalarPotentialTwo framework.scalarPacketTwo
        framework.scalarTubeTwo ∧
    framework.scalarPotentialZeroBeforeEntryAndAfterExit
      framework.scalarPotentialOne framework.scalarPacketOne
        framework.scalarTubeOne ∧
    framework.scalarPotentialZeroBeforeEntryAndAfterExit
      framework.scalarPotentialTwo framework.scalarPacketTwo
        framework.scalarTubeTwo ∧
    framework.coherentBeamSplitIntoPackets
      framework.coherentBeam framework.scalarPacketOne framework.scalarPacketTwo

/--
Original Physical Review pp. 485-486: for the two-tube scalar experiment,
the packet actions are

`S_1 = e integral phi_1 dt` and `S_2 = e integral phi_2 dt`,

and the interference phase is `(S_1 - S_2) / hbar`. The time integrals are
imported mathematical outputs; this proposition retains the selected values
and the printed charge and reduced-Planck-constant factors.
-/
def PrintedScalarTwoTubePhaseFormulaAt
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  let charge := framework.electronChargeValue
  let hbar := framework.reducedPlanckConstantValue
  let integralOne :=
    framework.scalarPotentialTimeIntegralValueAt framework.scalarPotentialOne
  let integralTwo :=
    framework.scalarPotentialTimeIntegralValueAt framework.scalarPotentialTwo
  let actionOne :=
    framework.scalarPhaseActionValueAt framework.scalarPhaseOne
  let actionTwo :=
    framework.scalarPhaseActionValueAt framework.scalarPhaseTwo
  let relativePhase :=
    framework.scalarRelativePhaseValueAt framework.scalarRelativePhase
  0 < hbar ∧
    actionOne = charge * integralOne ∧
      actionTwo = charge * integralTwo ∧
        relativePhase = (actionOne - actionTwo) / hbar

/--
If the two isolated packets receive equal scalar-potential time integrals,
the printed two-tube formula gives no relative phase shift.
-/
theorem equal_scalar_time_integrals_give_zero_relative_phase
    (framework : ElectromagneticPotentialFramework T)
    (formula : framework.PrintedScalarTwoTubePhaseFormulaAt)
    (equalIntegrals :
      framework.scalarPotentialTimeIntegralValueAt
          framework.scalarPotentialOne =
        framework.scalarPotentialTimeIntegralValueAt
          framework.scalarPotentialTwo) :
    framework.scalarRelativePhaseValueAt framework.scalarRelativePhase = 0 := by
  dsimp [PrintedScalarTwoTubePhaseFormulaAt] at formula
  rcases formula with
    ⟨_positiveHbar, actionOne, actionTwo, relativePhase⟩
  rw [actionOne, actionTwo, equalIntegrals] at relativePhase
  simpa using relativePhase

def ScalarPotentialCalculation
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.ScalarPotentialSetup →
    framework.scalarPotentialAddsHamiltonianTerm
        framework.scalarPotentialOne framework.scalarHamiltonian ∧
    framework.scalarPotentialAddsHamiltonianTerm
        framework.scalarPotentialTwo framework.scalarHamiltonian ∧
    framework.unperturbedSolutionKnown
      framework.electronState framework.scalarHamiltonian ∧
    framework.timeDependentScalarPhaseSolutionCalculated
        framework.electronState framework.scalarPotentialOne
          framework.scalarPhaseOne ∧
    framework.timeDependentScalarPhaseSolutionCalculated
        framework.electronState framework.scalarPotentialTwo
          framework.scalarPhaseTwo ∧
    framework.scalarPhaseIsTimeIntegral
        framework.scalarPhaseOne framework.scalarPotentialOne ∧
    framework.scalarPhaseIsTimeIntegral
        framework.scalarPhaseTwo framework.scalarPotentialTwo ∧
    framework.scalarRelativePhaseCalculated
      framework.scalarPhaseOne framework.scalarPhaseTwo
        framework.scalarRelativePhase ∧
    framework.PrintedScalarTwoTubePhaseFormulaAt

def ScalarObservationBridge
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.scalarRelativePhaseCalculated
      framework.scalarPhaseOne framework.scalarPhaseTwo
        framework.scalarRelativePhase →
    framework.packetsRecombinedCoherently
        framework.scalarInterferenceExperiment framework.scalarPacketOne
          framework.scalarPacketTwo ∧
    framework.scalarInterferenceDependsOnPhaseDifference
      framework.scalarInterferenceExperiment framework.scalarRelativePhase ∧
    framework.scalarPotentialEffectOccursWithoutForce
      framework.scalarInterferenceExperiment

def ScalarPotentialResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.scalarRelativePhaseCalculated
      framework.scalarPhaseOne framework.scalarPhaseTwo
        framework.scalarRelativePhase ∧
    framework.PrintedScalarTwoTubePhaseFormulaAt ∧
      framework.packetsRecombinedCoherently
          framework.scalarInterferenceExperiment framework.scalarPacketOne
            framework.scalarPacketTwo ∧
      framework.scalarInterferenceDependsOnPhaseDifference
        framework.scalarInterferenceExperiment framework.scalarRelativePhase ∧
      framework.scalarPotentialEffectOccursWithoutForce
        framework.scalarInterferenceExperiment

theorem time_dependent_scalar_potentials_shift_force_free_interference
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.ScalarPotentialSetup)
    (calculation : framework.ScalarPotentialCalculation)
    (observation : framework.ScalarObservationBridge) :
    framework.ScalarPotentialResult := by
  rcases calculation setup with
    ⟨_hamiltonianOne, _hamiltonianTwo, _unperturbed, _phaseOne, _phaseTwo,
      _integralOne, _integralTwo, relativePhase, printedFormula⟩
  have observed := observation relativePhase
  exact ⟨relativePhase, printedFormula, observed⟩

/--
The scalar result retains the printed two-tube action and relative-phase
formula rather than only a named time-integral relation.
-/
theorem scalar_potential_result_retains_printed_two_tube_phase_formula
    (framework : ElectromagneticPotentialFramework T)
    (result : framework.ScalarPotentialResult) :
    framework.PrintedScalarTwoTubePhaseFormulaAt :=
  result.2.1

def CovariantPhaseSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.ScalarPotentialResult

def CovariantPhaseCalculation
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.CovariantPhaseSetup →
    framework.phaseDifferenceWrittenAsClosedSpacetimeIntegral
        framework.scalarRelativePhase framework.spacetimeCircuit ∧
    framework.covariantPotentialIntegralCalculated
      framework.spacetimeCircuit framework.scalarPotentialOne
        framework.vectorPotential framework.scalarRelativePhase ∧
    framework.scalarAndVectorCasesAreCovariantSpecializations
      framework.spacetimeCircuit

def CovariantPhaseResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.phaseDifferenceWrittenAsClosedSpacetimeIntegral
      framework.scalarRelativePhase framework.spacetimeCircuit ∧
    framework.covariantPotentialIntegralCalculated
      framework.spacetimeCircuit framework.scalarPotentialOne
        framework.vectorPotential framework.scalarRelativePhase ∧
    framework.scalarAndVectorCasesAreCovariantSpecializations
      framework.spacetimeCircuit

theorem scalar_phase_has_covariant_closed_loop_organization
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.CovariantPhaseSetup)
    (calculation : framework.CovariantPhaseCalculation) :
    framework.CovariantPhaseResult :=
  calculation setup

def MagneticInterferenceSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.chargedQuantumSystem framework.electronSystem ∧
    framework.stateBelongsToSystem
      framework.magneticBeamState framework.electronSystem ∧
    framework.coherentBeamSplitsAlong
      framework.magneticBeamState framework.upperPath framework.lowerPath ∧
    framework.pathLiesInRegion framework.upperPath framework.exteriorRegion ∧
    framework.pathLiesInRegion framework.lowerPath framework.exteriorRegion ∧
    framework.fieldSupportExcludedFromRegion
      framework.solenoidInterior framework.exteriorRegion ∧
    framework.magneticFieldConfinedToSupport
      framework.magneticField framework.solenoidInterior ∧
    framework.magneticFieldVanishesThroughout
      framework.magneticField framework.exteriorRegion ∧
    framework.alternativesComposeCircuit
      framework.upperPath framework.lowerPath framework.magneticCircuit ∧
    framework.circuitEnclosesFieldSupport
      framework.magneticCircuit framework.solenoidInterior ∧
    framework.vectorPotentialDefinedOutsideSupport
      framework.vectorPotential framework.exteriorRegion

/--
Original Physical Review p. 486: in Gaussian units, the split electron beams
acquire the closed-loop phase

Delta S / hbar = (e / (hbar c)) integral A dx
               = e Phi / (hbar c),

because the vector-potential circulation equals the enclosed magnetic flux.
This proposition retains the selected numerical circulation, flux, and phase
values together with the nonzero denominator domain. The branch
wavefunction calculation and gauge argument remain paper-local imported
physics.
-/
def PrintedShieldedFluxPhaseFormulaAt
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  let charge := framework.electronChargeValue
  let hbar := framework.reducedPlanckConstantValue
  let lightSpeed := framework.lightSpeedValue
  let circulation :=
    framework.vectorPotentialCirculationValueAt
      framework.vectorPotential framework.magneticCircuit
  let flux := framework.magneticFluxValueAt framework.totalFlux
  let phase :=
    framework.magneticRelativePhaseValueAt
      framework.magneticRelativePhase
  0 < hbar ∧
    0 < lightSpeed ∧
      circulation = flux ∧
        phase = charge * circulation / (hbar * lightSpeed) ∧
          phase = charge * flux / (hbar * lightSpeed)

def MagneticPhaseCalculation
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.MagneticInterferenceSetup →
    framework.vectorPotentialCirculationEqualsFlux
        framework.vectorPotential framework.magneticCircuit
          framework.totalFlux ∧
    framework.branchWavefunctionsCalculated
      framework.magneticBeamState framework.upperPath framework.lowerPath
        framework.vectorPotential ∧
    framework.magneticClosedLoopPhaseValue
        framework.vectorPotential framework.magneticCircuit =
          framework.magneticRelativePhase ∧
    framework.PrintedShieldedFluxPhaseFormulaAt ∧
    (framework.PrintedShieldedFluxPhaseFormulaAt →
      framework.magneticRelativePhaseEqualsFluxCoupling
        framework.magneticRelativePhase framework.totalFlux) ∧
    framework.closedLoopMagneticPhaseGaugeInvariant
      framework.vectorPotential framework.magneticCircuit
        framework.magneticRelativePhase ∧
    (∀ potential,
      framework.electromagneticGaugeRelated
          framework.vectorPotential potential →
        framework.magneticClosedLoopPhaseValue
          potential framework.magneticCircuit =
            framework.magneticRelativePhase) ∧
    framework.localGaugeRemovalPossibleOnEachBranch
        framework.vectorPotential framework.upperPath ∧
    framework.localGaugeRemovalPossibleOnEachBranch
        framework.vectorPotential framework.lowerPath ∧
    framework.globalGaugeRemovalWouldBeMultivaluedUnlessFluxQuantized
      framework.vectorPotential framework.magneticCircuit framework.totalFlux

def MagneticObservationCalculation
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.MagneticInterferenceSetup →
    framework.magneticExperimentRecombinesPaths
        framework.magneticInterferenceExperiment framework.magneticBeamState
          framework.upperPath framework.lowerPath ∧
    framework.magneticInterferenceDependsOnPhase
      framework.magneticInterferenceExperiment framework.magneticRelativePhase

def MagneticInterpretationBridge
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.magneticRelativePhaseEqualsFluxCoupling
      framework.magneticRelativePhase framework.totalFlux →
    framework.magneticInterferenceDependsOnPhase
        framework.magneticInterferenceExperiment
          framework.magneticRelativePhase →
      framework.magneticInterferenceDependsOnFlux
        framework.magneticInterferenceExperiment framework.totalFlux

def MagneticInterferenceResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.vectorPotentialCirculationEqualsFlux
      framework.vectorPotential framework.magneticCircuit framework.totalFlux ∧
    framework.magneticRelativePhaseEqualsFluxCoupling
      framework.magneticRelativePhase framework.totalFlux ∧
    framework.closedLoopMagneticPhaseGaugeInvariant
      framework.vectorPotential framework.magneticCircuit
        framework.magneticRelativePhase ∧
    framework.magneticInterferenceDependsOnPhase
      framework.magneticInterferenceExperiment framework.magneticRelativePhase ∧
    framework.magneticInterferenceDependsOnFlux
      framework.magneticInterferenceExperiment framework.totalFlux

theorem shielded_flux_shifts_field_free_electron_interference
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge) :
    framework.MagneticInterferenceResult := by
  rcases calculation setup with
    ⟨circulation, _, _, formula, fluxPhaseFromFormula,
      gaugeInvariant, _, _, _, _⟩
  have fluxPhase := fluxPhaseFromFormula formula
  have phaseReadout := (observation setup).2
  exact
    ⟨circulation, fluxPhase, gaugeInvariant, phaseReadout,
      interpretation fluxPhase phaseReadout⟩

/-- The checked magnetic branch retains the printed closed-loop
e Phi / (hbar c) phase relation, rather than merely a flux-coupling label. -/
theorem magnetic_phase_calculation_retains_printed_shielded_flux_formula
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation) :
    framework.PrintedShieldedFluxPhaseFormulaAt :=
  (calculation setup).2.2.2.1

/-!
## Operational coherence adapter

Pages 486-487 start from one coherently split beam and derive a relative-phase
dependent interference pattern. The comparator below erases that relative
phase by definition. Thus the adapter formalizes the paper's interference
route as a witness against phase-erased mixture equivalence without claiming
that the paper prepared or measured such a mixture.
-/

def toMagneticCoherenceContext
    (framework : ElectromagneticPotentialFramework T) :
    CoherenceContext
      MagneticCoherenceDescription T.Path T.Experiment
        MagneticInterferenceOutcome Unit where
  predictions :=
    { predicts := fun description experiment outcome _ =>
        match description, outcome with
        | .coherentBeam, .fluxDependentPattern =>
            experiment = framework.magneticInterferenceExperiment ∧
              framework.magneticInterferenceDependsOnFlux
                experiment framework.totalFlux
        | .phaseErasedMixture, .referencePattern =>
            experiment = framework.magneticInterferenceExperiment
        | _, _ => False }
  coherentCombination := fun description firstPath secondPath =>
    description = .coherentBeam ∧
      firstPath = framework.upperPath ∧ secondPath = framework.lowerPath
  statisticalMixture := fun description firstPath secondPath =>
    description = .phaseErasedMixture ∧
      firstPath = framework.upperPath ∧ secondPath = framework.lowerPath

def magneticInterferenceSector
    (framework : ElectromagneticPotentialFramework T) :
    T.Experiment → Prop :=
  fun experiment => experiment = framework.magneticInterferenceExperiment

theorem magnetic_route_realizes_interference_witness_against_phase_erased_mixture
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge) :
    framework.toMagneticCoherenceContext.InterferenceWitnessAgainst
      .coherentBeam .phaseErasedMixture
        framework.upperPath framework.lowerPath ()
        framework.magneticInterferenceSector := by
  have result :=
    framework.shielded_flux_shifts_field_free_electron_interference
      setup calculation observation interpretation
  refine
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      framework.magneticInterferenceExperiment, .fluxDependentPattern,
        rfl, Or.inl ?_⟩
  constructor
  · exact ⟨rfl, result.2.2.2.2⟩
  · simp [toMagneticCoherenceContext]

theorem magnetic_interference_excludes_phase_erased_prediction_equivalence
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge) :
    ¬framework.toMagneticCoherenceContext.PredictionEquivalentIn
      .coherentBeam .phaseErasedMixture ()
        framework.magneticInterferenceSector :=
  interference_witness_excludes_prediction_equivalence
    framework.toMagneticCoherenceContext
      .coherentBeam .phaseErasedMixture
        framework.upperPath framework.lowerPath ()
        framework.magneticInterferenceSector
          (framework.magnetic_route_realizes_interference_witness_against_phase_erased_mixture
            setup calculation observation interpretation)

/-!
## Predicted controlled-dependence adapter

The paper predicts a flux-dependent interference outcome and explicitly says
that the direct test had not yet been performed. Accordingly,
`observedTogether` is false. The controlled-intervention relation is tied to
the practicable experiment, its within-exposure comparison, and its explicit
control of the transient induced electric field. The gauge-invariant
closed-loop phase is retained only as a calculational mediator. It is not
promoted to the uniquely selected physical cause because the paper leaves its
nonlocal-field and local-potential interpretations open.
-/

def toMagneticFluxInterventionContext
    (framework : ElectromagneticPotentialFramework T) :
    InterventionContext
      T.Flux MagneticInterferenceOutcome T.Experiment
        (MagneticFluxIntervention T) Unit where
  observedTogether := fun _ _ _ _ => False
  baselinePossible := fun outcome background _ =>
    outcome = .referencePattern ∧
      background = framework.practicableExperiment
  setsCause := fun intervention flux =>
    intervention.selectedFlux = flux
  interventionAvailableAt := fun intervention background _ =>
    intervention.selectedFlux = framework.totalFlux ∧
      background = framework.practicableExperiment ∧
        framework.coherentElectronSeparationTechnicallyAvailable
            framework.practicableExperiment ∧
          framework.localizedFluxSourceFitsBetweenBeams
              framework.practicableExperiment framework.solenoidInterior ∧
            framework.practicableExperimentImplementsMagneticInterference
              framework.practicableExperiment
                framework.magneticInterferenceExperiment
  relevantBackgroundPreservedAt := fun intervention background _ =>
    intervention.selectedFlux = framework.totalFlux ∧
      background = framework.practicableExperiment ∧
        framework.comparingFluxValuesWithinOneExposure
          framework.practicableExperiment
  alternativeOutcomeChannelsControlledAt :=
    fun intervention outcome background _ =>
      intervention.selectedFlux = framework.totalFlux ∧
        outcome = .fluxDependentPattern ∧
          background = framework.practicableExperiment ∧
            framework.inducedElectricFieldActsOnlyBriefly
                framework.practicableExperiment ∧
              framework.inducedFieldContributionCanBeNegligible
                framework.practicableExperiment
  underInterventionPossible := fun intervention outcome background _ =>
    intervention.selectedFlux = framework.totalFlux ∧
      outcome = .fluxDependentPattern ∧
        background = framework.practicableExperiment ∧
          framework.varyingFluxChangesBandSharpnessAndForm
            framework.practicableExperiment framework.totalFlux

def MagneticPhaseCalculationallyMediatesFluxInterference
    (framework : ElectromagneticPotentialFramework T)
    (phase : T.Phase) (flux : T.Flux)
    (outcome : MagneticInterferenceOutcome) : Prop :=
  phase = framework.magneticRelativePhase ∧
    flux = framework.totalFlux ∧
      outcome = .fluxDependentPattern ∧
        framework.vectorPotentialCirculationEqualsFlux
            framework.vectorPotential framework.magneticCircuit flux ∧
          framework.magneticRelativePhaseEqualsFluxCoupling phase flux ∧
            framework.closedLoopMagneticPhaseGaugeInvariant
                framework.vectorPotential framework.magneticCircuit phase ∧
              framework.magneticInterferenceDependsOnPhase
                framework.magneticInterferenceExperiment phase

theorem predicted_controlled_flux_dependence_does_not_assert_observed_association
    (framework : ElectromagneticPotentialFramework T) :
    ¬(framework.toMagneticFluxInterventionContext
      |>.ObservedAssociationAt
        framework.totalFlux .fluxDependentPattern ()) := by
  intro association
  obtain ⟨_background, observed⟩ := association
  exact observed

def ShieldingSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.barrierPerfectlyExcludesElectrons
    framework.shieldingBarrier framework.solenoidInterior

def ShieldingCalculation
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.ShieldingSetup →
    framework.barrierDoesNotChangeMagneticPhase
      framework.shieldingBarrier framework.magneticRelativePhase

def ShieldingResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.barrierPerfectlyExcludesElectrons
      framework.shieldingBarrier framework.solenoidInterior ∧
    framework.barrierDoesNotChangeMagneticPhase
      framework.shieldingBarrier framework.magneticRelativePhase

theorem perfect_field_exclusion_preserves_magnetic_phase
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.ShieldingSetup)
    (calculation : framework.ShieldingCalculation) :
    framework.ShieldingResult :=
  ⟨setup, calculation setup⟩

def GratingSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.periodicShieldedSolenoidArray
    framework.solenoidGrating framework.solenoidInterior
      framework.shieldingBarrier

def GratingCalculation
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.GratingSetup →
    framework.gratingElementsReceiveFluxDependentRelativePhases
        framework.solenoidGrating framework.totalFlux ∧
    framework.gratingDiffractionDirectionsShift
      framework.gratingExperiment framework.solenoidGrating ∧
    framework.diffractedBeamMomentumChanges framework.gratingExperiment

def GratingResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.gratingElementsReceiveFluxDependentRelativePhases
      framework.solenoidGrating framework.totalFlux ∧
    framework.gratingDiffractionDirectionsShift
      framework.gratingExperiment framework.solenoidGrating ∧
    framework.diffractedBeamMomentumChanges framework.gratingExperiment

theorem shielded_flux_grating_shifts_diffracted_momentum
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.GratingSetup)
    (calculation : framework.GratingCalculation) :
    framework.GratingResult :=
  calculation setup

def PracticalTestSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.coherentElectronSeparationTechnicallyAvailable
      framework.practicableExperiment ∧
    framework.localizedFluxSourceFitsBetweenBeams
      framework.practicableExperiment framework.solenoidInterior ∧
    framework.practicableExperimentImplementsMagneticInterference
        framework.practicableExperiment
          framework.magneticInterferenceExperiment ∧
      framework.comparingFluxValuesWithinOneExposure
        framework.practicableExperiment

def PracticalTestAssessment
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.PracticalTestSetup →
    framework.varyingFluxChangesBandSharpnessAndForm
        framework.practicableExperiment framework.totalFlux ∧
    framework.inducedElectricFieldActsOnlyBriefly
      framework.practicableExperiment ∧
    framework.inducedFieldContributionCanBeNegligible
      framework.practicableExperiment ∧
    framework.experimentWouldTestPrediction framework.practicableExperiment

def PracticalTestResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.practicableExperimentImplementsMagneticInterference
      framework.practicableExperiment
        framework.magneticInterferenceExperiment ∧
    framework.varyingFluxChangesBandSharpnessAndForm
        framework.practicableExperiment framework.totalFlux ∧
      framework.inducedElectricFieldActsOnlyBriefly
        framework.practicableExperiment ∧
      framework.inducedFieldContributionCanBeNegligible
        framework.practicableExperiment ∧
      framework.experimentWouldTestPrediction framework.practicableExperiment

theorem feasible_flux_variation_would_test_the_predicted_effect
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.PracticalTestSetup)
    (assessment : framework.PracticalTestAssessment) :
    framework.PracticalTestResult :=
  ⟨setup.2.2.1, assessment setup⟩

def PredictedControlledFluxDependenceResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.MagneticInterferenceResult ∧
    framework.PracticalTestResult ∧
      (framework.toMagneticFluxInterventionContext
        |>.InterventionallyInfluencesAt
          framework.totalFlux .fluxDependentPattern ())

theorem practical_flux_variation_realizes_predicted_controlled_dependence
    (framework : ElectromagneticPotentialFramework T)
    (magnetic : framework.MagneticInterferenceResult)
    (setup : framework.PracticalTestSetup)
    (assessment : framework.PracticalTestAssessment) :
    framework.PredictedControlledFluxDependenceResult := by
  have practical :=
    framework.feasible_flux_variation_would_test_the_predicted_effect
      setup assessment
  let intervention : MagneticFluxIntervention T :=
    { selectedFlux := framework.totalFlux }
  have influence :
      framework.toMagneticFluxInterventionContext
        |>.InterventionallyInfluencesAt
          framework.totalFlux .fluxDependentPattern () := by
    apply
      controlled_outcome_change_under_targeted_intervention_realizes_influence
        framework.toMagneticFluxInterventionContext
        framework.totalFlux .fluxDependentPattern ()
        framework.practicableExperiment intervention
    · rfl
    · exact ⟨rfl, rfl, setup.1, setup.2.1, setup.2.2.1⟩
    · exact ⟨rfl, rfl, setup.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, practical.2.2.1, practical.2.2.2.1⟩
    · apply Or.inr
      constructor
      · exact ⟨rfl, rfl, rfl, practical.2.1⟩
      · intro baseline
        cases baseline.1
  exact ⟨magnetic, practical, influence⟩

def ExactScatteringSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.magneticSupportRadiusTendsToZeroAtFixedFlux
    framework.solenoidInterior framework.totalFlux framework.fixedFluxRegime

def ExactScatteringCalculation
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.ExactScatteringSetup →
    framework.exteriorWaveEquationDerived
        framework.electronSystem framework.vectorPotential
          framework.fixedFluxRegime ∧
    framework.regularBesselExpansionConstructed
      framework.exactScatteringSolution framework.fixedFluxRegime ∧
    framework.probabilityInsideSupportTendsToZero
      framework.exactScatteringSolution framework.solenoidInterior
        framework.fixedFluxRegime ∧
    framework.zeroRadiusBarrierLeavesSolutionUnchanged
      framework.shieldingBarrier framework.exactScatteringSolution
        framework.fixedFluxRegime ∧
    framework.correctIncidentCurrentBoundaryConditionImposed
      framework.exactScatteringSolution ∧
    framework.incidentAndScatteredAsymptoticsDerived
      framework.exactScatteringSolution ∧
    framework.fluxPeriodicCrossSectionCalculated
      framework.exactScatteringSolution framework.exactCrossSection
        framework.totalFlux ∧
    framework.integerFluxParameterMakesCrossSectionVanish
      framework.exactCrossSection framework.totalFlux ∧
    framework.halfIntegerFluxParameterMaximizesCrossSection
      framework.exactCrossSection framework.totalFlux ∧
    framework.exactWavefunctionSingleValued
      framework.exactScatteringSolution ∧
    framework.exactSolutionConfirmsOppositeSidePhaseDifference
      framework.exactScatteringSolution framework.magneticRelativePhase ∧
    framework.diffractionNegligibleLimitRecoversTwoBeamPhase
      framework.exactScatteringSolution framework.magneticRelativePhase

def ExactScatteringResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.probabilityInsideSupportTendsToZero
      framework.exactScatteringSolution framework.solenoidInterior
        framework.fixedFluxRegime ∧
    framework.fluxPeriodicCrossSectionCalculated
      framework.exactScatteringSolution framework.exactCrossSection
        framework.totalFlux ∧
    framework.integerFluxParameterMakesCrossSectionVanish
      framework.exactCrossSection framework.totalFlux ∧
    framework.halfIntegerFluxParameterMaximizesCrossSection
      framework.exactCrossSection framework.totalFlux ∧
    framework.exactWavefunctionSingleValued
      framework.exactScatteringSolution ∧
    framework.exactSolutionConfirmsOppositeSidePhaseDifference
      framework.exactScatteringSolution framework.magneticRelativePhase ∧
    framework.diffractionNegligibleLimitRecoversTwoBeamPhase
      framework.exactScatteringSolution framework.magneticRelativePhase

theorem exact_fixed_flux_scattering_confirms_the_two_path_phase
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.ExactScatteringSetup)
    (calculation : framework.ExactScatteringCalculation) :
    framework.ExactScatteringResult := by
  rcases calculation setup with
    ⟨_, _, probability, _, _, _, crossSection, integerZero, halfMaximum,
      singleValued, sidePhase, twoBeamLimit⟩
  exact
    ⟨probability, crossSection, integerZero, halfMaximum, singleValued,
      sidePhase, twoBeamLimit⟩

def InterpretationSetup
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.MagneticInterferenceResult ∧
    framework.ExactScatteringResult ∧
    framework.gaugeInvariantQuantumTheory framework.electronSystem ∧
    framework.quantumCanonicalEquationUsesPotentials framework.electronSystem

def InterpretationAssessment
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.InterpretationSetup →
    framework.fieldFreeMultiplyConnectedPropertiesDependOnPotential
        framework.electronSystem framework.exteriorRegion
          framework.vectorPotential ∧
    framework.physicalEffectDependsOnlyOnGaugeInvariantCirculation
      framework.electronSystem framework.magneticCircuit ∧
    framework.remoteFieldCannotSupplyLocalInteractionExplanation
      framework.electronSystem framework.solenoidInterior ∧
    framework.nonlocalFieldInterpretationProposed
      framework.nonlocalFieldInterpretation ∧
    framework.localPotentialInterpretationProposed
      framework.localPotentialInterpretation ∧
    framework.interpretiveDirectionsDistinctAt
      framework.nonlocalFieldInterpretation
        framework.localPotentialInterpretation framework.fixedFluxRegime ∧
    ¬framework.paperSelectsUniqueInterpretation
      framework.nonlocalFieldInterpretation ∧
    ¬framework.paperSelectsUniqueInterpretation
      framework.localPotentialInterpretation ∧
    framework.indefiniteChargeGaugeObservableDeferred framework.electronSystem ∧
    framework.superconductivityConnectionDeferred framework.electronSystem

def InterpretationResult
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.fieldFreeMultiplyConnectedPropertiesDependOnPotential
      framework.electronSystem framework.exteriorRegion
        framework.vectorPotential ∧
    framework.physicalEffectDependsOnlyOnGaugeInvariantCirculation
      framework.electronSystem framework.magneticCircuit ∧
    framework.remoteFieldCannotSupplyLocalInteractionExplanation
      framework.electronSystem framework.solenoidInterior ∧
    framework.nonlocalFieldInterpretationProposed
      framework.nonlocalFieldInterpretation ∧
    framework.localPotentialInterpretationProposed
      framework.localPotentialInterpretation ∧
    framework.interpretiveDirectionsDistinctAt
      framework.nonlocalFieldInterpretation
        framework.localPotentialInterpretation framework.fixedFluxRegime ∧
    ¬framework.paperSelectsUniqueInterpretation
      framework.nonlocalFieldInterpretation ∧
    ¬framework.paperSelectsUniqueInterpretation
      framework.localPotentialInterpretation ∧
    framework.indefiniteChargeGaugeObservableDeferred framework.electronSystem ∧
    framework.superconductivityConnectionDeferred framework.electronSystem

theorem field_free_effect_leaves_two_interpretive_directions_open
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.InterpretationSetup)
    (assessment : framework.InterpretationAssessment) :
    framework.InterpretationResult :=
  assessment setup

theorem phase_calculation_and_controlled_dependence_leave_causal_interpretation_open
    (framework : ElectromagneticPotentialFramework T)
    (controlled : framework.PredictedControlledFluxDependenceResult)
    (interpretation : framework.InterpretationResult) :
    framework.MagneticPhaseCalculationallyMediatesFluxInterference
        framework.magneticRelativePhase framework.totalFlux
          .fluxDependentPattern ∧
      (framework.toMagneticFluxInterventionContext
        |>.InterventionallyInfluencesAt
          framework.totalFlux .fluxDependentPattern ()) ∧
      ¬framework.paperSelectsUniqueInterpretation
          framework.nonlocalFieldInterpretation ∧
      ¬framework.paperSelectsUniqueInterpretation
          framework.localPotentialInterpretation := by
  rcases controlled with ⟨magnetic, _practical, influence⟩
  rcases magnetic with
    ⟨circulation, fluxPhase, gaugeInvariant, phaseReadout, _fluxReadout⟩
  rcases interpretation with
    ⟨_potentialDependence, _circulationOnly, _remoteField,
      _nonlocalProposed, _localProposed, _distinct,
      nonlocalNotSelected, localNotSelected,
      _gaugeDeferred, _superconductivityDeferred⟩
  exact
    ⟨⟨rfl, rfl, rfl, circulation, fluxPhase,
        gaugeInvariant, phaseReadout⟩,
      influence, nonlocalNotSelected, localNotSelected⟩

def toInterpretiveAlternativeSelectionStatusContext
    (framework : ElectromagneticPotentialFramework T) :
    AlternativeSelectionStatusContext T.Interpretation T.Regime where
  proposedAt := fun interpretation _regime =>
    framework.nonlocalFieldInterpretationProposed interpretation ∨
      framework.localPotentialInterpretationProposed interpretation
  alternativesDistinctAt := framework.interpretiveDirectionsDistinctAt
  uniquelySelectedAt := fun interpretation _regime =>
    framework.paperSelectsUniqueInterpretation interpretation

/-!
Aharonov and Bohm, pp. 490-491, present a nonlocal field direction and a
local-potential direction as distinct alternatives, while leaving a unique
choice unresolved.  This theorem records only that selection status; it does
not claim that the alternatives are empirically or ontologically equivalent.
-/

theorem interpretation_result_realizes_open_alternative_pair
    (framework : ElectromagneticPotentialFramework T)
    (result : framework.InterpretationResult) :
    framework.toInterpretiveAlternativeSelectionStatusContext
      |>.OpenAlternativePairAt
        framework.nonlocalFieldInterpretation
          framework.localPotentialInterpretation framework.fixedFluxRegime := by
  rcases result with
    ⟨_potentialDependence, _circulation, _remoteField, nonlocalProposed,
      localProposed, distinct, nonlocalNotSelected, localNotSelected,
      _gaugeDeferred, _superconductivityDeferred⟩
  exact
    ⟨distinct, Or.inl nonlocalProposed, Or.inr localProposed,
      nonlocalNotSelected, localNotSelected⟩

def ScopedPaperConclusion
    (framework : ElectromagneticPotentialFramework T) : Prop :=
  framework.ScalarPotentialResult ∧
    framework.CovariantPhaseResult ∧
    framework.MagneticInterferenceResult ∧
    framework.ShieldingResult ∧
    framework.GratingResult ∧
    framework.PredictedControlledFluxDependenceResult ∧
    framework.ExactScatteringResult ∧
    framework.InterpretationResult

theorem paper_routes_yield_scoped_potential_conclusion
    (framework : ElectromagneticPotentialFramework T)
    (scalar : framework.ScalarPotentialResult)
    (covariant : framework.CovariantPhaseResult)
    (magnetic : framework.MagneticInterferenceResult)
    (shielding : framework.ShieldingResult)
    (grating : framework.GratingResult)
    (practical : framework.PredictedControlledFluxDependenceResult)
    (exactScattering : framework.ExactScatteringResult)
    (interpretation : framework.InterpretationResult) :
    framework.ScopedPaperConclusion :=
  ⟨scalar, covariant, magnetic, shielding, grating, practical,
    exactScattering, interpretation⟩

/--
Typed provenance for the original pp. 486-487 field-free interference route.
The token names the split coherent beam and closed-loop phase calculation,
not the later exact scattering solution or either interpretive proposal.
-/
inductive AharonovBohmFieldFreeInterferenceDerivation where
  | shieldedSolenoidSplitBeamClosedLoopPhase
deriving DecidableEq, Repr

/--
The raw source contract behind the Aharonov-Bohm realization of the shared
field-free interference route. It contains setup, calculation, observation,
interpretation, and explicit nonvacuity witnesses, but no paper result,
shared route, established endpoint, or structural explanation.
-/
def AharonovBohmFieldFreeInterferenceDerivationObtains
    (framework : ElectromagneticPotentialFramework T) :
    AharonovBohmFieldFreeInterferenceDerivation -> Prop
  | .shieldedSolenoidSplitBeamClosedLoopPhase =>
      framework.MagneticInterferenceSetup ∧
        framework.MagneticPhaseCalculation ∧
          framework.MagneticObservationCalculation ∧
            framework.MagneticInterpretationBridge ∧
              framework.upperPath ≠ framework.lowerPath ∧
                framework.electromagneticGaugeRelated
                  framework.vectorPotential framework.vectorPotential

def toFieldFreeMagneticInterferenceContext
    (framework : ElectromagneticPotentialFramework T) :
    FieldFreeMagneticInterferenceContext
      T.System T.State T.Region T.FieldSupport T.Path T.Circuit T.Potential
        T.Field T.Flux T.Phase T.Experiment where
  selectedSystem := framework.electronSystem
  selectedState := framework.magneticBeamState
  selectedAccessibleRegion := framework.exteriorRegion
  selectedFieldSupport := framework.solenoidInterior
  selectedFirstPath := framework.upperPath
  selectedSecondPath := framework.lowerPath
  selectedClosedCircuit := framework.magneticCircuit
  selectedVectorPotential := framework.vectorPotential
  selectedMagneticField := framework.magneticField
  selectedEnclosedFlux := framework.totalFlux
  selectedRelativePhase := framework.magneticRelativePhase
  selectedInterferenceExperiment := framework.magneticInterferenceExperiment
  chargedQuantumSystem := framework.chargedQuantumSystem
  stateBelongsToSystem := framework.stateBelongsToSystem
  coherentAlternativePaths := framework.coherentBeamSplitsAlong
  pathLiesInAccessibleRegion := framework.pathLiesInRegion
  fieldSupportExcludedFromRegion := framework.fieldSupportExcludedFromRegion
  magneticFieldSupportedWithin := framework.magneticFieldConfinedToSupport
  magneticFieldVanishesThroughout := framework.magneticFieldVanishesThroughout
  alternativesComposeClosedCircuit := framework.alternativesComposeCircuit
  circuitEnclosesFieldSupport := framework.circuitEnclosesFieldSupport
  vectorPotentialDefinedOnRegion :=
    framework.vectorPotentialDefinedOutsideSupport
  gaugeRelated := framework.electromagneticGaugeRelated
  closedLoopPhaseValue := framework.magneticClosedLoopPhaseValue
  circulationEqualsEnclosedFlux :=
    framework.vectorPotentialCirculationEqualsFlux
  phaseRepresentsFluxCoupling :=
    framework.magneticRelativePhaseEqualsFluxCoupling
  experimentRecombinesAlternatives :=
    framework.magneticExperimentRecombinesPaths
  interferencePatternDependsOnPhase :=
    framework.magneticInterferenceDependsOnPhase
  interferencePatternDependsOnEnclosedFlux :=
    framework.magneticInterferenceDependsOnFlux

def fieldFreeMagneticInterferenceModel
    (framework : ElectromagneticPotentialFramework T) :
    FieldFreeMagneticInterferenceModel
      T.System T.State T.Region T.FieldSupport T.Path T.Circuit T.Potential
        T.Field T.Flux T.Phase T.Experiment :=
  framework.toFieldFreeMagneticInterferenceContext.modelAt
    framework.electronSystem framework.magneticBeamState
      framework.exteriorRegion framework.solenoidInterior framework.upperPath
        framework.lowerPath framework.magneticCircuit framework.vectorPotential
          framework.magneticField framework.totalFlux
            framework.magneticRelativePhase
              framework.magneticInterferenceExperiment

theorem field_free_magnetic_interference_model_retains_paper_semantics
    (framework : ElectromagneticPotentialFramework T) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
        framework.fieldFreeMagneticInterferenceModel := by
  rfl

theorem magnetic_setup_realizes_shared_selected_field_free_setup
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.SelectedFieldFreeSetupAt
        framework.fieldFreeMagneticInterferenceModel :=
  framework.toFieldFreeMagneticInterferenceContext
    |>.selected_semantics_and_context_setup_establish_model_setup
      framework.field_free_magnetic_interference_model_retains_paper_semantics
      setup

theorem magnetic_inputs_make_shared_route_applicable
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.FieldFreeMagneticInterferenceRouteApplicableAt
        framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have sharedSetup :=
    framework.magnetic_setup_realizes_shared_selected_field_free_setup setup
  have sharedCirculation :
      shared.ClosedCirculationCalculationAt
        framework.fieldFreeMagneticInterferenceModel := by
    intro _data
    rcases calculation setup with
      ⟨circulation, _, phaseValue, formula, fluxCouplingFromFormula,
        _, gaugeInvariant, _, _, _⟩
    have fluxCoupling := fluxCouplingFromFormula formula
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      (⟨circulation, phaseValue, fluxCoupling, gaugeInvariant⟩)
  have sharedObservation :
      shared.InterferenceCalculationAt
        framework.fieldFreeMagneticInterferenceModel := by
    intro _data
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      observation setup
  have sharedBridge :
      shared.FluxInterpretationBridgeAt
        framework.fieldFreeMagneticInterferenceModel := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      interpretation
  exact
    shared.setup_calculations_and_bridge_make_route_applicable
      sharedSetup sharedCirculation sharedObservation sharedBridge

/--
The original split-beam source contract reconstructs the complete shared
technical route rather than storing that route as provenance.
-/
theorem
    aharonov_bohm_field_free_source_derivation_makes_shared_route_applicable
    (framework : ElectromagneticPotentialFramework T)
    (source :
      framework.AharonovBohmFieldFreeInterferenceDerivationObtains
        .shieldedSolenoidSplitBeamClosedLoopPhase) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.FieldFreeMagneticInterferenceRouteApplicableAt
        framework.fieldFreeMagneticInterferenceModel :=
  framework.magnetic_inputs_make_shared_route_applicable
    source.1 source.2.1 source.2.2.1 source.2.2.2.1

/--
Aharonov and Bohm's split-beam calculation realizes the source-sensitive
structural explanation while retaining its own typed provenance.
-/
theorem
    aharonov_bohm_split_beam_inputs_realize_source_structural_field_free_magnetic_interference_explanation
    (framework : ElectromagneticPotentialFramework T)
    (source :
      framework.AharonovBohmFieldFreeInterferenceDerivationObtains
        .shieldedSolenoidSplitBeamClosedLoopPhase) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt
        framework.fieldFreeMagneticInterferenceModel
        AharonovBohmFieldFreeInterferenceDerivation.shieldedSolenoidSplitBeamClosedLoopPhase
        framework.AharonovBohmFieldFreeInterferenceDerivationObtains := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have sharedDistinctPaths :
      framework.fieldFreeMagneticInterferenceModel.firstPath ≠
        framework.fieldFreeMagneticInterferenceModel.secondPath := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      source.2.2.2.2.1
  have sharedGaugeWitness :
      framework.fieldFreeMagneticInterferenceModel.gaugeRelated
        framework.fieldFreeMagneticInterferenceModel.vectorPotential
          framework.fieldFreeMagneticInterferenceModel.vectorPotential := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt,
      toFieldFreeMagneticInterferenceContext] using source.2.2.2.2.2
  exact
    shared
      |>.source_derivation_route_and_witnesses_realize_source_structural_field_free_magnetic_interference_explanation
        .shieldedSolenoidSplitBeamClosedLoopPhase
        framework.AharonovBohmFieldFreeInterferenceDerivationObtains
        source
        (framework
          |>.aharonov_bohm_field_free_source_derivation_makes_shared_route_applicable
            source)
        sharedDistinctPaths sharedGaugeWitness

theorem magnetic_route_realizes_shared_field_free_interference
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.EstablishedFieldFreeMagneticInterferenceAt
        framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  exact
    shared.applicable_route_establishes_field_free_magnetic_interference
      (framework.magnetic_inputs_make_shared_route_applicable
        setup calculation observation interpretation)

/--
Original Physical Review pp. 486-487: the shielded solenoid, split coherent
beam, closed-loop flux phase, recombination, and flux-dependent fringes
exhibit one direct shared field-free magnetic interference model. The selected
path-distinction and gauge witnesses are explicit obligations, not hidden
consequences of the coherent-path or universal gauge-invariance clauses.
-/
theorem magnetic_route_exhibits_nonvacuous_shared_field_free_interference
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge)
    (distinctPathWitness : framework.upperPath ≠ framework.lowerPath)
    (selectedGaugeWitness :
      framework.electromagneticGaugeRelated
        framework.vectorPotential framework.vectorPotential) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.NonvacuousFieldFreeMagneticInterferenceAt
        framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have sharedDistinctPathWitness :
      framework.fieldFreeMagneticInterferenceModel.firstPath ≠
        framework.fieldFreeMagneticInterferenceModel.secondPath := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      distinctPathWitness
  have sharedGaugeWitness :
      framework.fieldFreeMagneticInterferenceModel.gaugeRelated
        framework.fieldFreeMagneticInterferenceModel.vectorPotential
          framework.fieldFreeMagneticInterferenceModel.vectorPotential := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt,
      toFieldFreeMagneticInterferenceContext] using selectedGaugeWitness
  exact
    shared
      |>.established_interference_and_selected_gauge_witness_exhibit_nonvacuous_field_free_magnetic_interference
        (framework.magnetic_route_realizes_shared_field_free_interference
          setup calculation observation interpretation)
        sharedDistinctPathWitness sharedGaugeWitness

/-- The original shielded-solenoid argument preserves the selected gauge-phase law. -/
theorem magnetic_route_realizes_nonvacuous_gauge_phase_covariance
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge)
    (distinctPathWitness : framework.upperPath ≠ framework.lowerPath)
    (selectedGaugeWitness :
      framework.electromagneticGaugeRelated
        framework.vectorPotential framework.vectorPotential) :
    framework.fieldFreeMagneticInterferenceModel
      |>.toSelectedGaugePhaseCovarianceContext.NonvacuousLawCovariant
        framework.fieldFreeMagneticInterferenceModel.relativePhase :=
  framework.toFieldFreeMagneticInterferenceContext
    |>.nonvacuous_interference_realizes_selected_gauge_phase_covariance
      framework.fieldFreeMagneticInterferenceModel
        (framework
          |>.magnetic_route_exhibits_nonvacuous_shared_field_free_interference
            setup calculation observation interpretation distinctPathWitness
              selectedGaugeWitness)

/--
The original shielded-solenoid route makes the selected closed-loop flux
phase representative-independent and separately predicts a phase- and
flux-sensitive recombined interference pattern.
-/
theorem magnetic_route_realizes_representative_independent_interferometric_flux_phase
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge)
    (distinctPathWitness : framework.upperPath ≠ framework.lowerPath)
    (selectedGaugeWitness :
      framework.electromagneticGaugeRelated
        framework.vectorPotential framework.vectorPotential) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.RepresentativeIndependentInterferometricFluxPhaseAt
        framework.fieldFreeMagneticInterferenceModel :=
  framework.toFieldFreeMagneticInterferenceContext
    |>.nonvacuous_interference_realizes_representative_independent_interferometric_flux_phase
      framework.fieldFreeMagneticInterferenceModel
      (framework
        |>.magnetic_route_exhibits_nonvacuous_shared_field_free_interference
          setup calculation observation interpretation distinctPathWitness
            selectedGaugeWitness)

def toFieldFreeMagneticInterferenceInterpretation
    (framework : ElectromagneticPotentialFramework T) :
    FieldFreeMagneticInterferenceInterpretation
      PotentialTheory PotentialWorld
      T.System T.State T.Region T.FieldSupport T.Path T.Circuit T.Potential
        T.Field T.Flux T.Phase T.Experiment where
  theoryUsesInterferenceModel :=
    fun theory model =>
      theory = .localQuantumElectromagneticTheory ∧
        model = framework.fieldFreeMagneticInterferenceModel ∧
        framework.quantumCanonicalEquationUsesPotentials model.system ∧
        framework.gaugeInvariantQuantumTheory model.system
  interferenceModelRepresentsWorld :=
    fun model world =>
      world = .shieldedElectronInterferenceExperiment ∧
        model = framework.fieldFreeMagneticInterferenceModel
  theoryClaim :=
    fun theory model claim =>
      theory = .localQuantumElectromagneticTheory ∧
        model = framework.fieldFreeMagneticInterferenceModel ∧
        (framework.toFieldFreeMagneticInterferenceContext
          |>.ClaimHoldsAt model claim)
  physicalClaim :=
    fun world model claim =>
      world = .shieldedElectronInterferenceExperiment ∧
        model = framework.fieldFreeMagneticInterferenceModel ∧
        (framework.toFieldFreeMagneticInterferenceContext
          |>.ClaimHoldsAt model claim)

theorem field_free_interference_model_inputs_establish_theory_model_grounding
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (canonical :
      framework.quantumCanonicalEquationUsesPotentials
        framework.electronSystem)
    (gaugeInvariant :
      framework.gaugeInvariantQuantumTheory framework.electronSystem) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.TheoryModelGroundingAt
        framework.toFieldFreeMagneticInterferenceInterpretation
          .localQuantumElectromagneticTheory
          .shieldedElectronInterferenceExperiment
          framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  apply shared.theory_model_inputs_establish_grounding
    framework.toFieldFreeMagneticInterferenceInterpretation
  · exact
      framework.magnetic_setup_realizes_shared_selected_field_free_setup setup
  · exact ⟨rfl, rfl, canonical, gaugeInvariant⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem magnetic_route_establishes_grounded_shared_interference
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (calculation : framework.MagneticPhaseCalculation)
    (observation : framework.MagneticObservationCalculation)
    (interpretation : framework.MagneticInterpretationBridge)
    (canonical :
      framework.quantumCanonicalEquationUsesPotentials
        framework.electronSystem)
    (gaugeInvariant :
      framework.gaugeInvariantQuantumTheory framework.electronSystem) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.TheoryModelGroundedFieldFreeMagneticInterferenceAt
        framework.toFieldFreeMagneticInterferenceInterpretation
          .localQuantumElectromagneticTheory
          .shieldedElectronInterferenceExperiment
          framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have established :=
    framework.magnetic_route_realizes_shared_field_free_interference
      setup calculation observation interpretation
  exact
    shared.established_interference_and_grounding_establish_grounded_result
      framework.toFieldFreeMagneticInterferenceInterpretation
      .localQuantumElectromagneticTheory
      .shieldedElectronInterferenceExperiment
      established
      (framework.field_free_interference_model_inputs_establish_theory_model_grounding
        setup canonical gaugeInvariant)

theorem grounded_magnetic_interference_transfers_every_shared_claim
    (framework : ElectromagneticPotentialFramework T)
    (grounded :
      framework.toFieldFreeMagneticInterferenceContext
        |>.TheoryModelGroundedFieldFreeMagneticInterferenceAt
          framework.toFieldFreeMagneticInterferenceInterpretation
            .localQuantumElectromagneticTheory
            .shieldedElectronInterferenceExperiment
            framework.fieldFreeMagneticInterferenceModel) :
    ∀ claim : FieldFreeMagneticInterferenceClaim,
      (framework.toFieldFreeMagneticInterferenceContext.toTheoryModelContext
        framework.toFieldFreeMagneticInterferenceInterpretation
        |>.theoryEntails
          (fieldFreeMagneticInterferenceTheoryAt
            PotentialTheory.localQuantumElectromagneticTheory
              framework.fieldFreeMagneticInterferenceModel)
          claim ()) ∧
        (framework.toFieldFreeMagneticInterferenceContext.toTheoryModelContext
          framework.toFieldFreeMagneticInterferenceInterpretation
          |>.trueIn
            (fieldFreeMagneticInterferenceWorldAt
              PotentialWorld.shieldedElectronInterferenceExperiment
                framework.fieldFreeMagneticInterferenceModel)
            claim ()) :=
  framework.toFieldFreeMagneticInterferenceContext
    |>.grounded_interference_transfers_all_claims_to_theory_and_world
      framework.toFieldFreeMagneticInterferenceInterpretation grounded

namespace Countermodels

theorem field_free_paths_do_not_by_themselves_supply_a_phase
    (framework : ElectromagneticPotentialFramework T)
    (setup : framework.MagneticInterferenceSetup)
    (missing :
      ¬framework.magneticRelativePhaseEqualsFluxCoupling
        framework.magneticRelativePhase framework.totalFlux) :
    ¬framework.MagneticPhaseCalculation := by
  intro calculation
  rcases calculation setup with
    ⟨_, _, _, formula, fluxPhaseFromFormula, _, _, _, _, _⟩
  exact missing (fluxPhaseFromFormula formula)

structure ReducedPrintedScalarTwoTubePhaseModel where
  charge : ℝ
  hbar : ℝ
  integralOne : ℝ
  integralTwo : ℝ
  actionOne : ℝ
  actionTwo : ℝ
  relativePhase : ℝ

def hasNamedScalarPhaseCalculation
    (model : ReducedPrintedScalarTwoTubePhaseModel) : Prop :=
  0 < model.hbar ∧
    model.charge ≠ 0 ∧
      model.actionOne = model.charge * model.integralOne ∧
        model.actionTwo = model.charge * model.integralTwo

def realizesPrintedScalarTwoTubePhaseFormula
    (model : ReducedPrintedScalarTwoTubePhaseModel) : Prop :=
  0 < model.hbar ∧
    model.actionOne = model.charge * model.integralOne ∧
      model.actionTwo = model.charge * model.integralTwo ∧
        model.relativePhase =
          (model.actionOne - model.actionTwo) / model.hbar

def wrongPrintedScalarTwoTubePhaseModel :
    ReducedPrintedScalarTwoTubePhaseModel :=
  {
    charge := 1
    hbar := 1
    integralOne := 0
    integralTwo := 0
    actionOne := 0
    actionTwo := 0
    relativePhase := 1
  }

/--
A named scalar-phase calculation can get both packet actions right while
assigning the wrong relative phase; the label does not supply the printed
two-tube formula.
-/
theorem
    named_scalar_phase_calculation_does_not_supply_printed_two_tube_formula :
    hasNamedScalarPhaseCalculation wrongPrintedScalarTwoTubePhaseModel ∧
      ¬realizesPrintedScalarTwoTubePhaseFormula
        wrongPrintedScalarTwoTubePhaseModel := by
  norm_num [hasNamedScalarPhaseCalculation,
    realizesPrintedScalarTwoTubePhaseFormula,
    wrongPrintedScalarTwoTubePhaseModel]

structure ReducedPrintedShieldedFluxPhaseModel where
  charge : ℝ
  hbar : ℝ
  lightSpeed : ℝ
  circulation : ℝ
  flux : ℝ
  phase : ℝ

def hasNamedMagneticPhaseCalculation
    (model : ReducedPrintedShieldedFluxPhaseModel) : Prop :=
  0 < model.hbar ∧
    0 < model.lightSpeed ∧
      model.charge ≠ 0 ∧
        model.flux ≠ 0 ∧
          model.circulation = model.flux

def realizesPrintedShieldedFluxPhaseFormula
    (model : ReducedPrintedShieldedFluxPhaseModel) : Prop :=
  0 < model.hbar ∧
    0 < model.lightSpeed ∧
      model.circulation = model.flux ∧
        model.phase =
          model.charge * model.circulation /
            (model.hbar * model.lightSpeed) ∧
          model.phase =
            model.charge * model.flux /
              (model.hbar * model.lightSpeed)

def wrongPrintedShieldedFluxPhaseModel :
    ReducedPrintedShieldedFluxPhaseModel :=
  {
    charge := 1
    hbar := 1
    lightSpeed := 1
    circulation := 2
    flux := 2
    phase := 0
  }

theorem named_magnetic_phase_calculation_does_not_supply_printed_flux_formula :
    hasNamedMagneticPhaseCalculation
        wrongPrintedShieldedFluxPhaseModel ∧
      ¬realizesPrintedShieldedFluxPhaseFormula
        wrongPrintedShieldedFluxPhaseModel := by
  norm_num [hasNamedMagneticPhaseCalculation,
    realizesPrintedShieldedFluxPhaseFormula,
    wrongPrintedShieldedFluxPhaseModel]

theorem gauge_related_potentials_are_not_distinct_physical_predictions
    (framework : ElectromagneticPotentialFramework T)
    {left right : T.Potential}
    (related : framework.electromagneticGaugeRelated left right)
    (same :
      framework.gaugeRelatedPotentialsGiveSamePhysicalQuantities left right) :
    framework.electromagneticGaugeRelated left right ∧
      framework.gaugeRelatedPotentialsGiveSamePhysicalQuantities left right :=
  ⟨related, same⟩

theorem approximate_two_beam_phase_does_not_supply_exact_scattering
    (framework : ElectromagneticPotentialFramework T)
    (missing :
      ¬framework.fluxPeriodicCrossSectionCalculated
        framework.exactScatteringSolution framework.exactCrossSection
          framework.totalFlux) :
    ¬framework.ExactScatteringResult := by
  intro exactResult
  exact missing exactResult.2.1

end Countermodels

end ElectromagneticPotentialFramework

end PhysicsLogic.Papers.AharonovBohm1959
