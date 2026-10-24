import PhysicsLogic.Framework.ValidatedNumericalNearReturn
import PhysicsLogic.Framework.ValidatedNumericalPrediction
import PhysicsLogic.Framework.SolitaryTravelingWave
import PhysicsLogic.Paradigm.ComputationalEvidence
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Zabusky and Kruskal 1965

This module parses the original Physical Review Letters article on numerical
Korteweg-de Vries evolution, interacting solitary pulses, and recurrence of
initial states. The isolated solitary-wave calculation, finite-difference
validation, pulse identification, interaction observations, phase-focusing
recurrence account, and thermalization expectation remain distinct.

The paper does not contain the later inverse-scattering solution. Numerical
observations and phenomenological interpretations therefore enter as explicit
proposition-valued hypotheses with their exact outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ZabuskyKruskal1965

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ComputationalEvidence
open PhysicsLogic.Paradigm.EntropyAndIrreversibility

universe u

inductive MediumKind where
  | shallowWater
  | collisionlessPlasma
  | anharmonicCrystal
deriving DecidableEq, Repr

structure ZKTypes where
  Description : Type u
  System : Type u
  Equation : Type u
  Frame : Type u
  Background : Type u
  Amplitude : Type u
  Width : Type u
  Speed : Type u
  Regime : Type u
  Run : Type u
  State : Type u
  Time : Type u
  Soliton : Type u

inductive ZKValidatedNumericalTheory where
  | finiteDifferenceKdVEvolution

inductive ZKValidatedNumericalWorld where
  | selectedPeriodicKdVSystem

inductive ZKSolitaryWaveTheory where
  | isolatedKdVWave
deriving DecidableEq, Repr

inductive ZKSolitaryWaveWorld where
  | idealizedNonlinearDispersiveMedium
deriving DecidableEq, Repr

/-- The 1965 stationary-substitution and isolated-pulse source derivation. -/
inductive ZabuskyKruskalSolitaryWaveDerivation where
  | stationarySubstitutionAndIsolatedPulseCalculation

/-- The 1965 validated near-return source derivation. -/
inductive ZabuskyKruskalValidatedNearReturnDerivation where
  | periodicKdVValidationSolitonFocusingAndWaveformReconstruction

/-- The source-specific join from checked KdV prediction to waveform return. -/
inductive ZabuskyKruskalPredictionNearReturnHandoffDerivation where
  | periodicKdVApproximateEnergyEightSolitonFocusingAndImperfectReturn

/-- The real sech-squared profile used in the isolated pulse formula. -/
noncomputable def realSechSquaredValueAt (value : Real) : Real :=
  (Real.cosh value)⁻¹ ^ 2

structure KdVFramework (T : ZKTypes) where
  selectedDescription : T.Description
  selectedSystem : T.System
  selectedEquation : T.Equation
  selectedStationaryEquation : T.Equation
  selectedMovingFrame : T.Frame
  selectedBackground : T.Background
  selectedRegime : T.Regime
  selectedIsolatedPulse : T.Soliton
  selectedIsolatedAmplitude : T.Amplitude
  selectedIsolatedWidth : T.Width
  selectedIsolatedSpeed : T.Speed
  isolatedPulseProfileValueAt : T.Soliton → Real → Real
  evolutionFieldValueAt : T.Run → Real → Real → Real
  backgroundValueAt : T.Background → Real
  amplitudeContrastValueAt : T.Amplitude → Real
  widthValueAt : T.Width → Real
  speedValueAt : T.Speed → Real
  pulseCenterValueAt : T.Soliton → Real
  selectedRun : T.Run
  selectedMedium : MediumKind
  initialTime : T.Time
  formationTime : T.Time
  recurrenceTime : T.Time
  secondRecurrenceTime : T.Time

  stateAt : T.Run → T.Time → T.State
  evolves : T.Time → T.State → T.State → Prop
  positiveTime : T.Time → Prop
  profileNear : T.State → T.State → Prop
  secondProfileLessNearThanFirst : T.Run → Prop

  kdvEquationSelected : T.System → Prop
  oneDimensionalPeriodicDomain : T.System → Prop
  periodNormalizedToTwo : T.System → Prop
  smallFiniteAmplitudeRegime : T.System → Prop
  longTimeAsymptoticDescription :
    T.System → MediumKind → Prop

  descriptionValidAt : T.Description → T.Regime → Prop
  equationDescribesSystemAt :
    T.Equation → T.System → T.Regime → Prop
  nonlinearDispersiveEquationAt :
    T.Equation → T.System → T.Regime → Prop
  stationaryMovingFrameSelectedAt :
    T.Frame → T.Equation → T.System → T.Regime → Prop
  stationaryEquationReducedAt :
    T.Equation → T.Equation → T.Frame → T.System → T.Regime → Prop
  isolatedPulseApproachesBackgroundAt :
    T.Soliton → T.Background → T.Frame → T.System → T.Regime → Prop
  isolatedPulseProfileCalculatedAt :
    T.Soliton → T.Amplitude → T.Width → T.Equation → T.Equation →
      T.Frame → T.Background → T.System → T.Regime → Prop
  isolatedPulseHasNonzeroBackgroundContrastAt :
    T.Soliton → T.Amplitude → T.Background → T.Frame →
      T.System → T.Regime → Prop
  amplitudeWidthRelationCalculatedAt :
    T.Amplitude → T.Width → T.Soliton → T.Equation → T.Equation →
      T.Frame → T.Background → T.System → T.Regime → Prop
  amplitudeSpeedRelationCalculatedAt :
    T.Amplitude → T.Speed → T.Soliton → T.Equation → T.Equation →
      T.Frame → T.Background → T.System → T.Regime → Prop
  shapePreservingSolitaryWaveAt :
    T.Soliton → T.Speed → T.Equation → T.Frame → T.Background →
      T.System → T.Regime → Prop

  cosineInitialProfile : T.Run → Prop
  dispersionParameter : T.Run → Real
  rectangularFiniteDifferenceSchemeUsed : T.Run → Prop
  stableNumericalRun : T.Run → Prop
  momentumExactlyConserved : T.Run → Prop
  energyConservedToFiveSignificantFigures : T.Run → Prop
  reliableForWaveProfilesAndTrajectories : T.Run → Prop

  nonlinearSteepeningObserved : T.Run → Prop
  dispersiveOscillationsPreventDiscontinuity : T.Run → Prop
  separatedPulseTrainForms : T.Run → Prop
  observedCalculatedWidthsAgreeForFirstSeven : T.Run → Prop
  observedCalculatedVelocitiesAgreeForFirstSeven : T.Run → Prop
  trainMember : T.Run → T.Soliton → Prop
  identifiedAsSoliton : T.Run → T.Soliton → Prop

  identityPreservedOutsideOverlap : T.Run → T.Soliton → Prop
  overlapIsNonlinearRatherThanLinearSuperposition : T.Run → Prop
  comparablePulsesSeemToExchangeAmplitude : T.Run → Prop
  closeInteractionMechanismResolved : T.Run → Prop

  trajectoriesSupportCommonFocus : T.Run → T.Time → Prop
  solitonsArriveAlmostInPhase : T.Run → T.Time → Prop
  solitonFocusingExplainsNearReconstruction : T.Run → Prop
  exactFullStateRecurrenceEstablished : T.Run → Prop
  exactInteractingMultisolitonSolutionEstablished : T.Run → Prop

  thermalizationExpectedOnlyAfterExtremelyLongTimesOrNever :
    T.Run → Prop
  asymptoticThermalizationExcluded : T.Run → Prop
  fullNumericalDetailsPublishedInPaper : T.Run → Prop

namespace KdVFramework

variable {T : ZKTypes}

/-- The time derivative in the original normalized KdV equation (1). -/
noncomputable def evolutionTimeDerivativeValueAt
    (framework : KdVFramework T) (position time : Real) : Real :=
  deriv
    (fun time' =>
      framework.evolutionFieldValueAt framework.selectedRun position time')
    time

/-- The spatial derivative multiplying the nonlinear field value in (1). -/
noncomputable def evolutionSpatialDerivativeValueAt
    (framework : KdVFramework T) (position time : Real) : Real :=
  deriv
    (fun position' =>
      framework.evolutionFieldValueAt framework.selectedRun position' time)
    position

/-- The second spatial derivative needed to define the dispersive term. -/
noncomputable def evolutionSecondSpatialDerivativeValueAt
    (framework : KdVFramework T) (position time : Real) : Real :=
  deriv
    (fun position' =>
      framework.evolutionSpatialDerivativeValueAt position' time)
    position

/-- The third spatial derivative appearing in the original equation (1). -/
noncomputable def evolutionThirdSpatialDerivativeValueAt
    (framework : KdVFramework T) (position time : Real) : Real :=
  deriv
    (fun position' =>
      framework.evolutionSecondSpatialDerivativeValueAt position' time)
    position

/-- Actual time and spatial regularity prevents totalized derivatives from
silently turning an irregular named field into a KdV solution. -/
def KdVEvolutionRegularityAt (framework : KdVFramework T) : Prop :=
  ∀ position time,
    DifferentiableAt Real
        (fun time' =>
          framework.evolutionFieldValueAt framework.selectedRun position time')
        time ∧
      DifferentiableAt Real
          (fun position' =>
            framework.evolutionFieldValueAt framework.selectedRun position' time)
          position ∧
        DifferentiableAt Real
            (fun position' =>
              framework.evolutionSpatialDerivativeValueAt position' time)
            position ∧
          DifferentiableAt Real
              (fun position' =>
                framework.evolutionSecondSpatialDerivativeValueAt
                  position' time)
              position

/-- Physical Review Letters p. 240, equation (1), with its printed nonlinear
coefficient and squared positive dispersion parameter retained exactly. -/
def EquationOneKdVEvolutionFormulaAt
    (framework : KdVFramework T) : Prop :=
  0 < framework.dispersionParameter framework.selectedRun ∧
    framework.KdVEvolutionRegularityAt ∧
      ∀ position time,
        framework.evolutionTimeDerivativeValueAt position time +
            framework.evolutionFieldValueAt
                framework.selectedRun position time *
              framework.evolutionSpatialDerivativeValueAt position time +
            framework.dispersionParameter framework.selectedRun ^ 2 *
              framework.evolutionThirdSpatialDerivativeValueAt position time =
          0

/-- Physical Review Letters p. 241, equation (5), together with the period-two
spatial evolution selected in the original numerical experiment. -/
def EquationFivePeriodicCosineInitialConditionAt
    (framework : KdVFramework T) : Prop :=
  (∀ position time,
      framework.evolutionFieldValueAt
          framework.selectedRun (position + 2) time =
        framework.evolutionFieldValueAt
          framework.selectedRun position time) ∧
    ∀ position,
      framework.evolutionFieldValueAt framework.selectedRun position 0 =
        Real.cos (Real.pi * position)

def toEvolutionReturnContext
    (framework : KdVFramework T) :
    EvolutionReturnContext T.State T.Time where
  evolves := framework.evolves
  positiveTime := framework.positiveTime

def PhysicalKdVSetup
    (framework : KdVFramework T) : Prop :=
  framework.kdvEquationSelected framework.selectedSystem ∧
    framework.oneDimensionalPeriodicDomain framework.selectedSystem ∧
      framework.periodNormalizedToTwo framework.selectedSystem ∧
        framework.smallFiniteAmplitudeRegime framework.selectedSystem ∧
          framework.longTimeAsymptoticDescription
            framework.selectedSystem framework.selectedMedium ∧
              framework.EquationOneKdVEvolutionFormulaAt

/-- The selected physical setup retains the source's actual nonlinear and
dispersive differential equation rather than only its conventional name. -/
theorem physical_kdv_setup_retains_printed_equation_one
    (framework : KdVFramework T)
    (setup : framework.PhysicalKdVSetup) :
    framework.EquationOneKdVEvolutionFormulaAt :=
  setup.2.2.2.2.2

def IsolatedSolitonSetup
    (framework : KdVFramework T) : Prop :=
  framework.PhysicalKdVSetup ∧
    framework.descriptionValidAt
        framework.selectedDescription framework.selectedRegime ∧
      framework.equationDescribesSystemAt
          framework.selectedEquation framework.selectedSystem
            framework.selectedRegime ∧
        framework.nonlinearDispersiveEquationAt
            framework.selectedEquation framework.selectedSystem
              framework.selectedRegime ∧
          framework.stationaryMovingFrameSelectedAt
              framework.selectedMovingFrame framework.selectedEquation
                framework.selectedSystem framework.selectedRegime ∧
            framework.isolatedPulseApproachesBackgroundAt
              framework.selectedIsolatedPulse framework.selectedBackground
                framework.selectedMovingFrame framework.selectedSystem
                  framework.selectedRegime

/--
Journal p. 240, equation (2): in the selected moving coordinate, the isolated
pulse is the background plus its contrast times a sech-squared profile.
-/
def EquationTwoIsolatedPulseProfileValueAt
    (framework : KdVFramework T) : Prop :=
  ∀ movingCoordinate : Real,
    framework.isolatedPulseProfileValueAt
        framework.selectedIsolatedPulse movingCoordinate =
      framework.backgroundValueAt framework.selectedBackground +
        framework.amplitudeContrastValueAt
            framework.selectedIsolatedAmplitude *
          realSechSquaredValueAt
            ((movingCoordinate -
                framework.pulseCenterValueAt
                  framework.selectedIsolatedPulse) /
              framework.widthValueAt framework.selectedIsolatedWidth)

/--
Journal p. 240, equation (3): the pulse width is delta times the inverse
square root of the selected contrast divided by twelve.
-/
def EquationThreeAmplitudeWidthValueAt
    (framework : KdVFramework T) : Prop :=
  framework.widthValueAt framework.selectedIsolatedWidth =
    framework.dispersionParameter framework.selectedRun *
      (Real.sqrt
        (framework.amplitudeContrastValueAt
            framework.selectedIsolatedAmplitude / 12))⁻¹

/--
Journal p. 240, equation (4): the pulse speed is the background plus one
third of the selected pulse contrast.
-/
def EquationFourAmplitudeSpeedValueAt
    (framework : KdVFramework T) : Prop :=
  framework.speedValueAt framework.selectedIsolatedSpeed =
    framework.backgroundValueAt framework.selectedBackground +
      framework.amplitudeContrastValueAt
          framework.selectedIsolatedAmplitude / 3

/--
The isolated-pulse calculation retains the paper's profile, width, and speed
values rather than collapsing them to named relations.
-/
def EquationTwoThroughFourIsolatedPulseFormulaBundleAt
    (framework : KdVFramework T) : Prop :=
  framework.EquationTwoIsolatedPulseProfileValueAt ∧
    framework.EquationThreeAmplitudeWidthValueAt ∧
      framework.EquationFourAmplitudeSpeedValueAt

def IsolatedSolitonCalculation
    (framework : KdVFramework T) : Prop :=
  framework.IsolatedSolitonSetup →
    framework.stationaryEquationReducedAt
        framework.selectedStationaryEquation framework.selectedEquation
          framework.selectedMovingFrame framework.selectedSystem
            framework.selectedRegime ∧
      framework.isolatedPulseProfileCalculatedAt
          framework.selectedIsolatedPulse framework.selectedIsolatedAmplitude
            framework.selectedIsolatedWidth framework.selectedEquation
              framework.selectedStationaryEquation
                framework.selectedMovingFrame framework.selectedBackground
                  framework.selectedSystem framework.selectedRegime ∧
        framework.isolatedPulseHasNonzeroBackgroundContrastAt
            framework.selectedIsolatedPulse
              framework.selectedIsolatedAmplitude framework.selectedBackground
                framework.selectedMovingFrame framework.selectedSystem
                  framework.selectedRegime ∧
          framework.amplitudeWidthRelationCalculatedAt
            framework.selectedIsolatedAmplitude
              framework.selectedIsolatedWidth
                framework.selectedIsolatedPulse framework.selectedEquation
                  framework.selectedStationaryEquation
                    framework.selectedMovingFrame framework.selectedBackground
                      framework.selectedSystem framework.selectedRegime ∧
          framework.amplitudeSpeedRelationCalculatedAt
            framework.selectedIsolatedAmplitude
              framework.selectedIsolatedSpeed
                framework.selectedIsolatedPulse framework.selectedEquation
                  framework.selectedStationaryEquation
                    framework.selectedMovingFrame framework.selectedBackground
                      framework.selectedSystem framework.selectedRegime ∧
            framework.EquationTwoThroughFourIsolatedPulseFormulaBundleAt

def IsolatedSolitonInterpretationBridge
    (framework : KdVFramework T) : Prop :=
  framework.IsolatedSolitonSetup →
    framework.stationaryEquationReducedAt
        framework.selectedStationaryEquation framework.selectedEquation
          framework.selectedMovingFrame framework.selectedSystem
            framework.selectedRegime →
      framework.isolatedPulseProfileCalculatedAt
          framework.selectedIsolatedPulse framework.selectedIsolatedAmplitude
            framework.selectedIsolatedWidth framework.selectedEquation
              framework.selectedStationaryEquation
                framework.selectedMovingFrame framework.selectedBackground
                  framework.selectedSystem framework.selectedRegime →
        framework.isolatedPulseHasNonzeroBackgroundContrastAt
            framework.selectedIsolatedPulse
              framework.selectedIsolatedAmplitude framework.selectedBackground
                framework.selectedMovingFrame framework.selectedSystem
                  framework.selectedRegime →
          framework.amplitudeWidthRelationCalculatedAt
            framework.selectedIsolatedAmplitude
              framework.selectedIsolatedWidth
                framework.selectedIsolatedPulse framework.selectedEquation
                  framework.selectedStationaryEquation
                    framework.selectedMovingFrame framework.selectedBackground
                      framework.selectedSystem framework.selectedRegime →
          framework.amplitudeSpeedRelationCalculatedAt
              framework.selectedIsolatedAmplitude
                framework.selectedIsolatedSpeed
                  framework.selectedIsolatedPulse framework.selectedEquation
                    framework.selectedStationaryEquation
                      framework.selectedMovingFrame
                        framework.selectedBackground framework.selectedSystem
                          framework.selectedRegime →
            framework.shapePreservingSolitaryWaveAt
              framework.selectedIsolatedPulse framework.selectedIsolatedSpeed
                framework.selectedEquation framework.selectedMovingFrame
                  framework.selectedBackground framework.selectedSystem
                    framework.selectedRegime

def IsolatedSolitonResult
    (framework : KdVFramework T) : Prop :=
  framework.IsolatedSolitonSetup ∧
    framework.stationaryEquationReducedAt
        framework.selectedStationaryEquation framework.selectedEquation
          framework.selectedMovingFrame framework.selectedSystem
            framework.selectedRegime ∧
      framework.isolatedPulseProfileCalculatedAt
          framework.selectedIsolatedPulse framework.selectedIsolatedAmplitude
            framework.selectedIsolatedWidth framework.selectedEquation
              framework.selectedStationaryEquation
                framework.selectedMovingFrame framework.selectedBackground
                  framework.selectedSystem framework.selectedRegime ∧
        framework.isolatedPulseHasNonzeroBackgroundContrastAt
            framework.selectedIsolatedPulse
              framework.selectedIsolatedAmplitude framework.selectedBackground
                framework.selectedMovingFrame framework.selectedSystem
                  framework.selectedRegime ∧
          framework.amplitudeWidthRelationCalculatedAt
            framework.selectedIsolatedAmplitude
              framework.selectedIsolatedWidth
                framework.selectedIsolatedPulse framework.selectedEquation
                  framework.selectedStationaryEquation
                    framework.selectedMovingFrame framework.selectedBackground
                      framework.selectedSystem framework.selectedRegime ∧
          framework.amplitudeSpeedRelationCalculatedAt
              framework.selectedIsolatedAmplitude
                framework.selectedIsolatedSpeed
                  framework.selectedIsolatedPulse framework.selectedEquation
                    framework.selectedStationaryEquation
                      framework.selectedMovingFrame
                        framework.selectedBackground framework.selectedSystem
                          framework.selectedRegime ∧
            framework.EquationTwoThroughFourIsolatedPulseFormulaBundleAt ∧
              framework.shapePreservingSolitaryWaveAt
                framework.selectedIsolatedPulse framework.selectedIsolatedSpeed
                  framework.selectedEquation framework.selectedMovingFrame
                    framework.selectedBackground framework.selectedSystem
                      framework.selectedRegime

theorem stationary_reduction_and_profile_calculations_fix_width_and_speed
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge)
    (formulas :
      framework.EquationTwoThroughFourIsolatedPulseFormulaBundleAt) :
    framework.IsolatedSolitonResult := by
  have outputs := calculation setup
  exact
    ⟨setup, outputs.1, outputs.2.1, outputs.2.2.1,
      outputs.2.2.2.1, outputs.2.2.2.2.1, formulas,
      interpretation setup outputs.1 outputs.2.1 outputs.2.2.1
        outputs.2.2.2.1 outputs.2.2.2.2.1⟩

/--
The stationary isolated-pulse calculation retains the literal p. 240
equations (2)-(4) before the shape-preserving interpretation is applied.
-/
theorem isolated_soliton_calculation_retains_equations_two_through_four
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation) :
    framework.EquationTwoThroughFourIsolatedPulseFormulaBundleAt :=
  (calculation setup).2.2.2.2.2

def toSolitaryTravelingWaveContext
    (framework : KdVFramework T) :
    SolitaryTravelingWaveContext
      T.Description T.System T.Equation T.Soliton T.Frame
        T.Background T.Amplitude T.Width T.Speed T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedEquation := framework.selectedEquation
  selectedReducedEquation := framework.selectedStationaryEquation
  selectedPulse := framework.selectedIsolatedPulse
  selectedFrame := framework.selectedMovingFrame
  selectedBackground := framework.selectedBackground
  selectedAmplitude := framework.selectedIsolatedAmplitude
  selectedWidth := framework.selectedIsolatedWidth
  selectedSpeed := framework.selectedIsolatedSpeed
  selectedRegime := framework.selectedRegime
  descriptionValidAt := framework.descriptionValidAt
  equationDescribesSystemAt := framework.equationDescribesSystemAt
  nonlinearDispersiveEquationAt :=
    framework.nonlinearDispersiveEquationAt
  stationaryMovingFrameSelectedAt :=
    framework.stationaryMovingFrameSelectedAt
  pulseApproachesBackgroundAt :=
    framework.isolatedPulseApproachesBackgroundAt
  pulseHasNonzeroBackgroundContrastAt :=
    framework.isolatedPulseHasNonzeroBackgroundContrastAt
  stationaryEquationReducedAt :=
    framework.stationaryEquationReducedAt
  localizedPulseProfileObtainedAt :=
    framework.isolatedPulseProfileCalculatedAt
  amplitudeWidthRelationObtainedAt :=
    framework.amplitudeWidthRelationCalculatedAt
  amplitudeSpeedRelationObtainedAt :=
    framework.amplitudeSpeedRelationCalculatedAt
  shapePreservingSolitaryWaveAt :=
    framework.shapePreservingSolitaryWaveAt

def selectedSolitaryWaveModel
    (framework : KdVFramework T) :
    SolitaryTravelingWaveModel
      T.Description T.System T.Equation T.Soliton T.Frame
        T.Background T.Amplitude T.Width T.Speed T.Regime :=
  framework.toSolitaryTravelingWaveContext.modelAt

theorem solitary_wave_model_retains_paper_semantics
    (framework : KdVFramework T) :
    framework.toSolitaryTravelingWaveContext
      |>.SelectedSolitaryTravelingWaveSemanticsAt
        framework.selectedSolitaryWaveModel :=
  rfl

def toSolitaryTravelingWaveInterpretation
    (framework : KdVFramework T) :
    SolitaryTravelingWaveInterpretation
      ZKSolitaryWaveTheory ZKSolitaryWaveWorld
      T.Description T.System T.Equation T.Soliton T.Frame
        T.Background T.Amplitude T.Width T.Speed T.Regime where
  theoryUsesSolitaryWaveModel := fun theory model =>
    theory = .isolatedKdVWave ∧
      model = framework.selectedSolitaryWaveModel ∧
        framework.IsolatedSolitonSetup
  solitaryWaveModelRepresentsWorld := fun model world =>
    model = framework.selectedSolitaryWaveModel ∧
      world = .idealizedNonlinearDispersiveMedium ∧
        framework.IsolatedSolitonSetup
  theoryClaim := fun _ model claim =>
    framework.toSolitaryTravelingWaveContext.SharedClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    framework.toSolitaryTravelingWaveContext.SharedClaimHoldsAt
      model claim

/-!
The source relation retains the selected isolated-pulse setup, stationary
substitution/profile calculation, and shape-preserving interpretation bridge.
It contains no completed isolated-pulse or shared solitary-wave result.
-/
def zabuskyKruskalSolitaryWaveDerivationObtains
    (framework : KdVFramework T) :
    ZabuskyKruskalSolitaryWaveDerivation -> Prop
  | .stationarySubstitutionAndIsolatedPulseCalculation =>
      framework.IsolatedSolitonSetup ∧
        framework.IsolatedSolitonCalculation ∧
          framework.IsolatedSolitonInterpretationBridge

theorem isolated_pulse_realizes_shared_solitary_traveling_wave
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.toSolitaryTravelingWaveContext
      |>.EstablishedSolitaryTravelingWaveAt
        framework.selectedSolitaryWaveModel := by
  have outputs := calculation setup
  exact
    ⟨framework.solitary_wave_model_retains_paper_semantics,
      ⟨setup.2.1, setup.2.2.1, setup.2.2.2.1,
        setup.2.2.2.2.1, setup.2.2.2.2.2⟩,
      outputs.1, ⟨outputs.2.1, outputs.2.2.1⟩,
      outputs.2.2.2.1, outputs.2.2.2.2.1,
      interpretation setup outputs.1 outputs.2.1 outputs.2.2.1
        outputs.2.2.2.1 outputs.2.2.2.2.1⟩

theorem isolated_pulse_inputs_make_shared_solitary_wave_route_applicable
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.toSolitaryTravelingWaveContext
      |>.SolitaryTravelingWaveRouteApplicableAt
        framework.selectedSolitaryWaveModel := by
  have outputs := calculation setup
  exact
    framework.toSolitaryTravelingWaveContext
      |>.setup_calculations_and_interpretation_make_route_applicable
        framework.solitary_wave_model_retains_paper_semantics
        ⟨setup.2.1, setup.2.2.1, setup.2.2.2.1,
          setup.2.2.2.2.1, setup.2.2.2.2.2⟩
        (fun _ => outputs.1)
        (fun _ _ => ⟨outputs.2.1, outputs.2.2.1⟩)
        (fun _ _ _ => outputs.2.2.2.1)
        (fun _ _ _ => outputs.2.2.2.2.1)
        (fun _ _ _ _ _ =>
          interpretation setup outputs.1 outputs.2.1 outputs.2.2.1
            outputs.2.2.2.1 outputs.2.2.2.2.1)

/--
The raw 1965 isolated-pulse inputs structurally explain the selected
shape-preserving pulse without consuming an established shared endpoint or
derivational-reduction wrapper.
-/
theorem isolated_pulse_source_inputs_realize_structural_explanation
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.toSolitaryTravelingWaveContext
      |>.DirectStructuralSolitaryTravelingWaveExplanationAt
        framework.selectedSolitaryWaveModel :=
  framework.toSolitaryTravelingWaveContext
    |>.applicable_route_realizes_structural_solitary_wave_explanation
      (framework
        |>.isolated_pulse_inputs_make_shared_solitary_wave_route_applicable
          setup calculation interpretation)

/--
The typed 1965 source reconstructs the raw shared stationary route instead of
storing an established pulse or ordinary explanation.
-/
theorem
    zabusky_kruskal_source_derivation_makes_shared_route_applicable
    (framework : KdVFramework T)
    (source :
      framework.zabuskyKruskalSolitaryWaveDerivationObtains
        .stationarySubstitutionAndIsolatedPulseCalculation) :
    framework.toSolitaryTravelingWaveContext
      |>.SolitaryTravelingWaveRouteApplicableAt
        framework.selectedSolitaryWaveModel := by
  rcases source with ⟨setup, calculation, interpretation⟩
  exact
    framework
      |>.isolated_pulse_inputs_make_shared_solitary_wave_route_applicable
        setup calculation interpretation

/--
The typed 1965 isolated-KdV source realizes the stronger source-sensitive
structural explanation without identifying it with the 1895 hydrodynamic
stationary-profile calculation.
-/
theorem
    isolated_pulse_source_inputs_realize_source_structural_explanation
    (framework : KdVFramework T)
    (source :
      framework.zabuskyKruskalSolitaryWaveDerivationObtains
        .stationarySubstitutionAndIsolatedPulseCalculation) :
    framework.toSolitaryTravelingWaveContext
      |>.DirectSourceStructuralSolitaryTravelingWaveExplanationAt
        framework.selectedSolitaryWaveModel
        .stationarySubstitutionAndIsolatedPulseCalculation
        framework.zabuskyKruskalSolitaryWaveDerivationObtains := by
  apply
    framework.toSolitaryTravelingWaveContext
      |>.source_derivation_and_applicable_route_realize_source_structural_solitary_wave_explanation
        framework.selectedSolitaryWaveModel
        .stationarySubstitutionAndIsolatedPulseCalculation
        framework.zabuskyKruskalSolitaryWaveDerivationObtains
  · exact source
  · exact
      framework
        |>.zabusky_kruskal_source_derivation_makes_shared_route_applicable
          source

/--
The isolated KdV pulse calculation realizes the direct shared solitary-wave
result rather than only implication-valued calculation contracts.

Primary-source anchor: PRL p. 240 for the stationary substitution, isolated
profile, width relation, speed relation, and shape-preserving interpretation.
-/
theorem isolated_pulse_exhibits_nonvacuous_shared_solitary_wave
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.selectedSolitaryWaveModel
      |>.NonvacuousSolitaryTravelingWaveAt :=
  (framework.isolated_pulse_realizes_shared_solitary_traveling_wave
    setup calculation interpretation).2

/--
The isolated pulse realizes the shared typed derivation from the nonlinear
KdV description to the reduced shape-preserving profile.
-/
theorem isolated_pulse_realizes_shared_derivational_reduction
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.selectedSolitaryWaveModel
      |>.DirectSolitaryWaveDerivationalReductionAt :=
  framework.toSolitaryTravelingWaveContext
    |>.applicable_route_realizes_solitary_wave_derivational_reduction
      (framework
        |>.isolated_pulse_inputs_make_shared_solitary_wave_route_applicable
          setup calculation interpretation)

/-!
PRL p. 240: the raw selected KdV setup, stationary substitution and isolated-
pulse calculation, and shape-preserving interpretation realize the source-
sensitive reduction without consuming a completed paper or shared endpoint.
-/
theorem isolated_pulse_source_inputs_realize_source_derivational_reduction
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.selectedSolitaryWaveModel
      |>.DirectSourceSolitaryWaveDerivationalReductionAt
        .stationarySubstitutionAndIsolatedPulseCalculation
        framework.zabuskyKruskalSolitaryWaveDerivationObtains := by
  have route :=
    framework
      |>.isolated_pulse_inputs_make_shared_solitary_wave_route_applicable
        setup calculation interpretation
  exact
    framework.toSolitaryTravelingWaveContext
      |>.source_derivation_and_applicable_route_realize_source_solitary_wave_derivational_reduction
        framework.selectedSolitaryWaveModel
        .stationarySubstitutionAndIsolatedPulseCalculation
        framework.zabuskyKruskalSolitaryWaveDerivationObtains
        ⟨setup, calculation, interpretation⟩ route

/--
The isolated stationary KdV calculation realizes the shared structural
explanation of the selected nontrivial pulse. The projection stops at the
profile, width, speed, and shape-preserving interpretation on PRL p. 240; it
does not import pulse collisions, soliton-train formation, recurrence,
thermalization, or later inverse-scattering results.
-/
theorem isolated_pulse_realizes_shared_structural_explanation
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.toSolitaryTravelingWaveContext
      |>.DirectStructuralSolitaryTravelingWaveExplanationAt
        framework.selectedSolitaryWaveModel :=
  framework.toSolitaryTravelingWaveContext
    |>.applicable_route_realizes_structural_solitary_wave_explanation
      (framework
        |>.isolated_pulse_inputs_make_shared_solitary_wave_route_applicable
          setup calculation interpretation)

theorem isolated_pulse_has_nonzero_background_contrast
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.isolatedPulseHasNonzeroBackgroundContrastAt
      framework.selectedIsolatedPulse framework.selectedIsolatedAmplitude
        framework.selectedBackground framework.selectedMovingFrame
          framework.selectedSystem framework.selectedRegime := by
  have established :=
    framework.isolated_pulse_realizes_shared_solitary_traveling_wave
      setup calculation interpretation
  simpa [selectedSolitaryWaveModel, toSolitaryTravelingWaveContext]
    using
      (framework.toSolitaryTravelingWaveContext
        |>.established_solitary_wave_exposes_nonzero_background_contrast
          established)

theorem isolated_pulse_realizes_every_shared_solitary_wave_claim
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    ∀ claim,
      framework.toSolitaryTravelingWaveContext.SharedClaimHoldsAt
        framework.selectedSolitaryWaveModel claim :=
  framework.toSolitaryTravelingWaveContext
    |>.established_solitary_wave_realizes_every_shared_claim
      framework.selectedSolitaryWaveModel
      (framework
        |>.isolated_pulse_realizes_shared_solitary_traveling_wave
          setup calculation interpretation)

/--
The isolated KdV-wave model is grounded by the physical and stationary
moving-frame setup stated on PRL p. 240, before the reduced equation, pulse
profile, width, speed, or shape-preserving interpretation is calculated.
-/
theorem zk_solitary_wave_model_inputs_establish_theory_model_grounding
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup) :
    framework.toSolitaryTravelingWaveContext
      |>.TheoryModelGroundingAt
        framework.toSolitaryTravelingWaveInterpretation
        .isolatedKdVWave .idealizedNonlinearDispersiveMedium
        framework.selectedSolitaryWaveModel := by
  apply
    framework.toSolitaryTravelingWaveContext
      |>.theory_model_inputs_establish_grounding
        framework.toSolitaryTravelingWaveInterpretation
          .isolatedKdVWave .idealizedNonlinearDispersiveMedium
            framework.selectedSolitaryWaveModel
  · exact
      ⟨framework.solitary_wave_model_retains_paper_semantics,
        ⟨setup.2.1, setup.2.2.1, setup.2.2.2.1,
          setup.2.2.2.2.1, setup.2.2.2.2.2⟩⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, setup⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem isolated_pulse_establishes_grounded_shared_solitary_wave
    (framework : KdVFramework T)
    (setup : framework.IsolatedSolitonSetup)
    (calculation : framework.IsolatedSolitonCalculation)
    (interpretation : framework.IsolatedSolitonInterpretationBridge) :
    framework.toSolitaryTravelingWaveContext
      |>.TheoryModelGroundedSolitaryTravelingWaveAt
        framework.toSolitaryTravelingWaveInterpretation
        .isolatedKdVWave .idealizedNonlinearDispersiveMedium
        framework.selectedSolitaryWaveModel := by
  have established :=
    framework.isolated_pulse_realizes_shared_solitary_traveling_wave
      setup calculation interpretation
  exact
    framework.toSolitaryTravelingWaveContext
      |>.established_solitary_wave_and_grounding_establish_grounded_result
        framework.toSolitaryTravelingWaveInterpretation
        established
        (framework
          |>.zk_solitary_wave_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_zk_solitary_wave_transfers_every_shared_claim
    (framework : KdVFramework T)
    (grounded :
      framework.toSolitaryTravelingWaveContext
        |>.TheoryModelGroundedSolitaryTravelingWaveAt
          framework.toSolitaryTravelingWaveInterpretation
          .isolatedKdVWave .idealizedNonlinearDispersiveMedium
          framework.selectedSolitaryWaveModel) :
    ∀ claim,
      (framework.toSolitaryTravelingWaveContext
        |>.toTheoryModelContext
          framework.toSolitaryTravelingWaveInterpretation
        |>.theoryEntails
          (SolitaryTravelingWaveContext.solitaryWaveTheoryAt
            ZKSolitaryWaveTheory.isolatedKdVWave
            framework.selectedSolitaryWaveModel)
          claim ()) ∧
        (framework.toSolitaryTravelingWaveContext
          |>.toTheoryModelContext
            framework.toSolitaryTravelingWaveInterpretation
          |>.trueIn
            (SolitaryTravelingWaveContext.solitaryWaveWorldAt
              ZKSolitaryWaveWorld.idealizedNonlinearDispersiveMedium
              framework.selectedSolitaryWaveModel)
            claim ()) :=
  framework.toSolitaryTravelingWaveContext
    |>.grounded_solitary_wave_transfers_every_claim_to_theory_and_world
      grounded

def NumericalProtocol
    (framework : KdVFramework T) : Prop :=
  framework.cosineInitialProfile framework.selectedRun ∧
    framework.dispersionParameter framework.selectedRun =
      (22 : Real) / 1000 ∧
      framework.rectangularFiniteDifferenceSchemeUsed
        framework.selectedRun ∧
        framework.stableNumericalRun framework.selectedRun ∧
          framework.EquationFivePeriodicCosineInitialConditionAt

/-- The executed numerical protocol preserves the original selected cosine
profile as a real function, not merely as a descriptive predicate. -/
theorem numerical_protocol_retains_printed_periodic_cosine_initial_data
    (framework : KdVFramework T)
    (protocol : framework.NumericalProtocol) :
    framework.EquationFivePeriodicCosineInitialConditionAt :=
  protocol.2.2.2.2

def NumericalValidationCalculation
    (framework : KdVFramework T) : Prop :=
  framework.NumericalProtocol →
    framework.momentumExactlyConserved framework.selectedRun ∧
      framework.energyConservedToFiveSignificantFigures
        framework.selectedRun

def NumericalReliabilityBridge
    (framework : KdVFramework T) : Prop :=
  framework.NumericalProtocol →
    framework.momentumExactlyConserved framework.selectedRun →
      framework.energyConservedToFiveSignificantFigures
        framework.selectedRun →
        framework.reliableForWaveProfilesAndTrajectories
          framework.selectedRun

def ValidatedNumericalRun
    (framework : KdVFramework T) : Prop :=
  framework.NumericalProtocol ∧
    framework.momentumExactlyConserved framework.selectedRun ∧
      framework.energyConservedToFiveSignificantFigures
        framework.selectedRun ∧
        framework.reliableForWaveProfilesAndTrajectories
          framework.selectedRun

theorem protocol_checks_and_bridge_establish_validated_kdv_run
    (framework : KdVFramework T)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (bridge : framework.NumericalReliabilityBridge) :
    framework.ValidatedNumericalRun := by
  have checks := validation protocol
  exact
    ⟨protocol, checks.1, checks.2,
      bridge protocol checks.1 checks.2⟩

def SolitonFormationCalculation
    (framework : KdVFramework T) : Prop :=
  framework.ValidatedNumericalRun →
    framework.nonlinearSteepeningObserved framework.selectedRun ∧
      framework.dispersiveOscillationsPreventDiscontinuity
          framework.selectedRun ∧
        framework.separatedPulseTrainForms framework.selectedRun ∧
          framework.observedCalculatedWidthsAgreeForFirstSeven
              framework.selectedRun ∧
            framework.observedCalculatedVelocitiesAgreeForFirstSeven
              framework.selectedRun

def SolitonIdentificationBridge
    (framework : KdVFramework T) : Prop :=
  framework.IsolatedSolitonResult →
    framework.separatedPulseTrainForms framework.selectedRun →
      framework.observedCalculatedWidthsAgreeForFirstSeven
          framework.selectedRun →
        framework.observedCalculatedVelocitiesAgreeForFirstSeven
            framework.selectedRun →
          ∀ pulse,
            framework.trainMember framework.selectedRun pulse →
              framework.identifiedAsSoliton
                framework.selectedRun pulse

def SolitonFormationResult
    (framework : KdVFramework T) : Prop :=
  framework.nonlinearSteepeningObserved framework.selectedRun ∧
    framework.dispersiveOscillationsPreventDiscontinuity
        framework.selectedRun ∧
      framework.separatedPulseTrainForms framework.selectedRun ∧
        (∀ pulse,
          framework.trainMember framework.selectedRun pulse →
            framework.identifiedAsSoliton
              framework.selectedRun pulse)

theorem validated_evolution_and_isolated_profile_identify_the_soliton_train
    (framework : KdVFramework T)
    (validated : framework.ValidatedNumericalRun)
    (isolated : framework.IsolatedSolitonResult)
    (formation : framework.SolitonFormationCalculation)
    (identification : framework.SolitonIdentificationBridge) :
    framework.SolitonFormationResult := by
  rcases formation validated with
    ⟨steepening, dispersion, train, widths, velocities⟩
  exact
    ⟨steepening, dispersion, train,
      identification isolated train widths velocities⟩

def InteractionCalculation
    (framework : KdVFramework T) : Prop :=
  framework.ValidatedNumericalRun →
    framework.SolitonFormationResult →
      (∀ pulse,
        framework.trainMember framework.selectedRun pulse →
          framework.identityPreservedOutsideOverlap
            framework.selectedRun pulse) ∧
        framework.overlapIsNonlinearRatherThanLinearSuperposition
            framework.selectedRun ∧
          framework.comparablePulsesSeemToExchangeAmplitude
            framework.selectedRun

def InteractionResult
    (framework : KdVFramework T) : Prop :=
  (∀ pulse,
    framework.trainMember framework.selectedRun pulse →
      framework.identityPreservedOutsideOverlap
        framework.selectedRun pulse) ∧
    framework.overlapIsNonlinearRatherThanLinearSuperposition
        framework.selectedRun ∧
      framework.comparablePulsesSeemToExchangeAmplitude
        framework.selectedRun ∧
        ¬framework.closeInteractionMechanismResolved
          framework.selectedRun

theorem interacting_pulses_preserve_identity_with_unresolved_overlap_mechanism
    (framework : KdVFramework T)
    (validated : framework.ValidatedNumericalRun)
    (formation : framework.SolitonFormationResult)
    (calculation : framework.InteractionCalculation)
    (unresolved :
      ¬framework.closeInteractionMechanismResolved
        framework.selectedRun) :
    framework.InteractionResult := by
  have outputs := calculation validated formation
  exact ⟨outputs.1, outputs.2.1, outputs.2.2, unresolved⟩

def PhaseFocusingCalculation
    (framework : KdVFramework T) : Prop :=
  framework.ValidatedNumericalRun →
    framework.SolitonFormationResult →
      framework.InteractionResult →
        framework.trajectoriesSupportCommonFocus
            framework.selectedRun framework.recurrenceTime ∧
          framework.solitonsArriveAlmostInPhase
            framework.selectedRun framework.recurrenceTime

def NearRecurrenceInterpretationBridge
    (framework : KdVFramework T) : Prop :=
  framework.trajectoriesSupportCommonFocus
      framework.selectedRun framework.recurrenceTime →
    framework.solitonsArriveAlmostInPhase
        framework.selectedRun framework.recurrenceTime →
      framework.InteractionResult →
        framework.solitonFocusingExplainsNearReconstruction
            framework.selectedRun ∧
          framework.evolves framework.recurrenceTime
            (framework.stateAt framework.selectedRun
              framework.initialTime)
            (framework.stateAt framework.selectedRun
              framework.recurrenceTime) ∧
          framework.profileNear
            (framework.stateAt framework.selectedRun
              framework.initialTime)
            (framework.stateAt framework.selectedRun
              framework.recurrenceTime)

def NearRecurrenceResult
    (framework : KdVFramework T) : Prop :=
  framework.trajectoriesSupportCommonFocus
      framework.selectedRun framework.recurrenceTime ∧
    framework.solitonsArriveAlmostInPhase
        framework.selectedRun framework.recurrenceTime ∧
      framework.solitonFocusingExplainsNearReconstruction
          framework.selectedRun ∧
        framework.toEvolutionReturnContext.NearRecursAt
          framework.profileNear framework.recurrenceTime
          (framework.stateAt framework.selectedRun
            framework.initialTime)

/-!
The source relation retains the full original-paper route: the stable checked
periodic KdV computation, isolated-pulse calculation, numerical soliton-train
identification, interaction observations with unresolved overlap mechanism,
phase focusing, and the near-reconstruction interpretation on PRL pp. 240-243.
-/
def zabuskyKruskalValidatedNearReturnDerivationObtains
    (framework : KdVFramework T) :
    ZabuskyKruskalValidatedNearReturnDerivation -> Prop
  | .periodicKdVValidationSolitonFocusingAndWaveformReconstruction =>
      framework.NumericalProtocol ∧
        framework.NumericalValidationCalculation ∧
          framework.NumericalReliabilityBridge ∧
            framework.IsolatedSolitonSetup ∧
              framework.IsolatedSolitonCalculation ∧
                framework.IsolatedSolitonInterpretationBridge ∧
                  framework.SolitonFormationCalculation ∧
                    framework.SolitonIdentificationBridge ∧
                      framework.InteractionCalculation ∧
                        ¬framework.closeInteractionMechanismResolved
                            framework.selectedRun ∧
                          framework.PhaseFocusingCalculation ∧
                            framework.NearRecurrenceInterpretationBridge ∧
                              framework.positiveTime
                                framework.recurrenceTime

theorem phase_focusing_and_stable_identity_yield_profile_near_recurrence
    (framework : KdVFramework T)
    (validated : framework.ValidatedNumericalRun)
    (formation : framework.SolitonFormationResult)
    (interaction : framework.InteractionResult)
    (focusing : framework.PhaseFocusingCalculation)
    (interpretation : framework.NearRecurrenceInterpretationBridge)
    (positive : framework.positiveTime framework.recurrenceTime) :
    framework.NearRecurrenceResult := by
  have focus := focusing validated formation interaction
  rcases interpretation focus.1 focus.2 interaction with
    ⟨explains, evolution, nearProfile⟩
  exact
    ⟨focus.1, focus.2, explains,
      ⟨positive,
        ⟨framework.stateAt framework.selectedRun
            framework.recurrenceTime,
          evolution, nearProfile⟩⟩⟩

def toValidatedNumericalNearReturnContext
    (framework : KdVFramework T) (finalState : T.State) :
    ValidatedNumericalNearReturnContext
      T.System T.Run T.State T.Time where
  selectedSystem := framework.selectedSystem
  selectedRun := framework.selectedRun
  selectedFinalState := finalState
  selectedReturnObservableNeighborhood := framework.profileNear
  evolution := fun _ => framework.toEvolutionReturnContext
  runForSystem := fun system run =>
    system = framework.selectedSystem ∧
      run = framework.selectedRun
  regimeValidForRun := fun system run =>
    system = framework.selectedSystem ∧
      run = framework.selectedRun ∧
        framework.PhysicalKdVSetup
  initialState := fun run =>
    framework.stateAt run framework.initialTime
  returnTime := fun _ => framework.recurrenceTime
  returnObservableNeighborhoodSelectedForRun := fun run observable =>
    run = framework.selectedRun ∧ observable = framework.profileNear
  numericalProtocol := fun run =>
    run = framework.selectedRun ∧ framework.NumericalProtocol
  validationChecksPass := fun run =>
    run = framework.selectedRun ∧
      framework.momentumExactlyConserved run ∧
        framework.energyConservedToFiveSignificantFigures run
  reliableForReturnObservable := fun run observable =>
    run = framework.selectedRun ∧
      observable = framework.profileNear ∧
        framework.reliableForWaveProfilesAndTrajectories run

def toValidatedNumericalPredictionContext
    (framework : KdVFramework T) (value : T.State) :
    ValidatedNumericalPredictionContext
      T.System T.Run T.Run (T.State → T.State → Prop) T.State :=
  framework.toValidatedNumericalNearReturnContext value
    |>.toValidatedNumericalPredictionContext

def validatedNumericalNearReturnModel
    (framework : KdVFramework T) (finalState : T.State) :
    ValidatedNumericalNearReturnCalculationModel
      T.System T.Run T.State T.Time :=
  (framework.toValidatedNumericalNearReturnContext finalState).selectedModel

theorem validated_near_return_model_retains_paper_semantics
    (framework : KdVFramework T) (finalState : T.State) :
    framework.toValidatedNumericalNearReturnContext finalState
      |>.SelectedValidatedNumericalNearReturnSemanticsAt
        (framework.validatedNumericalNearReturnModel finalState) :=
  rfl

/--
The selected periodic KdV regime and positive recurrence time realize the
exact pre-calculation setup of the shared near-return model, independently of
the numerical protocol and reconstructed profile.
-/
theorem periodic_kdv_regime_realizes_selected_near_return_setup
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (positive : framework.positiveTime framework.recurrenceTime)
    (finalState : T.State) :
    framework.toValidatedNumericalNearReturnContext finalState
      |>.SelectedValidatedNumericalNearReturnSetupAt
        (framework.validatedNumericalNearReturnModel finalState) :=
  ⟨framework.validated_near_return_model_retains_paper_semantics finalState,
    ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, physical⟩,
      ⟨rfl, rfl⟩, positive⟩⟩

def validatedNumericalModel
    (framework : KdVFramework T) (value : T.State) :
    ValidatedNumericalCalculationModel
      T.System T.Run T.Run (T.State → T.State → Prop) T.State :=
  (framework.toValidatedNumericalPredictionContext value).selectedModel

theorem validated_numerical_model_retains_paper_semantics
    (framework : KdVFramework T) (value : T.State) :
    framework.toValidatedNumericalPredictionContext value
      |>.SelectedValidatedNumericalSemanticsAt
        (framework.validatedNumericalModel value) :=
  rfl

theorem validated_numerical_prediction_selects_waveform_criterion
    (framework : KdVFramework T) (value : T.State) :
    (framework.validatedNumericalModel value).observable =
      framework.profileNear :=
  rfl

def toValidatedNumericalInterpretation
    (framework : KdVFramework T) (value : T.State) :
    ValidatedNumericalInterpretation
      ZKValidatedNumericalTheory ZKValidatedNumericalWorld
      T.System T.Run T.Run (T.State → T.State → Prop) T.State where
  theoryUsesValidatedNumericalModel := fun theory calculation =>
    theory = .finiteDifferenceKdVEvolution ∧
      calculation = framework.validatedNumericalModel value ∧
        framework.PhysicalKdVSetup
  validatedNumericalModelRepresentsWorld := fun calculation world =>
      calculation = framework.validatedNumericalModel value ∧
      world = .selectedPeriodicKdVSystem ∧
        framework.PhysicalKdVSetup
  theoryClaim := fun _ calculation claim =>
    framework.toValidatedNumericalPredictionContext value
      |>.ValidatedNumericalClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toValidatedNumericalPredictionContext value
      |>.ValidatedNumericalClaimHoldsAt calculation claim

def toValidatedNumericalNearReturnInterpretation
    (framework : KdVFramework T) (finalState : T.State) :
    ValidatedNumericalNearReturnInterpretation
      ZKValidatedNumericalTheory ZKValidatedNumericalWorld
      T.System T.Run T.State T.Time where
  theoryUsesValidatedNearReturnModel := fun theory calculation =>
    theory = .finiteDifferenceKdVEvolution ∧
      calculation = framework.validatedNumericalNearReturnModel finalState ∧
        framework.PhysicalKdVSetup ∧
          framework.positiveTime framework.recurrenceTime
  validatedNearReturnModelRepresentsWorld := fun calculation world =>
    calculation = framework.validatedNumericalNearReturnModel finalState ∧
      world = .selectedPeriodicKdVSystem ∧
        framework.PhysicalKdVSetup ∧
          framework.positiveTime framework.recurrenceTime
  theoryClaim := fun _ calculation claim =>
    framework.toValidatedNumericalNearReturnContext finalState
      |>.ValidatedNumericalNearReturnClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toValidatedNumericalNearReturnContext finalState
      |>.ValidatedNumericalNearReturnClaimHoldsAt calculation claim

theorem recurrence_inputs_make_shared_near_return_route_applicable
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      (framework.toValidatedNumericalNearReturnContext finalState
        |>.NearReturnRouteApplicableAt
          (framework.validatedNumericalNearReturnModel finalState)) := by
  rcases nearRecurrence.2.2.2.2 with
    ⟨finalState, evolution, nearProfile⟩
  let shared := framework.toValidatedNumericalNearReturnContext finalState
  let nearReturnModel :=
    framework.validatedNumericalNearReturnModel finalState
  have setup :
      shared.NumericalNearReturnSetupAt
        nearReturnModel :=
    ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, physical⟩,
      ⟨rfl, rfl⟩,
      nearRecurrence.2.2.2.1⟩
  have sharedProtocol :
      nearReturnModel.numericalProtocol nearReturnModel.run :=
    ⟨rfl, protocol⟩
  have sharedValidation :
      shared.ValidationCalculationAt nearReturnModel := by
    intro actualProtocol
    have checks := validation actualProtocol.2
    exact ⟨rfl, checks.1, checks.2⟩
  have sharedInterpretation :
      shared.ValidationInterpretationBridgeAt
        nearReturnModel := by
    intro actualProtocol checks
    exact
      ⟨rfl, rfl,
        reliability actualProtocol.2 checks.2.1 checks.2.2⟩
  have sharedReturn :
      shared.NearReturnCalculationAt
        nearReturnModel := by
    intro _reliable
    constructor
    · simpa [shared, toValidatedNumericalNearReturnContext] using evolution
    · simpa [shared, toValidatedNumericalNearReturnContext] using nearProfile
  refine ⟨finalState, ?_⟩
  exact
    shared.setup_validation_and_return_calculation_make_route_applicable
      (by
        simpa [shared, nearReturnModel,
          validatedNumericalNearReturnModel] using
            framework.validated_near_return_model_retains_paper_semantics
              finalState)
      setup sharedProtocol sharedValidation sharedInterpretation
        sharedReturn

/--
The raw KdV near-return route realizes the narrower shared validated
numerical-prediction route without first packaging an established endpoint.
-/
theorem
    recurrence_inputs_make_shared_validated_numerical_prediction_route_applicable
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ value,
      framework.toValidatedNumericalPredictionContext value
        |>.RouteApplicableAt
          (framework.validatedNumericalModel value) := by
  rcases
      framework.recurrence_inputs_make_shared_near_return_route_applicable
        physical protocol validation reliability nearRecurrence with
    ⟨value, nearRoute⟩
  refine ⟨value, ?_⟩
  simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
    ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
    using
      (framework.toValidatedNumericalNearReturnContext value
        |>.near_return_route_realizes_validated_numerical_prediction_route
          nearRoute)

/-- The validated recurrence inputs structurally explain the selected return. -/
theorem
    recurrence_inputs_realize_structural_validated_numerical_near_return_explanation
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.DirectStructuralValidatedNumericalNearReturnExplanationAt
          (framework.validatedNumericalNearReturnModel finalState) := by
  rcases
      framework.recurrence_inputs_make_shared_near_return_route_applicable
        physical protocol validation reliability nearRecurrence with
    ⟨finalState, route⟩
  exact
    ⟨finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.applicable_route_realizes_structural_validated_numerical_near_return_explanation
          route⟩

/-!
The original checked KdV/soliton-focusing chain realizes a source-sensitive
near-return explanation without consuming a packaged near-recurrence result,
an established shared endpoint, or the ordinary explanation.
-/
theorem
    soliton_focusing_source_inputs_realize_source_structural_validated_near_return_explanation
    (framework : KdVFramework T)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (isolatedSetup : framework.IsolatedSolitonSetup)
    (isolatedCalculation : framework.IsolatedSolitonCalculation)
    (isolatedInterpretation : framework.IsolatedSolitonInterpretationBridge)
    (formationCalculation : framework.SolitonFormationCalculation)
    (identification : framework.SolitonIdentificationBridge)
    (interactionCalculation : framework.InteractionCalculation)
    (unresolved :
      ¬framework.closeInteractionMechanismResolved framework.selectedRun)
    (focusing : framework.PhaseFocusingCalculation)
    (nearInterpretation : framework.NearRecurrenceInterpretationBridge)
    (positive : framework.positiveTime framework.recurrenceTime) :
    ∃ finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
          (framework.validatedNumericalNearReturnModel finalState)
            .periodicKdVValidationSolitonFocusingAndWaveformReconstruction
              framework.zabuskyKruskalValidatedNearReturnDerivationObtains := by
  have validated :=
    framework.protocol_checks_and_bridge_establish_validated_kdv_run
      protocol validation reliability
  have isolated :=
    framework.stationary_reduction_and_profile_calculations_fix_width_and_speed
      isolatedSetup isolatedCalculation isolatedInterpretation
        (framework
          |>.isolated_soliton_calculation_retains_equations_two_through_four
            isolatedSetup isolatedCalculation)
  have formation :=
    framework.validated_evolution_and_isolated_profile_identify_the_soliton_train
      validated isolated formationCalculation identification
  have interaction :=
    framework.interacting_pulses_preserve_identity_with_unresolved_overlap_mechanism
      validated formation interactionCalculation unresolved
  have nearRecurrence :=
    framework.phase_focusing_and_stable_identity_yield_profile_near_recurrence
      validated formation interaction focusing nearInterpretation positive
  have sourceRealized :
      framework.zabuskyKruskalValidatedNearReturnDerivationObtains
        .periodicKdVValidationSolitonFocusingAndWaveformReconstruction :=
    ⟨protocol, validation, reliability, isolatedSetup,
      isolatedCalculation, isolatedInterpretation, formationCalculation,
      identification, interactionCalculation, unresolved, focusing,
      nearInterpretation, positive⟩
  rcases
      framework.recurrence_inputs_make_shared_near_return_route_applicable
        isolatedSetup.1 protocol validation reliability nearRecurrence with
    ⟨finalState, route⟩
  exact
    ⟨finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_near_return_explanation
          .periodicKdVValidationSolitonFocusingAndWaveformReconstruction
            framework.zabuskyKruskalValidatedNearReturnDerivationObtains
              sourceRealized route⟩

/--
The checked periodic-KdV source contract reconstructs the shared validated
numerical-prediction route instead of storing that route as provenance.
-/
theorem
    zabusky_kruskal_validated_numerical_prediction_source_derivation_makes_shared_route_applicable
    (framework : KdVFramework T)
    (source :
      framework.zabuskyKruskalValidatedNearReturnDerivationObtains
        .periodicKdVValidationSolitonFocusingAndWaveformReconstruction) :
    ∃ value,
      framework.toValidatedNumericalPredictionContext value
        |>.RouteApplicableAt
          (framework.validatedNumericalModel value) := by
  rcases source with
    ⟨protocol, validation, reliability, isolatedSetup,
      isolatedCalculation, isolatedInterpretation, formationCalculation,
      identification, interactionCalculation, unresolved, focusing,
      nearInterpretation, positive⟩
  have validated :=
    framework.protocol_checks_and_bridge_establish_validated_kdv_run
      protocol validation reliability
  have isolated :=
    framework.stationary_reduction_and_profile_calculations_fix_width_and_speed
      isolatedSetup isolatedCalculation isolatedInterpretation
        (framework
          |>.isolated_soliton_calculation_retains_equations_two_through_four
            isolatedSetup isolatedCalculation)
  have formation :=
    framework.validated_evolution_and_isolated_profile_identify_the_soliton_train
      validated isolated formationCalculation identification
  have interaction :=
    framework.interacting_pulses_preserve_identity_with_unresolved_overlap_mechanism
      validated formation interactionCalculation unresolved
  have nearRecurrence :=
    framework.phase_focusing_and_stable_identity_yield_profile_near_recurrence
      validated formation interaction focusing nearInterpretation positive
  exact
    framework
      |>.recurrence_inputs_make_shared_validated_numerical_prediction_route_applicable
        isolatedSetup.1 protocol validation reliability nearRecurrence

/--
Zabusky and Kruskal's checked soliton-focusing calculation realizes the
source-sensitive shared prediction explanation without consuming an
established near-return or prediction endpoint.
-/
theorem
    soliton_focusing_source_inputs_realize_source_structural_validated_numerical_prediction_explanation
    (framework : KdVFramework T)
    (source :
      framework.zabuskyKruskalValidatedNearReturnDerivationObtains
        .periodicKdVValidationSolitonFocusingAndWaveformReconstruction) :
    ∃ value,
      framework.toValidatedNumericalPredictionContext value
        |>.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
          (framework.validatedNumericalModel value)
          ZabuskyKruskalValidatedNearReturnDerivation.periodicKdVValidationSolitonFocusingAndWaveformReconstruction
          framework.zabuskyKruskalValidatedNearReturnDerivationObtains := by
  rcases
      framework
        |>.zabusky_kruskal_validated_numerical_prediction_source_derivation_makes_shared_route_applicable
          source with
    ⟨value, route⟩
  exact
    ⟨value,
      framework.toValidatedNumericalPredictionContext value
        |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_prediction_explanation
          .periodicKdVValidationSolitonFocusingAndWaveformReconstruction
          framework.zabuskyKruskalValidatedNearReturnDerivationObtains
          source route⟩

theorem recurrence_route_establishes_shared_validated_near_return
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      (framework.toValidatedNumericalNearReturnContext finalState
        |>.EstablishedValidatedNumericalNearReturnAt
          (framework.validatedNumericalNearReturnModel finalState)) := by
  rcases
      framework.recurrence_inputs_make_shared_near_return_route_applicable
        physical protocol validation reliability nearRecurrence with
    ⟨finalState, route⟩
  exact
    ⟨finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.applicable_route_establishes_validated_numerical_near_return
          route⟩

theorem recurrence_route_exhibits_nonvacuous_shared_validated_near_return
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      (framework.validatedNumericalNearReturnModel finalState)
        |>.NonvacuousValidatedNumericalNearReturnAt := by
  rcases
      framework.recurrence_route_establishes_shared_validated_near_return
        physical protocol validation reliability nearRecurrence with
    ⟨finalState, established⟩
  exact
    ⟨finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.established_near_return_exhibits_nonvacuous_validated_numerical_near_return
          established⟩

theorem recurrence_route_establishes_waveform_return_criterion
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      (framework.validatedNumericalNearReturnModel finalState
        |>.returnObservableNeighborhoodSelectedForRun
          framework.selectedRun framework.profileNear) := by
  rcases
      framework.recurrence_route_establishes_shared_validated_near_return
        physical protocol validation reliability nearRecurrence with
    ⟨finalState, established⟩
  refine ⟨finalState, ?_⟩
  exact
    framework.toValidatedNumericalNearReturnContext finalState
      |>.established_near_return_exposes_selected_return_observable
        established

theorem recurrence_route_realizes_every_shared_near_return_claim
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      ∀ claim,
        framework.toValidatedNumericalNearReturnContext finalState
          |>.ValidatedNumericalNearReturnClaimHoldsAt
            (framework.validatedNumericalNearReturnModel finalState)
            claim := by
  rcases
    framework.recurrence_route_establishes_shared_validated_near_return
      physical protocol validation reliability nearRecurrence with
    ⟨finalState, established⟩
  refine ⟨finalState, ?_⟩
  exact
    framework.toValidatedNumericalNearReturnContext finalState
      |>.established_near_return_realizes_every_shared_claim established

theorem zk_near_return_model_inputs_establish_theory_model_grounding
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (positive : framework.positiveTime framework.recurrenceTime)
    {finalState : T.State} :
    framework.toValidatedNumericalNearReturnContext finalState
      |>.TheoryModelGroundingAt
        (framework.toValidatedNumericalNearReturnInterpretation finalState)
        .finiteDifferenceKdVEvolution .selectedPeriodicKdVSystem
        (framework.validatedNumericalNearReturnModel finalState) := by
  let nearReturnModel :=
    framework.validatedNumericalNearReturnModel finalState
  have theoryUse :
      framework.toValidatedNumericalNearReturnInterpretation finalState
        |>.theoryUsesValidatedNearReturnModel
          .finiteDifferenceKdVEvolution nearReturnModel :=
    ⟨rfl, rfl, physical, positive⟩
  have represents :
      framework.toValidatedNumericalNearReturnInterpretation finalState
        |>.validatedNearReturnModelRepresentsWorld
          nearReturnModel .selectedPeriodicKdVSystem :=
    ⟨rfl, rfl, physical, positive⟩
  apply
    framework.toValidatedNumericalNearReturnContext finalState
      |>.theory_model_inputs_establish_grounding
        (framework.toValidatedNumericalNearReturnInterpretation finalState)
  · exact
      framework.periodic_kdv_regime_realizes_selected_near_return_setup
        physical positive finalState
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem recurrence_route_establishes_theory_model_grounded_near_return
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.TheoryModelGroundedValidatedNumericalNearReturnAt
          (framework.toValidatedNumericalNearReturnInterpretation finalState)
          .finiteDifferenceKdVEvolution .selectedPeriodicKdVSystem
          (framework.validatedNumericalNearReturnModel finalState) := by
  rcases
    framework.recurrence_route_establishes_shared_validated_near_return
      physical protocol validation reliability nearRecurrence with
    ⟨finalState, established⟩
  refine ⟨finalState, ?_⟩
  exact
    framework.toValidatedNumericalNearReturnContext finalState
      |>.established_result_and_grounding_establish_grounded_near_return
        (framework.toValidatedNumericalNearReturnInterpretation finalState)
        established
        (framework
          |>.zk_near_return_model_inputs_establish_theory_model_grounding
            physical nearRecurrence.2.2.2.1)

theorem grounded_recurrence_route_transfers_every_shared_near_return_claim
    (framework : KdVFramework T)
    {finalState : T.State}
    (grounded :
      framework.toValidatedNumericalNearReturnContext finalState
        |>.TheoryModelGroundedValidatedNumericalNearReturnAt
          (framework.toValidatedNumericalNearReturnInterpretation finalState)
          .finiteDifferenceKdVEvolution .selectedPeriodicKdVSystem
          (framework.validatedNumericalNearReturnModel finalState)) :
    ∀ claim,
      (framework.toValidatedNumericalNearReturnContext finalState
        |>.toTheoryModelContext
          (framework.toValidatedNumericalNearReturnInterpretation finalState)
        |>.theoryEntails
          (validatedNumericalNearReturnTheoryAt
            ZKValidatedNumericalTheory.finiteDifferenceKdVEvolution
            (framework.validatedNumericalNearReturnModel finalState))
          claim ()) ∧
        (framework.toValidatedNumericalNearReturnContext finalState
          |>.toTheoryModelContext
            (framework.toValidatedNumericalNearReturnInterpretation finalState)
          |>.trueIn
            (validatedNumericalNearReturnWorldAt
              ZKValidatedNumericalWorld.selectedPeriodicKdVSystem
              (framework.validatedNumericalNearReturnModel finalState))
            claim ()) :=
  framework.toValidatedNumericalNearReturnContext finalState
    |>.grounded_near_return_transfers_all_claims_to_theory_and_world
      grounded

theorem recurrence_route_realizes_validated_numerical_near_return
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.ValidatedNumericalNearReturnAt
          (framework.validatedNumericalNearReturnModel finalState) := by
  rcases
      framework.recurrence_route_establishes_shared_validated_near_return
        physical protocol validation reliability nearRecurrence with
    ⟨finalState, established⟩
  exact
    ⟨finalState,
      framework.toValidatedNumericalNearReturnContext finalState
        |>.established_near_return_exposes_validated_result established⟩

theorem recurrence_route_realizes_validated_numerical_prediction
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ value,
      framework.toValidatedNumericalPredictionContext value
        |>.EstablishedValidatedNumericalPredictionAt
          (framework.validatedNumericalModel value) := by
  rcases
    framework.recurrence_route_establishes_shared_validated_near_return
      physical protocol validation reliability nearRecurrence with
    ⟨value, established⟩
  have sharedEstablished :
      framework.toValidatedNumericalPredictionContext value
        |>.EstablishedValidatedNumericalPredictionAt
          (framework.validatedNumericalModel value) := by
    simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
      ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
      using
        (framework.toValidatedNumericalNearReturnContext value
          |>.established_near_return_realizes_validated_numerical_prediction_output
            established).1
  refine ⟨value, ?_⟩
  exact
    ⟨⟨framework.validated_numerical_model_retains_paper_semantics value,
        sharedEstablished.1.2⟩,
      sharedEstablished.2⟩

/--
The periodic finite-difference run on p. 241 and the momentum and five-
significant-figure energy checks on p. 243 realize every direct relation in
the shared validated numerical-prediction model. The reported recurrence
state remains the witness supplied by the paper-local near-return route.
-/
theorem recurrence_route_exhibits_nonvacuous_shared_validated_numerical_prediction
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ value,
      (framework.validatedNumericalModel value)
        |>.NonvacuousValidatedNumericalPredictionAt := by
  rcases
    framework.recurrence_route_establishes_shared_validated_near_return
      physical protocol validation reliability nearRecurrence with
    ⟨value, establishedNearReturn⟩
  refine ⟨value, ?_⟩
  simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
      ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
    using
      (framework.toValidatedNumericalNearReturnContext value
        |>.established_near_return_exhibits_nonvacuous_validated_numerical_prediction
          establishedNearReturn)

theorem recurrence_route_realizes_scoped_computational_evidence
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    exists value,
      (framework.toValidatedNumericalPredictionContext value
        |>.toComputationalEvidenceContext
        |>.ScopedComputationalEvidenceAt
          ValidatedNumericalPredictionContext.selectedValidatedNumericalCheck
            (framework.validatedNumericalModel value).run
              (framework.validatedNumericalModel value)
                (framework.validatedNumericalModel value).reportedValue
                  (framework.validatedNumericalModel value).reportedValue
                    (framework.validatedNumericalModel value).regime) := by
  rcases
      framework.recurrence_route_establishes_shared_validated_near_return
        physical protocol validation reliability nearRecurrence with
    ⟨value, establishedNearReturn⟩
  have shared :=
    framework.toValidatedNumericalNearReturnContext value
      |>.established_near_return_realizes_validated_numerical_prediction_output
        establishedNearReturn
  have established :
      framework.toValidatedNumericalPredictionContext value
        |>.EstablishedValidatedNumericalPredictionAt
          (framework.validatedNumericalModel value) := by
    simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
      ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
      using shared.1
  exact
    ⟨value,
      framework.toValidatedNumericalPredictionContext value
        |>.established_prediction_realizes_scoped_computational_evidence
          established⟩

theorem recurrence_route_realizes_every_shared_validated_numerical_claim
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ value,
      ∀ claim,
        framework.toValidatedNumericalPredictionContext value
          |>.ValidatedNumericalClaimHoldsAt
            (framework.validatedNumericalModel value)
            claim := by
  rcases
    framework.recurrence_route_realizes_validated_numerical_prediction
      physical protocol validation reliability nearRecurrence with
    ⟨value, established⟩
  exact
    ⟨value,
      framework.toValidatedNumericalPredictionContext value
        |>.established_prediction_realizes_every_shared_claim established⟩

theorem zk_numerical_model_inputs_establish_theory_model_grounding
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    {value : T.State} :
    framework.toValidatedNumericalPredictionContext value
      |>.TheoryModelGroundingAt
        (framework.toValidatedNumericalInterpretation value)
        .finiteDifferenceKdVEvolution .selectedPeriodicKdVSystem
        (framework.validatedNumericalModel value) := by
  let numericalModel := framework.validatedNumericalModel value
  have theoryUse :
      framework.toValidatedNumericalInterpretation value
        |>.theoryUsesValidatedNumericalModel
          .finiteDifferenceKdVEvolution numericalModel :=
    ⟨rfl, rfl, physical⟩
  have represents :
      framework.toValidatedNumericalInterpretation value
        |>.validatedNumericalModelRepresentsWorld
          numericalModel .selectedPeriodicKdVSystem :=
    ⟨rfl, rfl, physical⟩
  apply
    framework.toValidatedNumericalPredictionContext value
      |>.theory_model_inputs_establish_grounding
        (framework.toValidatedNumericalInterpretation value)
          .finiteDifferenceKdVEvolution .selectedPeriodicKdVSystem
            numericalModel
  · exact
      ⟨rfl,
        ⟨⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, physical⟩⟩,
          ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem recurrence_route_establishes_theory_model_grounded_numerical_prediction
    (framework : KdVFramework T)
    (physical : framework.PhysicalKdVSetup)
    (protocol : framework.NumericalProtocol)
    (validation : framework.NumericalValidationCalculation)
    (reliability : framework.NumericalReliabilityBridge)
    (nearRecurrence : framework.NearRecurrenceResult) :
    ∃ value,
      framework.toValidatedNumericalPredictionContext value
        |>.TheoryModelGroundedValidatedNumericalPredictionAt
          (framework.toValidatedNumericalInterpretation value)
          .finiteDifferenceKdVEvolution .selectedPeriodicKdVSystem
          (framework.validatedNumericalModel value) := by
  rcases
    framework.recurrence_route_establishes_shared_validated_near_return
      physical protocol validation reliability nearRecurrence with
    ⟨value, nearReturnEstablished⟩
  have shared :=
    framework.toValidatedNumericalNearReturnContext value
      |>.established_near_return_realizes_validated_numerical_prediction_output
        nearReturnEstablished
  have established :
      framework.toValidatedNumericalPredictionContext value
        |>.EstablishedValidatedNumericalPredictionAt
          (framework.validatedNumericalModel value) := by
    simpa [validatedNumericalModel, toValidatedNumericalPredictionContext,
      ValidatedNumericalNearReturnContext.validatedNumericalPredictionModelAt]
      using shared.1
  refine ⟨value, ?_⟩
  exact
    framework.toValidatedNumericalPredictionContext value
      |>.established_prediction_and_grounding_establish_grounded_prediction
        (framework.toValidatedNumericalInterpretation value)
        established
        (framework
          |>.zk_numerical_model_inputs_establish_theory_model_grounding
            physical)

theorem grounded_recurrence_route_transfers_every_shared_validated_numerical_claim
    (framework : KdVFramework T)
    {value : T.State}
    (grounded :
      framework.toValidatedNumericalPredictionContext value
        |>.TheoryModelGroundedValidatedNumericalPredictionAt
          (framework.toValidatedNumericalInterpretation value)
          .finiteDifferenceKdVEvolution .selectedPeriodicKdVSystem
          (framework.validatedNumericalModel value)) :
    ∀ claim,
      (framework.toValidatedNumericalPredictionContext value
        |>.toTheoryModelContext
          (framework.toValidatedNumericalInterpretation value)
        |>.theoryEntails
          (validatedNumericalTheoryAt
            ZKValidatedNumericalTheory.finiteDifferenceKdVEvolution
            (framework.validatedNumericalModel value))
          claim ()) ∧
        (framework.toValidatedNumericalPredictionContext value
          |>.toTheoryModelContext
            (framework.toValidatedNumericalInterpretation value)
          |>.trueIn
            (validatedNumericalWorldAt
              ZKValidatedNumericalWorld.selectedPeriodicKdVSystem
              (framework.validatedNumericalModel value))
            claim ()) :=
  framework.toValidatedNumericalPredictionContext value
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world
      grounded

def ThermalizationInterpretation
    (framework : KdVFramework T) : Prop :=
  framework.InteractionResult →
    framework.NearRecurrenceResult →
      framework.thermalizationExpectedOnlyAfterExtremelyLongTimesOrNever
        framework.selectedRun

theorem stable_solitons_and_recurrence_support_only_qualified_thermalization_expectation
    (framework : KdVFramework T)
    (interaction : framework.InteractionResult)
    (recurrence : framework.NearRecurrenceResult)
    (interpretation : framework.ThermalizationInterpretation) :
    framework.thermalizationExpectedOnlyAfterExtremelyLongTimesOrNever
      framework.selectedRun :=
  interpretation interaction recurrence

def ScopeAssessment
    (framework : KdVFramework T) : Prop :=
  ¬framework.exactInteractingMultisolitonSolutionEstablished
      framework.selectedRun ∧
    ¬framework.closeInteractionMechanismResolved
        framework.selectedRun ∧
      ¬framework.exactFullStateRecurrenceEstablished
          framework.selectedRun ∧
        framework.secondProfileLessNearThanFirst
            framework.selectedRun ∧
          ¬framework.asymptoticThermalizationExcluded
              framework.selectedRun ∧
            ¬framework.fullNumericalDetailsPublishedInPaper
              framework.selectedRun

def QualifiedConclusion
    (framework : KdVFramework T) : Prop :=
  framework.SolitonFormationResult ∧
    framework.InteractionResult ∧
      framework.NearRecurrenceResult ∧
        framework.thermalizationExpectedOnlyAfterExtremelyLongTimesOrNever
            framework.selectedRun ∧
          framework.ScopeAssessment

theorem paper_conclusion_retains_numerical_interpretive_and_asymptotic_scope
    (framework : KdVFramework T)
    (formation : framework.SolitonFormationResult)
    (interaction : framework.InteractionResult)
    (recurrence : framework.NearRecurrenceResult)
    (thermalization :
      framework.thermalizationExpectedOnlyAfterExtremelyLongTimesOrNever
        framework.selectedRun)
    (scope : framework.ScopeAssessment) :
    framework.QualifiedConclusion :=
  ⟨formation, interaction, recurrence, thermalization, scope⟩

/--
Zabusky and Kruskal's joining source retains the actual nonlinear dispersive
KdV equation, period-two cosine data, isolated sech-squared pulse and its
width/speed formulas, rectangular stable finite-difference scheme, exact
discrete momentum but only approximate numerical energy conservation,
formation and focusing of independently identified solitons, actual selected
waveform reconstruction, worse second recurrence, and unresolved collision,
exact-recurrence, numerical-detail, and asymptotic-thermalization claims.
-/
def zabuskyKruskalPredictionNearReturnHandoffDerivationObtains
    (framework : KdVFramework T) :
    ZabuskyKruskalPredictionNearReturnHandoffDerivation → Prop
  | .periodicKdVApproximateEnergyEightSolitonFocusingAndImperfectReturn =>
      framework.zabuskyKruskalValidatedNearReturnDerivationObtains
          .periodicKdVValidationSolitonFocusingAndWaveformReconstruction ∧
        framework.EquationOneKdVEvolutionFormulaAt ∧
          framework.EquationFivePeriodicCosineInitialConditionAt ∧
            framework.EquationTwoThroughFourIsolatedPulseFormulaBundleAt ∧
              framework.oneDimensionalPeriodicDomain
                  framework.selectedSystem ∧
                framework.periodNormalizedToTwo framework.selectedSystem ∧
                  framework.dispersionParameter framework.selectedRun =
                      (22 : Real) / 1000 ∧
                    framework.rectangularFiniteDifferenceSchemeUsed
                        framework.selectedRun ∧
                      framework.stableNumericalRun framework.selectedRun ∧
                        framework.momentumExactlyConserved
                            framework.selectedRun ∧
                          framework.energyConservedToFiveSignificantFigures
                              framework.selectedRun ∧
                            framework.reliableForWaveProfilesAndTrajectories
                                framework.selectedRun ∧
                              framework.nonlinearSteepeningObserved
                                  framework.selectedRun ∧
                                framework.dispersiveOscillationsPreventDiscontinuity
                                    framework.selectedRun ∧
                                  framework.separatedPulseTrainForms
                                      framework.selectedRun ∧
                                    framework.observedCalculatedWidthsAgreeForFirstSeven
                                        framework.selectedRun ∧
                                      framework.observedCalculatedVelocitiesAgreeForFirstSeven
                                          framework.selectedRun ∧
                                        (∀ pulse,
                                          framework.trainMember
                                              framework.selectedRun pulse →
                                            framework.identifiedAsSoliton
                                              framework.selectedRun pulse) ∧
                                          framework.overlapIsNonlinearRatherThanLinearSuperposition
                                              framework.selectedRun ∧
                                            (¬framework.closeInteractionMechanismResolved
                                              framework.selectedRun) ∧
                                              framework.trajectoriesSupportCommonFocus
                                                  framework.selectedRun
                                                    framework.recurrenceTime ∧
                                                framework.solitonsArriveAlmostInPhase
                                                    framework.selectedRun
                                                      framework.recurrenceTime ∧
                                                  framework.solitonFocusingExplainsNearReconstruction
                                                      framework.selectedRun ∧
                                                    framework.evolves
                                                        framework.recurrenceTime
                                                          (framework.stateAt
                                                            framework.selectedRun
                                                              framework.initialTime)
                                                          (framework.stateAt
                                                            framework.selectedRun
                                                              framework.recurrenceTime) ∧
                                                      framework.profileNear
                                                          (framework.stateAt
                                                            framework.selectedRun
                                                              framework.initialTime)
                                                          (framework.stateAt
                                                            framework.selectedRun
                                                              framework.recurrenceTime) ∧
                                                        framework.ScopeAssessment

/--
The source-selected actual recurrence state is the same reported value in
both composed models. The formal join retains KdV nonlinearity/dispersion,
distinct exact-momentum and approximate-energy checks, isolated-pulse
formulas, unresolved nonlinear interactions, imperfect phase focusing, and
the explicitly limited finite-time interpretation.
-/
theorem
    periodic_kdv_soliton_focusing_and_imperfect_waveform_realize_source_sensitive_near_return
    (framework : KdVFramework T)
    (source :
      framework.zabuskyKruskalValidatedNearReturnDerivationObtains
        .periodicKdVValidationSolitonFocusingAndWaveformReconstruction)
    (scope : framework.ScopeAssessment) :
    (framework.toValidatedNumericalNearReturnContext
      (framework.stateAt framework.selectedRun framework.recurrenceTime))
      |>.SourceSensitivePredictionSupportedNumericalNearReturnAt
        (framework.validatedNumericalModel
          (framework.stateAt framework.selectedRun framework.recurrenceTime))
          (framework.validatedNumericalNearReturnModel
            (framework.stateAt framework.selectedRun framework.recurrenceTime))
          .periodicKdVValidationSolitonFocusingAndWaveformReconstruction
          framework.zabuskyKruskalValidatedNearReturnDerivationObtains
          .periodicKdVValidationSolitonFocusingAndWaveformReconstruction
          framework.zabuskyKruskalValidatedNearReturnDerivationObtains
          .periodicKdVApproximateEnergyEightSolitonFocusingAndImperfectReturn
          framework.zabuskyKruskalPredictionNearReturnHandoffDerivationObtains := by
  let finalState :=
    framework.stateAt framework.selectedRun framework.recurrenceTime
  let nearContext :=
    framework.toValidatedNumericalNearReturnContext finalState
  let nearModel := framework.validatedNumericalNearReturnModel finalState
  rcases source with
    ⟨protocol, validation, reliability, isolatedSetup,
      isolatedCalculation, isolatedInterpretation, formationCalculation,
      identification, interactionCalculation, unresolved, focusing,
      nearInterpretation, positive⟩
  have sourceRealized :
      framework.zabuskyKruskalValidatedNearReturnDerivationObtains
        .periodicKdVValidationSolitonFocusingAndWaveformReconstruction :=
    ⟨protocol, validation, reliability, isolatedSetup,
      isolatedCalculation, isolatedInterpretation, formationCalculation,
      identification, interactionCalculation, unresolved, focusing,
      nearInterpretation, positive⟩
  have validated :=
    framework.protocol_checks_and_bridge_establish_validated_kdv_run
      protocol validation reliability
  have isolatedFormulas :=
    framework.isolated_soliton_calculation_retains_equations_two_through_four
      isolatedSetup isolatedCalculation
  have isolated :=
    framework.stationary_reduction_and_profile_calculations_fix_width_and_speed
      isolatedSetup isolatedCalculation isolatedInterpretation isolatedFormulas
  have formationDetails := formationCalculation validated
  have formation :=
    framework.validated_evolution_and_isolated_profile_identify_the_soliton_train
      validated isolated formationCalculation identification
  have interaction :=
    framework.interacting_pulses_preserve_identity_with_unresolved_overlap_mechanism
      validated formation interactionCalculation unresolved
  have focus := focusing validated formation interaction
  have reconstruction :=
    nearInterpretation focus.1 focus.2 interaction
  have nearSetup :
      nearContext.NumericalNearReturnSetupAt nearModel :=
    (framework.periodic_kdv_regime_realizes_selected_near_return_setup
      isolatedSetup.1 positive finalState).2
  have sharedProtocol : nearModel.numericalProtocol nearModel.run :=
    ⟨rfl, protocol⟩
  have sharedValidation : nearContext.ValidationCalculationAt nearModel := by
    intro actualProtocol
    have checks := validation actualProtocol.2
    exact ⟨rfl, checks.1, checks.2⟩
  have sharedReliability :
      nearContext.ValidationInterpretationBridgeAt nearModel := by
    intro actualProtocol checks
    exact
      ⟨rfl, rfl,
        reliability actualProtocol.2 checks.2.1 checks.2.2⟩
  have sharedReturn : nearContext.NearReturnCalculationAt nearModel := by
    intro _reliable
    exact ⟨reconstruction.2.1, reconstruction.2.2⟩
  have nearRoute :=
    nearContext.setup_validation_and_return_calculation_make_route_applicable
      (framework.validated_near_return_model_retains_paper_semantics
        finalState)
      nearSetup sharedProtocol sharedValidation sharedReliability sharedReturn
  have predictionRoute :=
    nearContext.near_return_route_realizes_validated_numerical_prediction_route
      nearRoute
  have predictionExplanation :=
    nearContext.toValidatedNumericalPredictionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_prediction_explanation
        ZabuskyKruskalValidatedNearReturnDerivation.periodicKdVValidationSolitonFocusingAndWaveformReconstruction
          framework.zabuskyKruskalValidatedNearReturnDerivationObtains
            sourceRealized predictionRoute
  have returnExplanation :=
    nearContext
      |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_near_return_explanation
        ZabuskyKruskalValidatedNearReturnDerivation.periodicKdVValidationSolitonFocusingAndWaveformReconstruction
          framework.zabuskyKruskalValidatedNearReturnDerivationObtains
            sourceRealized nearRoute
  have handoff :
      framework.zabuskyKruskalPredictionNearReturnHandoffDerivationObtains
        .periodicKdVApproximateEnergyEightSolitonFocusingAndImperfectReturn :=
    ⟨sourceRealized, isolatedSetup.1.2.2.2.2.2,
      protocol.2.2.2.2, isolatedFormulas, isolatedSetup.1.2.1,
      isolatedSetup.1.2.2.1, protocol.2.1, protocol.2.2.1,
      protocol.2.2.2.1, validated.2.1, validated.2.2.1,
      validated.2.2.2, formation.1, formation.2.1,
      formation.2.2.1, formationDetails.2.2.2.1,
      formationDetails.2.2.2.2, formation.2.2.2,
      interaction.2.1, unresolved, focus.1, focus.2,
      reconstruction.1, reconstruction.2.1, reconstruction.2.2,
      scope⟩
  exact
    nearContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_numerical_near_return
        ZabuskyKruskalValidatedNearReturnDerivation.periodicKdVValidationSolitonFocusingAndWaveformReconstruction
        framework.zabuskyKruskalValidatedNearReturnDerivationObtains
        ZabuskyKruskalValidatedNearReturnDerivation.periodicKdVValidationSolitonFocusingAndWaveformReconstruction
        framework.zabuskyKruskalValidatedNearReturnDerivationObtains
        ZabuskyKruskalPredictionNearReturnHandoffDerivation.periodicKdVApproximateEnergyEightSolitonFocusingAndImperfectReturn
        framework.zabuskyKruskalPredictionNearReturnHandoffDerivationObtains
        (framework.validated_numerical_model_retains_paper_semantics
          finalState)
        (framework.validated_near_return_model_retains_paper_semantics
          finalState)
        rfl
        (nearContext
          |>.applicable_route_establishes_validated_numerical_near_return
            nearRoute).2
        predictionExplanation returnExplanation handoff

namespace Countermodels

structure ReducedKdVEvolutionReadout where
  fieldValue : Real
  timeDerivativeValue : Real
  spatialDerivativeValue : Real
  thirdSpatialDerivativeValue : Real
  dispersionValue : Real

def HasNonlinearSteepeningAt
    (readout : ReducedKdVEvolutionReadout) : Prop :=
  readout.fieldValue * readout.spatialDerivativeValue ≠ 0

def HasDispersiveCurvatureAt
    (readout : ReducedKdVEvolutionReadout) : Prop :=
  0 < readout.dispersionValue ∧
    readout.thirdSpatialDerivativeValue ≠ 0

def HasOriginalKdVBalanceAt
    (readout : ReducedKdVEvolutionReadout) : Prop :=
  readout.timeDerivativeValue +
      readout.fieldValue * readout.spatialDerivativeValue +
      readout.dispersionValue ^ 2 *
        readout.thirdSpatialDerivativeValue = 0

def HasInviscidSteepeningBalanceAt
    (readout : ReducedKdVEvolutionReadout) : Prop :=
  readout.timeDerivativeValue +
    readout.fieldValue * readout.spatialDerivativeValue = 0

def HasLinearDispersiveBalanceAt
    (readout : ReducedKdVEvolutionReadout) : Prop :=
  readout.timeDerivativeValue +
    readout.dispersionValue ^ 2 *
      readout.thirdSpatialDerivativeValue = 0

def inviscidSteepeningWithoutKdV : ReducedKdVEvolutionReadout where
  fieldValue := 2
  timeDerivativeValue := -2
  spatialDerivativeValue := 1
  thirdSpatialDerivativeValue := 1
  dispersionValue := 1

theorem inviscid_steepening_does_not_supply_original_dispersive_equation :
    HasNonlinearSteepeningAt inviscidSteepeningWithoutKdV ∧
      HasDispersiveCurvatureAt inviscidSteepeningWithoutKdV ∧
        HasInviscidSteepeningBalanceAt inviscidSteepeningWithoutKdV ∧
          ¬HasOriginalKdVBalanceAt inviscidSteepeningWithoutKdV := by
  norm_num [HasNonlinearSteepeningAt, HasDispersiveCurvatureAt,
    HasInviscidSteepeningBalanceAt, HasOriginalKdVBalanceAt,
    inviscidSteepeningWithoutKdV]

def linearDispersionWithoutKdV : ReducedKdVEvolutionReadout where
  fieldValue := 2
  timeDerivativeValue := -1
  spatialDerivativeValue := 1
  thirdSpatialDerivativeValue := 1
  dispersionValue := 1

theorem linear_dispersion_does_not_supply_original_nonlinear_equation :
    HasNonlinearSteepeningAt linearDispersionWithoutKdV ∧
      HasDispersiveCurvatureAt linearDispersionWithoutKdV ∧
        HasLinearDispersiveBalanceAt linearDispersionWithoutKdV ∧
          ¬HasOriginalKdVBalanceAt linearDispersionWithoutKdV := by
  constructor
  · norm_num [HasNonlinearSteepeningAt, linearDispersionWithoutKdV]
  constructor
  · norm_num [HasDispersiveCurvatureAt, linearDispersionWithoutKdV]
  constructor
  · norm_num [HasLinearDispersiveBalanceAt, linearDispersionWithoutKdV]
  · intro balance
    norm_num [HasOriginalKdVBalanceAt, linearDispersionWithoutKdV] at balance
    have distinct : (1 : Real) + 1 ≠ 0 := by norm_num
    exact distinct balance

structure ReducedPeriodicInitialProfileReadout where
  profileValueAt : Real → Real

def HasPeriodTwoAt
    (readout : ReducedPeriodicInitialProfileReadout) : Prop :=
  ∀ position,
    readout.profileValueAt (position + 2) =
      readout.profileValueAt position

def HasUnitAmplitudeAt
    (readout : ReducedPeriodicInitialProfileReadout) : Prop :=
  ∃ position, readout.profileValueAt position = 1

def HasSourceCosineInitialProfileAt
    (readout : ReducedPeriodicInitialProfileReadout) : Prop :=
  ∀ position,
    readout.profileValueAt position = Real.cos (Real.pi * position)

noncomputable def phaseReversedPeriodicCosine :
    ReducedPeriodicInitialProfileReadout where
  profileValueAt position := -Real.cos (Real.pi * position)

theorem periodic_unit_amplitude_profile_does_not_fix_source_cosine_phase :
    HasPeriodTwoAt phaseReversedPeriodicCosine ∧
      HasUnitAmplitudeAt phaseReversedPeriodicCosine ∧
        ¬HasSourceCosineInitialProfileAt phaseReversedPeriodicCosine := by
  constructor
  · intro position
    simp only [phaseReversedPeriodicCosine]
    congr 1
    rw [mul_add]
    have angle : Real.pi * 2 = 2 * Real.pi := by ring
    rw [angle, Real.cos_add_two_pi]
  constructor
  · refine ⟨1, ?_⟩
    simp [phaseReversedPeriodicCosine, Real.cos_pi]
  · intro source
    have origin := source 0
    norm_num [HasSourceCosineInitialProfileAt,
      phaseReversedPeriodicCosine] at origin

structure ReducedIsolatedPulseFormulaModel where
  dispersionValue : Real
  backgroundValue : Real
  peakValue : Real
  amplitudeContrastValue : Real
  profileAtCenterValue : Real
  widthValue : Real
  speedValue : Real

def hasNamedIsolatedPulse
    (model : ReducedIsolatedPulseFormulaModel) : Prop :=
  0 < model.dispersionValue ∧
    model.backgroundValue < model.peakValue ∧
      model.profileAtCenterValue = model.peakValue ∧
        0 < model.widthValue

def retainsEquationsTwoThroughFour
    (model : ReducedIsolatedPulseFormulaModel) : Prop :=
  model.amplitudeContrastValue =
      model.peakValue - model.backgroundValue ∧
    model.profileAtCenterValue = model.peakValue ∧
      model.widthValue ^ 2 * model.amplitudeContrastValue =
          12 * model.dispersionValue ^ 2 ∧
        model.speedValue =
          model.backgroundValue + model.amplitudeContrastValue / 3

def wrongIsolatedPulseFormulaModel : ReducedIsolatedPulseFormulaModel :=
  { dispersionValue := 1
    backgroundValue := 0
    peakValue := 3
    amplitudeContrastValue := 3
    profileAtCenterValue := 3
    widthValue := 1
    speedValue := 0 }

theorem named_isolated_pulse_does_not_supply_equations_two_through_four :
    hasNamedIsolatedPulse wrongIsolatedPulseFormulaModel ∧
      ¬retainsEquationsTwoThroughFour
        wrongIsolatedPulseFormulaModel := by
  norm_num [hasNamedIsolatedPulse, retainsEquationsTwoThroughFour,
    wrongIsolatedPulseFormulaModel]

noncomputable def completeIsolatedPulseFormulaModel :
    ReducedIsolatedPulseFormulaModel where
  dispersionValue := 1
  backgroundValue := 0
  peakValue := 3
  amplitudeContrastValue := 3
  profileAtCenterValue := 3
  widthValue := 2
  speedValue := 1

structure ReducedZKNumericalEvidenceReadout where
  pulseCountValue : Nat
  widthComparisonResidualValue : Real
  speedComparisonResidualValue : Real
  widthComparisonToleranceValue : Real
  speedComparisonToleranceValue : Real
  closeInteractionResidualValue : Real
  momentumDriftValue : Real
  energyDriftValue : Real
  energyCheckToleranceValue : Real
  recurrenceTimeValue : Real
  firstProfileResidualValue : Real
  secondProfileResidualValue : Real
  profileReturnToleranceValue : Real
  fullStateResidualValue : Real
  asymptoticEquipartitionDeficitValue : Real

namespace ReducedZKNumericalEvidenceReadout

def HasInteractingPulseIdentificationAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  0 < readout.pulseCountValue ∧
    |readout.widthComparisonResidualValue| ≤
        readout.widthComparisonToleranceValue ∧
      |readout.speedComparisonResidualValue| ≤
        readout.speedComparisonToleranceValue

def HasResolvedCloseInteractionAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  readout.closeInteractionResidualValue = 0

def HasExactlyConservedMomentumAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  readout.momentumDriftValue = 0

def HasFiveSignificantFigureEnergyCheckAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  readout.energyCheckToleranceValue = 1 / 100000 ∧
    |readout.energyDriftValue| ≤ readout.energyCheckToleranceValue

def HasExactlyConservedNumericalEnergyAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  readout.energyDriftValue = 0

def HasProfileNearRecurrenceAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  0 < readout.recurrenceTimeValue ∧
    0 < readout.profileReturnToleranceValue ∧
      |readout.firstProfileResidualValue| ≤
          readout.profileReturnToleranceValue ∧
        readout.firstProfileResidualValue <
          readout.secondProfileResidualValue

def HasExactFullStateRecurrenceAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  readout.fullStateResidualValue = 0

def HasAsymptoticNonthermalizationAt
    (readout : ReducedZKNumericalEvidenceReadout) : Prop :=
  0 < readout.asymptoticEquipartitionDeficitValue

end ReducedZKNumericalEvidenceReadout

open ReducedZKNumericalEvidenceReadout

noncomputable def isolatedOnlyZKReadout :
    ReducedZKNumericalEvidenceReadout where
  pulseCountValue := 0
  widthComparisonResidualValue := 1
  speedComparisonResidualValue := 1
  widthComparisonToleranceValue := 1 / 100
  speedComparisonToleranceValue := 1 / 5
  closeInteractionResidualValue := 1
  momentumDriftValue := 0
  energyDriftValue := 1 / 100000
  energyCheckToleranceValue := 1 / 100000
  recurrenceTimeValue := 304 / 10
  firstProfileResidualValue := 1 / 100
  secondProfileResidualValue := 2 / 100
  profileReturnToleranceValue := 1 / 100
  fullStateResidualValue := 1
  asymptoticEquipartitionDeficitValue := 0

noncomputable def qualifiedZKNumericalEvidenceReadout :
    ReducedZKNumericalEvidenceReadout :=
  { isolatedOnlyZKReadout with
      pulseCountValue := 8
      widthComparisonResidualValue := 1 / 100
      speedComparisonResidualValue := 1 / 5 }

theorem isolated_profile_calculation_does_not_identify_interacting_pulses :
    retainsEquationsTwoThroughFour completeIsolatedPulseFormulaModel ∧
      ¬isolatedOnlyZKReadout.HasInteractingPulseIdentificationAt := by
  norm_num [retainsEquationsTwoThroughFour,
    HasInteractingPulseIdentificationAt,
    completeIsolatedPulseFormulaModel, isolatedOnlyZKReadout]

theorem calculated_pulse_train_does_not_resolve_close_interaction :
    qualifiedZKNumericalEvidenceReadout.HasInteractingPulseIdentificationAt ∧
      ¬qualifiedZKNumericalEvidenceReadout.HasResolvedCloseInteractionAt := by
  norm_num [HasInteractingPulseIdentificationAt,
    HasResolvedCloseInteractionAt, qualifiedZKNumericalEvidenceReadout,
    isolatedOnlyZKReadout]

theorem exact_momentum_conservation_does_not_make_numerical_energy_exact :
    qualifiedZKNumericalEvidenceReadout.HasExactlyConservedMomentumAt ∧
      HasFiveSignificantFigureEnergyCheckAt
          qualifiedZKNumericalEvidenceReadout ∧
        ¬HasExactlyConservedNumericalEnergyAt
          qualifiedZKNumericalEvidenceReadout := by
  norm_num [HasExactlyConservedMomentumAt,
    HasFiveSignificantFigureEnergyCheckAt,
    HasExactlyConservedNumericalEnergyAt,
    qualifiedZKNumericalEvidenceReadout, isolatedOnlyZKReadout]

theorem profile_reconstruction_does_not_establish_exact_state_recurrence :
    qualifiedZKNumericalEvidenceReadout.HasProfileNearRecurrenceAt ∧
      ¬qualifiedZKNumericalEvidenceReadout.HasExactFullStateRecurrenceAt := by
  norm_num [HasProfileNearRecurrenceAt, HasExactFullStateRecurrenceAt,
    qualifiedZKNumericalEvidenceReadout, isolatedOnlyZKReadout]

theorem finite_numerical_recurrence_does_not_exclude_thermalization :
    qualifiedZKNumericalEvidenceReadout.HasProfileNearRecurrenceAt ∧
      ¬qualifiedZKNumericalEvidenceReadout.HasAsymptoticNonthermalizationAt := by
  norm_num [HasProfileNearRecurrenceAt, HasAsymptoticNonthermalizationAt,
    qualifiedZKNumericalEvidenceReadout, isolatedOnlyZKReadout]

end Countermodels

end KdVFramework

end PhysicsLogic.Papers.ZabuskyKruskal1965
