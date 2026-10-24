import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Solitary Traveling Waves

Korteweg-de Vries 1895 and Zabusky-Kruskal 1965 independently use the same
narrow technical inference. A nonlinear dispersive wave equation is valid for
a selected system and regime. In a stationary moving frame, a pulse approaches
a background away from its center. A paper-local stationary substitution
produces a reduced equation. Separate calculations then supply a localized
profile with selected amplitude and width, an amplitude-width relation, and
an amplitude-speed relation. A final interpretation identifies the result as
a shape-preserving solitary traveling wave.

The shared component stops there. It does not define the KdV equation, water
waves, capillarity, cnoidal waves, numerical pulse trains, nonlinear
interaction, recurrence, integrability, inverse scattering, or a generic
notion of soliton.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence

universe
  uDescription uSystem uEquation uPulse uFrame uBackground uAmplitude
  uWidth uSpeed uRegime uTheory uWorld uDerivation

/--
Data selected for one solitary-wave calculation. The reduced equation,
amplitude, width, and speed are proof-free paper-local values. Besides the
eleven selected physical indices, the model retains all eleven proposition-valued
relation families used by the shared route. No field stores a proof of
equation validity, reduction, localization, a parameter relation, or
solitary-wave behavior.
-/
structure SolitaryTravelingWaveModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  description : Description
  system : System
  equation : Equation
  reducedEquation : Equation
  pulse : Pulse
  frame : Frame
  background : Background
  amplitude : Amplitude
  width : Width
  speed : Speed
  regime : Regime
  descriptionValidAt : Description → Regime → Prop
  equationDescribesSystemAt : Equation → System → Regime → Prop
  nonlinearDispersiveEquationAt : Equation → System → Regime → Prop
  stationaryMovingFrameSelectedAt :
    Frame → Equation → System → Regime → Prop
  pulseApproachesBackgroundAt :
    Pulse → Background → Frame → System → Regime → Prop
  pulseHasNonzeroBackgroundContrastAt :
    Pulse → Amplitude → Background → Frame → System → Regime → Prop
  stationaryEquationReducedAt :
    Equation → Equation → Frame → System → Regime → Prop
  localizedPulseProfileObtainedAt :
    Pulse → Amplitude → Width → Equation → Equation →
      Frame → Background → System → Regime → Prop
  amplitudeWidthRelationObtainedAt :
    Amplitude → Width → Pulse → Equation → Equation →
      Frame → Background → System → Regime → Prop
  amplitudeSpeedRelationObtainedAt :
    Amplitude → Speed → Pulse → Equation → Equation →
      Frame → Background → System → Regime → Prop
  shapePreservingSolitaryWaveAt :
    Pulse → Speed → Equation → Frame → Background →
      System → Regime → Prop

/-- The selected full nonlinear-wave description before stationary reduction. -/
structure FullDispersiveWaveDescription
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Regime : Type uRegime) where
  description : Description
  system : System
  equation : Equation
  pulse : Pulse
  frame : Frame
  background : Background
  regime : Regime

/-- The selected stationary profile description after equation reduction. -/
structure ReducedSolitaryProfileDescription
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  system : System
  reducedEquation : Equation
  pulse : Pulse
  frame : Frame
  background : Background
  amplitude : Amplitude
  width : Width
  speed : Speed
  regime : Regime

/-- The paper-local physical behavior exhibited by the reduced profile. -/
structure ShapePreservingPulseBehavior
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  system : System
  equation : Equation
  pulse : Pulse
  frame : Frame
  background : Background
  speed : Speed
  regime : Regime

/--
The exact stationary nonlinear-dispersive construction used to explain one
selected pulse. This proof-free constraint retains the full equation,
reduction, profile, and parameter selection without storing any route proof.
-/
structure StationaryNonlinearDispersivePulseConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  description : Description
  system : System
  equation : Equation
  reducedEquation : Equation
  pulse : Pulse
  frame : Frame
  background : Background
  amplitude : Amplitude
  width : Width
  speed : Speed
  regime : Regime

/-!
The source-sensitive reduction retains the stationary construction together
with one typed paper-local derivation and its proposition-valued realization
relation. It stores no setup, profile, parameter, or shape-preservation proof.
-/
structure SolitaryWaveDerivationSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  stationaryConstruction :
    StationaryNonlinearDispersivePulseConstraint
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated physical phenomenon explained by the stationary construction:
one nontrivial localized pulse has selected amplitude, width, and speed and
propagates without changing shape in the selected regime.
-/
structure LocalizedShapePreservingPulsePhenomenon
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  system : System
  equation : Equation
  pulse : Pulse
  frame : Frame
  background : Background
  amplitude : Amplitude
  width : Width
  speed : Speed
  regime : Regime

namespace SolitaryTravelingWaveModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Equation : Type uEquation}
  {Pulse : Type uPulse}
  {Frame : Type uFrame}
  {Background : Type uBackground}
  {Amplitude : Type uAmplitude}
  {Width : Type uWidth}
  {Speed : Type uSpeed}
  {Regime : Type uRegime}
  (model :
    SolitaryTravelingWaveModel
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime)

/--
The actual equation, moving-frame, and asymptotic-background setup at one
proof-free solitary-wave model.
-/
def SolitaryWaveSetup : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.equationDescribesSystemAt
        model.equation model.system model.regime ∧
      model.nonlinearDispersiveEquationAt
          model.equation model.system model.regime ∧
        model.stationaryMovingFrameSelectedAt
            model.frame model.equation model.system model.regime ∧
          model.pulseApproachesBackgroundAt
            model.pulse model.background model.frame
              model.system model.regime

/--
A localized profile is model-natively nontrivial only when the profile is
actually obtained and its selected amplitude actually has nonzero contrast
with the asymptotic background.
-/
def NontrivialLocalizedProfile : Prop :=
  model.localizedPulseProfileObtainedAt
      model.pulse model.amplitude model.width model.equation
        model.reducedEquation model.frame model.background
          model.system model.regime ∧
    model.pulseHasNonzeroBackgroundContrastAt
      model.pulse model.amplitude model.background model.frame
        model.system model.regime

/--
The complete realized solitary-traveling-wave result at one proof-free model.

This direct proposition is stronger than the implication-valued calculation
contracts: the setup, stationary reduction, nontrivial localized profile,
amplitude-width relation, amplitude-speed relation, and shape-preserving
interpretation all actually hold at the model's own selected data.
-/
def NonvacuousSolitaryTravelingWaveAt : Prop :=
  model.SolitaryWaveSetup ∧
    model.stationaryEquationReducedAt
        model.reducedEquation model.equation model.frame
          model.system model.regime ∧
      model.NontrivialLocalizedProfile ∧
        model.amplitudeWidthRelationObtainedAt
          model.amplitude model.width model.pulse model.equation
            model.reducedEquation model.frame model.background
              model.system model.regime ∧
          model.amplitudeSpeedRelationObtainedAt
            model.amplitude model.speed model.pulse model.equation
              model.reducedEquation model.frame model.background
                model.system model.regime ∧
            model.shapePreservingSolitaryWaveAt
              model.pulse model.speed model.equation model.frame
                model.background model.system model.regime

/-- The exact selected nonlinear equation, pulse ansatz, and physical scope. -/
def selectedFullDispersiveWaveDescription :
    FullDispersiveWaveDescription
      Description System Equation Pulse Frame Background Regime where
  description := model.description
  system := model.system
  equation := model.equation
  pulse := model.pulse
  frame := model.frame
  background := model.background
  regime := model.regime

/-- The exact stationary reduction and its calculated profile parameters. -/
def selectedReducedSolitaryProfileDescription :
    ReducedSolitaryProfileDescription
      System Equation Pulse Frame Background Amplitude Width Speed Regime where
  system := model.system
  reducedEquation := model.reducedEquation
  pulse := model.pulse
  frame := model.frame
  background := model.background
  amplitude := model.amplitude
  width := model.width
  speed := model.speed
  regime := model.regime

/-- The selected shape-preserving pulse behavior. -/
def selectedShapePreservingPulseBehavior :
    ShapePreservingPulseBehavior
      System Equation Pulse Frame Background Speed Regime where
  system := model.system
  equation := model.equation
  pulse := model.pulse
  frame := model.frame
  background := model.background
  speed := model.speed
  regime := model.regime

/-- The exact proof-free stationary construction selected by this model. -/
def selectedStationaryNonlinearDispersivePulseConstraint :
    StationaryNonlinearDispersivePulseConstraint
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime where
  description := model.description
  system := model.system
  equation := model.equation
  reducedEquation := model.reducedEquation
  pulse := model.pulse
  frame := model.frame
  background := model.background
  amplitude := model.amplitude
  width := model.width
  speed := model.speed
  regime := model.regime

/-- The exact source-sensitive derivation constraint selected by this model. -/
def selectedSolitaryWaveDerivationSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SolitaryWaveDerivationSourceConstraint
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime Derivation where
  stationaryConstruction :=
    model.selectedStationaryNonlinearDispersivePulseConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact amplitude-indexed pulse phenomenon selected by this model. -/
def selectedLocalizedShapePreservingPulsePhenomenon :
    LocalizedShapePreservingPulsePhenomenon
      System Equation Pulse Frame Background Amplitude Width Speed Regime where
  system := model.system
  equation := model.equation
  pulse := model.pulse
  frame := model.frame
  background := model.background
  amplitude := model.amplitude
  width := model.width
  speed := model.speed
  regime := model.regime

/-- Direct occurrence of the complete selected pulse phenomenon. -/
def SelectedLocalizedShapePreservingPulsePhenomenonAt : Prop :=
  model.NontrivialLocalizedProfile ∧
    model.amplitudeWidthRelationObtainedAt
        model.amplitude model.width model.pulse model.equation
          model.reducedEquation model.frame model.background
            model.system model.regime ∧
      model.amplitudeSpeedRelationObtainedAt
          model.amplitude model.speed model.pulse model.equation
            model.reducedEquation model.frame model.background
              model.system model.regime ∧
        model.shapePreservingSolitaryWaveAt
          model.pulse model.speed model.equation model.frame
            model.background model.system model.regime

/--
Derivational semantics for the stationary solitary-wave construction.
Realization requires the inhabited nonlinear-wave setup and performed
stationary reduction. Micro support requires a nontrivial localized profile
and both calculated parameter relations. Macro exhibition requires the
separate physical shape-preserving-wave interpretation.
-/
def toDerivationalReductionContext :
    RealizationContext
      (FullDispersiveWaveDescription
        Description System Equation Pulse Frame Background Regime)
      (ReducedSolitaryProfileDescription
        System Equation Pulse Frame Background Amplitude Width Speed Regime)
      (ShapePreservingPulseBehavior
        System Equation Pulse Frame Background Speed Regime) where
  realizes := fun micro macroDescription =>
    micro = model.selectedFullDispersiveWaveDescription ∧
      macroDescription = model.selectedReducedSolitaryProfileDescription ∧
        model.SolitaryWaveSetup ∧
          model.stationaryEquationReducedAt
            model.reducedEquation model.equation model.frame
              model.system model.regime
  microSupports := fun micro behavior =>
    micro = model.selectedFullDispersiveWaveDescription ∧
      behavior = model.selectedShapePreservingPulseBehavior ∧
        model.NontrivialLocalizedProfile ∧
          model.amplitudeWidthRelationObtainedAt
              model.amplitude model.width model.pulse model.equation
                model.reducedEquation model.frame model.background
                  model.system model.regime ∧
            model.amplitudeSpeedRelationObtainedAt
              model.amplitude model.speed model.pulse model.equation
                model.reducedEquation model.frame model.background
                  model.system model.regime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedReducedSolitaryProfileDescription ∧
      behavior = model.selectedShapePreservingPulseBehavior ∧
        model.shapePreservingSolitaryWaveAt
          model.pulse model.speed model.equation model.frame
            model.background model.system model.regime

/--
One actual full/reduced description pair, its profile support, the universal
derivation bridge, and the exhibited shape-preserving behavior.
-/
def DirectSolitaryWaveDerivationalReductionAt : Prop :=
  model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedFullDispersiveWaveDescription
          model.selectedReducedSolitaryProfileDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedFullDispersiveWaveDescription
            model.selectedShapePreservingPulseBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
          model.selectedReducedSolitaryProfileDescription
            model.selectedShapePreservingPulseBehavior

/-!
This source-sensitive realization uses the typed derivation constraint as its
micro side. The macrodescription and pulse behavior remain unchanged, so a
common localized profile does not identify the Korteweg-de Vries hydrodynamic
derivation with Zabusky-Kruskal's isolated-pulse calculation.
-/
def toSourceSensitiveDerivationalReductionContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (SolitaryWaveDerivationSourceConstraint
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime Derivation)
      (ReducedSolitaryProfileDescription
        System Equation Pulse Frame Background Amplitude Width Speed Regime)
      (ShapePreservingPulseBehavior
        System Equation Pulse Frame Background Speed Regime) where
  realizes := fun source macroDescription =>
    source =
        model.selectedSolitaryWaveDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      macroDescription = model.selectedReducedSolitaryProfileDescription ∧
        model.SolitaryWaveSetup ∧
          model.stationaryEquationReducedAt
            model.reducedEquation model.equation model.frame
              model.system model.regime
  microSupports := fun source behavior =>
    source =
        model.selectedSolitaryWaveDerivationSourceConstraint
          sourceDerivation derivationObtains ∧
      behavior = model.selectedShapePreservingPulseBehavior ∧
        derivationObtains sourceDerivation ∧
          model.NontrivialLocalizedProfile ∧
            model.amplitudeWidthRelationObtainedAt
                model.amplitude model.width model.pulse model.equation
                  model.reducedEquation model.frame model.background
                    model.system model.regime ∧
              model.amplitudeSpeedRelationObtainedAt
                model.amplitude model.speed model.pulse model.equation
                  model.reducedEquation model.frame model.background
                    model.system model.regime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedReducedSolitaryProfileDescription ∧
      behavior = model.selectedShapePreservingPulseBehavior ∧
        model.shapePreservingSolitaryWaveAt
          model.pulse model.speed model.equation model.frame
            model.background model.system model.regime

/-- One source-sensitive solitary-wave derivational reduction. -/
def DirectSourceSolitaryWaveDerivationalReductionAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedSolitaryWaveDerivationSourceConstraint
          sourceDerivation derivationObtains)
        model.selectedReducedSolitaryProfileDescription ∧
      sourceContext.microSupports
          (model.selectedSolitaryWaveDerivationSourceConstraint
            sourceDerivation derivationObtains)
          model.selectedShapePreservingPulseBehavior ∧
        sourceContext.macroExhibits
          model.selectedReducedSolitaryProfileDescription
            model.selectedShapePreservingPulseBehavior

theorem nonvacuous_solitary_wave_realizes_derivational_reduction
    (result : model.NonvacuousSolitaryTravelingWaveAt) :
    model.DirectSolitaryWaveDerivationalReductionAt := by
  rcases result with
    ⟨setup, reduction, nontrivialProfile, widthRelation, speedRelation,
      shapePreserving⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, shapePreserving⟩
  · exact ⟨rfl, rfl, setup, reduction⟩
  · exact
      ⟨rfl, rfl, nontrivialProfile, widthRelation, speedRelation⟩
  · exact ⟨rfl, rfl, shapePreserving⟩

end SolitaryTravelingWaveModel

structure SolitaryTravelingWaveTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    SolitaryTravelingWaveModel
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime

structure SolitaryTravelingWaveWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  world : World
  model :
    SolitaryTravelingWaveModel
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime

inductive SolitaryTravelingWaveClaim where
  | selectedSolitaryTravelingWaveSemantics
  | descriptionValid
  | equationDescribesSystem
  | nonlinearDispersiveEquation
  | stationaryMovingFrame
  | localizedBackgroundCondition
  | solitaryWaveSetup
  | stationaryReductionCalculation
  | reducedStationaryEquation
  | localizedProfileCalculation
  | amplitudeWidthCalculation
  | amplitudeSpeedCalculation
  | solitaryWaveInterpretation
  | localizedProfile
  | nonzeroBackgroundContrast
  | amplitudeWidthRelation
  | amplitudeSpeedRelation
  | shapePreservingSolitaryWave
  | routeApplicable
  | establishedSolitaryTravelingWave
deriving DecidableEq, Repr

structure SolitaryTravelingWaveInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  theoryUsesSolitaryWaveModel :
    Theory →
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime →
      Prop
  solitaryWaveModelRepresentsWorld :
    SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime →
      World → Prop
  theoryClaim :
    Theory →
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime →
      SolitaryTravelingWaveClaim → Prop
  physicalClaim :
    World →
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime →
      SolitaryTravelingWaveClaim → Prop

/--
Shared proposition-valued vocabulary for the solitary-wave inference. Each
paper supplies the physical meaning of every predicate and calculation.
-/
structure SolitaryTravelingWaveContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Equation : Type uEquation)
    (Pulse : Type uPulse)
    (Frame : Type uFrame)
    (Background : Type uBackground)
    (Amplitude : Type uAmplitude)
    (Width : Type uWidth)
    (Speed : Type uSpeed)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedEquation : Equation
  selectedReducedEquation : Equation
  selectedPulse : Pulse
  selectedFrame : Frame
  selectedBackground : Background
  selectedAmplitude : Amplitude
  selectedWidth : Width
  selectedSpeed : Speed
  selectedRegime : Regime
  descriptionValidAt : Description → Regime → Prop
  equationDescribesSystemAt : Equation → System → Regime → Prop
  nonlinearDispersiveEquationAt : Equation → System → Regime → Prop
  stationaryMovingFrameSelectedAt :
    Frame → Equation → System → Regime → Prop
  pulseApproachesBackgroundAt :
    Pulse → Background → Frame → System → Regime → Prop
  pulseHasNonzeroBackgroundContrastAt :
    Pulse → Amplitude → Background → Frame → System → Regime → Prop
  stationaryEquationReducedAt :
    Equation → Equation → Frame → System → Regime → Prop
  localizedPulseProfileObtainedAt :
    Pulse → Amplitude → Width → Equation → Equation →
      Frame → Background → System → Regime → Prop
  amplitudeWidthRelationObtainedAt :
    Amplitude → Width → Pulse → Equation → Equation →
      Frame → Background → System → Regime → Prop
  amplitudeSpeedRelationObtainedAt :
    Amplitude → Speed → Pulse → Equation → Equation →
      Frame → Background → System → Regime → Prop
  shapePreservingSolitaryWaveAt :
    Pulse → Speed → Equation → Frame → Background →
      System → Regime → Prop

namespace SolitaryTravelingWaveContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Equation : Type uEquation}
  {Pulse : Type uPulse}
  {Frame : Type uFrame}
  {Background : Type uBackground}
  {Amplitude : Type uAmplitude}
  {Width : Type uWidth}
  {Speed : Type uSpeed}
  {Regime : Type uRegime}
  (context :
    SolitaryTravelingWaveContext
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime)

def modelAt :
    SolitaryTravelingWaveModel
      Description System Equation Pulse Frame Background Amplitude Width Speed
        Regime :=
  {
    description := context.selectedDescription
    system := context.selectedSystem
    equation := context.selectedEquation
    reducedEquation := context.selectedReducedEquation
    pulse := context.selectedPulse
    frame := context.selectedFrame
    background := context.selectedBackground
    amplitude := context.selectedAmplitude
    width := context.selectedWidth
    speed := context.selectedSpeed
    regime := context.selectedRegime
    descriptionValidAt := context.descriptionValidAt
    equationDescribesSystemAt := context.equationDescribesSystemAt
    nonlinearDispersiveEquationAt :=
      context.nonlinearDispersiveEquationAt
    stationaryMovingFrameSelectedAt :=
      context.stationaryMovingFrameSelectedAt
    pulseApproachesBackgroundAt := context.pulseApproachesBackgroundAt
    pulseHasNonzeroBackgroundContrastAt :=
      context.pulseHasNonzeroBackgroundContrastAt
    stationaryEquationReducedAt := context.stationaryEquationReducedAt
    localizedPulseProfileObtainedAt :=
      context.localizedPulseProfileObtainedAt
    amplitudeWidthRelationObtainedAt :=
      context.amplitudeWidthRelationObtainedAt
    amplitudeSpeedRelationObtainedAt :=
      context.amplitudeSpeedRelationObtainedAt
    shapePreservingSolitaryWaveAt :=
      context.shapePreservingSolitaryWaveAt
  }

/--
The selected solitary-wave calculation retains exactly the context's eleven
route-defining relation families at its eleven explicit physical indices.
-/
def SelectedSolitaryTravelingWaveSemanticsAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  model = context.modelAt

def SolitaryWaveSetupAt
    (_context :
      SolitaryTravelingWaveContext
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  model.SolitaryWaveSetup

/--
The exactly selected solitary-wave model together with the equation,
moving-frame, and asymptotic-background setup, before any reduction or profile
output is used.
-/
def SelectedSolitaryTravelingWaveSetupAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SelectedSolitaryTravelingWaveSemanticsAt model ∧
    context.SolitaryWaveSetupAt model

/--
Substituting the stationary moving-frame ansatz into the selected nonlinear
dispersive equation produces a paper-local reduced ordinary differential
equation. Merely selecting the frame does not perform that reduction.
-/
def StationaryReductionCalculationAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SolitaryWaveSetupAt model →
    model.stationaryEquationReducedAt
      model.reducedEquation model.equation model.frame
        model.system model.regime

/--
A localized profile is physically nontrivial only when its selected amplitude
records nonzero contrast with the asymptotic background. Keeping this separate
prevents a constant background solution from satisfying the route merely by
being called a pulse.
-/
def NontrivialLocalizedProfileAt
    (_context :
      SolitaryTravelingWaveContext
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  model.NontrivialLocalizedProfile

/--
The localized-profile calculation consumes the stationary reduction and
background condition and identifies the selected amplitude and width in the
paper-local profile. It does not by itself calculate either parameter
relation.
-/
def LocalizedProfileCalculationAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SolitaryWaveSetupAt model →
    model.stationaryEquationReducedAt
        model.reducedEquation model.equation model.frame
          model.system model.regime →
    context.NontrivialLocalizedProfileAt model

/--
The width relation is a separate paper-local output of the stationary
profile. The shared layer does not define its formula.
-/
def AmplitudeWidthCalculationAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SolitaryWaveSetupAt model →
    model.stationaryEquationReducedAt
        model.reducedEquation model.equation model.frame
          model.system model.regime →
      context.NontrivialLocalizedProfileAt model →
        model.amplitudeWidthRelationObtainedAt
          model.amplitude model.width model.pulse model.equation
            model.reducedEquation model.frame model.background
              model.system model.regime

/--
The propagation-speed relation is independent of the width relation. In both
source papers it identifies the selected moving-frame speed as a function of
the pulse amplitude and background.
-/
def AmplitudeSpeedCalculationAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SolitaryWaveSetupAt model →
    model.stationaryEquationReducedAt
        model.reducedEquation model.equation model.frame
          model.system model.regime →
      context.NontrivialLocalizedProfileAt model →
        model.amplitudeSpeedRelationObtainedAt
          model.amplitude model.speed model.pulse model.equation
            model.reducedEquation model.frame model.background
              model.system model.regime

/--
An explicit physical interpretation is required. A calculated localized
profile is not definitionally a shape-preserving solitary wave.
-/
def SolitaryWaveInterpretationAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SolitaryWaveSetupAt model →
    model.stationaryEquationReducedAt
        model.reducedEquation model.equation model.frame
          model.system model.regime →
      context.NontrivialLocalizedProfileAt model →
        model.amplitudeWidthRelationObtainedAt
            model.amplitude model.width model.pulse model.equation
              model.reducedEquation model.frame model.background
                model.system model.regime →
          model.amplitudeSpeedRelationObtainedAt
              model.amplitude model.speed model.pulse model.equation
                model.reducedEquation model.frame model.background
                  model.system model.regime →
            model.shapePreservingSolitaryWaveAt
              model.pulse model.speed model.equation model.frame
                model.background model.system model.regime

def TechnicalRouteApplicableAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SolitaryWaveSetupAt model ∧
    context.StationaryReductionCalculationAt model ∧
      context.LocalizedProfileCalculationAt model ∧
        context.AmplitudeWidthCalculationAt model ∧
          context.AmplitudeSpeedCalculationAt model ∧
            context.SolitaryWaveInterpretationAt model

def SolitaryTravelingWaveRouteApplicableAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SelectedSolitaryTravelingWaveSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

def EstablishedSolitaryTravelingWaveAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.SelectedSolitaryTravelingWaveSemanticsAt model ∧
    model.NonvacuousSolitaryTravelingWaveAt

/-!
The structural projection is deliberately narrower than a generic soliton
mechanism. Satisfaction requires this exact model's valid nonlinear-
dispersive setup, stationary reduction, nontrivial profile construction,
parameter calculations, and shape-preserving interpretation. It says nothing
about collisions, recurrence, complete integrability, or inverse scattering.
-/
def toStructuralExplanationContext
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) :
    StructuralExplanationContext
      (SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
      (StationaryNonlinearDispersivePulseConstraint
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
      (LocalizedShapePreservingPulsePhenomenon
        System Equation Pulse Frame Background Amplitude Width Speed Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedStationaryNonlinearDispersivePulseConstraint ∧
        regime = model.regime ∧
          context.SolitaryTravelingWaveRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedLocalizedShapePreservingPulsePhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedLocalizedShapePreservingPulsePhenomenonAt

/--
The complete selected stationary route structurally explains its exact
nontrivial, amplitude-indexed, shape-preserving pulse phenomenon.
-/
def DirectStructuralSolitaryTravelingWaveExplanationAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedLocalizedShapePreservingPulsePhenomenon model.regime

/--
Source-sensitive structural semantics for one selected solitary-wave route.
The source constraint retains the proof-free stationary construction, one
typed paper derivation, and its proposition-valued realization relation, but
no completed pulse or endpoint.
-/
def toSourceStructuralExplanationContext
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
      (SolitaryWaveDerivationSourceConstraint
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime Derivation)
      (LocalizedShapePreservingPulsePhenomenon
        System Equation Pulse Frame Background Amplitude Width Speed Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedSolitaryWaveDerivationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.SolitaryTravelingWaveRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedLocalizedShapePreservingPulsePhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedLocalizedShapePreservingPulsePhenomenonAt

/-- Source-sensitive structural explanation of one selected solitary wave. -/
def DirectSourceStructuralSolitaryTravelingWaveExplanationAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedLocalizedShapePreservingPulsePhenomenon model.regime

def SharedClaimHoldsAt
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    (claim : SolitaryTravelingWaveClaim) : Prop :=
  match claim with
  | .selectedSolitaryTravelingWaveSemantics =>
      context.SelectedSolitaryTravelingWaveSemanticsAt model
  | .descriptionValid =>
      model.descriptionValidAt model.description model.regime
  | .equationDescribesSystem =>
      model.equationDescribesSystemAt
        model.equation model.system model.regime
  | .nonlinearDispersiveEquation =>
      model.nonlinearDispersiveEquationAt
        model.equation model.system model.regime
  | .stationaryMovingFrame =>
      model.stationaryMovingFrameSelectedAt
        model.frame model.equation model.system model.regime
  | .localizedBackgroundCondition =>
      model.pulseApproachesBackgroundAt
        model.pulse model.background model.frame model.system model.regime
  | .solitaryWaveSetup =>
      context.SolitaryWaveSetupAt model
  | .stationaryReductionCalculation =>
      context.StationaryReductionCalculationAt model
  | .reducedStationaryEquation =>
      model.stationaryEquationReducedAt
        model.reducedEquation model.equation model.frame
          model.system model.regime
  | .localizedProfileCalculation =>
      context.LocalizedProfileCalculationAt model
  | .amplitudeWidthCalculation =>
      context.AmplitudeWidthCalculationAt model
  | .amplitudeSpeedCalculation =>
      context.AmplitudeSpeedCalculationAt model
  | .solitaryWaveInterpretation =>
      context.SolitaryWaveInterpretationAt model
  | .localizedProfile =>
      model.localizedPulseProfileObtainedAt
        model.pulse model.amplitude model.width model.equation
          model.reducedEquation model.frame model.background
            model.system model.regime
  | .nonzeroBackgroundContrast =>
      model.pulseHasNonzeroBackgroundContrastAt
        model.pulse model.amplitude model.background model.frame
          model.system model.regime
  | .amplitudeWidthRelation =>
      model.amplitudeWidthRelationObtainedAt
        model.amplitude model.width model.pulse model.equation
          model.reducedEquation model.frame model.background
            model.system model.regime
  | .amplitudeSpeedRelation =>
      model.amplitudeSpeedRelationObtainedAt
        model.amplitude model.speed model.pulse model.equation
          model.reducedEquation model.frame model.background
            model.system model.regime
  | .shapePreservingSolitaryWave =>
      model.shapePreservingSolitaryWaveAt
        model.pulse model.speed model.equation model.frame
          model.background model.system model.regime
  | .routeApplicable =>
      context.SolitaryTravelingWaveRouteApplicableAt model
  | .establishedSolitaryTravelingWave =>
      context.EstablishedSolitaryTravelingWaveAt model

def solitaryWaveTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) :
    SolitaryTravelingWaveTheory
      Theory Description System Equation Pulse Frame Background Amplitude
        Width Speed Regime :=
  ⟨theory, model⟩

def solitaryWaveWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) :
    SolitaryTravelingWaveWorld
      World Description System Equation Pulse Frame Background Amplitude
        Width Speed Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime) :
    TheoryModelContext
      (SolitaryTravelingWaveWorld
        World Description System Equation Pulse Frame Background Amplitude
          Width Speed Regime)
      (SolitaryTravelingWaveTheory
        Theory Description System Equation Pulse Frame Background Amplitude
          Width Speed Regime)
      (SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
      SolitaryTravelingWaveClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedSolitaryTravelingWaveSetupAt model ∧
        interpretation.theoryUsesSolitaryWaveModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedSolitaryTravelingWaveSetupAt model ∧
        interpretation.solitaryWaveModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedSolitaryTravelingWaveSemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesSolitaryWaveModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.solitaryWaveModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime)
    (theory : Theory)
    (world : World)
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (solitaryWaveTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (solitaryWaveWorldAt world model) ())

def TheoryModelGroundedSolitaryTravelingWaveAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime)
    (theory : Theory)
    (world : World)
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime) : Prop :=
  context.EstablishedSolitaryTravelingWaveAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_interpretation_make_route_applicable
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (selected :
      context.SelectedSolitaryTravelingWaveSemanticsAt model)
    (setup : context.SolitaryWaveSetupAt model)
    (reduction : context.StationaryReductionCalculationAt model)
    (profile : context.LocalizedProfileCalculationAt model)
    (width : context.AmplitudeWidthCalculationAt model)
    (speed : context.AmplitudeSpeedCalculationAt model)
    (interpretation : context.SolitaryWaveInterpretationAt model) :
    context.SolitaryTravelingWaveRouteApplicableAt model :=
  ⟨selected, setup, reduction, profile, width, speed, interpretation⟩

/--
The complete raw stationary route directly realizes derivational reduction.
This theorem executes every calculation and the interpretation before any
output-led established or nonvacuous result is formed.
-/
theorem applicable_route_realizes_solitary_wave_derivational_reduction
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (applicable :
      context.SolitaryTravelingWaveRouteApplicableAt model) :
    model.DirectSolitaryWaveDerivationalReductionAt := by
  rcases applicable with
    ⟨_selected, setup, reductionCalculation, profileCalculation,
      widthCalculation, speedCalculation, interpretation⟩
  have reduction := reductionCalculation setup
  have profile := profileCalculation setup reduction
  have width := widthCalculation setup reduction profile
  have speed := speedCalculation setup reduction profile
  have solitary := interpretation setup reduction profile width speed
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, solitary⟩
  · exact ⟨rfl, rfl, setup, reduction⟩
  · exact ⟨rfl, rfl, profile, width, speed⟩
  · exact ⟨rfl, rfl, solitary⟩

/--
A realized paper-local derivation and complete raw stationary route establish
the source-sensitive reduction without consuming the ordinary reduction,
structural explanation, or an output-led endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_solitary_wave_derivational_reduction
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.SolitaryTravelingWaveRouteApplicableAt model) :
    model.DirectSourceSolitaryWaveDerivationalReductionAt
      sourceDerivation derivationObtains := by
  rcases applicable with
    ⟨_selected, setup, reductionCalculation, profileCalculation,
      widthCalculation, speedCalculation, interpretation⟩
  have reduction := reductionCalculation setup
  have profile := profileCalculation setup reduction
  have width := widthCalculation setup reduction profile
  have speed := speedCalculation setup reduction profile
  have solitary := interpretation setup reduction profile width speed
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro source macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, solitary⟩
  · exact ⟨rfl, rfl, setup, reduction⟩
  · exact ⟨rfl, rfl, sourceRealized, profile, width, speed⟩
  · exact ⟨rfl, rfl, solitary⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_solitary_wave_derivational_reduction_exposes_source_derivation
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction : model.DirectSourceSolitaryWaveDerivationalReductionAt
      sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary solitary-
wave derivational reduction.
-/
theorem
    source_solitary_wave_derivational_reduction_entails_ordinary_reduction
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction : model.DirectSourceSolitaryWaveDerivationalReductionAt
      sourceDerivation derivationObtains) :
    model.DirectSolitaryWaveDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup, reduction⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      profile, width, speed⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup, reduction⟩,
      ⟨rfl, rfl, profile, width, speed⟩, sourceExhibits⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup, candidateReduction⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateProfile,
      candidateWidth, candidateSpeed⟩
  exact
    sourceBridge
      (model.selectedSolitaryWaveDerivationSourceConstraint
        sourceDerivation derivationObtains)
      macroDescription behavior
      ⟨rfl, targetEq, candidateSetup, candidateReduction⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateProfile,
        candidateWidth, candidateSpeed⟩

/-- A source-sensitive reduction exposes the complete selected pulse. -/
theorem source_solitary_wave_derivational_reduction_exposes_pulse_phenomenon
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourced : model.DirectSourceSolitaryWaveDerivationalReductionAt
      sourceDerivation derivationObtains) :
    model.SelectedLocalizedShapePreservingPulsePhenomenonAt := by
  exact
    ⟨sourced.2.2.1.2.2.2.1, sourced.2.2.1.2.2.2.2.1,
      sourced.2.2.1.2.2.2.2.2, sourced.2.2.2.2.2⟩

/--
The complete raw stationary route directly exhibits the situated localized
shape-preserving pulse phenomenon without first packaging an established
endpoint.
-/
theorem applicable_route_exhibits_localized_shape_preserving_pulse_phenomenon
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (applicable :
      context.SolitaryTravelingWaveRouteApplicableAt model) :
    model.SelectedLocalizedShapePreservingPulsePhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, reductionCalculation, profileCalculation,
      widthCalculation, speedCalculation, interpretation⟩
  have reduction := reductionCalculation setup
  have profile := profileCalculation setup reduction
  have width := widthCalculation setup reduction profile
  have speed := speedCalculation setup reduction profile
  have solitary := interpretation setup reduction profile width speed
  exact ⟨profile, width, speed, solitary⟩

theorem applicable_route_establishes_solitary_traveling_wave
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (applicable :
      context.SolitaryTravelingWaveRouteApplicableAt model) :
    context.EstablishedSolitaryTravelingWaveAt model := by
  rcases applicable with
    ⟨selected, setup, reductionCalculation, profileCalculation,
      widthCalculation, speedCalculation, interpretation⟩
  have reduction := reductionCalculation setup
  have profile := profileCalculation setup reduction
  have width := widthCalculation setup reduction profile
  have speed := speedCalculation setup reduction profile
  have solitary :=
    interpretation setup reduction profile width speed
  exact
    ⟨selected, setup, reduction, profile, width, speed, solitary⟩

/--
The complete stationary nonlinear-dispersive route is a satisfied constraint
that necessitates the exact nontrivial localized pulse phenomenon.
-/
theorem applicable_route_realizes_structural_solitary_wave_explanation
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (applicable :
      context.SolitaryTravelingWaveRouteApplicableAt model) :
    context.DirectStructuralSolitaryTravelingWaveExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedStationaryNonlinearDispersivePulseConstraint
        model.selectedLocalizedShapePreservingPulsePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_localized_shape_preserving_pulse_phenomenon
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw stationary route
structurally explain the selected pulse without consuming an established
endpoint, ordinary explanation, or derivational reduction.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_solitary_wave_explanation
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.SolitaryTravelingWaveRouteApplicableAt model) :
    context.DirectSourceStructuralSolitaryTravelingWaveExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedSolitaryWaveDerivationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedLocalizedShapePreservingPulsePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _sourceRealized,
        candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_localized_shape_preserving_pulse_phenomenon
            candidateRoute⟩

/-- Source-sensitive structural explanation exposes its paper derivation. -/
theorem
    source_structural_solitary_wave_explanation_exposes_derivation
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralSolitaryTravelingWaveExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary pulse explanation. -/
theorem
    source_structural_solitary_wave_explanation_entails_ordinary_explanation
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralSolitaryTravelingWaveExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralSolitaryTravelingWaveExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_solitary_wave_explanation
        satisfies.2.2.2.2

/-- Structural explanation exposes the complete situated pulse phenomenon. -/
theorem structural_solitary_wave_explanation_exposes_pulse_phenomenon
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (explanation :
      context.DirectStructuralSolitaryTravelingWaveExplanationAt model) :
    model.SelectedLocalizedShapePreservingPulsePhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedLocalizedShapePreservingPulsePhenomenon model.regime
          explanation
  exact obtains.2.2.2

theorem established_solitary_wave_iff_selected_nonvacuous
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime} :
    context.EstablishedSolitaryTravelingWaveAt model ↔
      context.SelectedSolitaryTravelingWaveSemanticsAt model ∧
        model.NonvacuousSolitaryTravelingWaveAt :=
  Iff.rfl

theorem established_solitary_wave_exposes_selected_semantics
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    context.SelectedSolitaryTravelingWaveSemanticsAt model :=
  established.1

theorem established_solitary_wave_exposes_complete_route
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    context.SolitaryTravelingWaveRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, reduction, profile, width, speed, solitary⟩
  exact
    ⟨selected, setup, (fun _ => reduction), (fun _ _ => profile),
      (fun _ _ _ => width), (fun _ _ _ => speed),
      (fun _ _ _ _ _ => solitary)⟩

theorem established_solitary_wave_exposes_reduction_profile_and_relations
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    model.stationaryEquationReducedAt
        model.reducedEquation model.equation model.frame
          model.system model.regime ∧
      model.localizedPulseProfileObtainedAt
          model.pulse model.amplitude model.width model.equation
            model.reducedEquation model.frame model.background
              model.system model.regime ∧
        model.pulseHasNonzeroBackgroundContrastAt
            model.pulse model.amplitude model.background model.frame
              model.system model.regime ∧
          model.amplitudeWidthRelationObtainedAt
            model.amplitude model.width model.pulse model.equation
              model.reducedEquation model.frame model.background
                model.system model.regime ∧
            model.amplitudeSpeedRelationObtainedAt
            model.amplitude model.speed model.pulse model.equation
              model.reducedEquation model.frame model.background
                model.system model.regime :=
  ⟨established.2.2.1, established.2.2.2.1.1,
    established.2.2.2.1.2, established.2.2.2.2.1,
    established.2.2.2.2.2.1⟩

theorem established_solitary_wave_exposes_nonzero_background_contrast
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    model.pulseHasNonzeroBackgroundContrastAt
      model.pulse model.amplitude model.background model.frame
        model.system model.regime :=
  established.2.2.2.1.2

theorem established_solitary_wave_exposes_shape_preserving_interpretation
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    model.shapePreservingSolitaryWaveAt
      model.pulse model.speed model.equation model.frame
        model.background model.system model.regime :=
  established.2.2.2.2.2.2

theorem
    established_solitary_wave_exhibits_nonvacuous_solitary_traveling_wave
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    model.NonvacuousSolitaryTravelingWaveAt :=
  established.2

/--
The output-led established endpoint reconstructs the complete route and hence
the same route-bounded structural explanation.
-/
theorem established_solitary_wave_realizes_structural_explanation
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    context.DirectStructuralSolitaryTravelingWaveExplanationAt model :=
  context.applicable_route_realizes_structural_solitary_wave_explanation
    (context.established_solitary_wave_exposes_complete_route established)

/-- The established solitary wave realizes the typed stationary reduction. -/
theorem established_solitary_wave_realizes_derivational_reduction
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    model.DirectSolitaryWaveDerivationalReductionAt :=
  model.nonvacuous_solitary_wave_realizes_derivational_reduction
    established.2

theorem established_solitary_wave_realizes_every_shared_claim
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    (established :
      context.EstablishedSolitaryTravelingWaveAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have route :=
    context.established_solitary_wave_exposes_complete_route established
  intro claim
  cases claim with
  | selectedSolitaryTravelingWaveSemantics => exact established.1
  | descriptionValid => exact established.2.1.1
  | equationDescribesSystem => exact established.2.1.2.1
  | nonlinearDispersiveEquation => exact established.2.1.2.2.1
  | stationaryMovingFrame => exact established.2.1.2.2.2.1
  | localizedBackgroundCondition => exact established.2.1.2.2.2.2
  | solitaryWaveSetup => exact established.2.1
  | stationaryReductionCalculation => exact route.2.2.1
  | reducedStationaryEquation => exact established.2.2.1
  | localizedProfileCalculation => exact route.2.2.2.1
  | amplitudeWidthCalculation => exact route.2.2.2.2.1
  | amplitudeSpeedCalculation => exact route.2.2.2.2.2.1
  | solitaryWaveInterpretation => exact route.2.2.2.2.2.2
  | localizedProfile => exact established.2.2.2.1.1
  | nonzeroBackgroundContrast => exact established.2.2.2.1.2
  | amplitudeWidthRelation => exact established.2.2.2.2.1
  | amplitudeSpeedRelation => exact established.2.2.2.2.2.1
  | shapePreservingSolitaryWave => exact established.2.2.2.2.2.2
  | routeApplicable => exact route
  | establishedSolitaryTravelingWave => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime)
    (theory : Theory)
    (world : World)
    (model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime)
    (selectedSetup : context.SelectedSolitaryTravelingWaveSetupAt model)
    (theoryUses :
      interpretation.theoryUsesSolitaryWaveModel theory model)
    (represents :
      interpretation.solitaryWaveModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime}
    {theory : Theory}
    {world : World}
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedSolitaryTravelingWaveSetupAt model :=
  grounding.1.1.2.1

theorem established_solitary_wave_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime)
    {theory : Theory}
    {world : World}
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (established :
      context.EstablishedSolitaryTravelingWaveAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedSolitaryTravelingWaveAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_solitary_wave_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime}
    {theory : Theory}
    {world : World}
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (grounded :
      context.TheoryModelGroundedSolitaryTravelingWaveAt
        interpretation theory world model) :
    context.SolitaryTravelingWaveRouteApplicableAt model :=
  context.established_solitary_wave_exposes_complete_route grounded.1

theorem grounded_solitary_wave_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime}
    {theory : Theory}
    {world : World}
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (grounded :
      context.TheoryModelGroundedSolitaryTravelingWaveAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_solitary_wave_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      SolitaryTravelingWaveInterpretation
        Theory World Description System Equation Pulse
          Frame Background Amplitude Width Speed Regime}
    {theory : Theory}
    {world : World}
    {model :
      SolitaryTravelingWaveModel
        Description System Equation Pulse Frame Background Amplitude Width
          Speed Regime}
    (grounded :
      context.TheoryModelGroundedSolitaryTravelingWaveAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (solitaryWaveTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (solitaryWaveWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_solitary_wave_exposes_selected_semantics grounded.1,
      context.established_solitary_wave_realizes_every_shared_claim
        model grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (solitaryWaveTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (solitaryWaveWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def unitModelAt
    (context :
      SolitaryTravelingWaveContext
        Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit) :
    SolitaryTravelingWaveModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  context.modelAt

def setupWithoutReduction :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => True
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => True
  stationaryEquationReducedAt := fun _ _ _ _ _ => False
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => False
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => False

theorem a_valid_stationary_localized_setup_does_not_supply_the_reduction :
    setupWithoutReduction.SolitaryWaveSetupAt
        (unitModelAt setupWithoutReduction) ∧
      ¬setupWithoutReduction.StationaryReductionCalculationAt
        (unitModelAt setupWithoutReduction) := by
  constructor
  · exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · intro reduction
    exact reduction ⟨trivial, trivial, trivial, trivial, trivial⟩

def reductionWithoutProfile :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => True
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => True
  stationaryEquationReducedAt := fun _ _ _ _ _ => True
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => False
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => False

theorem a_stationary_reduction_does_not_supply_a_localized_profile :
    reductionWithoutProfile.StationaryReductionCalculationAt
        (unitModelAt reductionWithoutProfile) ∧
      ¬reductionWithoutProfile.LocalizedProfileCalculationAt
        (unitModelAt reductionWithoutProfile) := by
  constructor
  · intro _
    trivial
  · intro profile
    exact (profile
      ⟨trivial, trivial, trivial, trivial, trivial⟩ trivial).1

def profileWithoutWidthRelation :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => True
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => True
  stationaryEquationReducedAt := fun _ _ _ _ _ => True
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => True
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => False

theorem a_localized_profile_does_not_supply_the_amplitude_width_relation :
    profileWithoutWidthRelation.LocalizedProfileCalculationAt
        (unitModelAt profileWithoutWidthRelation) ∧
      ¬profileWithoutWidthRelation.AmplitudeWidthCalculationAt
        (unitModelAt profileWithoutWidthRelation) := by
  constructor
  · intro _ _
    exact ⟨trivial, trivial⟩
  · intro width
    exact width
      ⟨trivial, trivial, trivial, trivial, trivial⟩ trivial
        ⟨trivial, trivial⟩

/--
Every pre-existing solitary-wave label can hold for a profile called a pulse
while its selected amplitude still fails to represent nonzero contrast with
the background. This is the constant-background countermodel excluded by
`NontrivialLocalizedProfileAt`.
-/
def profileWithoutNonzeroBackgroundContrast :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => True
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => False
  stationaryEquationReducedAt := fun _ _ _ _ _ => True
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => True
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => True

theorem profile_labels_without_nonzero_contrast_do_not_establish_a_pulse :
    profileWithoutNonzeroBackgroundContrast.SolitaryWaveSetupAt
        (unitModelAt profileWithoutNonzeroBackgroundContrast) ∧
      profileWithoutNonzeroBackgroundContrast.StationaryReductionCalculationAt
        (unitModelAt profileWithoutNonzeroBackgroundContrast) ∧
      (unitModelAt profileWithoutNonzeroBackgroundContrast
        |>.localizedPulseProfileObtainedAt () () () () () () () () ()) ∧
      (unitModelAt profileWithoutNonzeroBackgroundContrast
        |>.amplitudeWidthRelationObtainedAt () () () () () () () () ()) ∧
      (unitModelAt profileWithoutNonzeroBackgroundContrast
        |>.amplitudeSpeedRelationObtainedAt () () () () () () () () ()) ∧
      (unitModelAt profileWithoutNonzeroBackgroundContrast
        |>.shapePreservingSolitaryWaveAt () () () () () () ()) ∧
      ¬profileWithoutNonzeroBackgroundContrast.NontrivialLocalizedProfileAt
        (unitModelAt profileWithoutNonzeroBackgroundContrast) ∧
      ¬profileWithoutNonzeroBackgroundContrast.LocalizedProfileCalculationAt
        (unitModelAt profileWithoutNonzeroBackgroundContrast) ∧
      ¬profileWithoutNonzeroBackgroundContrast.SolitaryTravelingWaveRouteApplicableAt
        (unitModelAt profileWithoutNonzeroBackgroundContrast) := by
  refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
    (fun _ => trivial), trivial, trivial, trivial, trivial, ?_, ?_, ?_⟩
  · intro profile
    exact profile.2
  · intro calculation
    exact (calculation ⟨trivial, trivial, trivial, trivial, trivial⟩ trivial).2
  · intro route
    exact (route.2.2.2.1
      ⟨trivial, trivial, trivial, trivial, trivial⟩ trivial).2

theorem shape_label_without_nontrivial_profile_support_does_not_realize_derivational_reduction :
    let model := unitModelAt profileWithoutNonzeroBackgroundContrast
    model.toDerivationalReductionContext.realizes
        model.selectedFullDispersiveWaveDescription
          model.selectedReducedSolitaryProfileDescription ∧
      model.toDerivationalReductionContext.macroExhibits
          model.selectedReducedSolitaryProfileDescription
            model.selectedShapePreservingPulseBehavior ∧
        ¬model.toDerivationalReductionContext.microSupports
            model.selectedFullDispersiveWaveDescription
              model.selectedShapePreservingPulseBehavior ∧
          ¬model.DirectSolitaryWaveDerivationalReductionAt := by
  simp [unitModelAt, profileWithoutNonzeroBackgroundContrast,
    SolitaryTravelingWaveContext.modelAt,
    SolitaryTravelingWaveModel.toDerivationalReductionContext,
    SolitaryTravelingWaveModel.selectedFullDispersiveWaveDescription,
    SolitaryTravelingWaveModel.selectedReducedSolitaryProfileDescription,
    SolitaryTravelingWaveModel.selectedShapePreservingPulseBehavior,
    SolitaryTravelingWaveModel.DirectSolitaryWaveDerivationalReductionAt,
    SolitaryTravelingWaveModel.SolitaryWaveSetup,
    SolitaryTravelingWaveModel.NontrivialLocalizedProfile]

def widthWithoutSpeedRelation :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => True
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => True
  stationaryEquationReducedAt := fun _ _ _ _ _ => True
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => True
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => False

theorem an_amplitude_width_relation_does_not_supply_the_speed_relation :
    widthWithoutSpeedRelation.AmplitudeWidthCalculationAt
        (unitModelAt widthWithoutSpeedRelation) ∧
      ¬widthWithoutSpeedRelation.AmplitudeSpeedCalculationAt
        (unitModelAt widthWithoutSpeedRelation) := by
  constructor
  · intro _ _ _
    trivial
  · intro speed
    exact speed
      ⟨trivial, trivial, trivial, trivial, trivial⟩ trivial
        ⟨trivial, trivial⟩

def calculationsWithoutInterpretation :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => True
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => True
  stationaryEquationReducedAt := fun _ _ _ _ _ => True
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => True
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => False

theorem reduction_profile_and_relations_do_not_supply_solitary_interpretation :
    calculationsWithoutInterpretation.StationaryReductionCalculationAt
        (unitModelAt calculationsWithoutInterpretation) ∧
      calculationsWithoutInterpretation.LocalizedProfileCalculationAt
          (unitModelAt calculationsWithoutInterpretation) ∧
        calculationsWithoutInterpretation.AmplitudeWidthCalculationAt
            (unitModelAt calculationsWithoutInterpretation) ∧
          calculationsWithoutInterpretation.AmplitudeSpeedCalculationAt
              (unitModelAt calculationsWithoutInterpretation) ∧
            ¬calculationsWithoutInterpretation.SolitaryWaveInterpretationAt
              (unitModelAt calculationsWithoutInterpretation) := by
  refine ⟨(fun _ => trivial), (fun _ _ => ⟨trivial, trivial⟩),
    (fun _ _ _ => trivial), (fun _ _ _ => trivial), ?_⟩
  intro interpretation
  exact interpretation
    ⟨trivial, trivial, trivial, trivial, trivial⟩
      trivial ⟨trivial, trivial⟩ trivial trivial

theorem calculations_without_shape_interpretation_do_not_realize_derivational_reduction :
    let model := unitModelAt calculationsWithoutInterpretation
    model.toDerivationalReductionContext.realizes
        model.selectedFullDispersiveWaveDescription
          model.selectedReducedSolitaryProfileDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedFullDispersiveWaveDescription
            model.selectedShapePreservingPulseBehavior ∧
        ¬model.toDerivationalReductionContext.macroExhibits
            model.selectedReducedSolitaryProfileDescription
              model.selectedShapePreservingPulseBehavior ∧
          ¬model.DirectSolitaryWaveDerivationalReductionAt := by
  simp [unitModelAt, calculationsWithoutInterpretation,
    SolitaryTravelingWaveContext.modelAt,
    SolitaryTravelingWaveModel.toDerivationalReductionContext,
    SolitaryTravelingWaveModel.selectedFullDispersiveWaveDescription,
    SolitaryTravelingWaveModel.selectedReducedSolitaryProfileDescription,
    SolitaryTravelingWaveModel.selectedShapePreservingPulseBehavior,
    SolitaryTravelingWaveModel.DirectSolitaryWaveDerivationalReductionAt,
    SolitaryTravelingWaveModel.SolitaryWaveSetup,
    SolitaryTravelingWaveModel.NontrivialLocalizedProfile]

def vacuousCalculationsWithoutSetup :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => False
  equationDescribesSystemAt := fun _ _ _ => False
  nonlinearDispersiveEquationAt := fun _ _ _ => False
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => False
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => False
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => False
  stationaryEquationReducedAt := fun _ _ _ _ _ => False
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => False
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => False
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => False

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetup.StationaryReductionCalculationAt
        (unitModelAt vacuousCalculationsWithoutSetup) ∧
      vacuousCalculationsWithoutSetup.LocalizedProfileCalculationAt
          (unitModelAt vacuousCalculationsWithoutSetup) ∧
        vacuousCalculationsWithoutSetup.AmplitudeWidthCalculationAt
            (unitModelAt vacuousCalculationsWithoutSetup) ∧
          vacuousCalculationsWithoutSetup.AmplitudeSpeedCalculationAt
              (unitModelAt vacuousCalculationsWithoutSetup) ∧
            vacuousCalculationsWithoutSetup.SolitaryWaveInterpretationAt
                (unitModelAt vacuousCalculationsWithoutSetup) ∧
        ¬(vacuousCalculationsWithoutSetup
          |>.SolitaryTravelingWaveRouteApplicableAt
            (unitModelAt vacuousCalculationsWithoutSetup)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro route
    exact route.2.1.1

/--
A nontrivial localized pulse, both parameter relations, and shape preservation
may all be declared for an equation outside the selected nonlinear-dispersive
setup. The terminal phenomenon then obtains, but this stationary route does
not explain it.
-/
def pulsePhenomenonWithoutNonlinearDispersiveRoute :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => False
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => True
  stationaryEquationReducedAt := fun _ _ _ _ _ => True
  localizedPulseProfileObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => True

def pulsePhenomenonWithoutNonlinearDispersiveRouteModel :
    SolitaryTravelingWaveModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  unitModelAt pulsePhenomenonWithoutNonlinearDispersiveRoute

theorem
    shape_preserving_pulse_without_nonlinear_dispersive_route_has_no_structural_explanation :
    (pulsePhenomenonWithoutNonlinearDispersiveRoute
      |>.toStructuralExplanationContext
        pulsePhenomenonWithoutNonlinearDispersiveRouteModel
      |>.phenomenonObtains
        pulsePhenomenonWithoutNonlinearDispersiveRouteModel
        (pulsePhenomenonWithoutNonlinearDispersiveRouteModel
          |>.selectedLocalizedShapePreservingPulsePhenomenon)
        pulsePhenomenonWithoutNonlinearDispersiveRouteModel.regime) ∧
      ¬(pulsePhenomenonWithoutNonlinearDispersiveRoute
        |>.SolitaryTravelingWaveRouteApplicableAt
          pulsePhenomenonWithoutNonlinearDispersiveRouteModel) ∧
        ¬(pulsePhenomenonWithoutNonlinearDispersiveRoute
          |>.DirectStructuralSolitaryTravelingWaveExplanationAt
            pulsePhenomenonWithoutNonlinearDispersiveRouteModel) := by
  have phenomenon :
      (pulsePhenomenonWithoutNonlinearDispersiveRoute
        |>.toStructuralExplanationContext
          pulsePhenomenonWithoutNonlinearDispersiveRouteModel
        |>.phenomenonObtains
          pulsePhenomenonWithoutNonlinearDispersiveRouteModel
          (pulsePhenomenonWithoutNonlinearDispersiveRouteModel
            |>.selectedLocalizedShapePreservingPulsePhenomenon)
          pulsePhenomenonWithoutNonlinearDispersiveRouteModel.regime) := by
    exact ⟨rfl, rfl, rfl, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
  have noRoute :
      ¬(pulsePhenomenonWithoutNonlinearDispersiveRoute
        |>.SolitaryTravelingWaveRouteApplicableAt
          pulsePhenomenonWithoutNonlinearDispersiveRouteModel) := by
    intro route
    exact route.2.1.2.2.1
  have noExplanation :
      ¬(pulsePhenomenonWithoutNonlinearDispersiveRoute
        |>.DirectStructuralSolitaryTravelingWaveExplanationAt
          pulsePhenomenonWithoutNonlinearDispersiveRouteModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact noRoute satisfies.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def completedSolitaryWave :
    SolitaryTravelingWaveContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedEquation := ()
  selectedReducedEquation := ()
  selectedPulse := ()
  selectedFrame := ()
  selectedBackground := ()
  selectedAmplitude := ()
  selectedWidth := ()
  selectedSpeed := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  equationDescribesSystemAt := fun _ _ _ => True
  nonlinearDispersiveEquationAt := fun _ _ _ => True
  stationaryMovingFrameSelectedAt := fun _ _ _ _ => True
  pulseApproachesBackgroundAt := fun _ _ _ _ _ => True
  pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => True
  stationaryEquationReducedAt := fun _ _ _ _ _ => True
  localizedPulseProfileObtainedAt :=
    fun _ _ _ _ _ _ _ _ _ => True
  amplitudeWidthRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  amplitudeSpeedRelationObtainedAt := fun _ _ _ _ _ _ _ _ _ => True
  shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => True

theorem completed_solitary_wave_is_established :
    completedSolitaryWave.EstablishedSolitaryTravelingWaveAt
      (unitModelAt completedSolitaryWave) := by
  apply
    completedSolitaryWave
      |>.applicable_route_establishes_solitary_traveling_wave
  exact
    ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial⟩,
      (fun _ => trivial),
      (fun _ _ => ⟨trivial, trivial⟩),
      (fun _ _ _ => trivial),
      (fun _ _ _ => trivial),
      (fun _ _ _ _ _ => trivial)⟩

theorem completed_solitary_wave_exhibits_nonvacuous_result :
    (unitModelAt completedSolitaryWave).NonvacuousSolitaryTravelingWaveAt :=
  completedSolitaryWave
    |>.established_solitary_wave_exhibits_nonvacuous_solitary_traveling_wave
      completed_solitary_wave_is_established

/--
The completed route realizes the ordinary derivational reduction but cannot
manufacture a paper-local source derivation.
-/
theorem
    completed_solitary_wave_and_route_without_source_derivation_have_no_source_sensitive_reduction :
    completedSolitaryWave.EstablishedSolitaryTravelingWaveAt
        (unitModelAt completedSolitaryWave) ∧
      completedSolitaryWave.SolitaryTravelingWaveRouteApplicableAt
          (unitModelAt completedSolitaryWave) ∧
        SolitaryTravelingWaveModel.DirectSolitaryWaveDerivationalReductionAt
            (unitModelAt completedSolitaryWave) ∧
          ¬SolitaryTravelingWaveModel.DirectSourceSolitaryWaveDerivationalReductionAt
              (unitModelAt completedSolitaryWave)
                () (fun _ : Unit => False) := by
  have route :=
    completedSolitaryWave.established_solitary_wave_exposes_complete_route
      completed_solitary_wave_is_established
  have ordinary :=
    completedSolitaryWave
      |>.applicable_route_realizes_solitary_wave_derivational_reduction route
  refine ⟨completed_solitary_wave_is_established, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

/--
Completed pulse output and ordinary structural explanation still do not
determine which paper-local derivation supplied the stationary construction.
-/
theorem
    completed_solitary_wave_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedSolitaryWave.EstablishedSolitaryTravelingWaveAt
        (unitModelAt completedSolitaryWave) ∧
      completedSolitaryWave.DirectStructuralSolitaryTravelingWaveExplanationAt
        (unitModelAt completedSolitaryWave) ∧
        ¬(completedSolitaryWave
          |>.DirectSourceStructuralSolitaryTravelingWaveExplanationAt
            (unitModelAt completedSolitaryWave)
            () (fun _ : Unit => False)) := by
  have route :=
    completedSolitaryWave.established_solitary_wave_exposes_complete_route
      completed_solitary_wave_is_established
  have ordinary :=
    completedSolitaryWave
      |>.applicable_route_realizes_structural_solitary_wave_explanation
        route
  refine ⟨completed_solitary_wave_is_established, ordinary, ?_⟩
  intro sourced
  exact
    completedSolitaryWave
      |>.source_structural_solitary_wave_explanation_exposes_derivation
        (unitModelAt completedSolitaryWave) sourced

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectingInterpretation :
    SolitaryTravelingWaveInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit
        Unit where
  theoryUsesSolitaryWaveModel := fun _ _ => True
  solitaryWaveModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .shapePreservingSolitaryWave => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem a_completed_solitary_wave_route_does_not_supply_grounding :
    completedSolitaryWave.EstablishedSolitaryTravelingWaveAt
        (unitModelAt completedSolitaryWave) ∧
      ¬completedSolitaryWave.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected
          (unitModelAt completedSolitaryWave) := by
  refine ⟨completed_solitary_wave_is_established, ?_⟩
  intro grounding
  have modelConclusion :
      (completedSolitaryWave.toTheoryModelContext
        rejectingInterpretation).modelEntails
          (unitModelAt completedSolitaryWave)
          .shapePreservingSolitaryWave () :=
    ⟨rfl, trivial⟩
  exact
    (grounding.1.2 .shapePreservingSolitaryWave modelConclusion).2

def allClaimsDeclaredTrue :
    SolitaryTravelingWaveInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit
        Unit where
  theoryUsesSolitaryWaveModel := fun _ _ => True
  solitaryWaveModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem
    a_false_solitary_wave_setup_cannot_be_theory_model_grounded :
    ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
      allClaimsDeclaredTrue
      .selected .selected
      (unitModelAt vacuousCalculationsWithoutSetup) := by
  intro grounding
  have selectedSetup :=
    vacuousCalculationsWithoutSetup
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

theorem
    false_setup_with_implication_valued_calculations_is_neither_grounded_nor_nonvacuous :
    vacuousCalculationsWithoutSetup.StationaryReductionCalculationAt
          (unitModelAt vacuousCalculationsWithoutSetup) ∧
        vacuousCalculationsWithoutSetup.LocalizedProfileCalculationAt
            (unitModelAt vacuousCalculationsWithoutSetup) ∧
          vacuousCalculationsWithoutSetup.AmplitudeWidthCalculationAt
              (unitModelAt vacuousCalculationsWithoutSetup) ∧
            vacuousCalculationsWithoutSetup.AmplitudeSpeedCalculationAt
                (unitModelAt vacuousCalculationsWithoutSetup) ∧
              vacuousCalculationsWithoutSetup.SolitaryWaveInterpretationAt
                  (unitModelAt vacuousCalculationsWithoutSetup) ∧
                ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
                  allClaimsDeclaredTrue
                  .selected .selected
                  (unitModelAt vacuousCalculationsWithoutSetup) ∧
                ¬(unitModelAt vacuousCalculationsWithoutSetup
                  |>.NonvacuousSolitaryTravelingWaveAt) := by
  rcases implication_valued_calculations_without_setup_are_not_applicable with
    ⟨reduction, profile, width, speed, interpretation, _notApplicable⟩
  refine ⟨reduction, profile, width, speed, interpretation,
    a_false_solitary_wave_setup_cannot_be_theory_model_grounded, ?_⟩
  · intro direct
    exact direct.1.1

def declaredGroundingWithoutSolitaryWaveRoute :
    setupWithoutReduction.TheoryModelGroundingAt
      allClaimsDeclaredTrue
      .selected .selected (unitModelAt setupWithoutReduction) := by
  apply
    setupWithoutReduction
      |>.theory_model_inputs_establish_grounding
        allClaimsDeclaredTrue
        .selected .selected (unitModelAt setupWithoutReduction)
  · exact ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_solitary_wave_route :
    setupWithoutReduction.TheoryModelGroundingAt
        allClaimsDeclaredTrue
        .selected .selected (unitModelAt setupWithoutReduction) ∧
      ¬(setupWithoutReduction
        |>.SolitaryTravelingWaveRouteApplicableAt
          (unitModelAt setupWithoutReduction)) :=
  ⟨declaredGroundingWithoutSolitaryWaveRoute,
    fun route =>
      (a_valid_stationary_localized_setup_does_not_supply_the_reduction
        ).2 route.2.2.1⟩

theorem theory_and_world_claims_do_not_reconstruct_solitary_wave_route :
    let model := unitModelAt setupWithoutReduction
    let semantics :=
      setupWithoutReduction.toTheoryModelContext allClaimsDeclaredTrue
    let theory := solitaryWaveTheoryAt TestTheory.selected model
    let world := solitaryWaveWorldAt TestWorld.selected model
    (∀ claim, semantics.theoryEntails theory claim ()) ∧
      (∀ claim, semantics.trueIn world claim ()) ∧
        ¬setupWithoutReduction.EstablishedSolitaryTravelingWaveAt model := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro established
      exact established.2.2.1

def selectedSemanticsContext :
    SolitaryTravelingWaveContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedEquation := false
  selectedReducedEquation := false
  selectedPulse := false
  selectedFrame := false
  selectedBackground := false
  selectedAmplitude := false
  selectedWidth := false
  selectedSpeed := false
  selectedRegime := false
  descriptionValidAt := fun description regime =>
    description = false ∧ regime = false
  equationDescribesSystemAt := fun equation system regime =>
    equation = false ∧ system = false ∧ regime = false
  nonlinearDispersiveEquationAt := fun equation system regime =>
    equation = false ∧ system = false ∧ regime = false
  stationaryMovingFrameSelectedAt := fun frame equation system regime =>
    frame = false ∧ equation = false ∧ system = false ∧ regime = false
  pulseApproachesBackgroundAt := fun pulse background frame system regime =>
    pulse = false ∧ background = false ∧ frame = false ∧ system = false ∧
      regime = false
  pulseHasNonzeroBackgroundContrastAt :=
    fun pulse amplitude background frame system regime =>
      pulse = false ∧ amplitude = false ∧ background = false ∧
        frame = false ∧ system = false ∧ regime = false
  stationaryEquationReducedAt :=
    fun reducedEquation equation frame system regime =>
      reducedEquation = false ∧ equation = false ∧ frame = false ∧
        system = false ∧ regime = false
  localizedPulseProfileObtainedAt :=
    fun pulse amplitude width equation reducedEquation frame background
        system regime =>
      pulse = false ∧ amplitude = false ∧ width = false ∧
        equation = false ∧ reducedEquation = false ∧ frame = false ∧
          background = false ∧ system = false ∧ regime = false
  amplitudeWidthRelationObtainedAt :=
    fun amplitude width pulse equation reducedEquation frame background
        system regime =>
      amplitude = false ∧ width = false ∧ pulse = false ∧
        equation = false ∧ reducedEquation = false ∧ frame = false ∧
          background = false ∧ system = false ∧ regime = false
  amplitudeSpeedRelationObtainedAt :=
    fun amplitude speed pulse equation reducedEquation frame background
        system regime =>
      amplitude = false ∧ speed = false ∧ pulse = false ∧
        equation = false ∧ reducedEquation = false ∧ frame = false ∧
          background = false ∧ system = false ∧ regime = false
  shapePreservingSolitaryWaveAt :=
    fun pulse speed equation frame background system regime =>
      pulse = false ∧ speed = false ∧ equation = false ∧ frame = false ∧
        background = false ∧ system = false ∧ regime = false

def selectedSemanticsModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.modelAt

def changedDescriptionModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with description := true }

def changedSystemModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedEquationModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with equation := true }

def changedReducedEquationModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with reducedEquation := true }

def changedPulseModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with pulse := true }

def changedFrameModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with frame := true }

def changedBackgroundModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with background := true }

def changedAmplitudeModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with amplitude := true }

def changedWidthModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with width := true }

def changedSpeedModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with speed := true }

def changedRegimeModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedDescriptionValidityModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with descriptionValidAt := fun _ _ => False }

def changedEquationDescriptionModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      equationDescribesSystemAt := fun _ _ _ => False }

def changedNonlinearDispersionModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      nonlinearDispersiveEquationAt := fun _ _ _ => False }

def changedStationaryFrameModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      stationaryMovingFrameSelectedAt := fun _ _ _ _ => False }

def changedBackgroundConditionModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      pulseApproachesBackgroundAt := fun _ _ _ _ _ => False }

def changedNonzeroBackgroundContrastModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      pulseHasNonzeroBackgroundContrastAt := fun _ _ _ _ _ _ => False }

def changedReductionModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      stationaryEquationReducedAt := fun _ _ _ _ _ => False }

def changedLocalizedProfileModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      localizedPulseProfileObtainedAt :=
        fun _ _ _ _ _ _ _ _ _ => False }

def changedAmplitudeWidthModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      amplitudeWidthRelationObtainedAt :=
        fun _ _ _ _ _ _ _ _ _ => False }

def changedAmplitudeSpeedModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      amplitudeSpeedRelationObtainedAt :=
        fun _ _ _ _ _ _ _ _ _ => False }

def changedShapePreservingModel :
    SolitaryTravelingWaveModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      shapePreservingSolitaryWaveAt := fun _ _ _ _ _ _ _ => False }

theorem
    selected_semantics_model_exhibits_nonvacuous_solitary_traveling_wave :
    selectedSemanticsModel.NonvacuousSolitaryTravelingWaveAt := by
  simp [
    SolitaryTravelingWaveModel.NonvacuousSolitaryTravelingWaveAt,
    SolitaryTravelingWaveModel.SolitaryWaveSetup,
    SolitaryTravelingWaveModel.NontrivialLocalizedProfile,
    selectedSemanticsModel, selectedSemanticsContext, modelAt]

theorem
    all_selected_solitary_wave_indices_directly_change_nonvacuous_result :
    selectedSemanticsModel.NonvacuousSolitaryTravelingWaveAt ∧
      (¬changedDescriptionModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedSystemModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedEquationModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedReducedEquationModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedPulseModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedFrameModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedBackgroundModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedAmplitudeModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedWidthModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedSpeedModel.NonvacuousSolitaryTravelingWaveAt) ∧
      ¬changedRegimeModel.NonvacuousSolitaryTravelingWaveAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_solitary_traveling_wave,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      SolitaryTravelingWaveModel.NonvacuousSolitaryTravelingWaveAt,
      SolitaryTravelingWaveModel.SolitaryWaveSetup,
      SolitaryTravelingWaveModel.NontrivialLocalizedProfile,
      changedDescriptionModel, changedSystemModel, changedEquationModel,
      changedReducedEquationModel, changedPulseModel, changedFrameModel,
      changedBackgroundModel, changedAmplitudeModel, changedWidthModel,
      changedSpeedModel, changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt]

theorem
    all_solitary_wave_relations_directly_change_nonvacuous_result :
    selectedSemanticsModel.NonvacuousSolitaryTravelingWaveAt ∧
      (¬changedDescriptionValidityModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedEquationDescriptionModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedNonlinearDispersionModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedStationaryFrameModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedBackgroundConditionModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedNonzeroBackgroundContrastModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedReductionModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedLocalizedProfileModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedAmplitudeWidthModel.NonvacuousSolitaryTravelingWaveAt) ∧
      (¬changedAmplitudeSpeedModel.NonvacuousSolitaryTravelingWaveAt) ∧
      ¬changedShapePreservingModel.NonvacuousSolitaryTravelingWaveAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_solitary_traveling_wave,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      SolitaryTravelingWaveModel.NonvacuousSolitaryTravelingWaveAt,
      SolitaryTravelingWaveModel.SolitaryWaveSetup,
      SolitaryTravelingWaveModel.NontrivialLocalizedProfile,
      changedDescriptionValidityModel, changedEquationDescriptionModel,
      changedNonlinearDispersionModel, changedStationaryFrameModel,
      changedBackgroundConditionModel,
      changedNonzeroBackgroundContrastModel, changedReductionModel,
      changedLocalizedProfileModel, changedAmplitudeWidthModel,
      changedAmplitudeSpeedModel, changedShapePreservingModel,
      selectedSemanticsModel, selectedSemanticsContext, modelAt]

theorem selected_solitary_wave_indices_are_distinct :
    selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedEquationModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedReducedEquationModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedPulseModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedFrameModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedBackgroundModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedAmplitudeModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedWidthModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedSpeedModel) ∧
      ¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.equation) equal
    simp [changedEquationModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.reducedEquation) equal
    simp [changedReducedEquationModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.pulse) equal
    simp [changedPulseModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.frame) equal
    simp [changedFrameModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.background) equal
    simp [changedBackgroundModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.amplitude) equal
    simp [changedAmplitudeModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.width) equal
    simp [changedWidthModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.speed) equal
    simp [changedSpeedModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed

theorem selected_solitary_wave_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedEquationDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedNonlinearDispersionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedStationaryFrameModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedBackgroundConditionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedNonzeroBackgroundContrastModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedReductionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedLocalizedProfileModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedAmplitudeWidthModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedAmplitudeSpeedModel) ∧
      ¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedShapePreservingModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.descriptionValidAt false false) selected
    simp [changedDescriptionValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.equationDescribesSystemAt false false false)
        selected
    simp [changedEquationDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.nonlinearDispersiveEquationAt false false false)
        selected
    simp [changedNonlinearDispersionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.stationaryMovingFrameSelectedAt false false false false)
        selected
    simp [changedStationaryFrameModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.pulseApproachesBackgroundAt
            false false false false false)
        selected
    simp [changedBackgroundConditionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.pulseHasNonzeroBackgroundContrastAt
            false false false false false false)
        selected
    simp [changedNonzeroBackgroundContrastModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.stationaryEquationReducedAt
            false false false false false)
        selected
    simp [changedReductionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.localizedPulseProfileObtainedAt
            false false false false false false false false false)
        selected
    simp [changedLocalizedProfileModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.amplitudeWidthRelationObtainedAt
            false false false false false false false false false)
        selected
    simp [changedAmplitudeWidthModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.amplitudeSpeedRelationObtainedAt
            false false false false false false false false false)
        selected
    simp [changedAmplitudeSpeedModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.shapePreservingSolitaryWaveAt
            false false false false false false false)
        selected
    simp [changedShapePreservingModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at atFalse

theorem selected_solitary_wave_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedEquationModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedReducedEquationModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedPulseModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedFrameModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedBackgroundModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedAmplitudeModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedWidthModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedSpeedModel) ∧
      ¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedEquationDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedNonlinearDispersionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedStationaryFrameModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedBackgroundConditionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedNonzeroBackgroundContrastModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedReductionModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedLocalizedProfileModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedAmplitudeWidthModel) ∧
      (¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedAmplitudeSpeedModel) ∧
      ¬selectedSemanticsContext.SelectedSolitaryTravelingWaveSemanticsAt
        changedShapePreservingModel) :=
  ⟨selected_solitary_wave_indices_are_distinct,
    selected_solitary_wave_relations_are_not_semantically_inert⟩

inductive PhysicalWaveDescription where
  | shallowWaterDerivation
  | numericalKdVEvolution
deriving DecidableEq, Repr

inductive PhysicalWaveSystem where
  | shallowCanal
  | periodicKdVRun
deriving DecidableEq, Repr

inductive PhysicalWaveEquation where
  | waterWaveEquation
  | shallowWaterStationaryODE
  | kdvEvolutionEquation
  | kdvTravelingODE
deriving DecidableEq, Repr

inductive PhysicalWavePulse where
  | elevationSolitaryPulse
  | numericalSoliton
  | flatBackground
deriving DecidableEq, Repr

inductive PhysicalWaveFrame where
  | canalComovingFrame
  | numericalComovingFrame
deriving DecidableEq, Repr

inductive PhysicalWaveBackground where
  | stillWater
  | periodicMean
deriving DecidableEq, Repr

inductive PhysicalWaveAmplitude where
  | waterElevation
  | numericalSolitonAmplitude
  | zeroContrast
deriving DecidableEq, Repr

inductive PhysicalWaveWidth where
  | canalPulseWidth
  | numericalPulseWidth
deriving DecidableEq, Repr

inductive PhysicalWaveSpeed where
  | waterPulseSpeed
  | numericalSolitonSpeed
deriving DecidableEq, Repr

inductive PhysicalWaveRegime where
  | weaklyNonlinearShallowWater
  | periodicKdV
deriving DecidableEq, Repr

def physicalShallowWaterSolitaryContext :
    SolitaryTravelingWaveContext
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime where
  selectedDescription := .shallowWaterDerivation
  selectedSystem := .shallowCanal
  selectedEquation := .waterWaveEquation
  selectedReducedEquation := .shallowWaterStationaryODE
  selectedPulse := .elevationSolitaryPulse
  selectedFrame := .canalComovingFrame
  selectedBackground := .stillWater
  selectedAmplitude := .waterElevation
  selectedWidth := .canalPulseWidth
  selectedSpeed := .waterPulseSpeed
  selectedRegime := .weaklyNonlinearShallowWater
  descriptionValidAt := fun description regime =>
    match description, regime with
    | .shallowWaterDerivation, .weaklyNonlinearShallowWater => True
    | .numericalKdVEvolution, .periodicKdV => True
    | _, _ => False
  equationDescribesSystemAt := fun equation system regime =>
    match equation, system, regime with
    | .waterWaveEquation, .shallowCanal,
        .weaklyNonlinearShallowWater => True
    | .kdvEvolutionEquation, .periodicKdVRun, .periodicKdV => True
    | _, _, _ => False
  nonlinearDispersiveEquationAt := fun equation system regime =>
    match equation, system, regime with
    | .waterWaveEquation, .shallowCanal,
        .weaklyNonlinearShallowWater => True
    | .kdvEvolutionEquation, .periodicKdVRun, .periodicKdV => True
    | _, _, _ => False
  stationaryMovingFrameSelectedAt := fun frame equation system regime =>
    match frame, equation, system, regime with
    | .canalComovingFrame, .waterWaveEquation, .shallowCanal,
        .weaklyNonlinearShallowWater => True
    | .numericalComovingFrame, .kdvEvolutionEquation,
        .periodicKdVRun, .periodicKdV => True
    | _, _, _, _ => False
  pulseApproachesBackgroundAt := fun pulse background frame system regime =>
    match pulse, background, frame, system, regime with
    | .elevationSolitaryPulse, .stillWater, .canalComovingFrame,
        .shallowCanal, .weaklyNonlinearShallowWater => True
    | .numericalSoliton, .periodicMean, .numericalComovingFrame,
        .periodicKdVRun, .periodicKdV => True
    | _, _, _, _, _ => False
  pulseHasNonzeroBackgroundContrastAt :=
    fun pulse amplitude background frame system regime =>
      match pulse, amplitude, background, frame, system, regime with
      | .elevationSolitaryPulse, .waterElevation, .stillWater,
          .canalComovingFrame, .shallowCanal,
            .weaklyNonlinearShallowWater => True
      | .numericalSoliton, .numericalSolitonAmplitude, .periodicMean,
          .numericalComovingFrame, .periodicKdVRun, .periodicKdV => True
      | _, _, _, _, _, _ => False
  stationaryEquationReducedAt :=
    fun reduced equation frame system regime =>
      match reduced, equation, frame, system, regime with
      | .shallowWaterStationaryODE, .waterWaveEquation,
          .canalComovingFrame, .shallowCanal,
            .weaklyNonlinearShallowWater => True
      | .kdvTravelingODE, .kdvEvolutionEquation,
          .numericalComovingFrame, .periodicKdVRun, .periodicKdV => True
      | _, _, _, _, _ => False
  localizedPulseProfileObtainedAt :=
    fun pulse amplitude width equation reduced frame background system regime =>
      match pulse, amplitude, width, equation, reduced,
          frame, background, system, regime with
      | .elevationSolitaryPulse, .waterElevation, .canalPulseWidth,
          .waterWaveEquation, .shallowWaterStationaryODE,
            .canalComovingFrame, .stillWater, .shallowCanal,
              .weaklyNonlinearShallowWater => True
      | .numericalSoliton, .numericalSolitonAmplitude, .numericalPulseWidth,
          .kdvEvolutionEquation, .kdvTravelingODE,
            .numericalComovingFrame, .periodicMean, .periodicKdVRun,
              .periodicKdV => True
      | _, _, _, _, _, _, _, _, _ => False
  amplitudeWidthRelationObtainedAt :=
    fun amplitude width pulse equation reduced frame background system regime =>
      match amplitude, width, pulse, equation, reduced,
          frame, background, system, regime with
      | .waterElevation, .canalPulseWidth, .elevationSolitaryPulse,
          .waterWaveEquation, .shallowWaterStationaryODE,
            .canalComovingFrame, .stillWater, .shallowCanal,
              .weaklyNonlinearShallowWater => True
      | .numericalSolitonAmplitude, .numericalPulseWidth, .numericalSoliton,
          .kdvEvolutionEquation, .kdvTravelingODE,
            .numericalComovingFrame, .periodicMean, .periodicKdVRun,
              .periodicKdV => True
      | _, _, _, _, _, _, _, _, _ => False
  amplitudeSpeedRelationObtainedAt :=
    fun amplitude speed pulse equation reduced frame background system regime =>
      match amplitude, speed, pulse, equation, reduced,
          frame, background, system, regime with
      | .waterElevation, .waterPulseSpeed, .elevationSolitaryPulse,
          .waterWaveEquation, .shallowWaterStationaryODE,
            .canalComovingFrame, .stillWater, .shallowCanal,
              .weaklyNonlinearShallowWater => True
      | .numericalSolitonAmplitude, .numericalSolitonSpeed, .numericalSoliton,
          .kdvEvolutionEquation, .kdvTravelingODE,
            .numericalComovingFrame, .periodicMean, .periodicKdVRun,
              .periodicKdV => True
      | _, _, _, _, _, _, _, _, _ => False
  shapePreservingSolitaryWaveAt :=
    fun pulse speed equation frame background system regime =>
      match pulse, speed, equation, frame, background, system, regime with
      | .elevationSolitaryPulse, .waterPulseSpeed, .waterWaveEquation,
          .canalComovingFrame, .stillWater, .shallowCanal,
            .weaklyNonlinearShallowWater => True
      | .numericalSoliton, .numericalSolitonSpeed, .kdvEvolutionEquation,
          .numericalComovingFrame, .periodicMean, .periodicKdVRun,
            .periodicKdV => True
      | _, _, _, _, _, _, _ => False

def physicalShallowWaterSolitaryModel :
    SolitaryTravelingWaveModel
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime :=
  physicalShallowWaterSolitaryContext.modelAt

def physicalWaveWithoutStationaryReductionContext :
    SolitaryTravelingWaveContext
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime :=
  { physicalShallowWaterSolitaryContext with
    stationaryEquationReducedAt := fun reduced equation frame system regime =>
      match reduced, equation, frame, system, regime with
      | .kdvTravelingODE, .kdvEvolutionEquation,
          .numericalComovingFrame, .periodicKdVRun, .periodicKdV => True
      | _, _, _, _, _ => False }

def physicalWaveWithoutStationaryReductionModel :
    SolitaryTravelingWaveModel
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime :=
  physicalWaveWithoutStationaryReductionContext.modelAt

def physicalFlatBackgroundWaveContext :
    SolitaryTravelingWaveContext
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime :=
  { physicalShallowWaterSolitaryContext with
    selectedPulse := .flatBackground
    selectedAmplitude := .zeroContrast
    pulseApproachesBackgroundAt := fun pulse background frame system regime =>
      match pulse, background, frame, system, regime with
      | .flatBackground, .stillWater, .canalComovingFrame,
          .shallowCanal, .weaklyNonlinearShallowWater => True
      | _, _, _, _, _ => False
    localizedPulseProfileObtainedAt :=
      fun pulse amplitude width equation reduced frame background system regime =>
        match pulse, amplitude, width, equation, reduced,
            frame, background, system, regime with
        | .flatBackground, .zeroContrast, .canalPulseWidth,
            .waterWaveEquation, .shallowWaterStationaryODE,
              .canalComovingFrame, .stillWater, .shallowCanal,
                .weaklyNonlinearShallowWater => True
        | _, _, _, _, _, _, _, _, _ => False }

def physicalFlatBackgroundWaveModel :
    SolitaryTravelingWaveModel
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime :=
  physicalFlatBackgroundWaveContext.modelAt

def numericalKdVSolitaryWaveControlContext :
    SolitaryTravelingWaveContext
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime :=
  { physicalShallowWaterSolitaryContext with
    selectedDescription := .numericalKdVEvolution
    selectedSystem := .periodicKdVRun
    selectedEquation := .kdvEvolutionEquation
    selectedReducedEquation := .kdvTravelingODE
    selectedPulse := .numericalSoliton
    selectedFrame := .numericalComovingFrame
    selectedBackground := .periodicMean
    selectedAmplitude := .numericalSolitonAmplitude
    selectedWidth := .numericalPulseWidth
    selectedSpeed := .numericalSolitonSpeed
    selectedRegime := .periodicKdV }

def numericalKdVSolitaryWaveControlModel :
    SolitaryTravelingWaveModel
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime :=
  numericalKdVSolitaryWaveControlContext.modelAt

theorem solitary_waves_distinguish_equations_pulses_backgrounds_reductions_and_controls :
    physicalShallowWaterSolitaryModel.equation ≠
        physicalShallowWaterSolitaryModel.reducedEquation ∧
      physicalShallowWaterSolitaryModel.system ≠
          numericalKdVSolitaryWaveControlModel.system ∧
        physicalShallowWaterSolitaryModel.pulse ≠
            numericalKdVSolitaryWaveControlModel.pulse ∧
          physicalShallowWaterSolitaryModel.background ≠
              numericalKdVSolitaryWaveControlModel.background ∧
            ¬physicalWaveWithoutStationaryReductionModel.stationaryEquationReducedAt
                .shallowWaterStationaryODE .waterWaveEquation
                  .canalComovingFrame .shallowCanal
                    .weaklyNonlinearShallowWater ∧
              physicalFlatBackgroundWaveModel.localizedPulseProfileObtainedAt
                  .flatBackground .zeroContrast .canalPulseWidth
                    .waterWaveEquation .shallowWaterStationaryODE
                      .canalComovingFrame .stillWater .shallowCanal
                        .weaklyNonlinearShallowWater ∧
                ¬physicalFlatBackgroundWaveModel.pulseHasNonzeroBackgroundContrastAt
                    .flatBackground .zeroContrast .stillWater
                      .canalComovingFrame .shallowCanal
                        .weaklyNonlinearShallowWater ∧
                  physicalShallowWaterSolitaryContext.EstablishedSolitaryTravelingWaveAt
                      physicalShallowWaterSolitaryModel ∧
                    numericalKdVSolitaryWaveControlContext.EstablishedSolitaryTravelingWaveAt
                        numericalKdVSolitaryWaveControlModel := by
  simp [physicalShallowWaterSolitaryModel,
    numericalKdVSolitaryWaveControlModel,
    physicalWaveWithoutStationaryReductionModel,
    physicalFlatBackgroundWaveModel,
    physicalShallowWaterSolitaryContext,
    numericalKdVSolitaryWaveControlContext,
    physicalWaveWithoutStationaryReductionContext,
    physicalFlatBackgroundWaveContext,
    EstablishedSolitaryTravelingWaveAt,
    SelectedSolitaryTravelingWaveSemanticsAt,
    SolitaryTravelingWaveModel.NonvacuousSolitaryTravelingWaveAt,
    SolitaryTravelingWaveModel.SolitaryWaveSetup,
    SolitaryTravelingWaveModel.NontrivialLocalizedProfile,
    modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalSolitaryWaveSource where
  | kortewegDeVries1895
  | zabuskyKruskal1965
deriving DecidableEq, Repr

inductive PhysicalSolitaryWaveDerivation where
  | shallowWaterCapillarityAndStationaryProfile
  | periodicNormalizedKdVAndNumericalSolitonTrain
deriving DecidableEq, Repr

inductive PhysicalSolitaryWaveSourceBranch where
  | kortewegCapillarityCoefficient
  | kortewegPositiveElevationProfile
  | kortewegCapillaryDepressionProfile
  | kortewegApproximationScope
  | zabuskyNormalizedEvolution
  | zabuskyPeriodicCosineProtocol
  | zabuskyIsolatedPulseRelations
  | zabuskyNumericalConservation
  | zabuskyQualifiedNearRecurrence
deriving DecidableEq, Repr

inductive PhysicalSolitaryWaveScopeClaim where
  | kortewegPositiveShallowWaterPulse
  | kortewegCapillaryDepressionPulse
  | zabuskyIsolatedKdVPulse
  | zabuskyNumericallyObservedNearRecurrence
  | thermalizationMayOccurAfterLongTimes
  | shallowWaterApproximationProvesExactEulerSolution
  | observedPulseCollisionProvesCompleteIntegrability
  | nearReturnProvesExactFullStateRecurrence
  | fiveDigitEnergyCheckIsExactConservation
  | finiteRunExcludesFutureThermalization
  | closeInteractionMechanismCompletelySolved
  | cnoidalFamilyIdenticalToIsolatedPulse
deriving DecidableEq, Repr

/-- Printed source relations and numerical qualifications without proof fields. -/
structure PhysicalSolitaryWaveSourceReadout where
  source : PhysicalSolitaryWaveSource
  derivation : PhysicalSolitaryWaveDerivation
  branch : PhysicalSolitaryWaveSourceBranch
  model :
    SolitaryTravelingWaveModel
      PhysicalWaveDescription PhysicalWaveSystem PhysicalWaveEquation
        PhysicalWavePulse PhysicalWaveFrame PhysicalWaveBackground
          PhysicalWaveAmplitude PhysicalWaveWidth PhysicalWaveSpeed
            PhysicalWaveRegime
  canalDepthValue : Real
  gravityAccelerationValue : Real
  fluidDensityValue : Real
  capillaryTensionValue : Real
  capillarityDispersionCoefficientValue : Real
  criticalDepthSquaredValue : Real
  backgroundValue : Real
  signedAmplitudeValue : Real
  pulsePeakValue : Real
  pulseValueAtInfinity : Real
  pulseWidthValue : Real
  pulseProfileValueAt : Real -> Real
  pulseSpeedValue : Real
  normalizedDispersionParameterValue : Real
  evolutionTimeDerivativeValue : Real
  evolutionFieldValue : Real
  evolutionFirstSpaceDerivativeValue : Real
  evolutionThirdSpaceDerivativeValue : Real
  nonlinearCoefficientValue : Real
  spatialPeriodValue : Real
  initialProfileAtZeroValue : Real
  initialProfileAtHalfPeriodValue : Real
  observedPulseCountValue : Nat
  quantitativelyComparedPulseCountValue : Nat
  momentumDriftValue : Real
  energyDriftValue : Real
  fiveSignificantFigureEnergyToleranceValue : Real
  recurrenceTimeValue : Real
  nearProfileResidualValue : Real
  nearProfileToleranceValue : Real
  fullStateResidualValue : Real
  sechSquaredProfileRetained : Bool
  shallowWaterApproximationRetained : Bool
  capillarityContributionRetained : Bool
  periodicCosineInitialDataRetained : Bool
  numericalValidationRetained : Bool
  closeInteractionMechanismResolved : Bool
  exactEulerSolutionEstablished : Bool
  exactNumericalEnergyConservationEstablished : Bool
  exactFullStateRecurrenceEstablished : Bool
  asymptoticThermalizationExcluded : Bool

/-- Source-valued sech-squared shape, not merely a retained-profile flag. -/
def PhysicalKortewegSechSquaredProfileAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  ∀ position : Real,
    readout.pulseProfileValueAt position =
      readout.backgroundValue +
        readout.signedAmplitudeValue *
          (Real.cosh (position / readout.pulseWidthValue))⁻¹ ^ 2

def PhysicalKortewegCapillarityCoefficientAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .kortewegDeVries1895 ∧
    readout.derivation = .shallowWaterCapillarityAndStationaryProfile ∧
      readout.branch = .kortewegCapillarityCoefficient ∧
        readout.model = physicalShallowWaterSolitaryModel ∧
          0 < readout.canalDepthValue ∧
            0 < readout.gravityAccelerationValue ∧
              0 < readout.fluidDensityValue ∧
                0 ≤ readout.capillaryTensionValue ∧
                  readout.capillarityDispersionCoefficientValue =
                    readout.canalDepthValue ^ 3 / 3 -
                      readout.capillaryTensionValue *
                        readout.canalDepthValue /
                          (readout.fluidDensityValue *
                            readout.gravityAccelerationValue) ∧
                    readout.criticalDepthSquaredValue =
                        3 * readout.capillaryTensionValue /
                          (readout.fluidDensityValue *
                            readout.gravityAccelerationValue) ∧
                      readout.capillarityContributionRetained = true

def PhysicalKortewegPositiveElevationProfileAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .kortewegDeVries1895 ∧
    readout.derivation = .shallowWaterCapillarityAndStationaryProfile ∧
      readout.branch = .kortewegPositiveElevationProfile ∧
        readout.model = physicalShallowWaterSolitaryModel ∧
          0 < readout.canalDepthValue ∧
            0 < readout.gravityAccelerationValue ∧
              0 < readout.fluidDensityValue ∧
                0 ≤ readout.capillaryTensionValue ∧
                  readout.capillarityDispersionCoefficientValue =
                      readout.canalDepthValue ^ 3 / 3 -
                        readout.capillaryTensionValue *
                          readout.canalDepthValue /
                            (readout.fluidDensityValue *
                              readout.gravityAccelerationValue) ∧
                    readout.criticalDepthSquaredValue =
                        3 * readout.capillaryTensionValue /
                          (readout.fluidDensityValue *
                            readout.gravityAccelerationValue) ∧
                      readout.criticalDepthSquaredValue <
                          readout.canalDepthValue ^ 2 ∧
                        0 < readout.capillarityDispersionCoefficientValue ∧
                          0 < readout.signedAmplitudeValue ∧
                            0 < readout.pulseWidthValue ∧
                              readout.signedAmplitudeValue *
                                  readout.pulseWidthValue ^ 2 =
                                4 * readout.capillarityDispersionCoefficientValue ∧
                                readout.pulsePeakValue =
                                    readout.backgroundValue +
                                      readout.signedAmplitudeValue ∧
                                  readout.pulseValueAtInfinity =
                                      readout.backgroundValue ∧
                                    readout.sechSquaredProfileRetained = true ∧
                                      PhysicalKortewegSechSquaredProfileAt readout

def PhysicalKortewegCapillaryDepressionProfileAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .kortewegDeVries1895 ∧
    readout.derivation = .shallowWaterCapillarityAndStationaryProfile ∧
      readout.branch = .kortewegCapillaryDepressionProfile ∧
        readout.model = physicalShallowWaterSolitaryModel ∧
          0 < readout.canalDepthValue ∧
            0 < readout.gravityAccelerationValue ∧
              0 < readout.fluidDensityValue ∧
                0 ≤ readout.capillaryTensionValue ∧
                  readout.capillarityDispersionCoefficientValue =
                      readout.canalDepthValue ^ 3 / 3 -
                        readout.capillaryTensionValue * readout.canalDepthValue /
                          (readout.fluidDensityValue *
                            readout.gravityAccelerationValue) ∧
                    readout.criticalDepthSquaredValue =
                        3 * readout.capillaryTensionValue /
                          (readout.fluidDensityValue *
                            readout.gravityAccelerationValue) ∧
                      readout.canalDepthValue ^ 2 <
                          readout.criticalDepthSquaredValue ∧
                        readout.capillarityDispersionCoefficientValue < 0 ∧
                          readout.signedAmplitudeValue < 0 ∧
                            0 < readout.pulseWidthValue ∧
                              readout.signedAmplitudeValue *
                                  readout.pulseWidthValue ^ 2 =
                                4 * readout.capillarityDispersionCoefficientValue ∧
                                readout.pulsePeakValue =
                                    readout.backgroundValue +
                                      readout.signedAmplitudeValue ∧
                                  readout.pulseValueAtInfinity =
                                      readout.backgroundValue ∧
                                    readout.sechSquaredProfileRetained = true ∧
                                      PhysicalKortewegSechSquaredProfileAt readout

def PhysicalKortewegApproximationScopeAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .kortewegDeVries1895 ∧
    readout.derivation = .shallowWaterCapillarityAndStationaryProfile ∧
      readout.branch = .kortewegApproximationScope ∧
        readout.model = physicalShallowWaterSolitaryModel ∧
          readout.shallowWaterApproximationRetained = true ∧
            readout.exactEulerSolutionEstablished = false

def PhysicalZabuskyNormalizedEvolutionAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .zabuskyKruskal1965 ∧
    readout.derivation = .periodicNormalizedKdVAndNumericalSolitonTrain ∧
      readout.branch = .zabuskyNormalizedEvolution ∧
        readout.model = numericalKdVSolitaryWaveControlModel ∧
          0 < readout.normalizedDispersionParameterValue ∧
            readout.nonlinearCoefficientValue = 1 ∧
              readout.evolutionTimeDerivativeValue +
                  readout.nonlinearCoefficientValue *
                    readout.evolutionFieldValue *
                      readout.evolutionFirstSpaceDerivativeValue +
                  readout.normalizedDispersionParameterValue ^ 2 *
                    readout.evolutionThirdSpaceDerivativeValue = 0

def PhysicalZabuskyPeriodicCosineProtocolAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .zabuskyKruskal1965 ∧
    readout.derivation = .periodicNormalizedKdVAndNumericalSolitonTrain ∧
      readout.branch = .zabuskyPeriodicCosineProtocol ∧
        readout.model = numericalKdVSolitaryWaveControlModel ∧
          readout.spatialPeriodValue = 2 ∧
            readout.initialProfileAtZeroValue = 1 ∧
              readout.initialProfileAtHalfPeriodValue = -1 ∧
                readout.periodicCosineInitialDataRetained = true

def PhysicalZabuskyIsolatedPulseRelationsAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .zabuskyKruskal1965 ∧
    readout.derivation = .periodicNormalizedKdVAndNumericalSolitonTrain ∧
      readout.branch = .zabuskyIsolatedPulseRelations ∧
        readout.model = numericalKdVSolitaryWaveControlModel ∧
          0 < readout.signedAmplitudeValue ∧
            0 < readout.pulseWidthValue ∧
              readout.signedAmplitudeValue * readout.pulseWidthValue ^ 2 =
                  12 * readout.normalizedDispersionParameterValue ^ 2 ∧
                readout.pulseSpeedValue =
                    readout.backgroundValue + readout.signedAmplitudeValue / 3 ∧
                  readout.pulsePeakValue =
                      readout.backgroundValue + readout.signedAmplitudeValue ∧
                    readout.sechSquaredProfileRetained = true

def PhysicalZabuskyNumericalConservationAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .zabuskyKruskal1965 ∧
    readout.derivation = .periodicNormalizedKdVAndNumericalSolitonTrain ∧
      readout.branch = .zabuskyNumericalConservation ∧
        readout.model = numericalKdVSolitaryWaveControlModel ∧
          readout.observedPulseCountValue = 8 ∧
            readout.quantitativelyComparedPulseCountValue = 7 ∧
              readout.quantitativelyComparedPulseCountValue <
                  readout.observedPulseCountValue ∧
                readout.momentumDriftValue = 0 ∧
                  readout.fiveSignificantFigureEnergyToleranceValue =
                      1 / 100000 ∧
                    0 < readout.energyDriftValue ∧
                      readout.energyDriftValue ≤
                          readout.fiveSignificantFigureEnergyToleranceValue ∧
                        readout.exactNumericalEnergyConservationEstablished =
                          false

def PhysicalZabuskyQualifiedNearRecurrenceAt
    (readout : PhysicalSolitaryWaveSourceReadout) : Prop :=
  readout.source = .zabuskyKruskal1965 ∧
    readout.derivation = .periodicNormalizedKdVAndNumericalSolitonTrain ∧
      readout.branch = .zabuskyQualifiedNearRecurrence ∧
        readout.model = numericalKdVSolitaryWaveControlModel ∧
          0 < readout.recurrenceTimeValue ∧
            0 < readout.nearProfileResidualValue ∧
              readout.nearProfileResidualValue ≤
                  readout.nearProfileToleranceValue ∧
                0 < readout.fullStateResidualValue ∧
                  readout.closeInteractionMechanismResolved = false ∧
                    readout.exactFullStateRecurrenceEstablished = false ∧
                      readout.asymptoticThermalizationExcluded = false

noncomputable def physicalKortewegCapillarityReadout :
    PhysicalSolitaryWaveSourceReadout where
  source := .kortewegDeVries1895
  derivation := .shallowWaterCapillarityAndStationaryProfile
  branch := .kortewegCapillarityCoefficient
  model := physicalShallowWaterSolitaryModel
  canalDepthValue := 3
  gravityAccelerationValue := 3
  fluidDensityValue := 1
  capillaryTensionValue := 6
  capillarityDispersionCoefficientValue := 3
  criticalDepthSquaredValue := 6
  backgroundValue := 0
  signedAmplitudeValue := 3
  pulsePeakValue := 3
  pulseValueAtInfinity := 0
  pulseWidthValue := 2
  pulseProfileValueAt := fun position =>
    3 * (Real.cosh (position / 2))⁻¹ ^ 2
  pulseSpeedValue := 1
  normalizedDispersionParameterValue := 1
  evolutionTimeDerivativeValue := -3
  evolutionFieldValue := 1
  evolutionFirstSpaceDerivativeValue := 2
  evolutionThirdSpaceDerivativeValue := 1
  nonlinearCoefficientValue := 1
  spatialPeriodValue := 2
  initialProfileAtZeroValue := 1
  initialProfileAtHalfPeriodValue := -1
  observedPulseCountValue := 8
  quantitativelyComparedPulseCountValue := 7
  momentumDriftValue := 0
  energyDriftValue := 1 / 100000
  fiveSignificantFigureEnergyToleranceValue := 1 / 100000
  recurrenceTimeValue := 304 / 10
  nearProfileResidualValue := 1 / 100
  nearProfileToleranceValue := 1 / 100
  fullStateResidualValue := 1
  sechSquaredProfileRetained := true
  shallowWaterApproximationRetained := true
  capillarityContributionRetained := true
  periodicCosineInitialDataRetained := true
  numericalValidationRetained := true
  closeInteractionMechanismResolved := false
  exactEulerSolutionEstablished := false
  exactNumericalEnergyConservationEstablished := false
  exactFullStateRecurrenceEstablished := false
  asymptoticThermalizationExcluded := false

noncomputable def physicalKortewegPositivePulseReadout :=
  { physicalKortewegCapillarityReadout with
    branch := .kortewegPositiveElevationProfile }

noncomputable def physicalKortewegCapillaryDepressionReadout :=
  { physicalKortewegCapillarityReadout with
    branch := .kortewegCapillaryDepressionProfile
    canalDepthValue := 1
    capillarityDispersionCoefficientValue := -(5 / 3 : Real)
    signedAmplitudeValue := -(5 / 3 : Real)
    pulsePeakValue := -(5 / 3 : Real)
    pulseProfileValueAt := fun position =>
      -(5 / 3 : Real) * (Real.cosh (position / 2))⁻¹ ^ 2 }

noncomputable def physicalKortewegApproximationReadout :=
  { physicalKortewegCapillarityReadout with
    branch := .kortewegApproximationScope }

noncomputable def physicalZabuskyEvolutionReadout :=
  { physicalKortewegCapillarityReadout with
    source := .zabuskyKruskal1965
    derivation := .periodicNormalizedKdVAndNumericalSolitonTrain
    branch := .zabuskyNormalizedEvolution
    model := numericalKdVSolitaryWaveControlModel }

noncomputable def physicalZabuskyPeriodicProtocolReadout :=
  { physicalZabuskyEvolutionReadout with
    branch := .zabuskyPeriodicCosineProtocol }

noncomputable def physicalZabuskyIsolatedPulseReadout :=
  { physicalZabuskyEvolutionReadout with
    branch := .zabuskyIsolatedPulseRelations }

noncomputable def physicalZabuskyConservationReadout :=
  { physicalZabuskyEvolutionReadout with
    branch := .zabuskyNumericalConservation }

noncomputable def physicalZabuskyNearRecurrenceReadout :=
  { physicalZabuskyEvolutionReadout with
    branch := .zabuskyQualifiedNearRecurrence }

noncomputable def physicalKortewegCapillarityErasedControl :=
  { physicalKortewegCapillarityReadout with
    capillaryTensionValue := 0 }

noncomputable def physicalKortewegDispersionCoefficientChangedControl :=
  { physicalKortewegCapillarityReadout with
    capillarityDispersionCoefficientValue := 9 }

noncomputable def physicalKortewegPositiveWidthRelationChangedControl :=
  { physicalKortewegPositivePulseReadout with pulseWidthValue := 1 }

noncomputable def physicalKortewegPositiveProfileFlattenedControl :=
  { physicalKortewegPositivePulseReadout with pulsePeakValue := 0 }

noncomputable def physicalKortewegCapillaryDepressionSignReversedControl :=
  { physicalKortewegCapillaryDepressionReadout with
    signedAmplitudeValue := 3 }

noncomputable def physicalKortewegCriticalDepthErasedControl :=
  { physicalKortewegPositivePulseReadout with
    criticalDepthSquaredValue := 0 }

noncomputable def physicalKortewegDepressionThresholdChangedControl :=
  { physicalKortewegCapillaryDepressionReadout with
    criticalDepthSquaredValue := 1 }

noncomputable def physicalKortewegDepressionAtElevationDepthControl :=
  { physicalKortewegCapillaryDepressionReadout with
    canalDepthValue := 3 }

noncomputable def physicalKortewegDepressionProfileErasedControl :=
  { physicalKortewegCapillaryDepressionReadout with
    pulseProfileValueAt := fun _ => 0 }

noncomputable def physicalKortewegDepressionWidthChangedControl :=
  { physicalKortewegCapillaryDepressionReadout with
    pulseWidthValue := 1 }

noncomputable def physicalKortewegExactEulerSolutionClaimedControl :=
  { physicalKortewegApproximationReadout with
    exactEulerSolutionEstablished := true }

noncomputable def physicalZabuskyNonlinearCoefficientErasedControl :=
  { physicalZabuskyEvolutionReadout with nonlinearCoefficientValue := 0 }

noncomputable def physicalZabuskyDispersiveDerivativeErasedControl :=
  { physicalZabuskyEvolutionReadout with
    evolutionThirdSpaceDerivativeValue := 0 }

noncomputable def physicalZabuskyPeriodChangedControl :=
  { physicalZabuskyPeriodicProtocolReadout with spatialPeriodValue := 1 }

noncomputable def physicalZabuskyCosinePhaseChangedControl :=
  { physicalZabuskyPeriodicProtocolReadout with
    initialProfileAtHalfPeriodValue := 1 }

noncomputable def physicalZabuskyAmplitudeWidthRelationChangedControl :=
  { physicalZabuskyIsolatedPulseReadout with pulseWidthValue := 1 }

noncomputable def physicalZabuskyAmplitudeSpeedRelationChangedControl :=
  { physicalZabuskyIsolatedPulseReadout with pulseSpeedValue := 2 }

noncomputable def physicalZabuskyPulseComparisonCountChangedControl :=
  { physicalZabuskyConservationReadout with
    quantitativelyComparedPulseCountValue := 8 }

noncomputable def physicalZabuskyNumericalEnergyDeclaredExactControl :=
  { physicalZabuskyConservationReadout with
    exactNumericalEnergyConservationEstablished := true }

noncomputable def physicalZabuskyExactStateRecurrenceClaimedControl :=
  { physicalZabuskyNearRecurrenceReadout with
    exactFullStateRecurrenceEstablished := true }

noncomputable def physicalZabuskyCloseInteractionDeclaredSolvedControl :=
  { physicalZabuskyNearRecurrenceReadout with
    closeInteractionMechanismResolved := true }

noncomputable def physicalZabuskyThermalizationDeclaredImpossibleControl :=
  { physicalZabuskyNearRecurrenceReadout with
    asymptoticThermalizationExcluded := true }

def physicalSolitaryWavePossibility :
    PossibilityStatusContext
      PhysicalSolitaryWaveScopeClaim PhysicalSolitaryWaveSource where
  consideredPossibleAt
    | .thermalizationMayOccurAfterLongTimes, .zabuskyKruskal1965 => True
    | _, _ => False

def physicalSolitaryWaveEstablishment :
    EstablishmentStatusContext
      PhysicalSolitaryWaveScopeClaim PhysicalSolitaryWaveSource where
  establishedAt
    | .kortewegPositiveShallowWaterPulse, .kortewegDeVries1895 => True
    | .kortewegCapillaryDepressionPulse, .kortewegDeVries1895 => True
    | .zabuskyIsolatedKdVPulse, .zabuskyKruskal1965 => True
    | .zabuskyNumericallyObservedNearRecurrence,
        .zabuskyKruskal1965 => True
    | _, _ => False

theorem physical_korteweg_dispersion_retains_depth_gravity_density_and_capillarity :
    PhysicalKortewegCapillarityCoefficientAt physicalKortewegCapillarityReadout ∧
      physicalKortewegCapillarityReadout.capillarityDispersionCoefficientValue =
        3 := by
  norm_num [PhysicalKortewegCapillarityCoefficientAt,
    physicalKortewegCapillarityReadout]
  constructor
  · change (3 : Real) = 9 - 6
    norm_num
  · rfl

theorem physical_korteweg_positive_and_capillary_negative_pulses_are_distinct :
    PhysicalKortewegPositiveElevationProfileAt physicalKortewegPositivePulseReadout ∧
      PhysicalKortewegCapillaryDepressionProfileAt
          physicalKortewegCapillaryDepressionReadout ∧
        physicalKortewegCapillaryDepressionReadout.signedAmplitudeValue <
          physicalKortewegPositivePulseReadout.signedAmplitudeValue := by
  norm_num [PhysicalKortewegPositiveElevationProfileAt,
    PhysicalKortewegCapillaryDepressionProfileAt,
    PhysicalKortewegSechSquaredProfileAt,
    physicalKortewegPositivePulseReadout,
    physicalKortewegCapillaryDepressionReadout,
    physicalKortewegCapillarityReadout]
  constructor
  · constructor
    · change (3 : Real) = 9 - 6
      norm_num
    · rfl
  · constructor
    · change -(5 / 3 : Real) = 1 / 3 - 2
      norm_num
    · rfl

theorem physical_zabusky_normalized_kdv_retains_nonlinear_and_dispersive_terms :
    PhysicalZabuskyNormalizedEvolutionAt physicalZabuskyEvolutionReadout ∧
      physicalZabuskyEvolutionReadout.evolutionThirdSpaceDerivativeValue =
        1 := by
  norm_num [PhysicalZabuskyNormalizedEvolutionAt,
    physicalZabuskyEvolutionReadout, physicalKortewegCapillarityReadout]

theorem physical_zabusky_period_two_cosine_and_isolated_pulse_relations_are_distinct :
    PhysicalZabuskyPeriodicCosineProtocolAt
        physicalZabuskyPeriodicProtocolReadout ∧
      PhysicalZabuskyIsolatedPulseRelationsAt physicalZabuskyIsolatedPulseReadout ∧
        physicalZabuskyIsolatedPulseReadout.pulseSpeedValue = 1 := by
  norm_num [PhysicalZabuskyPeriodicCosineProtocolAt,
    PhysicalZabuskyIsolatedPulseRelationsAt,
    physicalZabuskyPeriodicProtocolReadout,
    physicalZabuskyIsolatedPulseReadout,
    physicalZabuskyEvolutionReadout, physicalKortewegCapillarityReadout]

theorem physical_zabusky_exact_momentum_and_five_digit_energy_checks_are_distinct :
    PhysicalZabuskyNumericalConservationAt physicalZabuskyConservationReadout ∧
      physicalZabuskyConservationReadout.momentumDriftValue = 0 ∧
        0 < physicalZabuskyConservationReadout.energyDriftValue := by
  norm_num [PhysicalZabuskyNumericalConservationAt,
    physicalZabuskyConservationReadout,
    physicalZabuskyEvolutionReadout, physicalKortewegCapillarityReadout]

theorem physical_zabusky_near_profile_return_does_not_establish_exact_recurrence :
    PhysicalZabuskyQualifiedNearRecurrenceAt physicalZabuskyNearRecurrenceReadout ∧
      0 < physicalZabuskyNearRecurrenceReadout.fullStateResidualValue := by
  norm_num [PhysicalZabuskyQualifiedNearRecurrenceAt,
    physicalZabuskyNearRecurrenceReadout,
    physicalZabuskyEvolutionReadout, physicalKortewegCapillarityReadout]

theorem korteweg_capillarity_dispersion_profile_width_and_depression_sign_are_independent :
    PhysicalKortewegCapillarityCoefficientAt physicalKortewegCapillarityReadout ∧
      ¬PhysicalKortewegCapillarityCoefficientAt
          physicalKortewegCapillarityErasedControl ∧
        ¬PhysicalKortewegCapillarityCoefficientAt
            physicalKortewegDispersionCoefficientChangedControl ∧
          PhysicalKortewegPositiveElevationProfileAt
              physicalKortewegPositivePulseReadout ∧
            ¬PhysicalKortewegPositiveElevationProfileAt
                physicalKortewegPositiveWidthRelationChangedControl ∧
              ¬PhysicalKortewegPositiveElevationProfileAt
                  physicalKortewegPositiveProfileFlattenedControl ∧
                PhysicalKortewegCapillaryDepressionProfileAt
                    physicalKortewegCapillaryDepressionReadout ∧
                  ¬PhysicalKortewegCapillaryDepressionProfileAt
                      physicalKortewegCapillaryDepressionSignReversedControl := by
  refine
    ⟨physical_korteweg_dispersion_retains_depth_gravity_density_and_capillarity.1,
      ?_, ?_, physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.1,
      ?_, ?_,
      physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.2.1,
      ?_⟩
  · intro erased
    norm_num [PhysicalKortewegCapillarityCoefficientAt,
      physicalKortewegCapillarityErasedControl,
      physicalKortewegCapillarityReadout] at erased
  · intro changed
    norm_num [PhysicalKortewegCapillarityCoefficientAt,
      physicalKortewegDispersionCoefficientChangedControl,
      physicalKortewegCapillarityReadout] at changed
    have impossible := changed.1
    change (9 : Real) = 9 - 6 at impossible
    norm_num at impossible
    change (9 : Real) = 3 at impossible
    norm_num at impossible
  · intro width
    norm_num [PhysicalKortewegPositiveElevationProfileAt,
      physicalKortewegPositiveWidthRelationChangedControl,
      physicalKortewegPositivePulseReadout,
      physicalKortewegCapillarityReadout] at width
  · intro flattened
    norm_num [PhysicalKortewegPositiveElevationProfileAt,
      physicalKortewegPositiveProfileFlattenedControl,
      physicalKortewegPositivePulseReadout,
      physicalKortewegCapillarityReadout] at flattened
  · intro reversed
    norm_num [PhysicalKortewegCapillaryDepressionProfileAt,
      physicalKortewegCapillaryDepressionSignReversedControl,
      physicalKortewegCapillaryDepressionReadout,
      physicalKortewegCapillarityReadout] at reversed

/-- Each source-valued threshold, physical regime, profile, and width matters. -/
theorem korteweg_critical_depth_negative_profile_and_width_are_independent :
    PhysicalKortewegPositiveElevationProfileAt
        physicalKortewegPositivePulseReadout ∧
      ¬PhysicalKortewegPositiveElevationProfileAt
          physicalKortewegCriticalDepthErasedControl ∧
        PhysicalKortewegCapillaryDepressionProfileAt
            physicalKortewegCapillaryDepressionReadout ∧
          ¬PhysicalKortewegCapillaryDepressionProfileAt
              physicalKortewegDepressionThresholdChangedControl ∧
            ¬PhysicalKortewegCapillaryDepressionProfileAt
                physicalKortewegDepressionAtElevationDepthControl ∧
              ¬PhysicalKortewegCapillaryDepressionProfileAt
                  physicalKortewegDepressionProfileErasedControl ∧
                ¬PhysicalKortewegCapillaryDepressionProfileAt
                  physicalKortewegDepressionWidthChangedControl := by
  refine
    ⟨physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.1,
      ?_,
      physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.2.1,
      ?_, ?_, ?_, ?_⟩
  · intro erased
    norm_num [PhysicalKortewegPositiveElevationProfileAt,
      physicalKortewegCriticalDepthErasedControl,
      physicalKortewegPositivePulseReadout,
      physicalKortewegCapillarityReadout] at erased
    have impossible := erased.2.1
    change (0 : Real) = 6 at impossible
    norm_num at impossible
  · intro changed
    norm_num [PhysicalKortewegCapillaryDepressionProfileAt,
      physicalKortewegDepressionThresholdChangedControl,
      physicalKortewegCapillaryDepressionReadout,
      physicalKortewegCapillarityReadout] at changed
  · intro wrongDepth
    norm_num [PhysicalKortewegCapillaryDepressionProfileAt,
      physicalKortewegDepressionAtElevationDepthControl,
      physicalKortewegCapillaryDepressionReadout,
      physicalKortewegCapillarityReadout] at wrongDepth
  · intro flattened
    have profile := flattened.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have peak := profile.2.2.2 0
    norm_num [physicalKortewegDepressionProfileErasedControl,
      physicalKortewegCapillaryDepressionReadout,
      physicalKortewegCapillarityReadout,
      PhysicalKortewegSechSquaredProfileAt] at peak
  · intro width
    norm_num [PhysicalKortewegCapillaryDepressionProfileAt,
      physicalKortewegDepressionWidthChangedControl,
      physicalKortewegCapillaryDepressionReadout,
      physicalKortewegCapillarityReadout] at width

theorem korteweg_shallow_water_approximation_does_not_supply_exact_euler_dynamics :
    PhysicalKortewegApproximationScopeAt physicalKortewegApproximationReadout ∧
      ¬PhysicalKortewegApproximationScopeAt
          physicalKortewegExactEulerSolutionClaimedControl := by
  norm_num [PhysicalKortewegApproximationScopeAt,
    physicalKortewegExactEulerSolutionClaimedControl,
    physicalKortewegApproximationReadout, physicalKortewegCapillarityReadout]

theorem zabusky_nonlinearity_dispersion_period_and_initial_cosine_are_independent :
    PhysicalZabuskyNormalizedEvolutionAt physicalZabuskyEvolutionReadout ∧
      ¬PhysicalZabuskyNormalizedEvolutionAt
          physicalZabuskyNonlinearCoefficientErasedControl ∧
        ¬PhysicalZabuskyNormalizedEvolutionAt
            physicalZabuskyDispersiveDerivativeErasedControl ∧
          PhysicalZabuskyPeriodicCosineProtocolAt
              physicalZabuskyPeriodicProtocolReadout ∧
            ¬PhysicalZabuskyPeriodicCosineProtocolAt
                physicalZabuskyPeriodChangedControl ∧
              ¬PhysicalZabuskyPeriodicCosineProtocolAt
                  physicalZabuskyCosinePhaseChangedControl := by
  norm_num [PhysicalZabuskyNormalizedEvolutionAt,
    PhysicalZabuskyPeriodicCosineProtocolAt,
    physicalZabuskyNonlinearCoefficientErasedControl,
    physicalZabuskyDispersiveDerivativeErasedControl,
    physicalZabuskyPeriodChangedControl,
    physicalZabuskyCosinePhaseChangedControl,
    physicalZabuskyPeriodicProtocolReadout,
    physicalZabuskyEvolutionReadout, physicalKortewegCapillarityReadout]

theorem zabusky_amplitude_width_speed_and_finite_pulse_comparisons_are_independent :
    PhysicalZabuskyIsolatedPulseRelationsAt physicalZabuskyIsolatedPulseReadout ∧
      ¬PhysicalZabuskyIsolatedPulseRelationsAt
          physicalZabuskyAmplitudeWidthRelationChangedControl ∧
        ¬PhysicalZabuskyIsolatedPulseRelationsAt
            physicalZabuskyAmplitudeSpeedRelationChangedControl ∧
          PhysicalZabuskyNumericalConservationAt
              physicalZabuskyConservationReadout ∧
            ¬PhysicalZabuskyNumericalConservationAt
                physicalZabuskyPulseComparisonCountChangedControl ∧
              ¬PhysicalZabuskyNumericalConservationAt
                  physicalZabuskyNumericalEnergyDeclaredExactControl := by
  norm_num [PhysicalZabuskyIsolatedPulseRelationsAt,
    PhysicalZabuskyNumericalConservationAt,
    physicalZabuskyAmplitudeWidthRelationChangedControl,
    physicalZabuskyAmplitudeSpeedRelationChangedControl,
    physicalZabuskyPulseComparisonCountChangedControl,
    physicalZabuskyNumericalEnergyDeclaredExactControl,
    physicalZabuskyIsolatedPulseReadout,
    physicalZabuskyConservationReadout,
    physicalZabuskyEvolutionReadout, physicalKortewegCapillarityReadout]

theorem zabusky_profile_near_return_interaction_and_thermalization_scope_are_independent :
    PhysicalZabuskyQualifiedNearRecurrenceAt physicalZabuskyNearRecurrenceReadout ∧
      ¬PhysicalZabuskyQualifiedNearRecurrenceAt
          physicalZabuskyExactStateRecurrenceClaimedControl ∧
        ¬PhysicalZabuskyQualifiedNearRecurrenceAt
            physicalZabuskyCloseInteractionDeclaredSolvedControl ∧
          ¬PhysicalZabuskyQualifiedNearRecurrenceAt
              physicalZabuskyThermalizationDeclaredImpossibleControl := by
  norm_num [PhysicalZabuskyQualifiedNearRecurrenceAt,
    physicalZabuskyExactStateRecurrenceClaimedControl,
    physicalZabuskyCloseInteractionDeclaredSolvedControl,
    physicalZabuskyThermalizationDeclaredImpossibleControl,
    physicalZabuskyNearRecurrenceReadout,
    physicalZabuskyEvolutionReadout, physicalKortewegCapillarityReadout]

theorem solitary_wave_source_overclaims_remain_epistemically_unestablished :
    ¬physicalSolitaryWaveEstablishment.establishedAt
        .shallowWaterApproximationProvesExactEulerSolution
          .kortewegDeVries1895 ∧
      ¬physicalSolitaryWaveEstablishment.establishedAt
          .observedPulseCollisionProvesCompleteIntegrability
            .zabuskyKruskal1965 ∧
        ¬physicalSolitaryWaveEstablishment.establishedAt
            .nearReturnProvesExactFullStateRecurrence
              .zabuskyKruskal1965 ∧
          ¬physicalSolitaryWaveEstablishment.establishedAt
              .fiveDigitEnergyCheckIsExactConservation
                .zabuskyKruskal1965 ∧
            ¬physicalSolitaryWaveEstablishment.establishedAt
                .closeInteractionMechanismCompletelySolved
                  .zabuskyKruskal1965 ∧
              physicalSolitaryWavePossibility.TentativeAt
                physicalSolitaryWaveEstablishment
                  .thermalizationMayOccurAfterLongTimes
                    .zabuskyKruskal1965 := by
  simp [physicalSolitaryWavePossibility, physicalSolitaryWaveEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    solitary_wave_sources_distinguish_capillarity_depression_kdv_pulses_numerical_conservation_and_scope :
    PhysicalKortewegCapillarityCoefficientAt physicalKortewegCapillarityReadout ∧
      PhysicalKortewegPositiveElevationProfileAt
          physicalKortewegPositivePulseReadout ∧
        PhysicalKortewegCapillaryDepressionProfileAt
            physicalKortewegCapillaryDepressionReadout ∧
          PhysicalKortewegApproximationScopeAt
              physicalKortewegApproximationReadout ∧
            PhysicalZabuskyNormalizedEvolutionAt physicalZabuskyEvolutionReadout ∧
              PhysicalZabuskyPeriodicCosineProtocolAt
                  physicalZabuskyPeriodicProtocolReadout ∧
                PhysicalZabuskyIsolatedPulseRelationsAt
                    physicalZabuskyIsolatedPulseReadout ∧
                  PhysicalZabuskyNumericalConservationAt
                      physicalZabuskyConservationReadout ∧
                    PhysicalZabuskyQualifiedNearRecurrenceAt
                        physicalZabuskyNearRecurrenceReadout ∧
                      physicalKortewegPositivePulseReadout.source ≠
                          physicalZabuskyIsolatedPulseReadout.source ∧
                        ¬physicalSolitaryWaveEstablishment.establishedAt
                            .nearReturnProvesExactFullStateRecurrence
                              .zabuskyKruskal1965 := by
  refine ⟨physical_korteweg_dispersion_retains_depth_gravity_density_and_capillarity.1,
    physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.1,
    physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.2.1,
    korteweg_shallow_water_approximation_does_not_supply_exact_euler_dynamics.1,
    physical_zabusky_normalized_kdv_retains_nonlinear_and_dispersive_terms.1,
    physical_zabusky_period_two_cosine_and_isolated_pulse_relations_are_distinct.1,
    physical_zabusky_period_two_cosine_and_isolated_pulse_relations_are_distinct.2.1,
    physical_zabusky_exact_momentum_and_five_digit_energy_checks_are_distinct.1,
    physical_zabusky_near_profile_return_does_not_establish_exact_recurrence.1,
    ?_, solitary_wave_source_overclaims_remain_epistemically_unestablished.2.2.1⟩
  decide

end Countermodels

end SolitaryTravelingWaveContext

end PhysicsLogic.Framework
