import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Framework.BrokenSymmetrySpectrum
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Broken-Symmetry Collective-Mode Conversion

Nambu 1960 and Anderson 1963 independently use the same narrow technical
inference. A selected gapless collective mode belongs to a spectrum in which
the selected interaction is absent. In a second spectrum the interaction is
active and couples that mode to another sector. A paper-local calculation can
then convert it into a finite-frequency mode of the interacting spectrum and
remove the original mode from that final spectrum.

Both papers also realize a stronger route in which the selected mode is not
merely labelled gapless: an independently established spontaneous-breaking
and scoped Goldstone-spectrum route precedes the conversion. The stronger
route is optional because a mode-conversion calculation need not in general
have a Goldstone origin.

The module does not identify the coupling, calculate a polarization tensor,
define a gauge field, or infer conversion from symmetry breaking alone.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uSymmetry uState uPhase uMode uSpectrum uInteraction uSystem
  uTheory uWorld uDerivation

structure CollectiveModeConversionComponent
    (Mode : Type uMode) (Spectrum : Type uSpectrum) where
  originalMode : Mode
  uncoupledSpectrum : Spectrum

structure CollectiveModeCouplingActivity
    (Mode : Type uMode) (Interaction : Type uInteraction)
    (System : Type uSystem) where
  originalMode : Mode
  interaction : Interaction
  system : System

/-!
The source-sensitive activity retains the common coupling activity together
with one typed paper-local derivation and an independent proposition stating
whether that derivation obtains. It stores no proof of coupling, conversion,
finite frequency, or spectrum replacement.
-/
structure CollectiveModeConversionDerivationSourceActivity
    (Mode : Type uMode) (Interaction : Type uInteraction)
    (System : Type uSystem) (Derivation : Type uDerivation) where
  couplingActivity : CollectiveModeCouplingActivity Mode Interaction System
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure CollectiveModeConversionOrganization
    (Spectrum : Type uSpectrum) (System : Type uSystem) where
  uncoupledSpectrum : Spectrum
  interactingSpectrum : Spectrum
  system : System

structure FiniteFrequencyModeConversionPhenomenon
    (Mode : Type uMode) (Spectrum : Type uSpectrum)
    (System : Type uSystem) where
  originalMode : Mode
  convertedMode : Mode
  interactingSpectrum : Spectrum
  system : System

structure CollectiveModeConversionSituation
    (System : Type uSystem) where
  system : System

/--
The selected mode-conversion calculation is proof-free. It retains its
physical indices and every proposition-valued relation family used by the
shared Goldstone-spectrum and conversion routes, but no proof that either
route applies or that the model represents a physical system.
-/
structure BrokenSymmetryModeConversionCalculationModel
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum)
    (Interaction : Type uInteraction)
    (System : Type uSystem) where
  symmetry : Symmetry
  phase : Phase
  originalMode : Mode
  convertedMode : Mode
  uncoupledSpectrum : Spectrum
  interactingSpectrum : Spectrum
  interaction : Interaction
  system : System
  continuousSymmetry : Symmetry → Prop
  exactLawSymmetry : Symmetry → Prop
  stateInPhase : State → Phase → Prop
  symmetryActs : Symmetry → State → State → Prop
  gaplessMode : Symmetry → Phase → Mode → Prop
  modeInSpectrum : Mode → Spectrum → Prop
  interactionAbsentFromSpectrum :
    Interaction → Spectrum → System → Prop
  interactionActiveInSpectrum :
    Interaction → Spectrum → System → Prop
  modeCoupledBy : Mode → Interaction → System → Prop
  modeConvertedInto : Mode → Mode → Interaction → System → Prop
  finiteFrequencyMode : Mode → Prop

namespace BrokenSymmetryModeConversionCalculationModel

variable
  {Symmetry : Type uSymmetry}
  {State : Type uState}
  {Phase : Type uPhase}
  {Mode : Type uMode}
  {Spectrum : Type uSpectrum}
  {Interaction : Type uInteraction}
  {System : Type uSystem}

/-- The uncoupled part of the conversion model as a spectrum calculation. -/
def toUncoupledSpectrumModel
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    BrokenSymmetrySpectrumCalculationModel
      Symmetry State Phase Mode Spectrum where
  symmetry := model.symmetry
  phase := model.phase
  spectrum := model.uncoupledSpectrum
  continuousSymmetry := model.continuousSymmetry
  exactLawSymmetry := model.exactLawSymmetry
  stateInPhase := model.stateInPhase
  symmetryActs := model.symmetryActs
  gaplessMode := model.gaplessMode
  modeInSpectrum := model.modeInSpectrum

/-- The selected phase is genuinely broken inside the conversion model. -/
def SpontaneouslyBrokenInAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model.toUncoupledSpectrumModel.SpontaneouslyBrokenInAt

/-- The selected original mode is gapless in the uncoupled spectrum. -/
def OriginalGaplessModeInUncoupledSpectrumAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model.gaplessMode model.symmetry model.phase model.originalMode ∧
    model.modeInSpectrum model.originalMode model.uncoupledSpectrum

/-- Every setup relation used by the selected conversion is active. -/
def SelectedConversionSetupContentAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model.OriginalGaplessModeInUncoupledSpectrumAt ∧
    model.interactionAbsentFromSpectrum
        model.interaction model.uncoupledSpectrum model.system ∧
      model.interactionActiveInSpectrum
          model.interaction model.interactingSpectrum model.system ∧
        model.modeCoupledBy
          model.originalMode model.interaction model.system

/-- The selected calculation produces the complete final-spectrum change. -/
def SelectedConversionResultContentAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model.modeConvertedInto model.originalMode model.convertedMode
      model.interaction model.system ∧
    model.finiteFrequencyMode model.convertedMode ∧
      model.modeInSpectrum model.convertedMode model.interactingSpectrum ∧
        ¬model.modeInSpectrum model.originalMode model.interactingSpectrum

/--
The direct physical content of a generic two-spectrum mode conversion.

The selected original mode and finite-frequency converted mode are distinct,
as are the uncoupled and interacting spectra, and every setup and final-state
relation is active. This endpoint deliberately does not assert a
broken-symmetry origin: a paper may establish this conversion pattern without
first earning a Goldstone-spectrum route.
-/
def NonvacuousModeConversionAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model.originalMode ≠ model.convertedMode ∧
    model.uncoupledSpectrum ≠ model.interactingSpectrum ∧
      model.SelectedConversionSetupContentAt ∧
        model.SelectedConversionResultContentAt

/--
The direct physical content of the stronger Goldstone-originated route.

The generic conversion remains visible, but it is paired with the direct
nonvacuous child spectrum: a continuous exact symmetry moves two distinct
states in the selected phase and a concrete gapless mode belongs to the
uncoupled spectrum. Keeping that child prevents a completed conversion from
retroactively manufacturing a spontaneous-breaking origin.
-/
def NonvacuousGoldstoneOriginatedModeConversionAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model.toUncoupledSpectrumModel.NonvacuousBrokenSymmetrySpectrumAt ∧
    model.NonvacuousModeConversionAt

def selectedCollectiveModeConversionComponent
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    CollectiveModeConversionComponent Mode Spectrum where
  originalMode := model.originalMode
  uncoupledSpectrum := model.uncoupledSpectrum

def selectedCollectiveModeCouplingActivity
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    CollectiveModeCouplingActivity Mode Interaction System where
  originalMode := model.originalMode
  interaction := model.interaction
  system := model.system

/-- The selected coupling activity together with one paper-local derivation. -/
def selectedCollectiveModeConversionDerivationSourceActivity
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CollectiveModeConversionDerivationSourceActivity
      Mode Interaction System Derivation where
  couplingActivity := model.selectedCollectiveModeCouplingActivity
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedCollectiveModeConversionOrganization
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    CollectiveModeConversionOrganization Spectrum System where
  uncoupledSpectrum := model.uncoupledSpectrum
  interactingSpectrum := model.interactingSpectrum
  system := model.system

def selectedFiniteFrequencyModeConversionPhenomenon
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    FiniteFrequencyModeConversionPhenomenon Mode Spectrum System where
  originalMode := model.originalMode
  convertedMode := model.convertedMode
  interactingSpectrum := model.interactingSpectrum
  system := model.system

def selectedCollectiveModeConversionSituation
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    CollectiveModeConversionSituation System where
  system := model.system

/-!
The mechanistic projection uses only the generic conversion route. The
original mode in the uncoupled spectrum is the component; the selected
interaction and its coupling are the activity; the distinct before-and-after
spectra in one system are the organization; and the calculated converted mode
and final-spectrum replacement form the phenomenon. No spontaneous-breaking
or Goldstone premise is inserted here.
-/
def toMechanisticExplanationContext
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    MechanisticExplanationContext
      (CollectiveModeConversionComponent Mode Spectrum)
      (CollectiveModeCouplingActivity Mode Interaction System)
      (CollectiveModeConversionOrganization Spectrum System)
      (FiniteFrequencyModeConversionPhenomenon Mode Spectrum System)
      (CollectiveModeConversionSituation System) where
  componentIn := fun component organization situation =>
    component = model.selectedCollectiveModeConversionComponent ∧
      organization = model.selectedCollectiveModeConversionOrganization ∧
        situation = model.selectedCollectiveModeConversionSituation ∧
          model.OriginalGaplessModeInUncoupledSpectrumAt ∧
            model.interactionAbsentFromSpectrum
              model.interaction component.uncoupledSpectrum model.system
  activityOf := fun activity component situation =>
    activity = model.selectedCollectiveModeCouplingActivity ∧
      component = model.selectedCollectiveModeConversionComponent ∧
        situation = model.selectedCollectiveModeConversionSituation ∧
          model.interactionActiveInSpectrum
              activity.interaction model.interactingSpectrum activity.system ∧
            model.modeCoupledBy
              activity.originalMode activity.interaction activity.system
  organizedAs := fun organization situation =>
    organization = model.selectedCollectiveModeConversionOrganization ∧
      situation = model.selectedCollectiveModeConversionSituation ∧
        organization.uncoupledSpectrum ≠ organization.interactingSpectrum
  organizationProduces := fun organization phenomenon situation =>
    organization = model.selectedCollectiveModeConversionOrganization ∧
      phenomenon = model.selectedFiniteFrequencyModeConversionPhenomenon ∧
        situation = model.selectedCollectiveModeConversionSituation ∧
          model.modeConvertedInto phenomenon.originalMode
            phenomenon.convertedMode model.interaction phenomenon.system
  predictsPhenomenon := fun phenomenon situation =>
    phenomenon = model.selectedFiniteFrequencyModeConversionPhenomenon ∧
      situation = model.selectedCollectiveModeConversionSituation ∧
        phenomenon.originalMode ≠ phenomenon.convertedMode ∧
          model.finiteFrequencyMode phenomenon.convertedMode ∧
            model.modeInSpectrum phenomenon.convertedMode
                phenomenon.interactingSpectrum ∧
              ¬model.modeInSpectrum phenomenon.originalMode
                phenomenon.interactingSpectrum

/-!
Source-sensitive mechanistic semantics. The component, spectra, coupling,
and converted phenomenon agree with the ordinary projection. Activity
realization additionally requires one independently realized paper-local
derivation, so the common finite-frequency endpoint does not identify
Nambu's matched vertex and Coulomb-polarization construction with Anderson's
self-consistent plasma-response and gauge-field-mixing argument.
-/
def toSourceSensitiveMechanisticExplanationContext
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MechanisticExplanationContext
      (CollectiveModeConversionComponent Mode Spectrum)
      (CollectiveModeConversionDerivationSourceActivity
        Mode Interaction System Derivation)
      (CollectiveModeConversionOrganization Spectrum System)
      (FiniteFrequencyModeConversionPhenomenon Mode Spectrum System)
      (CollectiveModeConversionSituation System) where
  componentIn := fun component organization situation =>
    component = model.selectedCollectiveModeConversionComponent ∧
      organization = model.selectedCollectiveModeConversionOrganization ∧
        situation = model.selectedCollectiveModeConversionSituation ∧
          model.OriginalGaplessModeInUncoupledSpectrumAt ∧
            model.interactionAbsentFromSpectrum
              model.interaction component.uncoupledSpectrum model.system
  activityOf := fun activity component situation =>
    activity =
        model.selectedCollectiveModeConversionDerivationSourceActivity
          sourceDerivation derivationObtains ∧
      component = model.selectedCollectiveModeConversionComponent ∧
        situation = model.selectedCollectiveModeConversionSituation ∧
          derivationObtains sourceDerivation ∧
            model.interactionActiveInSpectrum
              activity.couplingActivity.interaction
                model.interactingSpectrum activity.couplingActivity.system ∧
              model.modeCoupledBy
                activity.couplingActivity.originalMode
                  activity.couplingActivity.interaction
                    activity.couplingActivity.system
  organizedAs := fun organization situation =>
    organization = model.selectedCollectiveModeConversionOrganization ∧
      situation = model.selectedCollectiveModeConversionSituation ∧
        organization.uncoupledSpectrum ≠ organization.interactingSpectrum
  organizationProduces := fun organization phenomenon situation =>
    organization = model.selectedCollectiveModeConversionOrganization ∧
      phenomenon = model.selectedFiniteFrequencyModeConversionPhenomenon ∧
        situation = model.selectedCollectiveModeConversionSituation ∧
          model.modeConvertedInto phenomenon.originalMode
            phenomenon.convertedMode model.interaction phenomenon.system
  predictsPhenomenon := fun phenomenon situation =>
    phenomenon = model.selectedFiniteFrequencyModeConversionPhenomenon ∧
      situation = model.selectedCollectiveModeConversionSituation ∧
        phenomenon.originalMode ≠ phenomenon.convertedMode ∧
          model.finiteFrequencyMode phenomenon.convertedMode ∧
            model.modeInSpectrum phenomenon.convertedMode
                phenomenon.interactingSpectrum ∧
              ¬model.modeInSpectrum phenomenon.originalMode
                phenomenon.interactingSpectrum

def DirectMechanisticModeConversionExplanationAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.selectedFiniteFrequencyModeConversionPhenomenon
      model.selectedCollectiveModeConversionSituation

/-- A source-sensitive explanation of the selected mode conversion. -/
def DirectSourceMechanisticModeConversionExplanationAt
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      sourceDerivation derivationObtains).MechanisticallyExplains
    model.selectedFiniteFrequencyModeConversionPhenomenon
      model.selectedCollectiveModeConversionSituation

theorem nonvacuous_mode_conversion_realizes_mechanistic_explanation
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    (result : model.NonvacuousModeConversionAt) :
    model.DirectMechanisticModeConversionExplanationAt := by
  rcases result with
    ⟨modeDistinct, spectrumDistinct,
      ⟨originalGapless, interactionAbsent, interactionActive, coupled⟩,
      ⟨converted, finiteFrequency, convertedInSpectrum,
        originalAbsent⟩⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedCollectiveModeConversionComponent,
        model.selectedCollectiveModeCouplingActivity,
        model.selectedCollectiveModeConversionOrganization,
        ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, originalGapless, interactionAbsent⟩
    · exact ⟨rfl, rfl, rfl, interactionActive, coupled⟩
    · exact ⟨rfl, rfl, spectrumDistinct⟩
    · exact ⟨rfl, rfl, rfl, converted⟩
  · exact
      ⟨rfl, rfl, modeDistinct, finiteFrequency, convertedInSpectrum,
        originalAbsent⟩

/-!
A realized paper-local derivation and inhabited generic conversion realize
the source-sensitive mechanism without consuming an established result or
the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_nonvacuous_mode_conversion_realize_source_mechanistic_explanation
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (result : model.NonvacuousModeConversionAt) :
    model.DirectSourceMechanisticModeConversionExplanationAt
      sourceDerivation derivationObtains := by
  rcases result with
    ⟨modeDistinct, spectrumDistinct,
      ⟨originalGapless, interactionAbsent, interactionActive, coupled⟩,
      ⟨converted, finiteFrequency, convertedInSpectrum,
        originalAbsent⟩⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedCollectiveModeConversionComponent,
        model.selectedCollectiveModeConversionDerivationSourceActivity
          sourceDerivation derivationObtains,
        model.selectedCollectiveModeConversionOrganization,
        ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, originalGapless, interactionAbsent⟩
    · exact
        ⟨rfl, rfl, rfl, sourceRealized, interactionActive, coupled⟩
    · exact ⟨rfl, rfl, spectrumDistinct⟩
    · exact ⟨rfl, rfl, rfl, converted⟩
  · exact
      ⟨rfl, rfl, modeDistinct, finiteFrequency, convertedInSpectrum,
        originalAbsent⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_mechanistic_mode_conversion_explanation_exposes_derivation
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticModeConversionExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with
    ⟨⟨_component, _activity, _organization, _componentIn, activity,
      _organized, _produces⟩, _prediction⟩
  exact activity.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary collective
mode-conversion mechanism. The original mode, coupling activity, spectrum
organization, converted-mode production, and finite-frequency prediction are
unchanged; only the independently realized source derivation is discarded.
-/
theorem
    source_mechanistic_mode_conversion_explanation_entails_ordinary_explanation
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticModeConversionExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectMechanisticModeConversionExplanationAt := by
  rcases explanation with
    ⟨⟨component, _sourceActivity, organization, componentIn, activityOf,
      organizedAs, produces⟩, prediction⟩
  rcases activityOf with
    ⟨rfl, componentEq, situationEq, _sourceRealized, interactionActive,
      coupled⟩
  exact
    ⟨⟨component, model.selectedCollectiveModeCouplingActivity, organization,
      componentIn,
      ⟨rfl, componentEq, situationEq, interactionActive, coupled⟩,
      organizedAs, produces⟩, prediction⟩

end BrokenSymmetryModeConversionCalculationModel

/-- The containing theory is distinct from the selected calculation. -/
structure BrokenSymmetryModeConversionTheory
    (Theory : Type uTheory)
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum)
    (Interaction : Type uInteraction)
    (System : Type uSystem) where
  theory : Theory
  calculation :
    BrokenSymmetryModeConversionCalculationModel
      Symmetry State Phase Mode Spectrum Interaction System

/-- The represented physical world is distinct from model and theory. -/
structure BrokenSymmetryModeConversionWorld
    (World : Type uWorld)
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum)
    (Interaction : Type uInteraction)
    (System : Type uSystem) where
  world : World
  calculation :
    BrokenSymmetryModeConversionCalculationModel
      Symmetry State Phase Mode Spectrum Interaction System

/--
Only claims in the shared Goldstone-originated mode-conversion route transfer.
Paper-local response equations, polarization functions, gap calculations,
and relativistic interpretations are not constructors.
-/
inductive BrokenSymmetryModeConversionClaim where
  | selectedModeConversionData
  | spontaneousBreaking
  | goldstoneSpectrumBridge
  | goldstoneSpectrumRouteApplicable
  | establishedGoldstoneSpectrum
  | selectedGaplessMode
  | interactionAbsentFromUncoupledSpectrum
  | interactionActiveInInteractingSpectrum
  | modeCoupled
  | modeConversionSetup
  | modeConversionCalculation
  | modeConversionRouteApplicable
  | modeConverted
  | convertedModeFiniteFrequency
  | convertedModeInInteractingSpectrum
  | originalModeAbsentFromInteractingSpectrum
  | establishedModeConversion
  | goldstoneOriginatedConversionRouteApplicable
  | establishedGoldstoneOriginatedModeConversion

/--
Paper-local meanings for the selected conversion calculation, the theory
using it, and the physical world it represents.
-/
structure BrokenSymmetryModeConversionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum)
    (Interaction : Type uInteraction)
    (System : Type uSystem) where
  theoryUsesBrokenSymmetryModeConversionModel :
    Theory →
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System →
      Prop
  brokenSymmetryModeConversionModelRepresentsWorld :
    BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System →
      World → Prop
  theoryClaim :
    Theory →
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System →
      BrokenSymmetryModeConversionClaim → Prop
  physicalClaim :
    World →
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System →
      BrokenSymmetryModeConversionClaim → Prop

def brokenSymmetryModeConversionTheoryAt
    {Theory : Type uTheory}
    {Symmetry : Type uSymmetry}
    {State : Type uState}
    {Phase : Type uPhase}
    {Mode : Type uMode}
    {Spectrum : Type uSpectrum}
    {Interaction : Type uInteraction}
    {System : Type uSystem}
    (theory : Theory)
    (calculation :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    BrokenSymmetryModeConversionTheory
      Theory Symmetry State Phase Mode Spectrum Interaction System :=
  ⟨theory, calculation⟩

def brokenSymmetryModeConversionWorldAt
    {World : Type uWorld}
    {Symmetry : Type uSymmetry}
    {State : Type uState}
    {Phase : Type uPhase}
    {Mode : Type uMode}
    {Spectrum : Type uSpectrum}
    {Interaction : Type uInteraction}
    {System : Type uSystem}
    (world : World)
    (calculation :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) :
    BrokenSymmetryModeConversionWorld
      World Symmetry State Phase Mode Spectrum Interaction System :=
  ⟨world, calculation⟩

structure BrokenSymmetryModeConversionContext
    (Symmetry : Type uSymmetry)
    (State : Type uState)
    (Phase : Type uPhase)
    (Mode : Type uMode)
    (Spectrum : Type uSpectrum)
    (Interaction : Type uInteraction)
    (System : Type uSystem) where
  selectedSymmetry : Symmetry
  selectedPhase : Phase
  selectedOriginalMode : Mode
  selectedConvertedMode : Mode
  selectedUncoupledSpectrum : Spectrum
  selectedInteractingSpectrum : Spectrum
  selectedInteraction : Interaction
  selectedSystem : System
  spectrumContext :
    BrokenSymmetrySpectrumContext Symmetry State Phase Mode Spectrum
  interactionAbsentFromSpectrum :
    Interaction → Spectrum → System → Prop
  interactionActiveInSpectrum :
    Interaction → Spectrum → System → Prop
  modeCoupledBy : Mode → Interaction → System → Prop
  modeConvertedInto :
    Mode → Mode → Interaction → System → Prop
  finiteFrequencyMode : Mode → Prop

/--
Build the proof-free selected calculation while retaining every relation
family used by the shared Goldstone-originated conversion route.
-/
def BrokenSymmetryModeConversionContext.modelAt
    {Symmetry : Type uSymmetry}
    {State : Type uState}
    {Phase : Type uPhase}
    {Mode : Type uMode}
    {Spectrum : Type uSpectrum}
    {Interaction : Type uInteraction}
    {System : Type uSystem}
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry)
    (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction)
    (system : System) :
    BrokenSymmetryModeConversionCalculationModel
      Symmetry State Phase Mode Spectrum Interaction System where
  symmetry := symmetry
  phase := phase
  originalMode := originalMode
  convertedMode := convertedMode
  uncoupledSpectrum := uncoupledSpectrum
  interactingSpectrum := interactingSpectrum
  interaction := interaction
  system := system
  continuousSymmetry :=
    context.spectrumContext.breakingContext.continuousSymmetry
  exactLawSymmetry :=
    context.spectrumContext.breakingContext.exactLawSymmetry
  stateInPhase := context.spectrumContext.breakingContext.stateInPhase
  symmetryActs := context.spectrumContext.breakingContext.symmetryActs
  gaplessMode := context.spectrumContext.breakingContext.gaplessMode
  modeInSpectrum := context.spectrumContext.modeInSpectrum
  interactionAbsentFromSpectrum := context.interactionAbsentFromSpectrum
  interactionActiveInSpectrum := context.interactionActiveInSpectrum
  modeCoupledBy := context.modeCoupledBy
  modeConvertedInto := context.modeConvertedInto
  finiteFrequencyMode := context.finiteFrequencyMode

/--
The unique conversion model fixed by the context's eight selected physical
indices and eleven retained relation families.
-/
def BrokenSymmetryModeConversionContext.selectedModel
    {Symmetry : Type uSymmetry}
    {State : Type uState}
    {Phase : Type uPhase}
    {Mode : Type uMode}
    {Spectrum : Type uSpectrum}
    {Interaction : Type uInteraction}
    {System : Type uSystem}
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System) :
    BrokenSymmetryModeConversionCalculationModel
      Symmetry State Phase Mode Spectrum Interaction System :=
  context.modelAt context.selectedSymmetry context.selectedPhase
    context.selectedOriginalMode context.selectedConvertedMode
      context.selectedUncoupledSpectrum context.selectedInteractingSpectrum
        context.selectedInteraction context.selectedSystem

/-- Parameterized compatibility name used by generic route constructors. -/
abbrev brokenSymmetryModeConversionCalculationModelAt
    {Symmetry : Type uSymmetry}
    {State : Type uState}
    {Phase : Type uPhase}
    {Mode : Type uMode}
    {Spectrum : Type uSpectrum}
    {Interaction : Type uInteraction}
    {System : Type uSystem}
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry)
    (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction)
    (system : System) :
    BrokenSymmetryModeConversionCalculationModel
      Symmetry State Phase Mode Spectrum Interaction System :=
  context.modelAt symmetry phase originalMode convertedMode
    uncoupledSpectrum interactingSpectrum interaction system

namespace BrokenSymmetryModeConversionContext

variable
  {Symmetry : Type uSymmetry}
  {State : Type uState}
  {Phase : Type uPhase}
  {Mode : Type uMode}
  {Spectrum : Type uSpectrum}
  {Interaction : Type uInteraction}
  {System : Type uSystem}

/--
The proof-free model is exactly the context-owned selected model. A candidate
cannot choose its own symmetry, phase, modes, spectra, interaction, or system.
-/
def SelectedBrokenSymmetryModeConversionDataAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  model = context.selectedModel

/--
The exactly selected conversion model together with the physical setup used
by its conversion calculation. This proposition contains no calculation,
route, converted-mode output, or Goldstone-origin claim.
-/
def SelectedModeConversionSetupAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System) : Prop :=
  context.SelectedBrokenSymmetryModeConversionDataAt model ∧
    model.SelectedConversionSetupContentAt

def goldstoneSpectrumCalculationAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry)
    (phase : Phase)
    (spectrum : Spectrum) :
    BrokenSymmetrySpectrumCalculationModel
      Symmetry State Phase Mode Spectrum :=
  context.spectrumContext.calculationModelAt symmetry phase spectrum

def SelectedGaplessModeInSpectrumAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (mode : Mode) (spectrum : Spectrum) : Prop :=
  context.spectrumContext.breakingContext.gaplessMode
      symmetry phase mode ∧
    context.spectrumContext.modeInSpectrum mode spectrum

def ModeConversionSetupAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) : Prop :=
  context.SelectedGaplessModeInSpectrumAt
      symmetry phase originalMode uncoupledSpectrum ∧
    context.interactionAbsentFromSpectrum
        interaction uncoupledSpectrum system ∧
      context.interactionActiveInSpectrum
          interaction interactingSpectrum system ∧
        context.modeCoupledBy originalMode interaction system

def ModeConversionCalculationAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) : Prop :=
  context.ModeConversionSetupAt
      symmetry phase originalMode uncoupledSpectrum interactingSpectrum
        interaction system →
    context.modeConvertedInto
        originalMode convertedMode interaction system ∧
      context.finiteFrequencyMode convertedMode ∧
        context.spectrumContext.modeInSpectrum
            convertedMode interactingSpectrum ∧
          ¬context.spectrumContext.modeInSpectrum
            originalMode interactingSpectrum

def ModeConversionRouteApplicableAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) : Prop :=
  context.SelectedBrokenSymmetryModeConversionDataAt
      (context.modelAt symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system) ∧
    context.ModeConversionSetupAt
        symmetry phase originalMode uncoupledSpectrum interactingSpectrum
          interaction system ∧
      context.ModeConversionCalculationAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system

def EstablishedModeConversionAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) : Prop :=
  let model :=
    context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system
  context.SelectedBrokenSymmetryModeConversionDataAt model ∧
    model.NonvacuousModeConversionAt

/--
The stronger route used by Anderson and Nambu. The uncoupled spectrum must
first be established as a broken-symmetry Goldstone spectrum, and the selected
mode-conversion route must then be independently applicable to a particular
gapless mode in that spectrum.
-/
def GoldstoneOriginatedConversionRouteApplicableAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) : Prop :=
  context.spectrumContext.GoldstoneSpectrumRouteApplicableAt
      (context.goldstoneSpectrumCalculationAt
        symmetry phase uncoupledSpectrum) ∧
    context.ModeConversionRouteApplicableAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system

/--
The output-led stronger result retains exact selection for both the composed
conversion model and its uncoupled-spectrum child, together with the direct
nonvacuous Goldstone-originated conversion endpoint. The implication-valued
routes are reconstructed from these facts rather than stored here.
-/
def EstablishedGoldstoneOriginatedModeConversionAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) : Prop :=
  let model :=
    context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system
  context.SelectedBrokenSymmetryModeConversionDataAt model ∧
    context.spectrumContext.SelectedBrokenSymmetrySpectrumDataAt
        model.toUncoupledSpectrumModel ∧
      model.NonvacuousGoldstoneOriginatedModeConversionAt

def BrokenSymmetryModeConversionClaimHoldsAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (calculation :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    (claim : BrokenSymmetryModeConversionClaim) : Prop :=
  match claim with
  | .selectedModeConversionData =>
      context.SelectedBrokenSymmetryModeConversionDataAt calculation
  | .spontaneousBreaking =>
      (context.goldstoneSpectrumCalculationAt
        calculation.symmetry calculation.phase
          calculation.uncoupledSpectrum).SpontaneouslyBrokenInAt
  | .goldstoneSpectrumBridge =>
      (context.goldstoneSpectrumCalculationAt
        calculation.symmetry calculation.phase
          calculation.uncoupledSpectrum).GoldstoneSpectrumBridgeAt
  | .goldstoneSpectrumRouteApplicable =>
      context.spectrumContext.GoldstoneSpectrumRouteApplicableAt
        (context.goldstoneSpectrumCalculationAt
          calculation.symmetry calculation.phase
            calculation.uncoupledSpectrum)
  | .establishedGoldstoneSpectrum =>
      context.spectrumContext.EstablishedGoldstoneSpectrumAt
        (context.goldstoneSpectrumCalculationAt
          calculation.symmetry calculation.phase
            calculation.uncoupledSpectrum)
  | .selectedGaplessMode =>
      context.SelectedGaplessModeInSpectrumAt
        calculation.symmetry calculation.phase
          calculation.originalMode calculation.uncoupledSpectrum
  | .interactionAbsentFromUncoupledSpectrum =>
      context.interactionAbsentFromSpectrum
        calculation.interaction calculation.uncoupledSpectrum
          calculation.system
  | .interactionActiveInInteractingSpectrum =>
      context.interactionActiveInSpectrum
        calculation.interaction calculation.interactingSpectrum
          calculation.system
  | .modeCoupled =>
      context.modeCoupledBy
        calculation.originalMode calculation.interaction
          calculation.system
  | .modeConversionSetup =>
      context.ModeConversionSetupAt
        calculation.symmetry calculation.phase
          calculation.originalMode calculation.uncoupledSpectrum
            calculation.interactingSpectrum calculation.interaction
              calculation.system
  | .modeConversionCalculation =>
      context.ModeConversionCalculationAt
        calculation.symmetry calculation.phase
          calculation.originalMode calculation.convertedMode
            calculation.uncoupledSpectrum calculation.interactingSpectrum
              calculation.interaction calculation.system
  | .modeConversionRouteApplicable =>
      context.ModeConversionRouteApplicableAt
        calculation.symmetry calculation.phase
          calculation.originalMode calculation.convertedMode
            calculation.uncoupledSpectrum calculation.interactingSpectrum
              calculation.interaction calculation.system
  | .modeConverted =>
      context.modeConvertedInto
        calculation.originalMode calculation.convertedMode
          calculation.interaction calculation.system
  | .convertedModeFiniteFrequency =>
      context.finiteFrequencyMode calculation.convertedMode
  | .convertedModeInInteractingSpectrum =>
      context.spectrumContext.modeInSpectrum
        calculation.convertedMode calculation.interactingSpectrum
  | .originalModeAbsentFromInteractingSpectrum =>
      ¬context.spectrumContext.modeInSpectrum
        calculation.originalMode calculation.interactingSpectrum
  | .establishedModeConversion =>
      context.EstablishedModeConversionAt
        calculation.symmetry calculation.phase
          calculation.originalMode calculation.convertedMode
            calculation.uncoupledSpectrum calculation.interactingSpectrum
              calculation.interaction calculation.system
  | .goldstoneOriginatedConversionRouteApplicable =>
      context.GoldstoneOriginatedConversionRouteApplicableAt
        calculation.symmetry calculation.phase
          calculation.originalMode calculation.convertedMode
            calculation.uncoupledSpectrum calculation.interactingSpectrum
              calculation.interaction calculation.system
  | .establishedGoldstoneOriginatedModeConversion =>
      context.EstablishedGoldstoneOriginatedModeConversionAt
        calculation.symmetry calculation.phase
          calculation.originalMode calculation.convertedMode
            calculation.uncoupledSpectrum calculation.interactingSpectrum
              calculation.interaction calculation.system

def toTheoryModelContext
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry)
    (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction)
    (system : System) :
    TheoryModelContext
      (BrokenSymmetryModeConversionWorld
        World Symmetry State Phase Mode Spectrum Interaction System)
      (BrokenSymmetryModeConversionTheory
        Theory Symmetry State Phase Mode Spectrum Interaction System)
      (BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
      BrokenSymmetryModeConversionClaim
      Unit where
  modelOf calculation theory :=
    calculation =
        brokenSymmetryModeConversionCalculationModelAt
          context symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system ∧
      theory.calculation = calculation ∧
        context.SelectedModeConversionSetupAt calculation ∧
          interpretation.theoryUsesBrokenSymmetryModeConversionModel
            theory.theory calculation
  represents calculation world _scope :=
    calculation =
        brokenSymmetryModeConversionCalculationModelAt
          context symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system ∧
      world.calculation = calculation ∧
        context.SelectedModeConversionSetupAt calculation ∧
          interpretation.brokenSymmetryModeConversionModelRepresentsWorld
            calculation world.world
  modelEntails calculation claim _scope :=
    context.BrokenSymmetryModeConversionClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesBrokenSymmetryModeConversionModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.brokenSymmetryModeConversionModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System)
    (theory : Theory)
    (world : World)
    (symmetry : Symmetry)
    (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction)
    (system : System) : Prop :=
  let calculation :=
    brokenSymmetryModeConversionCalculationModelAt
      context symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system
  (context.toTheoryModelContext interpretation
    symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system
    |>.ModelConclusionsTransferToTheory
      calculation
      (brokenSymmetryModeConversionTheoryAt theory calculation)
      ()) ∧
    (context.toTheoryModelContext interpretation
    symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system
    |>.ModelConclusionsAreWorldSound
      calculation
      (brokenSymmetryModeConversionWorldAt world calculation)
      ())

def TheoryModelGroundedGoldstoneOriginatedModeConversionAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System)
    (theory : Theory)
    (world : World)
    (symmetry : Symmetry)
    (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction)
    (system : System) : Prop :=
  context.EstablishedGoldstoneOriginatedModeConversionAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system ∧
    context.TheoryModelGroundingAt
      interpretation theory world symmetry phase
        originalMode convertedMode uncoupledSpectrum interactingSpectrum
          interaction system

theorem setup_and_calculation_make_conversion_route_applicable
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (selected :
      context.SelectedBrokenSymmetryModeConversionDataAt
        (context.modelAt symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system))
    (setup :
      context.ModeConversionSetupAt
        symmetry phase originalMode uncoupledSpectrum interactingSpectrum
          interaction system)
    (calculation :
      context.ModeConversionCalculationAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.ModeConversionRouteApplicableAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system :=
  ⟨selected, setup, calculation⟩

theorem applicable_route_establishes_mode_conversion
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (applicable :
      context.ModeConversionRouteApplicableAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.EstablishedModeConversionAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system := by
  have result := applicable.2.2 applicable.2.1
  have modesDistinct : originalMode ≠ convertedMode := by
    intro equalModes
    rw [equalModes] at result
    exact result.2.2.2 result.2.2.1
  have spectraDistinct : uncoupledSpectrum ≠ interactingSpectrum := by
    intro equalSpectra
    rw [equalSpectra] at applicable
    exact result.2.2.2 applicable.2.1.1.2
  exact
    ⟨applicable.1, modesDistinct, spectraDistinct, applicable.2.1, result⟩

/-- Execute an applicable generic route directly into its inhabited output. -/
theorem applicable_route_exhibits_nonvacuous_mode_conversion
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (applicable :
      context.ModeConversionRouteApplicableAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
        |>.NonvacuousModeConversionAt := by
  have result := applicable.2.2 applicable.2.1
  have modesDistinct : originalMode ≠ convertedMode := by
    intro equalModes
    rw [equalModes] at result
    exact result.2.2.2 result.2.2.1
  have spectraDistinct : uncoupledSpectrum ≠ interactingSpectrum := by
    intro equalSpectra
    rw [equalSpectra] at applicable
    exact result.2.2.2 applicable.2.1.1.2
  exact ⟨modesDistinct, spectraDistinct, applicable.2.1, result⟩

/-!
A realized source derivation and the complete applicable route yield the
source-sensitive mechanism directly, without consuming an established
conversion or the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_mechanistic_mode_conversion_explanation
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.ModeConversionRouteApplicableAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
        |>.DirectSourceMechanisticModeConversionExplanationAt
          sourceDerivation derivationObtains :=
  (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
    |>.source_derivation_and_nonvacuous_mode_conversion_realize_source_mechanistic_explanation
      sourceDerivation derivationObtains sourceRealized
        (context.applicable_route_exhibits_nonvacuous_mode_conversion
          symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system route)

/-- The generic endpoint is definitionally exact and output-led. -/
theorem established_conversion_iff_selected_semantics_and_direct_outputs
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) :
    context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system ↔
      context.SelectedBrokenSymmetryModeConversionDataAt
          (context.modelAt symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system) ∧
        ((context.modelAt symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system)
          |>.NonvacuousModeConversionAt) :=
  Iff.rfl

theorem established_conversion_exposes_complete_route
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.ModeConversionRouteApplicableAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system := by
  exact
    ⟨established.1, established.2.2.2.1,
      fun _setup => established.2.2.2.2⟩

theorem established_conversion_exposes_selected_semantics
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.SelectedBrokenSymmetryModeConversionDataAt
      (context.modelAt symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system) :=
  established.1

theorem established_conversion_exposes_complete_setup
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.ModeConversionSetupAt symmetry phase originalMode
      uncoupledSpectrum interactingSpectrum interaction system :=
  established.2.2.2.1

theorem established_conversion_exposes_uncoupled_interaction_absence
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.interactionAbsentFromSpectrum
      interaction uncoupledSpectrum system :=
  established.2.2.2.1.2.1

theorem established_conversion_exposes_interacting_spectrum_activity
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.interactionActiveInSpectrum
      interaction interactingSpectrum system :=
  established.2.2.2.1.2.2.1

theorem established_conversion_exposes_mode_coupling
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.modeCoupledBy originalMode interaction system :=
  established.2.2.2.1.2.2.2

theorem established_conversion_exposes_conversion_calculation
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.ModeConversionCalculationAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system :=
  fun _setup => established.2.2.2.2

theorem established_conversion_exposes_conversion_result
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.modeConvertedInto
        originalMode convertedMode interaction system ∧
      context.finiteFrequencyMode convertedMode ∧
        context.spectrumContext.modeInSpectrum
            convertedMode interactingSpectrum ∧
          ¬context.spectrumContext.modeInSpectrum
            originalMode interactingSpectrum :=
  established.2.2.2.2

theorem established_conversion_exposes_spectrum_change
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.SelectedGaplessModeInSpectrumAt
        symmetry phase originalMode uncoupledSpectrum ∧
      context.finiteFrequencyMode convertedMode ∧
        context.spectrumContext.modeInSpectrum
            convertedMode interactingSpectrum ∧
          ¬context.spectrumContext.modeInSpectrum
            originalMode interactingSpectrum :=
  ⟨established.2.2.2.1.1, established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1, established.2.2.2.2.2.2.2⟩

theorem goldstone_and_conversion_routes_make_originated_route_applicable
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (goldstone :
      context.spectrumContext.GoldstoneSpectrumRouteApplicableAt
        (context.goldstoneSpectrumCalculationAt
          symmetry phase uncoupledSpectrum))
    (conversion :
      context.ModeConversionRouteApplicableAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.GoldstoneOriginatedConversionRouteApplicableAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system :=
  ⟨goldstone, conversion⟩

theorem applicable_originated_route_establishes_goldstone_mode_conversion
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (applicable :
      context.GoldstoneOriginatedConversionRouteApplicableAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.EstablishedGoldstoneOriginatedModeConversionAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system := by
  have spectrumEstablished :=
    context.spectrumContext
      |>.applicable_goldstone_route_establishes_full_spectral_result
        applicable.1
  have conversionEstablished :=
    context.applicable_route_establishes_mode_conversion
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system
          applicable.2
  exact
    ⟨conversionEstablished.1, spectrumEstablished.1,
      spectrumEstablished.2, conversionEstablished.2⟩

/-- The stronger endpoint is definitionally exact and output-led. -/
theorem
    established_originated_conversion_iff_selected_semantics_and_direct_outputs
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System) :
    context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system ↔
      context.SelectedBrokenSymmetryModeConversionDataAt
          (context.modelAt symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system) ∧
        context.spectrumContext.SelectedBrokenSymmetrySpectrumDataAt
            ((context.modelAt symmetry phase originalMode convertedMode
              uncoupledSpectrum interactingSpectrum interaction system)
                |>.toUncoupledSpectrumModel) ∧
          ((context.modelAt symmetry phase originalMode convertedMode
              uncoupledSpectrum interactingSpectrum interaction system)
            |>.NonvacuousGoldstoneOriginatedModeConversionAt) :=
  Iff.rfl

theorem established_conversion_exhibits_nonvacuous_two_spectrum_change
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
        |>.NonvacuousModeConversionAt :=
  established.2

/-- The complete generic conversion route realizes its interaction mechanism. -/
theorem established_conversion_realizes_mechanistic_explanation
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
        |>.DirectMechanisticModeConversionExplanationAt :=
  (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
    |>.nonvacuous_mode_conversion_realizes_mechanistic_explanation
      established.2

/--
An established originated route exposes both direct layers: its independently
earned Goldstone spectrum and its generic two-spectrum conversion.
-/
theorem established_originated_conversion_exhibits_nonvacuous_two_spectrum_change
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
        |>.NonvacuousGoldstoneOriginatedModeConversionAt :=
  established.2.2

/-- Goldstone origin strengthens, but is not needed by, the mechanism. -/
theorem established_originated_conversion_realizes_mechanistic_explanation
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
        |>.DirectMechanisticModeConversionExplanationAt :=
  (context.modelAt symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system)
    |>.nonvacuous_mode_conversion_realizes_mechanistic_explanation
      established.2.2.2

theorem nonvacuous_originated_conversion_exposes_nonvacuous_goldstone_spectrum
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    (originated : model.NonvacuousGoldstoneOriginatedModeConversionAt) :
    model.toUncoupledSpectrumModel.NonvacuousBrokenSymmetrySpectrumAt :=
  originated.1

theorem nonvacuous_originated_conversion_exposes_nonvacuous_mode_conversion
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    (originated : model.NonvacuousGoldstoneOriginatedModeConversionAt) :
    model.NonvacuousModeConversionAt :=
  originated.2

/--
A source-sensitive Goldstone-originated conversion retains the exactly
selected conversion model and its exactly selected uncoupled-spectrum child,
an inhabited broken-symmetry/two-spectrum endpoint, separately sourced
Goldstone and conversion explanations, and an additional paper-local joining
derivation. Agreement on a finite-frequency endpoint cannot identify Nambu's
Coulomb-resummed pair calculation with Anderson's conductor response and
superconducting gauge-field argument.
-/
def SourceSensitiveGoldstoneSupportedModeConversionAt
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System)
    {GoldstoneDerivation ConversionDerivation HandoffDerivation :
      Type uDerivation}
    (goldstoneSource : GoldstoneDerivation)
    (goldstoneObtains : GoldstoneDerivation → Prop)
    (conversionSource : ConversionDerivation)
    (conversionObtains : ConversionDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop) : Prop :=
  context.SelectedBrokenSymmetryModeConversionDataAt model ∧
    context.spectrumContext.SelectedBrokenSymmetrySpectrumDataAt
        model.toUncoupledSpectrumModel ∧
      model.NonvacuousGoldstoneOriginatedModeConversionAt ∧
        (context.spectrumContext
          |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
            model.toUncoupledSpectrumModel goldstoneSource goldstoneObtains) ∧
          model.DirectSourceMechanisticModeConversionExplanationAt
              conversionSource conversionObtains ∧
            handoffObtains handoffSource

/-- Independently sourced child explanations require a realized handoff. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_mode_conversion
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System}
    {GoldstoneDerivation ConversionDerivation HandoffDerivation :
      Type uDerivation}
    (goldstoneSource : GoldstoneDerivation)
    (goldstoneObtains : GoldstoneDerivation → Prop)
    (conversionSource : ConversionDerivation)
    (conversionObtains : ConversionDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop)
    (selectedConversion :
      context.SelectedBrokenSymmetryModeConversionDataAt model)
    (selectedSpectrum :
      context.spectrumContext.SelectedBrokenSymmetrySpectrumDataAt
        model.toUncoupledSpectrumModel)
    (originated : model.NonvacuousGoldstoneOriginatedModeConversionAt)
    (goldstoneExplanation :
      context.spectrumContext
        |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
          model.toUncoupledSpectrumModel goldstoneSource goldstoneObtains)
    (conversionExplanation :
      model.DirectSourceMechanisticModeConversionExplanationAt
        conversionSource conversionObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitiveGoldstoneSupportedModeConversionAt
      model goldstoneSource goldstoneObtains conversionSource
        conversionObtains handoffSource handoffObtains :=
  ⟨selectedConversion, selectedSpectrum, originated,
    goldstoneExplanation, conversionExplanation, handoff⟩

/-- The uncoupled broken-phase mode retains its independent source. -/
theorem source_sensitive_mode_conversion_exposes_goldstone_derivation
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System}
    {GoldstoneDerivation ConversionDerivation HandoffDerivation :
      Type uDerivation}
    {goldstoneSource : GoldstoneDerivation}
    {goldstoneObtains : GoldstoneDerivation → Prop}
    {conversionSource : ConversionDerivation}
    {conversionObtains : ConversionDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveGoldstoneSupportedModeConversionAt
        model goldstoneSource goldstoneObtains conversionSource
          conversionObtains handoffSource handoffObtains) :
    goldstoneObtains goldstoneSource :=
  context.spectrumContext
    |>.source_structural_goldstone_spectrum_explanation_exposes_derivation
      composition.2.2.2.1

/-- The finite-frequency interacting-spectrum conversion has its own source. -/
theorem source_sensitive_mode_conversion_exposes_conversion_derivation
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System}
    {GoldstoneDerivation ConversionDerivation HandoffDerivation :
      Type uDerivation}
    {goldstoneSource : GoldstoneDerivation}
    {goldstoneObtains : GoldstoneDerivation → Prop}
    {conversionSource : ConversionDerivation}
    {conversionObtains : ConversionDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveGoldstoneSupportedModeConversionAt
        model goldstoneSource goldstoneObtains conversionSource
          conversionObtains handoffSource handoffObtains) :
    conversionObtains conversionSource :=
  model.source_mechanistic_mode_conversion_explanation_exposes_derivation
    composition.2.2.2.2.1

/-- Neither sourced child nor the completed endpoint supplies a missing join. -/
theorem source_sensitive_mode_conversion_exposes_handoff_derivation
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System}
    {GoldstoneDerivation ConversionDerivation HandoffDerivation :
      Type uDerivation}
    {goldstoneSource : GoldstoneDerivation}
    {goldstoneObtains : GoldstoneDerivation → Prop}
    {conversionSource : ConversionDerivation}
    {conversionObtains : ConversionDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveGoldstoneSupportedModeConversionAt
        model goldstoneSource goldstoneObtains conversionSource
          conversionObtains handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  composition.2.2.2.2.2

/-- Source-sensitive composition preserves the inhabited originated endpoint. -/
theorem source_sensitive_mode_conversion_entails_nonvacuous_composition
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System}
    {GoldstoneDerivation ConversionDerivation HandoffDerivation :
      Type uDerivation}
    {goldstoneSource : GoldstoneDerivation}
    {goldstoneObtains : GoldstoneDerivation → Prop}
    {conversionSource : ConversionDerivation}
    {conversionObtains : ConversionDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveGoldstoneSupportedModeConversionAt
        model goldstoneSource goldstoneObtains conversionSource
          conversionObtains handoffSource handoffObtains) :
    model.NonvacuousGoldstoneOriginatedModeConversionAt :=
  composition.2.2.1

/--
The sourced result retains moved distinct phase states, the selected original
gapless mode, two distinct modes and spectra, absent versus active coupling,
and replacement by an actual finite-frequency interacting-spectrum mode.
-/
theorem
    source_sensitive_mode_conversion_retains_broken_phase_coupling_and_spectrum_change
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {model :
      BrokenSymmetryModeConversionCalculationModel
        Symmetry State Phase Mode Spectrum Interaction System}
    {GoldstoneDerivation ConversionDerivation HandoffDerivation :
      Type uDerivation}
    {goldstoneSource : GoldstoneDerivation}
    {goldstoneObtains : GoldstoneDerivation → Prop}
    {conversionSource : ConversionDerivation}
    {conversionObtains : ConversionDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveGoldstoneSupportedModeConversionAt
        model goldstoneSource goldstoneObtains conversionSource
          conversionObtains handoffSource handoffObtains) :
    model.continuousSymmetry model.symmetry ∧
      model.exactLawSymmetry model.symmetry ∧
        ∃ state transformed,
          model.stateInPhase state model.phase ∧
            model.stateInPhase transformed model.phase ∧
              model.symmetryActs model.symmetry state transformed ∧
                transformed ≠ state ∧
                  model.gaplessMode model.symmetry model.phase
                      model.originalMode ∧
                    model.modeInSpectrum model.originalMode
                        model.uncoupledSpectrum ∧
                      model.originalMode ≠ model.convertedMode ∧
                        model.uncoupledSpectrum ≠ model.interactingSpectrum ∧
                          model.interactionAbsentFromSpectrum
                              model.interaction model.uncoupledSpectrum
                                model.system ∧
                            model.interactionActiveInSpectrum
                                model.interaction model.interactingSpectrum
                                  model.system ∧
                              model.modeCoupledBy model.originalMode
                                  model.interaction model.system ∧
                                model.modeConvertedInto model.originalMode
                                    model.convertedMode model.interaction
                                      model.system ∧
                                  model.finiteFrequencyMode model.convertedMode ∧
                                    model.modeInSpectrum model.convertedMode
                                        model.interactingSpectrum ∧
                                      ¬model.modeInSpectrum model.originalMode
                                        model.interactingSpectrum := by
  rcases composition.2.2.1 with
    ⟨⟨continuous, exactSymmetry, state, transformed, _mode,
        stateInPhase, transformedInPhase, movesState, distinctStates,
        _gaplessWitness, _witnessInSpectrum⟩,
      ⟨distinctModes, distinctSpectra,
        ⟨⟨originalGapless, originalInSpectrum⟩,
          interactionAbsent, interactionActive, coupled⟩,
        ⟨converted, finiteFrequency, convertedInSpectrum,
          originalRemoved⟩⟩⟩
  exact
    ⟨continuous, exactSymmetry, state, transformed,
      stateInPhase, transformedInPhase, movesState, distinctStates,
      originalGapless, originalInSpectrum, distinctModes, distinctSpectra,
      interactionAbsent, interactionActive, coupled, converted,
      finiteFrequency, convertedInSpectrum, originalRemoved⟩

theorem established_originated_conversion_realizes_every_shared_claim
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    ∀ claim,
      context.BrokenSymmetryModeConversionClaimHoldsAt
        (brokenSymmetryModeConversionCalculationModelAt
          context symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system)
        claim := by
  have spectrumEstablished :
      context.spectrumContext.EstablishedGoldstoneSpectrumAt
        (context.goldstoneSpectrumCalculationAt
          symmetry phase uncoupledSpectrum) :=
    ⟨established.2.1, established.2.2.1⟩
  have conversionEstablished :
      context.EstablishedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system :=
    ⟨established.1, established.2.2.2⟩
  have spectrumRoute :=
    context.spectrumContext
      |>.established_goldstone_spectrum_exposes_complete_route
        spectrumEstablished
  have conversionRoute :=
    context.established_conversion_exposes_complete_route
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system
          conversionEstablished
  have originatedRoute :
      context.GoldstoneOriginatedConversionRouteApplicableAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system :=
    ⟨spectrumRoute, conversionRoute⟩
  intro claim
  cases claim with
  | selectedModeConversionData => exact established.1
  | spontaneousBreaking => exact spectrumRoute.1.2
  | goldstoneSpectrumBridge => exact spectrumRoute.2
  | goldstoneSpectrumRouteApplicable => exact spectrumRoute
  | establishedGoldstoneSpectrum => exact spectrumEstablished
  | selectedGaplessMode => exact conversionEstablished.2.2.2.1.1
  | interactionAbsentFromUncoupledSpectrum =>
      exact conversionEstablished.2.2.2.1.2.1
  | interactionActiveInInteractingSpectrum =>
      exact conversionEstablished.2.2.2.1.2.2.1
  | modeCoupled => exact conversionEstablished.2.2.2.1.2.2.2
  | modeConversionSetup => exact conversionEstablished.2.2.2.1
  | modeConversionCalculation =>
      exact fun _setup => conversionEstablished.2.2.2.2
  | modeConversionRouteApplicable => exact conversionRoute
  | modeConverted => exact conversionEstablished.2.2.2.2.1
  | convertedModeFiniteFrequency =>
      exact conversionEstablished.2.2.2.2.2.1
  | convertedModeInInteractingSpectrum =>
      exact conversionEstablished.2.2.2.2.2.2.1
  | originalModeAbsentFromInteractingSpectrum =>
      exact conversionEstablished.2.2.2.2.2.2.2
  | establishedModeConversion => exact conversionEstablished
  | goldstoneOriginatedConversionRouteApplicable => exact originatedRoute
  | establishedGoldstoneOriginatedModeConversion => exact established

/--
Ground one exactly selected physical conversion setup through explicit theory
and world bridges. No conversion calculation, Goldstone route, conversion
route, or converted-spectrum result is a premise of this constructor.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System)
    {theory : Theory}
    {world : World}
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (setup :
      context.SelectedModeConversionSetupAt
        (brokenSymmetryModeConversionCalculationModelAt
          context symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system))
    (theoryUse :
      interpretation.theoryUsesBrokenSymmetryModeConversionModel
        theory
        (brokenSymmetryModeConversionCalculationModelAt
          context symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system))
    (worldRepresentation :
      interpretation.brokenSymmetryModeConversionModelRepresentsWorld
        (brokenSymmetryModeConversionCalculationModelAt
          context symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system)
        world)
    (theoryTransfer :
      ∀ claim,
        context.BrokenSymmetryModeConversionClaimHoldsAt
            (brokenSymmetryModeConversionCalculationModelAt
              context symmetry phase originalMode convertedMode
                uncoupledSpectrum interactingSpectrum interaction system)
            claim →
          interpretation.theoryClaim theory
            (brokenSymmetryModeConversionCalculationModelAt
              context symmetry phase originalMode convertedMode
                uncoupledSpectrum interactingSpectrum interaction system)
            claim)
    (worldTransfer :
      ∀ claim,
        context.BrokenSymmetryModeConversionClaimHoldsAt
            (brokenSymmetryModeConversionCalculationModelAt
              context symmetry phase originalMode convertedMode
                uncoupledSpectrum interactingSpectrum interaction system)
            claim →
          interpretation.physicalClaim world
            (brokenSymmetryModeConversionCalculationModelAt
              context symmetry phase originalMode convertedMode
                uncoupledSpectrum interactingSpectrum interaction system)
            claim) :
    context.TheoryModelGroundingAt
      interpretation theory world symmetry phase
        originalMode convertedMode uncoupledSpectrum interactingSpectrum
          interaction system := by
  let calculation :=
    brokenSymmetryModeConversionCalculationModelAt
      context symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system
  let semantics :=
    context.toTheoryModelContext interpretation
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system
  change
    semantics.ModelConclusionsTransferToTheory
        calculation
          (brokenSymmetryModeConversionTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation
          (brokenSymmetryModeConversionWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, rfl, setup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion⟩
  · constructor
    · exact ⟨rfl, rfl, setup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion⟩

/-- Grounding exposes the exactly selected physical conversion setup. -/
theorem theory_model_grounding_exposes_selected_mode_conversion_setup
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System}
    {theory : Theory}
    {world : World}
    {symmetry : Symmetry}
    {phase : Phase}
    {originalMode convertedMode : Mode}
    {uncoupledSpectrum interactingSpectrum : Spectrum}
    {interaction : Interaction}
    {system : System}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world symmetry phase
          originalMode convertedMode uncoupledSpectrum interactingSpectrum
            interaction system) :
    context.SelectedModeConversionSetupAt
      (context.modelAt symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system) :=
  grounding.1.1.2.2.1

theorem established_originated_conversion_and_grounding_establish_theory_model_grounded_conversion
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System)
    {theory : Theory}
    {world : World}
    {symmetry : Symmetry}
    {phase : Phase}
    {originalMode convertedMode : Mode}
    {uncoupledSpectrum interactingSpectrum : Spectrum}
    {interaction : Interaction}
    {system : System}
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world symmetry phase
          originalMode convertedMode uncoupledSpectrum interactingSpectrum
            interaction system) :
    context.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
      interpretation theory world symmetry phase
        originalMode convertedMode uncoupledSpectrum interactingSpectrum
          interaction system :=
  ⟨established, grounding⟩

theorem grounded_originated_conversion_exposes_complete_technical_route
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System}
    {theory : Theory}
    {world : World}
    {symmetry : Symmetry}
    {phase : Phase}
    {originalMode convertedMode : Mode}
    {uncoupledSpectrum interactingSpectrum : Spectrum}
    {interaction : Interaction}
    {system : System}
    (grounded :
      context.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
        interpretation theory world symmetry phase
          originalMode convertedMode uncoupledSpectrum interactingSpectrum
            interaction system) :
    context.GoldstoneOriginatedConversionRouteApplicableAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system := by
  exact
    context.established_originated_conversion_realizes_every_shared_claim
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system
          grounded.1 .goldstoneOriginatedConversionRouteApplicable

theorem grounded_originated_conversion_exposes_theory_and_world_bridges
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System}
    {theory : Theory}
    {world : World}
    {symmetry : Symmetry}
    {phase : Phase}
    {originalMode convertedMode : Mode}
    {uncoupledSpectrum interactingSpectrum : Spectrum}
    {interaction : Interaction}
    {system : System}
    (grounded :
      context.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
        interpretation theory world symmetry phase
          originalMode convertedMode uncoupledSpectrum interactingSpectrum
            interaction system) :
    context.TheoryModelGroundingAt
      interpretation theory world symmetry phase
        originalMode convertedMode uncoupledSpectrum interactingSpectrum
          interaction system :=
  grounded.2

theorem grounded_originated_conversion_exposes_goldstone_origin
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System}
    {theory : Theory}
    {world : World}
    {symmetry : Symmetry}
    {phase : Phase}
    {originalMode convertedMode : Mode}
    {uncoupledSpectrum interactingSpectrum : Spectrum}
    {interaction : Interaction}
    {system : System}
    (grounded :
      context.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
        interpretation theory world symmetry phase
          originalMode convertedMode uncoupledSpectrum interactingSpectrum
            interaction system) :
    context.spectrumContext.EstablishedGoldstoneSpectrumAt
      (context.goldstoneSpectrumCalculationAt
        symmetry phase uncoupledSpectrum) :=
  ⟨grounded.1.2.1, grounded.1.2.2.1⟩

theorem grounded_originated_conversion_exposes_final_spectrum_change
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System}
    {theory : Theory}
    {world : World}
    {symmetry : Symmetry}
    {phase : Phase}
    {originalMode convertedMode : Mode}
    {uncoupledSpectrum interactingSpectrum : Spectrum}
    {interaction : Interaction}
    {system : System}
    (grounded :
      context.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
        interpretation theory world symmetry phase
          originalMode convertedMode uncoupledSpectrum interactingSpectrum
            interaction system) :
    context.modeConvertedInto
        originalMode convertedMode interaction system ∧
      context.finiteFrequencyMode convertedMode ∧
        context.spectrumContext.modeInSpectrum
            convertedMode interactingSpectrum ∧
          ¬context.spectrumContext.modeInSpectrum
            originalMode interactingSpectrum :=
  context.established_conversion_exposes_conversion_result
    symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system
        ⟨grounded.1.1, grounded.1.2.2.2⟩

theorem grounded_originated_conversion_transfers_all_claims
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BrokenSymmetryModeConversionInterpretation
        Theory World Symmetry State Phase Mode Spectrum Interaction System}
    {theory : Theory}
    {world : World}
    {symmetry : Symmetry}
    {phase : Phase}
    {originalMode convertedMode : Mode}
    {uncoupledSpectrum interactingSpectrum : Spectrum}
    {interaction : Interaction}
    {system : System}
    (grounded :
      context.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
        interpretation theory world symmetry phase
          originalMode convertedMode uncoupledSpectrum interactingSpectrum
            interaction system) :
    let calculation :=
      brokenSymmetryModeConversionCalculationModelAt
        context symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system
    ∀ claim,
      (context.toTheoryModelContext interpretation
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system
        |>.theoryEntails
          (brokenSymmetryModeConversionTheoryAt theory calculation)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system
        |>.trueIn
          (brokenSymmetryModeConversionWorldAt world calculation)
          claim ()) := by
  dsimp only
  intro claim
  let calculation :=
    brokenSymmetryModeConversionCalculationModelAt
      context symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system
  have modelConclusion :
      context.toTheoryModelContext interpretation
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system
        |>.modelEntails calculation claim () := by
    exact
      context.established_originated_conversion_realizes_every_shared_claim
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system
            grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation
          symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system)
        calculation
        (brokenSymmetryModeConversionTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation
          symmetry phase originalMode convertedMode
            uncoupledSpectrum interactingSpectrum interaction system)
        calculation
        (brokenSymmetryModeConversionWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

theorem established_originated_conversion_exposes_complete_route
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.GoldstoneOriginatedConversionRouteApplicableAt
      symmetry phase originalMode convertedMode
        uncoupledSpectrum interactingSpectrum interaction system := by
  exact
    ⟨context.spectrumContext
        |>.established_goldstone_spectrum_exposes_complete_route
          ⟨established.2.1, established.2.2.1⟩,
      context.established_conversion_exposes_complete_route
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system
            ⟨established.1, established.2.2.2⟩⟩

theorem established_originated_conversion_exposes_spontaneous_breaking
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.spectrumContext.breakingContext.SpontaneouslyBrokenIn
      symmetry phase :=
  context.spectrumContext
    |>.established_goldstone_spectrum_exposes_spontaneous_breaking
      ⟨established.2.1, established.2.2.1⟩

theorem established_originated_conversion_exposes_original_gapless_mode
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.SelectedGaplessModeInSpectrumAt
      symmetry phase originalMode uncoupledSpectrum :=
  (context.established_conversion_exposes_spectrum_change
    symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system
        ⟨established.1, established.2.2.2⟩).1

theorem established_originated_conversion_exposes_final_spectrum_change
    (context :
      BrokenSymmetryModeConversionContext
        Symmetry State Phase Mode Spectrum Interaction System)
    (symmetry : Symmetry) (phase : Phase)
    (originalMode convertedMode : Mode)
    (uncoupledSpectrum interactingSpectrum : Spectrum)
    (interaction : Interaction) (system : System)
    (established :
      context.EstablishedGoldstoneOriginatedModeConversionAt
        symmetry phase originalMode convertedMode
          uncoupledSpectrum interactingSpectrum interaction system) :
    context.modeConvertedInto
        originalMode convertedMode interaction system ∧
      context.finiteFrequencyMode convertedMode ∧
        context.spectrumContext.modeInSpectrum
            convertedMode interactingSpectrum ∧
          ¬context.spectrumContext.modeInSpectrum
            originalMode interactingSpectrum :=
  context.established_conversion_exposes_conversion_result
    symmetry phase originalMode convertedMode
      uncoupledSpectrum interactingSpectrum interaction system
        ⟨established.1, established.2.2.2⟩

namespace Countermodels

inductive TestMode where
  | gapless
  | finite
deriving DecidableEq

inductive TestSpectrum where
  | uncoupled
  | interacting
deriving DecidableEq

def absenceWithoutInteractingActivity :
    BrokenSymmetryModeConversionContext
      Unit Unit Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun _ _ => True
          symmetryActs := fun _ _ _ => True
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        mode = .gapless ∧ spectrum = .uncoupled }
  interactionAbsentFromSpectrum := fun _ spectrum _ =>
    spectrum = .uncoupled
  interactionActiveInSpectrum := fun _ _ _ => False
  modeCoupledBy := fun mode _ _ => mode = .gapless
  modeConvertedInto := fun _ _ _ _ => False
  finiteFrequencyMode := fun mode => mode = .finite

def absenceWithoutInteractingActivityModel :
    BrokenSymmetryModeConversionCalculationModel
      Unit Unit Unit TestMode TestSpectrum Unit Unit :=
  absenceWithoutInteractingActivity.selectedModel

theorem uncoupled_interaction_absence_does_not_supply_interacting_activity :
    (absenceWithoutInteractingActivity
        |>.SelectedBrokenSymmetryModeConversionDataAt
          absenceWithoutInteractingActivityModel) ∧
      absenceWithoutInteractingActivity.interactionAbsentFromSpectrum
          () .uncoupled () ∧
        ¬absenceWithoutInteractingActivity.interactionActiveInSpectrum
            () .interacting () ∧
          ¬absenceWithoutInteractingActivity.ModeConversionSetupAt
              () () .gapless .uncoupled .interacting () () ∧
            ¬absenceWithoutInteractingActivity.ModeConversionRouteApplicableAt
                () () .gapless .finite .uncoupled .interacting () () ∧
              ¬absenceWithoutInteractingActivity.EstablishedModeConversionAt
                () () .gapless .finite .uncoupled .interacting () () := by
  simp [absenceWithoutInteractingActivity,
    absenceWithoutInteractingActivityModel,
    SelectedBrokenSymmetryModeConversionDataAt,
    ModeConversionSetupAt, ModeConversionRouteApplicableAt,
    EstablishedModeConversionAt,
    BrokenSymmetryModeConversionCalculationModel.NonvacuousModeConversionAt,
    BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
    BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
    BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
    BrokenSymmetryModeConversionContext.modelAt,
    SelectedGaplessModeInSpectrumAt]

def activityWithoutUncoupledAbsence :
    BrokenSymmetryModeConversionContext
      Unit Unit Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun _ _ => True
          symmetryActs := fun _ _ _ => True
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        mode = .gapless ∧ spectrum = .uncoupled }
  interactionAbsentFromSpectrum := fun _ _ _ => False
  interactionActiveInSpectrum := fun _ spectrum _ =>
    spectrum = .interacting
  modeCoupledBy := fun mode _ _ => mode = .gapless
  modeConvertedInto := fun _ _ _ _ => False
  finiteFrequencyMode := fun mode => mode = .finite

def activityWithoutUncoupledAbsenceModel :
    BrokenSymmetryModeConversionCalculationModel
      Unit Unit Unit TestMode TestSpectrum Unit Unit :=
  activityWithoutUncoupledAbsence.selectedModel

theorem interacting_activity_does_not_supply_uncoupled_interaction_absence :
    (activityWithoutUncoupledAbsence
        |>.SelectedBrokenSymmetryModeConversionDataAt
          activityWithoutUncoupledAbsenceModel) ∧
      activityWithoutUncoupledAbsence.interactionActiveInSpectrum
          () .interacting () ∧
        ¬activityWithoutUncoupledAbsence.interactionAbsentFromSpectrum
            () .uncoupled () ∧
          ¬activityWithoutUncoupledAbsence.ModeConversionSetupAt
              () () .gapless .uncoupled .interacting () () ∧
            ¬activityWithoutUncoupledAbsence.ModeConversionRouteApplicableAt
                () () .gapless .finite .uncoupled .interacting () () ∧
              ¬activityWithoutUncoupledAbsence.EstablishedModeConversionAt
                () () .gapless .finite .uncoupled .interacting () () := by
  simp [activityWithoutUncoupledAbsence,
    activityWithoutUncoupledAbsenceModel,
    SelectedBrokenSymmetryModeConversionDataAt,
    ModeConversionSetupAt, ModeConversionRouteApplicableAt,
    EstablishedModeConversionAt,
    BrokenSymmetryModeConversionCalculationModel.NonvacuousModeConversionAt,
    BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
    BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
    BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
    BrokenSymmetryModeConversionContext.modelAt,
    SelectedGaplessModeInSpectrumAt]

def setupWithoutConversion :
    BrokenSymmetryModeConversionContext
      Unit Unit Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun _ _ => True
          symmetryActs := fun _ _ _ => True
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        mode = .gapless ∧ spectrum = .uncoupled }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun mode _ _ => mode = .gapless
  modeConvertedInto := fun _ _ _ _ => False
  finiteFrequencyMode := fun mode => mode = .finite

theorem setup_does_not_perform_conversion_calculation :
    setupWithoutConversion.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () ∧
      ¬setupWithoutConversion.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () := by
  have setup :
      setupWithoutConversion.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () :=
    ⟨⟨rfl, ⟨rfl, rfl⟩⟩, trivial, trivial, rfl⟩
  refine ⟨setup, ?_⟩
  intro bridge
  exact (bridge setup).1

def conversionWithoutFiniteFrequency :
    BrokenSymmetryModeConversionContext
      Unit Unit Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun _ _ => True
          symmetryActs := fun _ _ _ => True
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        (mode = .gapless ∧ spectrum = .uncoupled) ∨
          (mode = .finite ∧ spectrum = .interacting) }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun _ _ _ => True
  modeConvertedInto := fun original converted _ _ =>
    original = .gapless ∧ converted = .finite
  finiteFrequencyMode := fun mode =>
    mode = .gapless ∧ mode = .finite

theorem conversion_relation_does_not_imply_finite_frequency :
    conversionWithoutFiniteFrequency.modeConvertedInto
        .gapless .finite () () ∧
      ¬conversionWithoutFiniteFrequency.finiteFrequencyMode .finite := by
  exact
    ⟨⟨rfl, rfl⟩,
      fun finite => TestMode.noConfusion finite.1⟩

def finalSpectrumRetainsOriginalMode :
    BrokenSymmetryModeConversionContext
      Unit Unit Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun _ _ => True
          symmetryActs := fun _ _ _ => True
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun _ _ => True }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun _ _ _ => True
  modeConvertedInto := fun _ _ _ _ => True
  finiteFrequencyMode := fun mode => mode = .finite

theorem finite_converted_mode_does_not_remove_original_mode :
    finalSpectrumRetainsOriginalMode.modeConvertedInto
        .gapless .finite () () ∧
      finalSpectrumRetainsOriginalMode.finiteFrequencyMode .finite ∧
        finalSpectrumRetainsOriginalMode.spectrumContext.modeInSpectrum
            .finite .interacting ∧
          finalSpectrumRetainsOriginalMode.spectrumContext.modeInSpectrum
            .gapless .interacting :=
  ⟨trivial, rfl, trivial, trivial⟩

def conversionWithoutBrokenSymmetry :
    BrokenSymmetryModeConversionContext
      Unit Unit Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => False
          exactLawSymmetry := fun _ => False
          stateInPhase := fun _ _ => False
          symmetryActs := fun _ _ _ => False
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        (mode = .gapless ∧ spectrum = .uncoupled) ∨
          (mode = .finite ∧ spectrum = .interacting) }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun mode _ _ => mode = .gapless
  modeConvertedInto := fun original converted _ _ =>
    original = .gapless ∧ converted = .finite
  finiteFrequencyMode := fun mode => mode = .finite

theorem mode_conversion_does_not_reconstruct_spontaneous_breaking :
    conversionWithoutBrokenSymmetry.ModeConversionRouteApplicableAt
        () () .gapless .finite .uncoupled .interacting () () ∧
      ¬conversionWithoutBrokenSymmetry.GoldstoneOriginatedConversionRouteApplicableAt
        () () .gapless .finite .uncoupled .interacting () () := by
  have setup :
      conversionWithoutBrokenSymmetry.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () :=
    ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, trivial, trivial, rfl⟩
  have bridge :
      conversionWithoutBrokenSymmetry.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () := by
    intro _
    exact
      ⟨⟨rfl, rfl⟩, rfl, Or.inr ⟨rfl, rfl⟩,
        by
          intro membership
          rcases membership with left | right
          · exact TestSpectrum.noConfusion left.2
          · exact TestMode.noConfusion right.1⟩
  refine ⟨⟨rfl, setup, bridge⟩, ?_⟩
  intro originated
  exact originated.1.1.2.1

def goldstoneWithoutInteraction :
    BrokenSymmetryModeConversionContext
      Unit TestMode Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun state _ =>
            state = .gapless ∨ state = .finite
          symmetryActs := fun _ initial final =>
            initial = .gapless ∧ final = .finite
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        mode = .gapless ∧ spectrum = .uncoupled }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => False
  modeCoupledBy := fun _ _ _ => False
  modeConvertedInto := fun _ _ _ _ => False
  finiteFrequencyMode := fun mode => mode = .finite

theorem goldstone_spectrum_does_not_supply_active_interaction :
    goldstoneWithoutInteraction.spectrumContext.GoldstoneSpectrumRouteApplicableAt
        (goldstoneWithoutInteraction.goldstoneSpectrumCalculationAt
          () () .uncoupled) ∧
      ¬goldstoneWithoutInteraction.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () := by
  have broken :
      (goldstoneWithoutInteraction.goldstoneSpectrumCalculationAt
        () () .uncoupled).SpontaneouslyBrokenInAt := by
    refine ⟨trivial, trivial, .gapless, .finite,
      Or.inl rfl, Or.inr rfl, ⟨rfl, rfl⟩, ?_⟩
    intro equality
    exact TestMode.noConfusion equality
  have bridge :
      (goldstoneWithoutInteraction.goldstoneSpectrumCalculationAt
        () () .uncoupled).GoldstoneSpectrumBridgeAt := by
    intro _
    exact ⟨.gapless, rfl, ⟨rfl, rfl⟩⟩
  refine
    ⟨⟨⟨rfl, broken⟩, bridge⟩, ?_⟩
  intro setup
  exact setup.2.2.1

def originAndInteractionWithoutConversion :
    BrokenSymmetryModeConversionContext
      Unit TestMode Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext := goldstoneWithoutInteraction.spectrumContext
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun mode _ _ => mode = .gapless
  modeConvertedInto := fun _ _ _ _ => False
  finiteFrequencyMode := fun mode => mode = .finite

theorem goldstone_origin_and_interaction_do_not_perform_conversion :
    originAndInteractionWithoutConversion.spectrumContext.GoldstoneSpectrumRouteApplicableAt
        (originAndInteractionWithoutConversion
          |>.goldstoneSpectrumCalculationAt () () .uncoupled) ∧
      originAndInteractionWithoutConversion.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () ∧
      ¬originAndInteractionWithoutConversion.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () := by
  have broken :
      (originAndInteractionWithoutConversion
        |>.goldstoneSpectrumCalculationAt
          () () .uncoupled).SpontaneouslyBrokenInAt := by
    refine ⟨trivial, trivial, .gapless, .finite,
      Or.inl rfl, Or.inr rfl, ⟨rfl, rfl⟩, ?_⟩
    intro equality
    exact TestMode.noConfusion equality
  have goldstoneBridge :
      (originAndInteractionWithoutConversion
        |>.goldstoneSpectrumCalculationAt
          () () .uncoupled).GoldstoneSpectrumBridgeAt := by
    intro _
    exact ⟨.gapless, rfl, ⟨rfl, rfl⟩⟩
  have setup :
      originAndInteractionWithoutConversion.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () :=
    ⟨⟨rfl, ⟨rfl, rfl⟩⟩, trivial, trivial, rfl⟩
  refine
    ⟨⟨⟨rfl, broken⟩,
        goldstoneBridge⟩,
      setup, ?_⟩
  intro bridge
  exact (bridge setup).1

def conversionOutputsWithoutCoupling :
    BrokenSymmetryModeConversionContext
      Unit Unit Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun _ _ => True
          symmetryActs := fun _ _ _ => True
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        (mode = .gapless ∧ spectrum = .uncoupled) ∨
          (mode = .finite ∧ spectrum = .interacting) }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun _ _ _ => False
  modeConvertedInto := fun original converted _ _ =>
    original = .gapless ∧ converted = .finite
  finiteFrequencyMode := fun mode => mode = .finite

def conversionOutputsWithoutCouplingModel :=
  conversionOutputsWithoutCoupling.selectedModel

/--
The final converted spectrum can be declared without a coupling activity, but
those terminal outputs do not constitute a mechanistic explanation.
-/
theorem conversion_outputs_without_coupling_do_not_realize_mechanistic_explanation :
    conversionOutputsWithoutCouplingModel.modeConvertedInto
        .gapless .finite () () ∧
      conversionOutputsWithoutCouplingModel.finiteFrequencyMode .finite ∧
        conversionOutputsWithoutCouplingModel.modeInSpectrum
            .finite .interacting ∧
          ¬conversionOutputsWithoutCouplingModel.modeInSpectrum
              .gapless .interacting ∧
            ¬(conversionOutputsWithoutCouplingModel
              |>.DirectMechanisticModeConversionExplanationAt) := by
  refine ⟨⟨rfl, rfl⟩, rfl, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro membership
    rcases membership with left | right
    · exact TestSpectrum.noConfusion left.2
    · exact TestMode.noConfusion right.1
  · intro explanation
    rcases explanation.1 with
      ⟨_component, _activity, _organization, _componentIn, activity,
        _organized, _produces⟩
    exact activity.2.2.2.2

def vacuousBridgeWithoutSetup :
    BrokenSymmetryModeConversionContext
      Unit TestMode Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => False
          exactLawSymmetry := fun _ => False
          stateInPhase := fun _ _ => False
          symmetryActs := fun _ _ _ => False
          gaplessMode := fun _ _ _ => False }
      modeInSpectrum := fun _ _ => False }
  interactionAbsentFromSpectrum := fun _ _ _ => False
  interactionActiveInSpectrum := fun _ _ _ => False
  modeCoupledBy := fun _ _ _ => False
  modeConvertedInto := fun _ _ _ _ => False
  finiteFrequencyMode := fun _ => False

theorem implication_valued_bridge_without_setup_is_not_applicable :
    vacuousBridgeWithoutSetup.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () ∧
      ¬vacuousBridgeWithoutSetup.ModeConversionRouteApplicableAt
        () () .gapless .finite .uncoupled .interacting () () ∧
        ¬vacuousBridgeWithoutSetup.EstablishedModeConversionAt
          () () .gapless .finite .uncoupled .interacting () () := by
  have bridge :
      vacuousBridgeWithoutSetup.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () := by
    intro setup
    exact False.elim setup.1.1
  refine ⟨bridge, ?_, ?_⟩
  · intro applicable
    exact applicable.2.1.1.1
  · intro established
    exact established.2.2.2.1.1.1

def vacuousBridgeWithoutSetupCalculation :=
  vacuousBridgeWithoutSetup.selectedModel

/--
An implication-valued conversion bridge can be true with no broken phase or
conversion setup, but it cannot exhibit the direct originated-conversion
endpoint.
-/
theorem
    implication_valued_bridge_without_setup_is_not_directly_nonvacuous :
    vacuousBridgeWithoutSetup.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () ∧
      ¬(vacuousBridgeWithoutSetupCalculation
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) := by
  refine ⟨implication_valued_bridge_without_setup_is_not_applicable.1, ?_⟩
  intro nonvacuous
  simpa [
    BrokenSymmetryModeConversionCalculationModel.NonvacuousGoldstoneOriginatedModeConversionAt,
    BrokenSymmetrySpectrumCalculationModel.NonvacuousBrokenSymmetrySpectrumAt,
    BrokenSymmetryModeConversionCalculationModel.toUncoupledSpectrumModel,
    vacuousBridgeWithoutSetupCalculation, vacuousBridgeWithoutSetup,
    BrokenSymmetryModeConversionContext.selectedModel,
    BrokenSymmetryModeConversionContext.modelAt] using nonvacuous.1

/--
The same setup-free bridge also fails the weaker generic direct endpoint.
Dropping Goldstone origin does not permit implication-valued conversion
contracts to count as completed conversion.
-/
theorem
    implication_valued_bridge_without_setup_is_not_directly_nonvacuous_mode_conversion :
    vacuousBridgeWithoutSetup.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () ∧
      ¬(vacuousBridgeWithoutSetupCalculation
        |>.NonvacuousModeConversionAt) := by
  refine ⟨implication_valued_bridge_without_setup_is_not_applicable.1, ?_⟩
  intro direct
  exact direct.2.2.1.1.1

def completeGenericConversionWithoutGoldstoneOrigin :
    BrokenSymmetryModeConversionContext
      Unit TestMode Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => False
          exactLawSymmetry := fun _ => True
          stateInPhase := fun state _ =>
            state = .gapless ∨ state = .finite
          symmetryActs := fun _ initial final =>
            initial = .gapless ∧ final = .finite
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        (mode = .gapless ∧ spectrum = .uncoupled) ∨
          (mode = .finite ∧ spectrum = .interacting) }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun mode _ _ => mode = .gapless
  modeConvertedInto := fun original converted _ _ =>
    original = .gapless ∧ converted = .finite
  finiteFrequencyMode := fun mode => mode = .finite

theorem complete_generic_conversion_without_goldstone_origin_is_established :
    completeGenericConversionWithoutGoldstoneOrigin
      |>.EstablishedModeConversionAt
        () () .gapless .finite .uncoupled .interacting () () := by
  have setup :
      completeGenericConversionWithoutGoldstoneOrigin.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () :=
    ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, trivial, trivial, rfl⟩
  have calculation :
      completeGenericConversionWithoutGoldstoneOrigin.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () := by
    intro _
    exact
      ⟨⟨rfl, rfl⟩, rfl, Or.inr ⟨rfl, rfl⟩,
        by
          intro membership
          rcases membership with left | right
          · exact TestSpectrum.noConfusion left.2
          · exact TestMode.noConfusion right.1⟩
  apply
    completeGenericConversionWithoutGoldstoneOrigin
      |>.applicable_route_establishes_mode_conversion
        () () .gapless .finite .uncoupled .interacting () ()
  exact ⟨rfl, setup, calculation⟩

/--
A complete two-spectrum conversion need not have a spontaneous-breaking
origin. The stronger endpoint therefore cannot collapse to generic
conversion.
-/
theorem
    complete_generic_conversion_without_goldstone_origin_is_not_goldstone_originated :
    (completeGenericConversionWithoutGoldstoneOrigin
        |>.EstablishedModeConversionAt
          () () .gapless .finite .uncoupled .interacting () ()) ∧
      (completeGenericConversionWithoutGoldstoneOrigin.selectedModel
        |>.NonvacuousModeConversionAt) ∧
        ¬(completeGenericConversionWithoutGoldstoneOrigin.selectedModel
          |>.NonvacuousGoldstoneOriginatedModeConversionAt) := by
  have established :=
    complete_generic_conversion_without_goldstone_origin_is_established
  refine ⟨established, ?_, ?_⟩
  · exact
      completeGenericConversionWithoutGoldstoneOrigin
        |>.established_conversion_exhibits_nonvacuous_two_spectrum_change
          () () .gapless .finite .uncoupled .interacting () () established
  · intro originated
    exact originated.1.1

def completedOriginatedConversionModel :
    BrokenSymmetryModeConversionContext
      Unit TestMode Unit TestMode TestSpectrum Unit Unit where
  selectedSymmetry := ()
  selectedPhase := ()
  selectedOriginalMode := .gapless
  selectedConvertedMode := .finite
  selectedUncoupledSpectrum := .uncoupled
  selectedInteractingSpectrum := .interacting
  selectedInteraction := ()
  selectedSystem := ()
  spectrumContext :=
    { selectedSymmetry := ()
      selectedPhase := ()
      selectedSpectrum := .uncoupled
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun state _ =>
            state = .gapless ∨ state = .finite
          symmetryActs := fun _ initial final =>
            initial = .gapless ∧ final = .finite
          gaplessMode := fun _ _ mode => mode = .gapless }
      modeInSpectrum := fun mode spectrum =>
        (mode = .gapless ∧ spectrum = .uncoupled) ∨
          (mode = .finite ∧ spectrum = .interacting) }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun mode _ _ => mode = .gapless
  modeConvertedInto := fun original converted _ _ =>
    original = .gapless ∧ converted = .finite
  finiteFrequencyMode := fun mode => mode = .finite

theorem completed_originated_conversion_result :
    completedOriginatedConversionModel
      |>.EstablishedGoldstoneOriginatedModeConversionAt
        () () .gapless .finite .uncoupled .interacting () () := by
  have broken :
      (completedOriginatedConversionModel
        |>.goldstoneSpectrumCalculationAt
          () () .uncoupled).SpontaneouslyBrokenInAt := by
    refine
      ⟨trivial, trivial, .gapless, .finite,
        Or.inl rfl, Or.inr rfl, ⟨rfl, rfl⟩, ?_⟩
    intro equality
    exact TestMode.noConfusion equality
  have goldstoneBridge :
      (completedOriginatedConversionModel
        |>.goldstoneSpectrumCalculationAt
          () () .uncoupled).GoldstoneSpectrumBridgeAt := by
    intro _
    exact ⟨.gapless, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have conversionSetup :
      completedOriginatedConversionModel.ModeConversionSetupAt
        () () .gapless .uncoupled .interacting () () :=
    ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, trivial, trivial, rfl⟩
  have conversionBridge :
      completedOriginatedConversionModel.ModeConversionCalculationAt
        () () .gapless .finite .uncoupled .interacting () () := by
    intro _
    exact
      ⟨⟨rfl, rfl⟩, rfl, Or.inr ⟨rfl, rfl⟩,
        by
          intro membership
          rcases membership with left | right
          · exact TestSpectrum.noConfusion left.2
          · exact TestMode.noConfusion right.1⟩
  apply
    completedOriginatedConversionModel
      |>.applicable_originated_route_establishes_goldstone_mode_conversion
        () () .gapless .finite .uncoupled .interacting () ()
  exact
      ⟨⟨⟨rfl, broken⟩,
        goldstoneBridge⟩,
      ⟨rfl, conversionSetup, conversionBridge⟩⟩

theorem
    completed_originated_conversion_exhibits_nonvacuous_generic_and_goldstone_supported_change :
    (completedOriginatedConversionModel.selectedModel
        |>.NonvacuousModeConversionAt) ∧
      (completedOriginatedConversionModel.selectedModel
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) := by
  have established := completed_originated_conversion_result
  exact
    ⟨completedOriginatedConversionModel
        |>.established_conversion_exhibits_nonvacuous_two_spectrum_change
          () () .gapless .finite .uncoupled .interacting () ()
            ⟨established.1, established.2.2.2⟩,
      completedOriginatedConversionModel
        |>.established_originated_conversion_exhibits_nonvacuous_two_spectrum_change
          () () .gapless .finite .uncoupled .interacting () () established⟩

theorem completed_originated_conversion_realizes_mechanistic_explanation :
    completedOriginatedConversionModel.selectedModel
      |>.DirectMechanisticModeConversionExplanationAt :=
  completedOriginatedConversionModel.selectedModel
    |>.nonvacuous_mode_conversion_realizes_mechanistic_explanation
      completed_originated_conversion_exhibits_nonvacuous_generic_and_goldstone_supported_change.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedOriginatedConversion :
    BrokenSymmetryModeConversionInterpretation
      TestTheory TestWorld Unit TestMode Unit TestMode TestSpectrum Unit Unit where
  theoryUsesBrokenSymmetryModeConversionModel := fun _ _ => True
  brokenSymmetryModeConversionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedGoldstoneOriginatedModeConversion
  physicalClaim := fun _ _ _ => True

theorem completed_originated_conversion_does_not_supply_theory_model_grounding :
    (completedOriginatedConversionModel
        |>.EstablishedGoldstoneOriginatedModeConversionAt
          () () .gapless .finite .uncoupled .interacting () ()) ∧
      ¬(completedOriginatedConversionModel
        |>.TheoryModelGroundingAt
          theoryRejectsEstablishedOriginatedConversion
          .selected .selected
          () () .gapless .finite .uncoupled .interacting () ()) := by
  refine ⟨completed_originated_conversion_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      BrokenSymmetryModeConversionClaim.establishedGoldstoneOriginatedModeConversion
      completed_originated_conversion_result
  exact transferred.2 rfl

def allModeConversionClaimsDeclaredTrue :
    BrokenSymmetryModeConversionInterpretation
      TestTheory TestWorld Unit TestMode Unit TestMode TestSpectrum Unit Unit where
  theoryUsesBrokenSymmetryModeConversionModel := fun _ _ => True
  brokenSymmetryModeConversionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def allUnitStateModeConversionClaimsDeclaredTrue :
    BrokenSymmetryModeConversionInterpretation
      TestTheory TestWorld Unit Unit Unit TestMode TestSpectrum Unit Unit where
  theoryUsesBrokenSymmetryModeConversionModel := fun _ _ => True
  brokenSymmetryModeConversionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def outputsWithoutSelectedModeConversionContext :
    BrokenSymmetryModeConversionContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedSymmetry := true
  selectedPhase := true
  selectedOriginalMode := false
  selectedConvertedMode := true
  selectedUncoupledSpectrum := false
  selectedInteractingSpectrum := true
  selectedInteraction := true
  selectedSystem := true
  spectrumContext :=
    { selectedSymmetry := true
      selectedPhase := true
      selectedSpectrum := false
      breakingContext :=
        { continuousSymmetry := fun _ => True
          exactLawSymmetry := fun _ => True
          stateInPhase := fun _ _ => True
          symmetryActs := fun _ _ _ => True
          gaplessMode := fun _ _ _ => True }
      modeInSpectrum := fun mode spectrum => mode = spectrum }
  interactionAbsentFromSpectrum := fun _ _ _ => True
  interactionActiveInSpectrum := fun _ _ _ => True
  modeCoupledBy := fun _ _ _ => True
  modeConvertedInto := fun _ _ _ _ => True
  finiteFrequencyMode := fun _ => True

def outputsWithoutSelectedModeConversionModel :=
  outputsWithoutSelectedModeConversionContext.modelAt
    false true false true false true true true

def allBoolModeConversionClaimsDeclaredTrue :
    BrokenSymmetryModeConversionInterpretation
      Unit Unit Bool Bool Bool Bool Bool Bool Bool where
  theoryUsesBrokenSymmetryModeConversionModel := fun _ _ => True
  brokenSymmetryModeConversionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem mode_conversion_outputs_without_selected_setup_cannot_ground :
    (outputsWithoutSelectedModeConversionModel
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
      ¬outputsWithoutSelectedModeConversionContext.SelectedModeConversionSetupAt
        outputsWithoutSelectedModeConversionModel ∧
      ¬outputsWithoutSelectedModeConversionContext.TheoryModelGroundingAt
        allBoolModeConversionClaimsDeclaredTrue () ()
        false true false true false true true true := by
  have nonvacuous :
      outputsWithoutSelectedModeConversionModel
        |>.NonvacuousGoldstoneOriginatedModeConversionAt := by
    constructor
    · exact
        ⟨trivial, trivial, false, true, false, trivial, trivial, trivial,
          by decide, trivial, rfl⟩
    · exact
        ⟨by decide, by decide,
          ⟨⟨trivial, rfl⟩, trivial, trivial, trivial⟩,
          ⟨trivial, trivial, rfl,
            by
              simp [outputsWithoutSelectedModeConversionModel,
                outputsWithoutSelectedModeConversionContext,
                BrokenSymmetryModeConversionContext.modelAt]⟩⟩
  have notSelectedSetup :
      ¬outputsWithoutSelectedModeConversionContext.SelectedModeConversionSetupAt
        outputsWithoutSelectedModeConversionModel := by
    intro setup
    have selectedSymmetry := congrArg
      BrokenSymmetryModeConversionCalculationModel.symmetry setup.1
    simp [outputsWithoutSelectedModeConversionModel,
      outputsWithoutSelectedModeConversionContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at selectedSymmetry
  refine ⟨nonvacuous, notSelectedSetup, ?_⟩
  intro grounding
  exact notSelectedSetup
    (outputsWithoutSelectedModeConversionContext
      |>.theory_model_grounding_exposes_selected_mode_conversion_setup
        grounding)

def selectedModeConversionGroundingWithoutRoute :
    setupWithoutConversion.TheoryModelGroundingAt
      allUnitStateModeConversionClaimsDeclaredTrue
      TestTheory.selected TestWorld.selected
      () () .gapless .finite .uncoupled .interacting () () := by
  apply
    setupWithoutConversion.theory_model_inputs_establish_grounding
      allUnitStateModeConversionClaimsDeclaredTrue
  · exact ⟨rfl, setup_does_not_perform_conversion_calculation.1⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_goldstone_originated_conversion_route :
    setupWithoutConversion.TheoryModelGroundingAt
        allUnitStateModeConversionClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected
        () () .gapless .finite .uncoupled .interacting () () ∧
      ¬setupWithoutConversion.GoldstoneOriginatedConversionRouteApplicableAt
        () () .gapless .finite .uncoupled .interacting () () := by
  refine ⟨selectedModeConversionGroundingWithoutRoute, ?_⟩
  intro applicable
  exact (applicable.2.2.2 setup_does_not_perform_conversion_calculation.1).1

theorem absent_mode_conversion_setup_cannot_supply_theory_model_grounding :
    ¬vacuousBridgeWithoutSetup.TheoryModelGroundingAt
      allModeConversionClaimsDeclaredTrue
      .selected .selected
      () () .gapless .finite .uncoupled .interacting () () := by
  intro grounding
  have setup :
      vacuousBridgeWithoutSetup.SelectedModeConversionSetupAt
        (vacuousBridgeWithoutSetup.modelAt
          () () .gapless .finite .uncoupled .interacting () ()) :=
    vacuousBridgeWithoutSetup
      |>.theory_model_grounding_exposes_selected_mode_conversion_setup
        grounding
  exact setup.2.1.1

theorem theory_and_world_conversion_claims_do_not_reconstruct_route :
    let calculation :=
      brokenSymmetryModeConversionCalculationModelAt
        vacuousBridgeWithoutSetup
          () () .gapless .finite .uncoupled .interacting () ()
    let semantic :=
      vacuousBridgeWithoutSetup.toTheoryModelContext
        allModeConversionClaimsDeclaredTrue
        () () .gapless .finite .uncoupled .interacting () ()
    semantic.theoryEntails
        (brokenSymmetryModeConversionTheoryAt
          TestTheory.selected calculation)
        .establishedGoldstoneOriginatedModeConversion () ∧
      semantic.trueIn
          (brokenSymmetryModeConversionWorldAt
            TestWorld.selected calculation)
          .establishedGoldstoneOriginatedModeConversion () ∧
        ¬(vacuousBridgeWithoutSetup
          |>.GoldstoneOriginatedConversionRouteApplicableAt
            () () .gapless .finite .uncoupled .interacting () ()) := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro applicable
  exact applicable.2.2.1.1.1

def selectedModeConversionDataContext :
    BrokenSymmetryModeConversionContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedSymmetry := true
  selectedPhase := false
  selectedOriginalMode := false
  selectedConvertedMode := true
  selectedUncoupledSpectrum := false
  selectedInteractingSpectrum := true
  selectedInteraction := true
  selectedSystem := true
  spectrumContext :=
    { selectedSymmetry := true
      selectedPhase := false
      selectedSpectrum := false
      breakingContext :=
        { continuousSymmetry := fun symmetry => symmetry = true
          exactLawSymmetry := fun symmetry => symmetry = true
          stateInPhase := fun _ phase => phase = false
          symmetryActs := fun symmetry initial transformed =>
            symmetry = true ∧ initial = false ∧ transformed = true
          gaplessMode := fun symmetry phase mode =>
            symmetry = true ∧ phase = false ∧ mode = false }
      modeInSpectrum := fun mode spectrum => mode = spectrum }
  interactionAbsentFromSpectrum := fun interaction spectrum system =>
    interaction = true ∧ spectrum = false ∧ system = true
  interactionActiveInSpectrum := fun interaction spectrum system =>
    interaction = true ∧ spectrum = true ∧ system = true
  modeCoupledBy := fun mode interaction system =>
    mode = false ∧ interaction = true ∧ system = true
  modeConvertedInto := fun original converted interaction system =>
    original = false ∧ converted = true ∧
      interaction = true ∧ system = true
  finiteFrequencyMode := fun mode => mode = true

def selectedModeConversionDataCalculation :=
  selectedModeConversionDataContext.selectedModel

def changedSelectedSymmetryModeConversionCalculation :=
  { selectedModeConversionDataCalculation with symmetry := false }

def changedSelectedPhaseModeConversionCalculation :=
  { selectedModeConversionDataCalculation with phase := true }

def changedOriginalModeConversionCalculation :=
  { selectedModeConversionDataCalculation with originalMode := true }

def changedConvertedModeConversionCalculation :=
  { selectedModeConversionDataCalculation with convertedMode := false }

def changedUncoupledSpectrumModeConversionCalculation :=
  { selectedModeConversionDataCalculation with uncoupledSpectrum := true }

def changedInteractingSpectrumModeConversionCalculation :=
  { selectedModeConversionDataCalculation with interactingSpectrum := false }

def changedSelectedInteractionModeConversionCalculation :=
  { selectedModeConversionDataCalculation with interaction := false }

def changedSelectedSystemModeConversionCalculation :=
  { selectedModeConversionDataCalculation with system := false }

def changedContinuousSymmetryModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      continuousSymmetry := fun _ => False }

def changedExactLawSymmetryModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      exactLawSymmetry := fun _ => False }

def changedStateInPhaseModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      stateInPhase := fun _ _ => False }

def changedSymmetryActionModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      symmetryActs := fun _ _ _ => False }

def changedGaplessModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      gaplessMode := fun _ _ _ => False }

def changedSpectrumMembershipModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      modeInSpectrum := fun _ _ => False }

def changedInteractionAbsenceModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      interactionAbsentFromSpectrum := fun _ _ _ => False }

def changedInteractionActivityModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      interactionActiveInSpectrum := fun _ _ _ => False }

def changedModeCouplingConversionCalculation :=
  { selectedModeConversionDataCalculation with
      modeCoupledBy := fun _ _ _ => False }

def changedModeConversionRelationCalculation :=
  { selectedModeConversionDataCalculation with
      modeConvertedInto := fun _ _ _ _ => False }

def changedFiniteFrequencyModeConversionCalculation :=
  { selectedModeConversionDataCalculation with
      finiteFrequencyMode := fun _ => False }

inductive SelectedModeConversionIndex where
  | symmetry
  | phase
  | originalMode
  | convertedMode
  | uncoupledSpectrum
  | interactingSpectrum
  | interaction
  | system
deriving DecidableEq, Repr

def mutateSelectedModeConversionIndex :
    SelectedModeConversionIndex →
      BrokenSymmetryModeConversionCalculationModel
        Bool Bool Bool Bool Bool Bool Bool
  | .symmetry => changedSelectedSymmetryModeConversionCalculation
  | .phase => changedSelectedPhaseModeConversionCalculation
  | .originalMode => changedOriginalModeConversionCalculation
  | .convertedMode => changedConvertedModeConversionCalculation
  | .uncoupledSpectrum => changedUncoupledSpectrumModeConversionCalculation
  | .interactingSpectrum => changedInteractingSpectrumModeConversionCalculation
  | .interaction => changedSelectedInteractionModeConversionCalculation
  | .system => changedSelectedSystemModeConversionCalculation

inductive ModeConversionRelationFamily where
  | continuousSymmetry
  | exactLawSymmetry
  | stateInPhase
  | symmetryAction
  | gaplessMode
  | spectrumMembership
  | interactionAbsence
  | interactionActivity
  | modeCoupling
  | modeConversion
  | finiteFrequency
deriving DecidableEq, Repr

def mutateModeConversionRelationFamily :
    ModeConversionRelationFamily →
      BrokenSymmetryModeConversionCalculationModel
        Bool Bool Bool Bool Bool Bool Bool
  | .continuousSymmetry => changedContinuousSymmetryModeConversionCalculation
  | .exactLawSymmetry => changedExactLawSymmetryModeConversionCalculation
  | .stateInPhase => changedStateInPhaseModeConversionCalculation
  | .symmetryAction => changedSymmetryActionModeConversionCalculation
  | .gaplessMode => changedGaplessModeConversionCalculation
  | .spectrumMembership => changedSpectrumMembershipModeConversionCalculation
  | .interactionAbsence => changedInteractionAbsenceModeConversionCalculation
  | .interactionActivity => changedInteractionActivityModeConversionCalculation
  | .modeCoupling => changedModeCouplingConversionCalculation
  | .modeConversion => changedModeConversionRelationCalculation
  | .finiteFrequency => changedFiniteFrequencyModeConversionCalculation

inductive GenericModeConversionRelationFamily where
  | gaplessMode
  | spectrumMembership
  | interactionAbsence
  | interactionActivity
  | modeCoupling
  | modeConversion
  | finiteFrequency
deriving DecidableEq, Repr

def mutateGenericModeConversionRelationFamily :
    GenericModeConversionRelationFamily →
      BrokenSymmetryModeConversionCalculationModel
        Bool Bool Bool Bool Bool Bool Bool
  | .gaplessMode => changedGaplessModeConversionCalculation
  | .spectrumMembership => changedSpectrumMembershipModeConversionCalculation
  | .interactionAbsence => changedInteractionAbsenceModeConversionCalculation
  | .interactionActivity => changedInteractionActivityModeConversionCalculation
  | .modeCoupling => changedModeCouplingConversionCalculation
  | .modeConversion => changedModeConversionRelationCalculation
  | .finiteFrequency => changedFiniteFrequencyModeConversionCalculation

theorem selected_mode_conversion_model_realizes_nonvacuous_originated_conversion :
    (selectedModeConversionDataContext
        |>.EstablishedGoldstoneOriginatedModeConversionAt
          true false false true false true true true) ∧
      (selectedModeConversionDataCalculation
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) := by
  let context := selectedModeConversionDataContext
  have broken :
      (context.goldstoneSpectrumCalculationAt true false false)
        |>.SpontaneouslyBrokenInAt := by
    refine ⟨rfl, rfl, false, true, ?_, ?_, ?_, by decide⟩ <;>
      simp [context, selectedModeConversionDataContext,
        BrokenSymmetrySpectrumCalculationModel.toBreakingContext,
        goldstoneSpectrumCalculationAt,
        BrokenSymmetrySpectrumContext.calculationModelAt]
  have bridge :
      (context.goldstoneSpectrumCalculationAt true false false)
        |>.GoldstoneSpectrumBridgeAt := by
    intro _broken
    exact
      ⟨false,
        by
          simp [context, selectedModeConversionDataContext,
            goldstoneSpectrumCalculationAt,
            BrokenSymmetrySpectrumContext.calculationModelAt],
        by
          simp [context, selectedModeConversionDataContext,
            goldstoneSpectrumCalculationAt,
            BrokenSymmetrySpectrumContext.calculationModelAt]⟩
  have goldstoneApplicable :
      context.spectrumContext.GoldstoneSpectrumRouteApplicableAt
        (context.goldstoneSpectrumCalculationAt true false false) :=
    context.spectrumContext
      |>.broken_phase_and_spectral_bridge_make_route_applicable
        rfl broken bridge
  have conversionSetup :
      context.ModeConversionSetupAt
        true false false false true true true := by
    simp [context, selectedModeConversionDataContext, ModeConversionSetupAt,
      SelectedGaplessModeInSpectrumAt]
  have conversionCalculation :
      context.ModeConversionCalculationAt
        true false false true false true true true := by
    intro _setup
    simp [context, selectedModeConversionDataContext]
  have conversionApplicable :
      context.ModeConversionRouteApplicableAt
        true false false true false true true true :=
    context.setup_and_calculation_make_conversion_route_applicable
      true false false true false true true true rfl conversionSetup
        conversionCalculation
  have originatedApplicable :
      context.GoldstoneOriginatedConversionRouteApplicableAt
        true false false true false true true true :=
    context.goldstone_and_conversion_routes_make_originated_route_applicable
      true false false true false true true true goldstoneApplicable
        conversionApplicable
  have established :=
    context
      |>.applicable_originated_route_establishes_goldstone_mode_conversion
        true false false true false true true true originatedApplicable
  exact
    ⟨established,
      context
        |>.established_originated_conversion_exhibits_nonvacuous_two_spectrum_change
          true false false true false true true true established⟩

theorem selected_mode_conversion_model_realizes_nonvacuous_generic_conversion :
    selectedModeConversionDataCalculation.NonvacuousModeConversionAt :=
  nonvacuous_originated_conversion_exposes_nonvacuous_mode_conversion
    selectedModeConversionDataCalculation
    selected_mode_conversion_model_realizes_nonvacuous_originated_conversion.2

/-!
The complete common route and its ordinary mechanism do not determine whether
Nambu's matched vertex and Coulomb-polarization derivation, Anderson's
self-consistent response and gauge-field-mixing derivation, or another
paper-local source route obtained.
-/
theorem
    completed_mode_conversion_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    (selectedModeConversionDataContext
        |>.EstablishedModeConversionAt
          true false false true false true true true) ∧
      (selectedModeConversionDataContext
        |>.ModeConversionRouteApplicableAt
          true false false true false true true true) ∧
        (selectedModeConversionDataCalculation
          |>.DirectMechanisticModeConversionExplanationAt) ∧
          ¬(selectedModeConversionDataCalculation
            |>.DirectSourceMechanisticModeConversionExplanationAt
              () (fun _ : Unit => False)) := by
  let context := selectedModeConversionDataContext
  have originated :=
    selected_mode_conversion_model_realizes_nonvacuous_originated_conversion.1
  have route :=
    (context.established_originated_conversion_exposes_complete_route
      true false false true false true true true originated).2
  have established :=
    context.applicable_route_establishes_mode_conversion
      true false false true false true true true route
  have ordinary :=
    selectedModeConversionDataCalculation
      |>.nonvacuous_mode_conversion_realizes_mechanistic_explanation
        selected_mode_conversion_model_realizes_nonvacuous_generic_conversion
  refine ⟨established, route, ordinary, ?_⟩
  intro sourced
  exact
    selectedModeConversionDataCalculation
      |>.source_mechanistic_mode_conversion_explanation_exposes_derivation
        sourced

theorem all_eight_selected_mode_conversion_indices_are_observable :
    SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        selectedModeConversionDataCalculation ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedSymmetryModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedPhaseModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedOriginalModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedConvertedModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedUncoupledSpectrumModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedInteractingSpectrumModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedInteractionModeConversionCalculation) ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedSystemModeConversionCalculation := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.symmetry) selected
    simp [changedSelectedSymmetryModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.phase) selected
    simp [changedSelectedPhaseModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.originalMode) selected
    simp [changedOriginalModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.convertedMode) selected
    simp [changedConvertedModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.uncoupledSpectrum) selected
    simp [changedUncoupledSpectrumModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.interactingSpectrum) selected
    simp [changedInteractingSpectrumModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.interaction) selected
    simp [changedSelectedInteractionModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSelectedSystemModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt] at changed

theorem selected_mode_conversion_relations_are_not_semantically_inert :
    SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        selectedModeConversionDataCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedContinuousSymmetryModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedExactLawSymmetryModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedStateInPhaseModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSymmetryActionModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedGaplessModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSpectrumMembershipModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedInteractionAbsenceModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedInteractionActivityModeConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedModeCouplingConversionCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedModeConversionRelationCalculation ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedFiniteFrequencyModeConversionCalculation := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality :=
      congrArg (fun model => model.continuousSymmetry) selected
    have atSelected := congrFun relationEquality true
    simp [changedContinuousSymmetryModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality :=
      congrArg (fun model => model.exactLawSymmetry) selected
    have atSelected := congrFun relationEquality true
    simp [changedExactLawSymmetryModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality := congrArg (fun model => model.stateInPhase) selected
    have atFalse := congrFun (congrFun relationEquality false) false
    simp [changedStateInPhaseModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atFalse
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality := congrArg (fun model => model.symmetryActs) selected
    have atSelected :=
      congrFun (congrFun (congrFun relationEquality true) false) true
    simp [changedSymmetryActionModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality := congrArg (fun model => model.gaplessMode) selected
    have atSelected :=
      congrFun (congrFun (congrFun relationEquality true) false) false
    simp [changedGaplessModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality := congrArg (fun model => model.modeInSpectrum) selected
    have atFalse :=
      congrFun (congrFun relationEquality false) false
    simp [changedSpectrumMembershipModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atFalse
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality :=
      congrArg (fun model => model.interactionAbsentFromSpectrum) selected
    have atSelected :=
      congrFun (congrFun (congrFun relationEquality true) false) true
    simp [changedInteractionAbsenceModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality :=
      congrArg (fun model => model.interactionActiveInSpectrum) selected
    have atSelected :=
      congrFun (congrFun (congrFun relationEquality true) true) true
    simp [changedInteractionActivityModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality := congrArg (fun model => model.modeCoupledBy) selected
    have atSelected :=
      congrFun (congrFun (congrFun relationEquality false) true) true
    simp [changedModeCouplingConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality :=
      congrArg (fun model => model.modeConvertedInto) selected
    have atSelected :=
      congrFun
        (congrFun (congrFun (congrFun relationEquality false) true) true)
        true
    simp [changedModeConversionRelationCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected
  · intro selected
    unfold SelectedBrokenSymmetryModeConversionDataAt at selected
    have relationEquality :=
      congrArg (fun model => model.finiteFrequencyMode) selected
    have atSelected := congrFun relationEquality true
    simp [changedFiniteFrequencyModeConversionCalculation,
      selectedModeConversionDataCalculation,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt,
      selectedModeConversionDataContext] at atSelected

theorem all_nineteen_mode_conversion_components_are_observable :
    (SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        selectedModeConversionDataCalculation ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedSymmetryModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedPhaseModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedOriginalModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedConvertedModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedUncoupledSpectrumModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedInteractingSpectrumModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedInteractionModeConversionCalculation) ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSelectedSystemModeConversionCalculation) ∧
      ((¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedContinuousSymmetryModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedExactLawSymmetryModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedStateInPhaseModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSymmetryActionModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedGaplessModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedSpectrumMembershipModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedInteractionAbsenceModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedInteractionActivityModeConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedModeCouplingConversionCalculation) ∧
      (¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedModeConversionRelationCalculation) ∧
      ¬SelectedBrokenSymmetryModeConversionDataAt
        selectedModeConversionDataContext
        changedFiniteFrequencyModeConversionCalculation) :=
  ⟨all_eight_selected_mode_conversion_indices_are_observable,
    selected_mode_conversion_relations_are_not_semantically_inert.2⟩

theorem
    every_selected_mode_conversion_index_directly_changes_nonvacuous_generic_conversion :
    ∀ index : SelectedModeConversionIndex,
      selectedModeConversionDataCalculation.NonvacuousModeConversionAt ∧
        ¬((mutateSelectedModeConversionIndex index)
          |>.NonvacuousModeConversionAt) := by
  intro index
  constructor
  · exact selected_mode_conversion_model_realizes_nonvacuous_generic_conversion
  · cases index <;>
      simp [
        BrokenSymmetryModeConversionCalculationModel.NonvacuousModeConversionAt,
        BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
        mutateSelectedModeConversionIndex,
        changedSelectedSymmetryModeConversionCalculation,
        changedSelectedPhaseModeConversionCalculation,
        changedOriginalModeConversionCalculation,
        changedConvertedModeConversionCalculation,
        changedUncoupledSpectrumModeConversionCalculation,
        changedInteractingSpectrumModeConversionCalculation,
        changedSelectedInteractionModeConversionCalculation,
        changedSelectedSystemModeConversionCalculation,
        selectedModeConversionDataCalculation,
        selectedModeConversionDataContext,
        BrokenSymmetryModeConversionContext.selectedModel,
        BrokenSymmetryModeConversionContext.modelAt]

theorem
    every_generic_mode_conversion_relation_family_directly_changes_nonvacuous_generic_conversion :
    ∀ relation : GenericModeConversionRelationFamily,
      selectedModeConversionDataCalculation.NonvacuousModeConversionAt ∧
        ¬((mutateGenericModeConversionRelationFamily relation)
          |>.NonvacuousModeConversionAt) := by
  intro relation
  constructor
  · exact selected_mode_conversion_model_realizes_nonvacuous_generic_conversion
  · cases relation <;>
      simp [
        BrokenSymmetryModeConversionCalculationModel.NonvacuousModeConversionAt,
        BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
        mutateGenericModeConversionRelationFamily,
        changedGaplessModeConversionCalculation,
        changedSpectrumMembershipModeConversionCalculation,
        changedInteractionAbsenceModeConversionCalculation,
        changedInteractionActivityModeConversionCalculation,
        changedModeCouplingConversionCalculation,
        changedModeConversionRelationCalculation,
        changedFiniteFrequencyModeConversionCalculation,
        selectedModeConversionDataCalculation,
        selectedModeConversionDataContext,
        BrokenSymmetryModeConversionContext.selectedModel,
        BrokenSymmetryModeConversionContext.modelAt]

theorem
    all_fifteen_generic_mode_conversion_components_directly_change_nonvacuous_generic_conversion :
    (∀ index : SelectedModeConversionIndex,
      selectedModeConversionDataCalculation.NonvacuousModeConversionAt ∧
        ¬((mutateSelectedModeConversionIndex index)
          |>.NonvacuousModeConversionAt)) ∧
      (∀ relation : GenericModeConversionRelationFamily,
        selectedModeConversionDataCalculation.NonvacuousModeConversionAt ∧
          ¬((mutateGenericModeConversionRelationFamily relation)
            |>.NonvacuousModeConversionAt)) :=
  ⟨every_selected_mode_conversion_index_directly_changes_nonvacuous_generic_conversion,
    every_generic_mode_conversion_relation_family_directly_changes_nonvacuous_generic_conversion⟩

/--
The four spontaneous-breaking provenance relations are intentionally absent
from generic mode conversion. Mutating any one of them preserves the generic
endpoint, even though the stronger originated endpoint below rejects each
mutation.
-/
theorem
    all_four_goldstone_origin_relation_mutations_preserve_nonvacuous_generic_conversion :
    changedContinuousSymmetryModeConversionCalculation.NonvacuousModeConversionAt ∧
      changedExactLawSymmetryModeConversionCalculation.NonvacuousModeConversionAt ∧
        changedStateInPhaseModeConversionCalculation.NonvacuousModeConversionAt ∧
          changedSymmetryActionModeConversionCalculation.NonvacuousModeConversionAt := by
  simp [
    BrokenSymmetryModeConversionCalculationModel.NonvacuousModeConversionAt,
    BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
    BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
    BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
    changedContinuousSymmetryModeConversionCalculation,
    changedExactLawSymmetryModeConversionCalculation,
    changedStateInPhaseModeConversionCalculation,
    changedSymmetryActionModeConversionCalculation,
    selectedModeConversionDataCalculation,
    selectedModeConversionDataContext,
    BrokenSymmetryModeConversionContext.selectedModel,
    BrokenSymmetryModeConversionContext.modelAt]

theorem all_eight_selected_mode_conversion_indices_change_route_used_semantics :
    (selectedModeConversionDataCalculation
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
      (¬(changedSelectedSymmetryModeConversionCalculation
        |>.SpontaneouslyBrokenInAt)) ∧
      (¬(changedSelectedPhaseModeConversionCalculation
        |>.SpontaneouslyBrokenInAt)) ∧
      (¬(changedOriginalModeConversionCalculation
        |>.OriginalGaplessModeInUncoupledSpectrumAt)) ∧
      (¬(changedConvertedModeConversionCalculation
        |>.SelectedConversionResultContentAt)) ∧
      (¬(changedUncoupledSpectrumModeConversionCalculation
        |>.SelectedConversionSetupContentAt)) ∧
      (¬(changedInteractingSpectrumModeConversionCalculation
        |>.SelectedConversionSetupContentAt)) ∧
      (¬(changedSelectedInteractionModeConversionCalculation
        |>.SelectedConversionSetupContentAt)) ∧
      ¬(changedSelectedSystemModeConversionCalculation
        |>.SelectedConversionSetupContentAt) := by
  refine
    ⟨selected_mode_conversion_model_realizes_nonvacuous_originated_conversion.2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BrokenSymmetryModeConversionCalculationModel.SpontaneouslyBrokenInAt,
      BrokenSymmetryModeConversionCalculationModel.toUncoupledSpectrumModel,
      BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
      BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
      BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
      BrokenSymmetrySpectrumCalculationModel.SpontaneouslyBrokenInAt,
      BrokenSymmetrySpectrumCalculationModel.toBreakingContext,
      PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly.BreakingContext.SpontaneouslyBrokenIn,
      changedSelectedSymmetryModeConversionCalculation,
      changedSelectedPhaseModeConversionCalculation,
      changedOriginalModeConversionCalculation,
      changedConvertedModeConversionCalculation,
      changedUncoupledSpectrumModeConversionCalculation,
      changedInteractingSpectrumModeConversionCalculation,
      changedSelectedInteractionModeConversionCalculation,
      changedSelectedSystemModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt]

theorem all_eleven_mode_conversion_relations_change_route_used_semantics :
    (selectedModeConversionDataCalculation
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
      (¬(changedContinuousSymmetryModeConversionCalculation
        |>.SpontaneouslyBrokenInAt)) ∧
      (¬(changedExactLawSymmetryModeConversionCalculation
        |>.SpontaneouslyBrokenInAt)) ∧
      (¬(changedStateInPhaseModeConversionCalculation
        |>.SpontaneouslyBrokenInAt)) ∧
      (¬(changedSymmetryActionModeConversionCalculation
        |>.SpontaneouslyBrokenInAt)) ∧
      (¬(changedGaplessModeConversionCalculation
        |>.OriginalGaplessModeInUncoupledSpectrumAt)) ∧
      (¬(changedSpectrumMembershipModeConversionCalculation
        |>.OriginalGaplessModeInUncoupledSpectrumAt)) ∧
      (¬(changedInteractionAbsenceModeConversionCalculation
        |>.SelectedConversionSetupContentAt)) ∧
      (¬(changedInteractionActivityModeConversionCalculation
        |>.SelectedConversionSetupContentAt)) ∧
      (¬(changedModeCouplingConversionCalculation
        |>.SelectedConversionSetupContentAt)) ∧
      (¬(changedModeConversionRelationCalculation
        |>.SelectedConversionResultContentAt)) ∧
      ¬(changedFiniteFrequencyModeConversionCalculation
        |>.SelectedConversionResultContentAt) := by
  refine
    ⟨selected_mode_conversion_model_realizes_nonvacuous_originated_conversion.2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [BrokenSymmetryModeConversionCalculationModel.SpontaneouslyBrokenInAt,
      BrokenSymmetryModeConversionCalculationModel.toUncoupledSpectrumModel,
      BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
      BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
      BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
      BrokenSymmetrySpectrumCalculationModel.SpontaneouslyBrokenInAt,
      BrokenSymmetrySpectrumCalculationModel.toBreakingContext,
      PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly.BreakingContext.SpontaneouslyBrokenIn,
      changedContinuousSymmetryModeConversionCalculation,
      changedExactLawSymmetryModeConversionCalculation,
      changedStateInPhaseModeConversionCalculation,
      changedSymmetryActionModeConversionCalculation,
      changedGaplessModeConversionCalculation,
      changedSpectrumMembershipModeConversionCalculation,
      changedInteractionAbsenceModeConversionCalculation,
      changedInteractionActivityModeConversionCalculation,
      changedModeCouplingConversionCalculation,
      changedModeConversionRelationCalculation,
      changedFiniteFrequencyModeConversionCalculation,
      selectedModeConversionDataCalculation,
      selectedModeConversionDataContext,
      BrokenSymmetryModeConversionContext.selectedModel,
      BrokenSymmetryModeConversionContext.modelAt]

theorem
    every_selected_mode_conversion_index_directly_changes_nonvacuous_originated_conversion :
    ∀ index : SelectedModeConversionIndex,
      (selectedModeConversionDataCalculation
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
        ¬((mutateSelectedModeConversionIndex index)
          |>.NonvacuousGoldstoneOriginatedModeConversionAt) := by
  intro index
  constructor
  · exact selected_mode_conversion_model_realizes_nonvacuous_originated_conversion.2
  · cases index <;>
      simp [
        BrokenSymmetryModeConversionCalculationModel.NonvacuousGoldstoneOriginatedModeConversionAt,
        BrokenSymmetryModeConversionCalculationModel.NonvacuousModeConversionAt,
        BrokenSymmetryModeConversionCalculationModel.toUncoupledSpectrumModel,
        BrokenSymmetrySpectrumCalculationModel.NonvacuousBrokenSymmetrySpectrumAt,
        BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
        mutateSelectedModeConversionIndex,
        changedSelectedSymmetryModeConversionCalculation,
        changedSelectedPhaseModeConversionCalculation,
        changedOriginalModeConversionCalculation,
        changedConvertedModeConversionCalculation,
        changedUncoupledSpectrumModeConversionCalculation,
        changedInteractingSpectrumModeConversionCalculation,
        changedSelectedInteractionModeConversionCalculation,
        changedSelectedSystemModeConversionCalculation,
        selectedModeConversionDataCalculation,
        selectedModeConversionDataContext,
        BrokenSymmetryModeConversionContext.selectedModel,
        BrokenSymmetryModeConversionContext.modelAt]

theorem
    every_mode_conversion_relation_family_directly_changes_nonvacuous_originated_conversion :
    ∀ relation : ModeConversionRelationFamily,
      (selectedModeConversionDataCalculation
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
        ¬((mutateModeConversionRelationFamily relation)
          |>.NonvacuousGoldstoneOriginatedModeConversionAt) := by
  intro relation
  constructor
  · exact selected_mode_conversion_model_realizes_nonvacuous_originated_conversion.2
  · cases relation <;>
      simp [
        BrokenSymmetryModeConversionCalculationModel.NonvacuousGoldstoneOriginatedModeConversionAt,
        BrokenSymmetryModeConversionCalculationModel.NonvacuousModeConversionAt,
        BrokenSymmetryModeConversionCalculationModel.toUncoupledSpectrumModel,
        BrokenSymmetrySpectrumCalculationModel.NonvacuousBrokenSymmetrySpectrumAt,
        BrokenSymmetryModeConversionCalculationModel.OriginalGaplessModeInUncoupledSpectrumAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionSetupContentAt,
        BrokenSymmetryModeConversionCalculationModel.SelectedConversionResultContentAt,
        mutateModeConversionRelationFamily,
        changedContinuousSymmetryModeConversionCalculation,
        changedExactLawSymmetryModeConversionCalculation,
        changedStateInPhaseModeConversionCalculation,
        changedSymmetryActionModeConversionCalculation,
        changedGaplessModeConversionCalculation,
        changedSpectrumMembershipModeConversionCalculation,
        changedInteractionAbsenceModeConversionCalculation,
        changedInteractionActivityModeConversionCalculation,
        changedModeCouplingConversionCalculation,
        changedModeConversionRelationCalculation,
        changedFiniteFrequencyModeConversionCalculation,
        selectedModeConversionDataCalculation,
        selectedModeConversionDataContext,
        BrokenSymmetryModeConversionContext.selectedModel,
        BrokenSymmetryModeConversionContext.modelAt]

theorem
    all_nineteen_mode_conversion_components_directly_change_nonvacuous_originated_conversion :
    (∀ index : SelectedModeConversionIndex,
      (selectedModeConversionDataCalculation
        |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
        ¬((mutateSelectedModeConversionIndex index)
          |>.NonvacuousGoldstoneOriginatedModeConversionAt)) ∧
      (∀ relation : ModeConversionRelationFamily,
        (selectedModeConversionDataCalculation
          |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
          ¬((mutateModeConversionRelationFamily relation)
            |>.NonvacuousGoldstoneOriginatedModeConversionAt)) :=
  ⟨every_selected_mode_conversion_index_directly_changes_nonvacuous_originated_conversion,
    every_mode_conversion_relation_family_directly_changes_nonvacuous_originated_conversion⟩

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalModeConversionSource where
  | nambu1960GaugeRestoredSuperconductor
  | anderson1963PlasmonGaugeInvarianceAndMass
deriving DecidableEq, Repr

inductive PhysicalModeConversionSystem where
  | phononPairedNeutralSuperconductor
  | coulombCoupledSuperconductor
  | ordinaryElectronConductor
  | andersonChargedSuperconductingCondensate
deriving DecidableEq, Repr

inductive PhysicalModeConversionBranch where
  | anomalousSelfEnergyWardVertex
  | neutralGaplessCollectivePair
  | coulombPolarizationShiftedPlasma
  | ordinaryConductorSelfConsistentResponse
  | superconductingGoldstoneGaugeMixing
deriving DecidableEq, Repr

inductive PhysicalModeConversionDerivation where
  | selfConsistentAnomalousGapAndMatchedWardVertex
  | homogeneousPairVertexAndNeutralLinearDispersion
  | coulombPolarizationResummationOfPairMode
  | inducedFieldSelfConsistencyAndConductorPole
  | brokenMatterGoldstoneAndElectromagneticMixing
deriving DecidableEq, Repr

inductive PhysicalModeConversionInterpretiveClaim where
  | selectedSourceModeConversionIsEstablished
  | bareQuasiparticleIsAChargeEigenstate
  | exactLinearWardIdentityProvesAllOrdersGaugeResponse
  | longitudinalCollectiveCorrectionErasesTransverseMeissnerResponse
  | uncoupledGoldstoneModeRemainsInCoulombCoupledSpectrum
  | gaugeInvarianceRequiresMasslessPhysicalExcitation
  | physicalLocalGaugeRedundancySpontaneouslyBreaks
  | ordinaryConductorPlasmonRequiresBrokenMatterSymmetry
  | threePlasmaModesHaveIdenticalFiniteMomentumDispersion
  | nonrelativisticPlasmaProvesRelativisticGaugeBosonTheory
  | andersonPaperConstructsNonAbelianMassGeneration
  | andersonPaperEstablishesBaryonGaugeConservationModel
deriving DecidableEq, Repr

structure PhysicalModeConversionReadout where
  source : PhysicalModeConversionSource
  system : PhysicalModeConversionSystem
  branch : PhysicalModeConversionBranch
  derivation : PhysicalModeConversionDerivation
  spacetimeDimension : Nat
  longitudinalModeCount : Nat
  transverseModeCount : Nat
  totalLongWavelengthModeCount : Nat
  anomalousPairingAmplitude : ℚ
  normalSelfEnergy : ℚ
  bareQuasiparticleDispersion : ℚ
  renormalizedQuasiparticleDispersion : ℚ
  quasiparticleEnergySquared : ℚ
  quasiparticleGap : ℚ
  phaseRotationCosine : ℚ
  phaseRotationSine : ℚ
  rotatedPairingComponentOne : ℚ
  rotatedPairingComponentTwo : ℚ
  inverseFinalZeroZero : ℚ
  inverseFinalZeroOne : ℚ
  inverseFinalOneZero : ℚ
  inverseFinalOneOne : ℚ
  inverseInitialZeroZero : ℚ
  inverseInitialZeroOne : ℚ
  inverseInitialOneZero : ℚ
  inverseInitialOneOne : ℚ
  chargeWardVertexZeroZero : ℚ
  chargeWardVertexZeroOne : ℚ
  chargeWardVertexOneZero : ℚ
  chargeWardVertexOneOne : ℚ
  selectedLongitudinalWavevector : ℚ
  bareLongitudinalResponse : ℚ
  collectiveLongitudinalResponse : ℚ
  correctedLongitudinalResponse : ℚ
  bareTransverseResponse : ℚ
  correctedTransverseResponse : ℚ
  electronDensity : ℚ
  electronCharge : ℚ
  electronMass : ℚ
  fermiMomentum : ℚ
  neutralCollectiveMomentum : ℚ
  neutralPhaseVelocitySquared : ℚ
  neutralCollectiveFrequencySquared : ℚ
  zeroMomentumPairFrequencySquared : ℚ
  nambuPlasmaFrequencySquared : ℚ
  andersonResponseCoefficient : ℚ
  andersonPoleMassSquaredOverPi : ℚ
  andersonPlasmaFrequencySquaredOverPi : ℚ
  andersonSelectedMomentumSquaredOverPi : ℚ
  andersonSelfConsistentDenominatorOverPi : ℚ
  andersonDressedFieldRatio : ℚ
  longitudinalFiniteMomentumFrequencySquaredOverPi : ℚ
  transverseFiniteMomentumFrequencySquaredOverPi : ℚ
  quasiparticleCoreChargeBefore : ℚ
  quasiparticleCoreChargeAfter : ℚ
  quasiparticleCloudChargeBefore : ℚ
  quasiparticleCloudChargeAfter : ℚ
  totalQuasiparticleChargeBefore : ℚ
  totalQuasiparticleChargeAfter : ℚ
  sourceSpecificDerivationObtains : Bool
  representationStateNotGaugeInvariant : Bool
  observableGaugeInvariancePreserved : Bool
  particleChargeConservationPreserved : Bool
  physicalLocalGaugeRedundancyBroken : Bool
  selfConsistentAnomalousGapEstablished : Bool
  finitePerturbationSeriesGeneratesGap : Bool
  gaugePhaseFamilyEstablished : Bool
  bareQuasiparticleChargeEigenstate : Bool
  wardVertexUsesSameSelfEnergyKernel : Bool
  everyChargedLineVertexInsertionIncluded : Bool
  exactChargeWardIdentityEstablished : Bool
  correctedCurrentContinuityEstablished : Bool
  onlyLinearExternalFieldResponseAnalyzed : Bool
  allOrdersExternalGaugeResponseEstablished : Bool
  longitudinalCollectiveCancellationEstablished : Bool
  transverseMeissnerResponseRetained : Bool
  neutralPairHomogeneousVertexSolutionEstablished : Bool
  neutralFiniteMomentumDispersionEstablished : Bool
  brokenMatterSymmetryEstablished : Bool
  uncoupledGoldstoneModeEstablished : Bool
  zeroModeBelongsToUncoupledSpectrum : Bool
  zeroModeBelongsToInteractingSpectrum : Bool
  longRangeCoulombAbsentFromNeutralSpectrum : Bool
  longRangeCoulombPresentInInteractingSpectrum : Bool
  coulombPolarizationBubblesResummed : Bool
  collectivePairConvertedIntoPlasmaMode : Bool
  physicalSpectrumContainsZeroMassMode : Bool
  physicalGaugeSectorContainsZeroMassMode : Bool
  quasiparticleCoreCloudChargeExchangeEstablished : Bool
  quasiparticleCoreChargeIndependentlyConserved : Bool
  totalCorePlusCloudChargeConserved : Bool
  bareMatterResponseHasZeroMassPole : Bool
  inducedGaugeFieldIncludedSelfConsistently : Bool
  conductorResponseCoefficientCalculated : Bool
  dressedResponsePoleCalculated : Bool
  longitudinalPlasmaModeEstablished : Bool
  twoTransversePlasmaModesEstablished : Bool
  equalLongWavelengthPlasmaFrequencies : Bool
  longitudinalAndTransverseFiniteMomentumDispersionsDiffer : Bool
  normalConductorExample : Bool
  superconductingExample : Bool
  nonrelativisticGalileanMedium : Bool
  relativisticMassiveVectorAnalogySuggested : Bool
  relativisticMassiveVectorTheoryEstablished : Bool
  nonAbelianGaugeGroupAnalyzed : Bool
  baryonConservationGaugeModelEstablished : Bool

def physicalNambu1960NeutralCollectivePairReadout :
    PhysicalModeConversionReadout where
  source := .nambu1960GaugeRestoredSuperconductor
  system := .phononPairedNeutralSuperconductor
  branch := .neutralGaplessCollectivePair
  derivation := .homogeneousPairVertexAndNeutralLinearDispersion
  spacetimeDimension := 4
  longitudinalModeCount := 1
  transverseModeCount := 2
  totalLongWavelengthModeCount := 3
  anomalousPairingAmplitude := 2
  normalSelfEnergy := 1
  bareQuasiparticleDispersion := 2
  renormalizedQuasiparticleDispersion := 3
  quasiparticleEnergySquared := 13
  quasiparticleGap := 4
  phaseRotationCosine := 0
  phaseRotationSine := 1
  rotatedPairingComponentOne := 0
  rotatedPairingComponentTwo := 2
  inverseFinalZeroZero := 5
  inverseFinalZeroOne := 2
  inverseFinalOneZero := 2
  inverseFinalOneOne := -3
  inverseInitialZeroZero := 3
  inverseInitialZeroOne := 2
  inverseInitialOneZero := 2
  inverseInitialOneOne := -1
  chargeWardVertexZeroZero := 2
  chargeWardVertexZeroOne := -4
  chargeWardVertexOneZero := 4
  chargeWardVertexOneOne := 2
  selectedLongitudinalWavevector := 2
  bareLongitudinalResponse := 5
  collectiveLongitudinalResponse := -5
  correctedLongitudinalResponse := 0
  bareTransverseResponse := 7
  correctedTransverseResponse := 7
  electronDensity := 1
  electronCharge := 2
  electronMass := 1
  fermiMomentum := 3
  neutralCollectiveMomentum := 2
  neutralPhaseVelocitySquared := 3
  neutralCollectiveFrequencySquared := 12
  zeroMomentumPairFrequencySquared := 0
  nambuPlasmaFrequencySquared := 4
  andersonResponseCoefficient := 4
  andersonPoleMassSquaredOverPi := 16
  andersonPlasmaFrequencySquaredOverPi := 16
  andersonSelectedMomentumSquaredOverPi := 4
  andersonSelfConsistentDenominatorOverPi := 20
  andersonDressedFieldRatio := 1 / 5
  longitudinalFiniteMomentumFrequencySquaredOverPi := 20
  transverseFiniteMomentumFrequencySquaredOverPi := 25
  quasiparticleCoreChargeBefore := 1
  quasiparticleCoreChargeAfter := 1 / 2
  quasiparticleCloudChargeBefore := 0
  quasiparticleCloudChargeAfter := 1 / 2
  totalQuasiparticleChargeBefore := 1
  totalQuasiparticleChargeAfter := 1
  sourceSpecificDerivationObtains := true
  representationStateNotGaugeInvariant := true
  observableGaugeInvariancePreserved := true
  particleChargeConservationPreserved := true
  physicalLocalGaugeRedundancyBroken := false
  selfConsistentAnomalousGapEstablished := true
  finitePerturbationSeriesGeneratesGap := false
  gaugePhaseFamilyEstablished := true
  bareQuasiparticleChargeEigenstate := false
  wardVertexUsesSameSelfEnergyKernel := true
  everyChargedLineVertexInsertionIncluded := true
  exactChargeWardIdentityEstablished := true
  correctedCurrentContinuityEstablished := true
  onlyLinearExternalFieldResponseAnalyzed := true
  allOrdersExternalGaugeResponseEstablished := false
  longitudinalCollectiveCancellationEstablished := true
  transverseMeissnerResponseRetained := true
  neutralPairHomogeneousVertexSolutionEstablished := true
  neutralFiniteMomentumDispersionEstablished := true
  brokenMatterSymmetryEstablished := true
  uncoupledGoldstoneModeEstablished := true
  zeroModeBelongsToUncoupledSpectrum := true
  zeroModeBelongsToInteractingSpectrum := true
  longRangeCoulombAbsentFromNeutralSpectrum := true
  longRangeCoulombPresentInInteractingSpectrum := false
  coulombPolarizationBubblesResummed := false
  collectivePairConvertedIntoPlasmaMode := false
  physicalSpectrumContainsZeroMassMode := true
  physicalGaugeSectorContainsZeroMassMode := true
  quasiparticleCoreCloudChargeExchangeEstablished := true
  quasiparticleCoreChargeIndependentlyConserved := false
  totalCorePlusCloudChargeConserved := true
  bareMatterResponseHasZeroMassPole := false
  inducedGaugeFieldIncludedSelfConsistently := false
  conductorResponseCoefficientCalculated := false
  dressedResponsePoleCalculated := false
  longitudinalPlasmaModeEstablished := false
  twoTransversePlasmaModesEstablished := false
  equalLongWavelengthPlasmaFrequencies := false
  longitudinalAndTransverseFiniteMomentumDispersionsDiffer := false
  normalConductorExample := false
  superconductingExample := true
  nonrelativisticGalileanMedium := true
  relativisticMassiveVectorAnalogySuggested := false
  relativisticMassiveVectorTheoryEstablished := false
  nonAbelianGaugeGroupAnalyzed := false
  baryonConservationGaugeModelEstablished := false

def physicalNambu1960CoulombConvertedPlasmaReadout :=
  { physicalNambu1960NeutralCollectivePairReadout with
      system := .coulombCoupledSuperconductor
      branch := .coulombPolarizationShiftedPlasma
      derivation := .coulombPolarizationResummationOfPairMode
      zeroModeBelongsToInteractingSpectrum := false
      longRangeCoulombPresentInInteractingSpectrum := true
      coulombPolarizationBubblesResummed := true
      collectivePairConvertedIntoPlasmaMode := true
      physicalSpectrumContainsZeroMassMode := false
      physicalGaugeSectorContainsZeroMassMode := false
      longitudinalPlasmaModeEstablished := true }

def physicalAnderson1963NormalConductorPlasmaReadout :=
  { physicalNambu1960NeutralCollectivePairReadout with
      source := .anderson1963PlasmonGaugeInvarianceAndMass
      system := .ordinaryElectronConductor
      branch := .ordinaryConductorSelfConsistentResponse
      derivation := .inducedFieldSelfConsistencyAndConductorPole
      anomalousPairingAmplitude := 0
      quasiparticleGap := 0
      representationStateNotGaugeInvariant := false
      selfConsistentAnomalousGapEstablished := false
      gaugePhaseFamilyEstablished := false
      bareQuasiparticleChargeEigenstate := true
      wardVertexUsesSameSelfEnergyKernel := false
      everyChargedLineVertexInsertionIncluded := false
      exactChargeWardIdentityEstablished := false
      longitudinalCollectiveCancellationEstablished := false
      transverseMeissnerResponseRetained := false
      neutralPairHomogeneousVertexSolutionEstablished := false
      neutralFiniteMomentumDispersionEstablished := false
      brokenMatterSymmetryEstablished := false
      uncoupledGoldstoneModeEstablished := false
      zeroModeBelongsToUncoupledSpectrum := false
      zeroModeBelongsToInteractingSpectrum := false
      longRangeCoulombAbsentFromNeutralSpectrum := false
      longRangeCoulombPresentInInteractingSpectrum := true
      collectivePairConvertedIntoPlasmaMode := false
      physicalSpectrumContainsZeroMassMode := true
      physicalGaugeSectorContainsZeroMassMode := false
      quasiparticleCoreCloudChargeExchangeEstablished := false
      bareMatterResponseHasZeroMassPole := true
      inducedGaugeFieldIncludedSelfConsistently := true
      conductorResponseCoefficientCalculated := true
      dressedResponsePoleCalculated := true
      longitudinalPlasmaModeEstablished := true
      twoTransversePlasmaModesEstablished := true
      equalLongWavelengthPlasmaFrequencies := true
      longitudinalAndTransverseFiniteMomentumDispersionsDiffer := true
      normalConductorExample := true
      superconductingExample := false
      relativisticMassiveVectorAnalogySuggested := true }

def physicalAnderson1963SuperconductingGoldstoneReadout :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      system := .andersonChargedSuperconductingCondensate
      branch := .superconductingGoldstoneGaugeMixing
      derivation := .brokenMatterGoldstoneAndElectromagneticMixing
      anomalousPairingAmplitude := 2
      quasiparticleGap := 4
      representationStateNotGaugeInvariant := true
      selfConsistentAnomalousGapEstablished := true
      brokenMatterSymmetryEstablished := true
      uncoupledGoldstoneModeEstablished := true
      zeroModeBelongsToUncoupledSpectrum := true
      longRangeCoulombAbsentFromNeutralSpectrum := true
      collectivePairConvertedIntoPlasmaMode := true
      physicalSpectrumContainsZeroMassMode := false
      normalConductorExample := false
      superconductingExample := true }

def PhysicalCommonModeConversionAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  selectedModeConversionDataCalculation.NonvacuousModeConversionAt ∧
    readout.spacetimeDimension = 4 ∧
      readout.sourceSpecificDerivationObtains = true ∧
        readout.observableGaugeInvariancePreserved = true ∧
          readout.particleChargeConservationPreserved = true ∧
            readout.physicalLocalGaugeRedundancyBroken = false

def PhysicalNambuWardResponseAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  readout.source = .nambu1960GaugeRestoredSuperconductor ∧
    PhysicalCommonModeConversionAt readout ∧
      readout.representationStateNotGaugeInvariant = true ∧
        0 < readout.anomalousPairingAmplitude ∧
          readout.selfConsistentAnomalousGapEstablished = true ∧
            readout.finitePerturbationSeriesGeneratesGap = false ∧
              readout.renormalizedQuasiparticleDispersion =
                  readout.bareQuasiparticleDispersion +
                    readout.normalSelfEnergy ∧
                readout.quasiparticleEnergySquared =
                    readout.renormalizedQuasiparticleDispersion ^ 2 +
                      readout.anomalousPairingAmplitude ^ 2 ∧
                  readout.quasiparticleGap =
                      2 * readout.anomalousPairingAmplitude ∧
                    readout.gaugePhaseFamilyEstablished = true ∧
                      readout.rotatedPairingComponentOne =
                          readout.anomalousPairingAmplitude *
                            readout.phaseRotationCosine ∧
                        readout.rotatedPairingComponentTwo =
                            readout.anomalousPairingAmplitude *
                              readout.phaseRotationSine ∧
                          readout.bareQuasiparticleChargeEigenstate = false ∧
                            readout.wardVertexUsesSameSelfEnergyKernel = true ∧
                              readout.everyChargedLineVertexInsertionIncluded =
                                  true ∧
                                readout.chargeWardVertexZeroZero =
                                    readout.inverseFinalZeroZero -
                                      readout.inverseInitialZeroZero ∧
                                  readout.chargeWardVertexZeroOne =
                                      -readout.inverseFinalZeroOne -
                                        readout.inverseInitialZeroOne ∧
                                    readout.chargeWardVertexOneZero =
                                        readout.inverseFinalOneZero +
                                          readout.inverseInitialOneZero ∧
                                      readout.chargeWardVertexOneOne =
                                          -readout.inverseFinalOneOne +
                                            readout.inverseInitialOneOne ∧
                                        readout.exactChargeWardIdentityEstablished =
                                            true ∧
                                          readout.correctedCurrentContinuityEstablished =
                                              true ∧
                                            readout.onlyLinearExternalFieldResponseAnalyzed =
                                                true ∧
                                              readout.allOrdersExternalGaugeResponseEstablished =
                                                false

def PhysicalNambuLongitudinalTransverseResponseAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  PhysicalNambuWardResponseAt readout ∧
    readout.selectedLongitudinalWavevector ≠ 0 ∧
      readout.correctedLongitudinalResponse =
          readout.bareLongitudinalResponse +
            readout.collectiveLongitudinalResponse ∧
        readout.correctedLongitudinalResponse = 0 ∧
          readout.longitudinalCollectiveCancellationEstablished = true ∧
            readout.bareTransverseResponse ≠ 0 ∧
              readout.correctedTransverseResponse =
                  readout.bareTransverseResponse ∧
                readout.transverseMeissnerResponseRetained = true

def PhysicalNambuNeutralPairAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  readout.system = .phononPairedNeutralSuperconductor ∧
    readout.branch = .neutralGaplessCollectivePair ∧
      readout.derivation = .homogeneousPairVertexAndNeutralLinearDispersion ∧
        PhysicalNambuLongitudinalTransverseResponseAt readout ∧
          0 < readout.electronMass ∧
            0 < readout.fermiMomentum ∧
              0 < readout.neutralCollectiveMomentum ∧
                readout.neutralPhaseVelocitySquared =
                    readout.fermiMomentum ^ 2 /
                      (3 * readout.electronMass ^ 2) ∧
                  readout.neutralCollectiveFrequencySquared =
                      readout.neutralPhaseVelocitySquared *
                        readout.neutralCollectiveMomentum ^ 2 ∧
                    readout.zeroMomentumPairFrequencySquared = 0 ∧
                      readout.neutralPairHomogeneousVertexSolutionEstablished =
                          true ∧
                        readout.neutralFiniteMomentumDispersionEstablished =
                            true ∧
                          readout.brokenMatterSymmetryEstablished = true ∧
                            readout.uncoupledGoldstoneModeEstablished = true ∧
                              readout.zeroModeBelongsToUncoupledSpectrum = true ∧
                                readout.longRangeCoulombAbsentFromNeutralSpectrum =
                                    true ∧
                                  readout.longRangeCoulombPresentInInteractingSpectrum =
                                      false ∧
                                    readout.collectivePairConvertedIntoPlasmaMode =
                                      false

def PhysicalNambuCoulombPlasmaAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  readout.system = .coulombCoupledSuperconductor ∧
    readout.branch = .coulombPolarizationShiftedPlasma ∧
      readout.derivation = .coulombPolarizationResummationOfPairMode ∧
        PhysicalNambuLongitudinalTransverseResponseAt readout ∧
          0 < readout.electronDensity ∧
            readout.electronCharge ≠ 0 ∧
              0 < readout.electronMass ∧
                readout.nambuPlasmaFrequencySquared =
                    readout.electronCharge ^ 2 * readout.electronDensity /
                      readout.electronMass ∧
                  0 < readout.nambuPlasmaFrequencySquared ∧
                    readout.zeroMomentumPairFrequencySquared = 0 ∧
                      readout.uncoupledGoldstoneModeEstablished = true ∧
                        readout.zeroModeBelongsToUncoupledSpectrum = true ∧
                          readout.longRangeCoulombAbsentFromNeutralSpectrum =
                              true ∧
                            readout.longRangeCoulombPresentInInteractingSpectrum =
                                true ∧
                              readout.coulombPolarizationBubblesResummed = true ∧
                                readout.collectivePairConvertedIntoPlasmaMode =
                                    true ∧
                                  readout.zeroModeBelongsToInteractingSpectrum =
                                      false ∧
                                    readout.physicalSpectrumContainsZeroMassMode =
                                      false

def PhysicalNambuCoreCloudChargeAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  PhysicalNambuWardResponseAt readout ∧
    readout.totalQuasiparticleChargeBefore =
        readout.quasiparticleCoreChargeBefore +
          readout.quasiparticleCloudChargeBefore ∧
      readout.totalQuasiparticleChargeAfter =
          readout.quasiparticleCoreChargeAfter +
            readout.quasiparticleCloudChargeAfter ∧
        readout.totalQuasiparticleChargeBefore =
            readout.totalQuasiparticleChargeAfter ∧
          readout.quasiparticleCoreChargeBefore ≠
              readout.quasiparticleCoreChargeAfter ∧
            readout.quasiparticleCoreCloudChargeExchangeEstablished = true ∧
              readout.quasiparticleCoreChargeIndependentlyConserved = false ∧
                readout.totalCorePlusCloudChargeConserved = true

def PhysicalAndersonConductorResponseAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  readout.source = .anderson1963PlasmonGaugeInvarianceAndMass ∧
    PhysicalCommonModeConversionAt readout ∧
      0 < readout.electronDensity ∧
        readout.electronCharge ≠ 0 ∧
          0 < readout.electronMass ∧
            readout.andersonResponseCoefficient =
                readout.electronDensity * readout.electronCharge ^ 2 /
                  readout.electronMass ∧
              readout.andersonPoleMassSquaredOverPi =
                  4 * readout.andersonResponseCoefficient ∧
                readout.andersonPlasmaFrequencySquaredOverPi =
                    readout.andersonPoleMassSquaredOverPi ∧
                  readout.andersonSelfConsistentDenominatorOverPi =
                      readout.andersonSelectedMomentumSquaredOverPi +
                        readout.andersonPoleMassSquaredOverPi ∧
                    readout.andersonDressedFieldRatio *
                          readout.andersonSelfConsistentDenominatorOverPi =
                        readout.andersonSelectedMomentumSquaredOverPi ∧
                      readout.bareMatterResponseHasZeroMassPole = true ∧
                        readout.inducedGaugeFieldIncludedSelfConsistently =
                            true ∧
                          readout.conductorResponseCoefficientCalculated =
                              true ∧
                            readout.dressedResponsePoleCalculated = true ∧
                              readout.physicalGaugeSectorContainsZeroMassMode =
                                  false ∧
                                readout.longitudinalModeCount = 1 ∧
                                  readout.transverseModeCount = 2 ∧
                                    readout.totalLongWavelengthModeCount =
                                        readout.longitudinalModeCount +
                                          readout.transverseModeCount ∧
                                      readout.longitudinalPlasmaModeEstablished =
                                          true ∧
                                        readout.twoTransversePlasmaModesEstablished =
                                            true ∧
                                          readout.equalLongWavelengthPlasmaFrequencies =
                                              true ∧
                                            readout.longitudinalFiniteMomentumFrequencySquaredOverPi ≠
                                                readout.transverseFiniteMomentumFrequencySquaredOverPi ∧
                                              readout.longitudinalAndTransverseFiniteMomentumDispersionsDiffer =
                                                  true ∧
                                                readout.nonrelativisticGalileanMedium =
                                                    true ∧
                                                  readout.relativisticMassiveVectorAnalogySuggested =
                                                      true ∧
                                                    readout.relativisticMassiveVectorTheoryEstablished =
                                                        false ∧
                                                      readout.nonAbelianGaugeGroupAnalyzed =
                                                          false ∧
                                                        readout.baryonConservationGaugeModelEstablished =
                                                          false

def PhysicalAndersonNormalConductorAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  readout.system = .ordinaryElectronConductor ∧
    readout.branch = .ordinaryConductorSelfConsistentResponse ∧
      readout.derivation = .inducedFieldSelfConsistencyAndConductorPole ∧
        PhysicalAndersonConductorResponseAt readout ∧
          readout.normalConductorExample = true ∧
            readout.superconductingExample = false ∧
              readout.brokenMatterSymmetryEstablished = false ∧
                readout.uncoupledGoldstoneModeEstablished = false ∧
                  readout.collectivePairConvertedIntoPlasmaMode = false ∧
                    readout.physicalSpectrumContainsZeroMassMode = true

def PhysicalAndersonSuperconductingGoldstoneAt
    (readout : PhysicalModeConversionReadout) : Prop :=
  readout.system = .andersonChargedSuperconductingCondensate ∧
    readout.branch = .superconductingGoldstoneGaugeMixing ∧
      readout.derivation = .brokenMatterGoldstoneAndElectromagneticMixing ∧
        PhysicalAndersonConductorResponseAt readout ∧
          readout.normalConductorExample = false ∧
            readout.superconductingExample = true ∧
              readout.representationStateNotGaugeInvariant = true ∧
                readout.brokenMatterSymmetryEstablished = true ∧
                  readout.uncoupledGoldstoneModeEstablished = true ∧
                    readout.zeroModeBelongsToUncoupledSpectrum = true ∧
                      readout.zeroModeBelongsToInteractingSpectrum = false ∧
                        readout.longRangeCoulombAbsentFromNeutralSpectrum =
                            true ∧
                          readout.longRangeCoulombPresentInInteractingSpectrum =
                              true ∧
                            readout.collectivePairConvertedIntoPlasmaMode = true ∧
                              readout.physicalSpectrumContainsZeroMassMode = false

def PhysicalSourceModeConversionAt
    (source : PhysicalModeConversionSource)
    (readout : PhysicalModeConversionReadout) : Prop :=
  readout.source = source ∧
    ((source = .nambu1960GaugeRestoredSuperconductor ∧
          (PhysicalNambuNeutralPairAt readout ∨
            PhysicalNambuCoulombPlasmaAt readout)) ∨
      (source = .anderson1963PlasmonGaugeInvarianceAndMass ∧
          (PhysicalAndersonNormalConductorAt readout ∨
            PhysicalAndersonSuperconductingGoldstoneAt readout)))

def physicalModeConversionInterpretationPossibility :
    PossibilityStatusContext
      PhysicalModeConversionInterpretiveClaim PhysicalModeConversionSource where
  consideredPossibleAt := fun _ _ => True

def physicalModeConversionInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalModeConversionInterpretiveClaim PhysicalModeConversionSource where
  establishedAt := fun claim _ =>
    claim = .selectedSourceModeConversionIsEstablished

def physicalNambuMissingAnomalousGapControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      selfConsistentAnomalousGapEstablished := false }

def physicalNambuFinitePerturbationGapControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      finitePerturbationSeriesGeneratesGap := true }

def physicalNambuWrongQuasiparticleDispersionControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      renormalizedQuasiparticleDispersion := 2 }

def physicalNambuWrongGapMagnitudeControl :=
  { physicalNambu1960NeutralCollectivePairReadout with quasiparticleGap := 2 }

def physicalNambuBareChargeEigenstateControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      bareQuasiparticleChargeEigenstate := true }

def physicalNambuMissingMatchedVertexKernelControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      wardVertexUsesSameSelfEnergyKernel := false }

def physicalNambuMissingAllChargedLineInsertionsControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      everyChargedLineVertexInsertionIncluded := false }

def physicalNambuCommutedWardOffDiagonalControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      chargeWardVertexZeroOne := 0 }

def physicalNambuAllOrdersGaugeResponseControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      allOrdersExternalGaugeResponseEstablished := true }

def physicalNambuMissingLongitudinalCancellationControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      collectiveLongitudinalResponse := 0 }

def physicalNambuErasedTransverseMeissnerResponseControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      correctedTransverseResponse := 0 }

def physicalNambuWrongNeutralSoundVelocityControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      neutralPhaseVelocitySquared := 9 }

def physicalNambuWrongNeutralCollectiveDispersionControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      neutralCollectiveFrequencySquared := 4 }

def physicalNambuNeutralModeWithCoulombControl :=
  { physicalNambu1960NeutralCollectivePairReadout with
      longRangeCoulombPresentInInteractingSpectrum := true }

def physicalNambuMissingPolarizationResummationControl :=
  { physicalNambu1960CoulombConvertedPlasmaReadout with
      coulombPolarizationBubblesResummed := false }

def physicalNambuWrongPlasmaFrequencyControl :=
  { physicalNambu1960CoulombConvertedPlasmaReadout with
      nambuPlasmaFrequencySquared := 16 }

def physicalNambuUnconvertedGoldstoneSurvivesControl :=
  { physicalNambu1960CoulombConvertedPlasmaReadout with
      zeroModeBelongsToInteractingSpectrum := true }

def physicalNambuCoreChargeClaimedIndependentlyConservedControl :=
  { physicalNambu1960CoulombConvertedPlasmaReadout with
      quasiparticleCoreChargeIndependentlyConserved := true }

def physicalNambuWrongTotalCoreCloudChargeControl :=
  { physicalNambu1960CoulombConvertedPlasmaReadout with
      totalQuasiparticleChargeAfter := 1 / 2 }

def physicalAndersonWrongConductorResponseControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      andersonResponseCoefficient := 3 }

def physicalAndersonMissingFourPiPoleControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      andersonPoleMassSquaredOverPi := 4 }

def physicalAndersonWrongSelfConsistentDenominatorControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      andersonSelfConsistentDenominatorOverPi := 16 }

def physicalAndersonMissingInducedGaugeFieldControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      inducedGaugeFieldIncludedSelfConsistently := false }

def physicalAndersonGaugeInvarianceImpliesMasslessModeControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      physicalGaugeSectorContainsZeroMassMode := true }

def physicalAndersonNormalPlasmaClaimedFullyGappedControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      physicalSpectrumContainsZeroMassMode := false }

def physicalAndersonSuperconductorClaimedGaplessControl :=
  { physicalAnderson1963SuperconductingGoldstoneReadout with
      physicalSpectrumContainsZeroMassMode := true }

def physicalAndersonWrongPlasmaPolarizationCountControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      transverseModeCount := 1 }

def physicalAndersonEqualFiniteMomentumDispersionsControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      transverseFiniteMomentumFrequencySquaredOverPi := 20 }

def physicalAndersonRelativisticAnalogyClaimedProofControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      relativisticMassiveVectorTheoryEstablished := true }

def physicalAndersonNonAbelianExtensionClaimedControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      nonAbelianGaugeGroupAnalyzed := true }

def physicalAndersonBaryonModelClaimedControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      baryonConservationGaugeModelEstablished := true }

def physicalAndersonNormalConductorClaimedBrokenControl :=
  { physicalAnderson1963NormalConductorPlasmaReadout with
      brokenMatterSymmetryEstablished := true }

def physicalAndersonMissingSuperconductingGoldstoneControl :=
  { physicalAnderson1963SuperconductingGoldstoneReadout with
      uncoupledGoldstoneModeEstablished := false }

def physicalAndersonSuperconductingGoldstoneSurvivesControl :=
  { physicalAnderson1963SuperconductingGoldstoneReadout with
      zeroModeBelongsToInteractingSpectrum := true }

def physicalAndersonPhysicalGaugeRedundancyBrokenControl :=
  { physicalAnderson1963SuperconductingGoldstoneReadout with
      physicalLocalGaugeRedundancyBroken := true }

theorem physical_nambu_neutral_collective_pair_is_nonvacuous :
    PhysicalSourceModeConversionAt .nambu1960GaugeRestoredSuperconductor
        physicalNambu1960NeutralCollectivePairReadout ∧
      PhysicalNambuNeutralPairAt physicalNambu1960NeutralCollectivePairReadout := by
  have neutral : PhysicalNambuNeutralPairAt
      physicalNambu1960NeutralCollectivePairReadout := by
    norm_num [PhysicalNambuNeutralPairAt,
      PhysicalNambuLongitudinalTransverseResponseAt, PhysicalNambuWardResponseAt,
      PhysicalCommonModeConversionAt,
      physicalNambu1960NeutralCollectivePairReadout,
      selected_mode_conversion_model_realizes_nonvacuous_generic_conversion]
  exact ⟨⟨rfl, Or.inl ⟨rfl, Or.inl neutral⟩⟩, neutral⟩

theorem physical_nambu_coulomb_converted_plasma_is_nonvacuous :
    PhysicalNambuCoulombPlasmaAt
      physicalNambu1960CoulombConvertedPlasmaReadout := by
  norm_num [PhysicalNambuCoulombPlasmaAt,
    PhysicalNambuLongitudinalTransverseResponseAt, PhysicalNambuWardResponseAt,
    PhysicalCommonModeConversionAt,
    physicalNambu1960CoulombConvertedPlasmaReadout,
    physicalNambu1960NeutralCollectivePairReadout,
    selected_mode_conversion_model_realizes_nonvacuous_generic_conversion]

theorem physical_nambu_quasiparticle_core_cloud_charge_is_nonvacuous :
    PhysicalNambuCoreCloudChargeAt
      physicalNambu1960CoulombConvertedPlasmaReadout := by
  norm_num [PhysicalNambuCoreCloudChargeAt, PhysicalNambuWardResponseAt,
    PhysicalCommonModeConversionAt,
    physicalNambu1960CoulombConvertedPlasmaReadout,
    physicalNambu1960NeutralCollectivePairReadout,
    selected_mode_conversion_model_realizes_nonvacuous_generic_conversion]

theorem physical_anderson_normal_conductor_plasma_is_nonvacuous :
    PhysicalSourceModeConversionAt
        .anderson1963PlasmonGaugeInvarianceAndMass
          physicalAnderson1963NormalConductorPlasmaReadout ∧
      PhysicalAndersonNormalConductorAt
        physicalAnderson1963NormalConductorPlasmaReadout := by
  have conductor : PhysicalAndersonNormalConductorAt
      physicalAnderson1963NormalConductorPlasmaReadout := by
    norm_num [PhysicalAndersonNormalConductorAt,
      PhysicalAndersonConductorResponseAt, PhysicalCommonModeConversionAt,
      physicalAnderson1963NormalConductorPlasmaReadout,
      physicalNambu1960NeutralCollectivePairReadout,
      selected_mode_conversion_model_realizes_nonvacuous_generic_conversion]
  exact ⟨⟨rfl, Or.inr ⟨rfl, Or.inl conductor⟩⟩, conductor⟩

theorem physical_anderson_superconducting_goldstone_conversion_is_nonvacuous :
    PhysicalAndersonSuperconductingGoldstoneAt
      physicalAnderson1963SuperconductingGoldstoneReadout := by
  norm_num [PhysicalAndersonSuperconductingGoldstoneAt,
    PhysicalAndersonConductorResponseAt, PhysicalCommonModeConversionAt,
    physicalAnderson1963SuperconductingGoldstoneReadout,
    physicalAnderson1963NormalConductorPlasmaReadout,
    physicalNambu1960NeutralCollectivePairReadout,
    selected_mode_conversion_model_realizes_nonvacuous_generic_conversion]

theorem
    nambu_nonperturbative_pairing_and_matrix_ward_vertex_preserve_linear_gauge_response :
    PhysicalNambuWardResponseAt
        physicalNambu1960NeutralCollectivePairReadout ∧
      physicalNambu1960NeutralCollectivePairReadout.anomalousPairingAmplitude =
          2 ∧
        physicalNambu1960NeutralCollectivePairReadout.quasiparticleEnergySquared =
            13 ∧
          physicalNambu1960NeutralCollectivePairReadout.quasiparticleGap = 4 ∧
            physicalNambu1960NeutralCollectivePairReadout.chargeWardVertexZeroOne =
                -4 ∧
              physicalNambu1960NeutralCollectivePairReadout.chargeWardVertexOneZero =
                  4 ∧
                ¬PhysicalNambuWardResponseAt
                    physicalNambuMissingAnomalousGapControl ∧
                  ¬PhysicalNambuWardResponseAt
                      physicalNambuFinitePerturbationGapControl ∧
                    ¬PhysicalNambuWardResponseAt
                        physicalNambuWrongQuasiparticleDispersionControl ∧
                      ¬PhysicalNambuWardResponseAt
                          physicalNambuWrongGapMagnitudeControl ∧
                        ¬PhysicalNambuWardResponseAt
                            physicalNambuBareChargeEigenstateControl ∧
                          ¬PhysicalNambuWardResponseAt
                              physicalNambuMissingMatchedVertexKernelControl ∧
                            ¬PhysicalNambuWardResponseAt
                                physicalNambuMissingAllChargedLineInsertionsControl ∧
                              ¬PhysicalNambuWardResponseAt
                                  physicalNambuCommutedWardOffDiagonalControl ∧
                                ¬PhysicalNambuWardResponseAt
                                  physicalNambuAllOrdersGaugeResponseControl := by
  obtain ⟨_, neutral⟩ := physical_nambu_neutral_collective_pair_is_nonvacuous
  have ward := neutral.2.2.2.1.1
  refine ⟨ward, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNambuWardResponseAt,
      physicalNambuMissingAnomalousGapControl,
      physicalNambuFinitePerturbationGapControl,
      physicalNambuWrongQuasiparticleDispersionControl,
      physicalNambuWrongGapMagnitudeControl,
      physicalNambuBareChargeEigenstateControl,
      physicalNambuMissingMatchedVertexKernelControl,
      physicalNambuMissingAllChargedLineInsertionsControl,
      physicalNambuCommutedWardOffDiagonalControl,
      physicalNambuAllOrdersGaugeResponseControl,
      physicalNambu1960NeutralCollectivePairReadout]

theorem
    nambu_collective_longitudinal_cancellation_preserves_transverse_meissner_response :
    PhysicalNambuLongitudinalTransverseResponseAt
        physicalNambu1960NeutralCollectivePairReadout ∧
      physicalNambu1960NeutralCollectivePairReadout.bareLongitudinalResponse =
          5 ∧
        physicalNambu1960NeutralCollectivePairReadout.collectiveLongitudinalResponse =
            -5 ∧
          physicalNambu1960NeutralCollectivePairReadout.correctedLongitudinalResponse =
              0 ∧
            physicalNambu1960NeutralCollectivePairReadout.correctedTransverseResponse =
                7 ∧
              ¬PhysicalNambuLongitudinalTransverseResponseAt
                  physicalNambuMissingLongitudinalCancellationControl ∧
                ¬PhysicalNambuLongitudinalTransverseResponseAt
                  physicalNambuErasedTransverseMeissnerResponseControl := by
  obtain ⟨_, neutral⟩ := physical_nambu_neutral_collective_pair_is_nonvacuous
  refine ⟨neutral.2.2.2.1, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalNambuLongitudinalTransverseResponseAt,
      physicalNambuMissingLongitudinalCancellationControl,
      physicalNambuErasedTransverseMeissnerResponseControl,
      physicalNambu1960NeutralCollectivePairReadout]

theorem
    nambu_neutral_pair_dispersion_and_coulomb_plasma_frequency_belong_to_distinct_spectra :
    PhysicalNambuNeutralPairAt physicalNambu1960NeutralCollectivePairReadout ∧
      PhysicalNambuCoulombPlasmaAt
          physicalNambu1960CoulombConvertedPlasmaReadout ∧
        physicalNambu1960NeutralCollectivePairReadout.neutralPhaseVelocitySquared =
            3 ∧
          physicalNambu1960NeutralCollectivePairReadout.neutralCollectiveFrequencySquared =
              12 ∧
            physicalNambu1960NeutralCollectivePairReadout.zeroMomentumPairFrequencySquared =
                0 ∧
              physicalNambu1960CoulombConvertedPlasmaReadout.nambuPlasmaFrequencySquared =
                  4 ∧
                ¬PhysicalNambuNeutralPairAt
                    physicalNambuWrongNeutralSoundVelocityControl ∧
                  ¬PhysicalNambuNeutralPairAt
                      physicalNambuWrongNeutralCollectiveDispersionControl ∧
                    ¬PhysicalNambuNeutralPairAt
                        physicalNambuNeutralModeWithCoulombControl ∧
                      ¬PhysicalNambuCoulombPlasmaAt
                          physicalNambuMissingPolarizationResummationControl ∧
                        ¬PhysicalNambuCoulombPlasmaAt
                            physicalNambuWrongPlasmaFrequencyControl ∧
                          ¬PhysicalNambuCoulombPlasmaAt
                            physicalNambuUnconvertedGoldstoneSurvivesControl := by
  obtain ⟨_, neutral⟩ := physical_nambu_neutral_collective_pair_is_nonvacuous
  refine ⟨neutral, physical_nambu_coulomb_converted_plasma_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNambuNeutralPairAt, PhysicalNambuCoulombPlasmaAt,
      physicalNambuWrongNeutralSoundVelocityControl,
      physicalNambuWrongNeutralCollectiveDispersionControl,
      physicalNambuNeutralModeWithCoulombControl,
      physicalNambuMissingPolarizationResummationControl,
      physicalNambuWrongPlasmaFrequencyControl,
      physicalNambuUnconvertedGoldstoneSurvivesControl,
      physicalNambu1960CoulombConvertedPlasmaReadout,
      physicalNambu1960NeutralCollectivePairReadout]

theorem nambu_quasiparticle_core_and_cloud_exchange_charge_without_total_loss :
    PhysicalNambuCoreCloudChargeAt
        physicalNambu1960CoulombConvertedPlasmaReadout ∧
      physicalNambu1960CoulombConvertedPlasmaReadout.quasiparticleCoreChargeBefore =
          1 ∧
        physicalNambu1960CoulombConvertedPlasmaReadout.quasiparticleCoreChargeAfter =
            1 / 2 ∧
          physicalNambu1960CoulombConvertedPlasmaReadout.quasiparticleCloudChargeAfter =
              1 / 2 ∧
            physicalNambu1960CoulombConvertedPlasmaReadout.totalQuasiparticleChargeAfter =
                1 ∧
              ¬PhysicalNambuCoreCloudChargeAt
                  physicalNambuCoreChargeClaimedIndependentlyConservedControl ∧
                ¬PhysicalNambuCoreCloudChargeAt
                  physicalNambuWrongTotalCoreCloudChargeControl := by
  refine ⟨physical_nambu_quasiparticle_core_cloud_charge_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalNambuCoreCloudChargeAt,
      physicalNambuCoreChargeClaimedIndependentlyConservedControl,
      physicalNambuWrongTotalCoreCloudChargeControl,
      physicalNambu1960CoulombConvertedPlasmaReadout,
      physicalNambu1960NeutralCollectivePairReadout]

theorem
    anderson_normal_conductor_self_consistency_produces_three_gapped_plasma_modes :
    PhysicalAndersonNormalConductorAt
        physicalAnderson1963NormalConductorPlasmaReadout ∧
      physicalAnderson1963NormalConductorPlasmaReadout.andersonResponseCoefficient =
          4 ∧
        physicalAnderson1963NormalConductorPlasmaReadout.andersonPoleMassSquaredOverPi =
            16 ∧
          physicalAnderson1963NormalConductorPlasmaReadout.andersonSelfConsistentDenominatorOverPi =
              20 ∧
            physicalAnderson1963NormalConductorPlasmaReadout.andersonDressedFieldRatio =
                1 / 5 ∧
              physicalAnderson1963NormalConductorPlasmaReadout.totalLongWavelengthModeCount =
                  3 ∧
                physicalAnderson1963NormalConductorPlasmaReadout.brokenMatterSymmetryEstablished =
                    false ∧
                  ¬PhysicalAndersonNormalConductorAt
                      physicalAndersonWrongConductorResponseControl ∧
                    ¬PhysicalAndersonNormalConductorAt
                        physicalAndersonMissingFourPiPoleControl ∧
                      ¬PhysicalAndersonNormalConductorAt
                          physicalAndersonWrongSelfConsistentDenominatorControl ∧
                        ¬PhysicalAndersonNormalConductorAt
                            physicalAndersonMissingInducedGaugeFieldControl ∧
                          ¬PhysicalAndersonNormalConductorAt
                              physicalAndersonGaugeInvarianceImpliesMasslessModeControl ∧
                            ¬PhysicalAndersonNormalConductorAt
                                physicalAndersonWrongPlasmaPolarizationCountControl ∧
                              ¬PhysicalAndersonNormalConductorAt
                                physicalAndersonNormalConductorClaimedBrokenControl := by
  obtain ⟨_, conductor⟩ :=
    physical_anderson_normal_conductor_plasma_is_nonvacuous
  refine ⟨conductor, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonNormalConductorAt,
      PhysicalAndersonConductorResponseAt,
      physicalAndersonWrongConductorResponseControl,
      physicalAndersonMissingFourPiPoleControl,
      physicalAndersonWrongSelfConsistentDenominatorControl,
      physicalAndersonMissingInducedGaugeFieldControl,
      physicalAndersonGaugeInvarianceImpliesMasslessModeControl,
      physicalAndersonWrongPlasmaPolarizationCountControl,
      physicalAndersonNormalConductorClaimedBrokenControl,
      physicalAnderson1963NormalConductorPlasmaReadout,
      physicalNambu1960NeutralCollectivePairReadout]

theorem
    anderson_superconducting_goldstone_conversion_preserves_exact_observable_gauge_symmetry :
    PhysicalAndersonSuperconductingGoldstoneAt
        physicalAnderson1963SuperconductingGoldstoneReadout ∧
      physicalAnderson1963SuperconductingGoldstoneReadout.representationStateNotGaugeInvariant =
          true ∧
        physicalAnderson1963SuperconductingGoldstoneReadout.observableGaugeInvariancePreserved =
            true ∧
          physicalAnderson1963SuperconductingGoldstoneReadout.zeroModeBelongsToUncoupledSpectrum =
              true ∧
            physicalAnderson1963SuperconductingGoldstoneReadout.zeroModeBelongsToInteractingSpectrum =
                false ∧
              ¬PhysicalAndersonSuperconductingGoldstoneAt
                  physicalAndersonMissingSuperconductingGoldstoneControl ∧
                ¬PhysicalAndersonSuperconductingGoldstoneAt
                    physicalAndersonSuperconductingGoldstoneSurvivesControl ∧
                  ¬PhysicalAndersonSuperconductingGoldstoneAt
                    physicalAndersonPhysicalGaugeRedundancyBrokenControl := by
  refine ⟨physical_anderson_superconducting_goldstone_conversion_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonSuperconductingGoldstoneAt,
      PhysicalAndersonConductorResponseAt, PhysicalCommonModeConversionAt,
      physicalAndersonMissingSuperconductingGoldstoneControl,
      physicalAndersonSuperconductingGoldstoneSurvivesControl,
      physicalAndersonPhysicalGaugeRedundancyBrokenControl,
      physicalAnderson1963SuperconductingGoldstoneReadout,
      physicalAnderson1963NormalConductorPlasmaReadout,
      physicalNambu1960NeutralCollectivePairReadout]

/-- Anderson's normal conductor retains gapless matter even though its gauge
sector has a plasma gap; only the superconducting comparison is fully gapped. -/
theorem
    anderson_normal_plasma_retains_gapless_matter_while_gauge_and_superconductor_are_gapped :
    PhysicalAndersonNormalConductorAt
        physicalAnderson1963NormalConductorPlasmaReadout ∧
      physicalAnderson1963NormalConductorPlasmaReadout.physicalSpectrumContainsZeroMassMode =
          true ∧
        physicalAnderson1963NormalConductorPlasmaReadout.physicalGaugeSectorContainsZeroMassMode =
            false ∧
          PhysicalAndersonSuperconductingGoldstoneAt
              physicalAnderson1963SuperconductingGoldstoneReadout ∧
            physicalAnderson1963SuperconductingGoldstoneReadout.physicalSpectrumContainsZeroMassMode =
                false ∧
              physicalAnderson1963SuperconductingGoldstoneReadout.physicalGaugeSectorContainsZeroMassMode =
                  false ∧
                ¬PhysicalAndersonNormalConductorAt
                    physicalAndersonNormalPlasmaClaimedFullyGappedControl ∧
                  ¬PhysicalAndersonSuperconductingGoldstoneAt
                    physicalAndersonSuperconductorClaimedGaplessControl := by
  refine ⟨physical_anderson_normal_conductor_plasma_is_nonvacuous.2,
    rfl, rfl, physical_anderson_superconducting_goldstone_conversion_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonNormalConductorAt,
      PhysicalAndersonSuperconductingGoldstoneAt,
      physicalAndersonNormalPlasmaClaimedFullyGappedControl,
      physicalAndersonSuperconductorClaimedGaplessControl,
      physicalAnderson1963SuperconductingGoldstoneReadout,
      physicalAnderson1963NormalConductorPlasmaReadout,
      physicalNambu1960NeutralCollectivePairReadout]

theorem
    anderson_massive_vector_language_is_a_nonrelativistic_analogy_not_nonabelian_theory :
    PhysicalAndersonConductorResponseAt
        physicalAnderson1963NormalConductorPlasmaReadout ∧
      physicalAnderson1963NormalConductorPlasmaReadout.longitudinalFiniteMomentumFrequencySquaredOverPi =
          20 ∧
        physicalAnderson1963NormalConductorPlasmaReadout.transverseFiniteMomentumFrequencySquaredOverPi =
            25 ∧
          physicalAnderson1963NormalConductorPlasmaReadout.relativisticMassiveVectorAnalogySuggested =
              true ∧
            physicalAnderson1963NormalConductorPlasmaReadout.relativisticMassiveVectorTheoryEstablished =
                false ∧
              ¬PhysicalAndersonConductorResponseAt
                  physicalAndersonEqualFiniteMomentumDispersionsControl ∧
                ¬PhysicalAndersonConductorResponseAt
                    physicalAndersonRelativisticAnalogyClaimedProofControl ∧
                  ¬PhysicalAndersonConductorResponseAt
                      physicalAndersonNonAbelianExtensionClaimedControl ∧
                    ¬PhysicalAndersonConductorResponseAt
                      physicalAndersonBaryonModelClaimedControl := by
  obtain ⟨_, conductor⟩ :=
    physical_anderson_normal_conductor_plasma_is_nonvacuous
  refine ⟨conductor.2.2.2.1, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonConductorResponseAt,
      physicalAndersonEqualFiniteMomentumDispersionsControl,
      physicalAndersonRelativisticAnalogyClaimedProofControl,
      physicalAndersonNonAbelianExtensionClaimedControl,
      physicalAndersonBaryonModelClaimedControl,
      physicalAnderson1963NormalConductorPlasmaReadout,
      physicalNambu1960NeutralCollectivePairReadout]

theorem mode_conversion_source_overclaims_remain_epistemically_open :
    physicalModeConversionInterpretationPossibility.TentativeAt
        physicalModeConversionInterpretationEstablishment
          .bareQuasiparticleIsAChargeEigenstate
            .nambu1960GaugeRestoredSuperconductor ∧
      physicalModeConversionInterpretationPossibility.TentativeAt
          physicalModeConversionInterpretationEstablishment
            .exactLinearWardIdentityProvesAllOrdersGaugeResponse
              .nambu1960GaugeRestoredSuperconductor ∧
        physicalModeConversionInterpretationPossibility.TentativeAt
            physicalModeConversionInterpretationEstablishment
              .longitudinalCollectiveCorrectionErasesTransverseMeissnerResponse
                .nambu1960GaugeRestoredSuperconductor ∧
          physicalModeConversionInterpretationPossibility.TentativeAt
              physicalModeConversionInterpretationEstablishment
                .uncoupledGoldstoneModeRemainsInCoulombCoupledSpectrum
                  .nambu1960GaugeRestoredSuperconductor ∧
            physicalModeConversionInterpretationPossibility.TentativeAt
                physicalModeConversionInterpretationEstablishment
                  .gaugeInvarianceRequiresMasslessPhysicalExcitation
                    .anderson1963PlasmonGaugeInvarianceAndMass ∧
              physicalModeConversionInterpretationPossibility.TentativeAt
                  physicalModeConversionInterpretationEstablishment
                    .physicalLocalGaugeRedundancySpontaneouslyBreaks
                      .anderson1963PlasmonGaugeInvarianceAndMass ∧
                physicalModeConversionInterpretationPossibility.TentativeAt
                    physicalModeConversionInterpretationEstablishment
                      .ordinaryConductorPlasmonRequiresBrokenMatterSymmetry
                        .anderson1963PlasmonGaugeInvarianceAndMass ∧
                  physicalModeConversionInterpretationPossibility.TentativeAt
                      physicalModeConversionInterpretationEstablishment
                        .threePlasmaModesHaveIdenticalFiniteMomentumDispersion
                          .anderson1963PlasmonGaugeInvarianceAndMass ∧
                    physicalModeConversionInterpretationPossibility.TentativeAt
                        physicalModeConversionInterpretationEstablishment
                          .nonrelativisticPlasmaProvesRelativisticGaugeBosonTheory
                            .anderson1963PlasmonGaugeInvarianceAndMass ∧
                      physicalModeConversionInterpretationPossibility.TentativeAt
                          physicalModeConversionInterpretationEstablishment
                            .andersonPaperConstructsNonAbelianMassGeneration
                              .anderson1963PlasmonGaugeInvarianceAndMass ∧
                        physicalModeConversionInterpretationPossibility.TentativeAt
                            physicalModeConversionInterpretationEstablishment
                              .andersonPaperEstablishesBaryonGaugeConservationModel
                                .anderson1963PlasmonGaugeInvarianceAndMass := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalModeConversionInterpretationPossibility,
    physicalModeConversionInterpretationEstablishment]

theorem
    mode_conversion_distinguishes_nambu_ward_pairs_coulomb_plasmons_anderson_conductors_and_gauge_scope :
    PhysicalSourceModeConversionAt .nambu1960GaugeRestoredSuperconductor
        physicalNambu1960NeutralCollectivePairReadout ∧
      PhysicalNambuCoulombPlasmaAt
          physicalNambu1960CoulombConvertedPlasmaReadout ∧
        PhysicalNambuCoreCloudChargeAt
            physicalNambu1960CoulombConvertedPlasmaReadout ∧
          PhysicalSourceModeConversionAt
              .anderson1963PlasmonGaugeInvarianceAndMass
                physicalAnderson1963NormalConductorPlasmaReadout ∧
            PhysicalAndersonSuperconductingGoldstoneAt
                physicalAnderson1963SuperconductingGoldstoneReadout ∧
              physicalNambu1960NeutralCollectivePairReadout.chargeWardVertexZeroOne =
                  -4 ∧
                physicalNambu1960NeutralCollectivePairReadout.chargeWardVertexOneZero =
                    4 ∧
                  physicalNambu1960CoulombConvertedPlasmaReadout.nambuPlasmaFrequencySquared =
                      4 ∧
                    physicalAnderson1963NormalConductorPlasmaReadout.andersonPlasmaFrequencySquaredOverPi =
                        16 ∧
                      physicalAnderson1963NormalConductorPlasmaReadout.totalLongWavelengthModeCount =
                          3 ∧
                        physicalAnderson1963SuperconductingGoldstoneReadout.physicalLocalGaugeRedundancyBroken =
                          false := by
  obtain ⟨nambu, _⟩ := physical_nambu_neutral_collective_pair_is_nonvacuous
  obtain ⟨anderson, _⟩ :=
    physical_anderson_normal_conductor_plasma_is_nonvacuous
  exact ⟨nambu, physical_nambu_coulomb_converted_plasma_is_nonvacuous,
    physical_nambu_quasiparticle_core_cloud_charge_is_nonvacuous, anderson,
    physical_anderson_superconducting_goldstone_conversion_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
Nambu's neutral pair and Coulomb-shifted superconductor are distinct from
Anderson's normal conductor and superconducting comparison. Their concrete
Ward-vertex, neutral-dispersion, plasma-pole, finite-momentum, and
broken-symmetry data remain visible even when the common originated endpoint
and both sourced children hold. None supplies an absent joining derivation.
-/
theorem
    completed_goldstone_mode_conversion_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalNambu1960NeutralCollectivePairReadout.source ≠
        physicalAnderson1963NormalConductorPlasmaReadout.source ∧
      physicalNambu1960NeutralCollectivePairReadout.system ≠
          physicalNambu1960CoulombConvertedPlasmaReadout.system ∧
        physicalAnderson1963NormalConductorPlasmaReadout.system ≠
            physicalAnderson1963SuperconductingGoldstoneReadout.system ∧
          physicalNambu1960NeutralCollectivePairReadout.branch ≠
              physicalNambu1960CoulombConvertedPlasmaReadout.branch ∧
            physicalNambu1960NeutralCollectivePairReadout.chargeWardVertexZeroOne =
                -4 ∧
              physicalNambu1960NeutralCollectivePairReadout.neutralCollectiveFrequencySquared =
                  12 ∧
                physicalNambu1960NeutralCollectivePairReadout.zeroMomentumPairFrequencySquared =
                    0 ∧
                  physicalNambu1960CoulombConvertedPlasmaReadout.nambuPlasmaFrequencySquared =
                      4 ∧
                    physicalAnderson1963NormalConductorPlasmaReadout.andersonResponseCoefficient =
                        4 ∧
                      physicalAnderson1963NormalConductorPlasmaReadout.andersonPlasmaFrequencySquaredOverPi =
                          16 ∧
                        physicalAnderson1963NormalConductorPlasmaReadout.longitudinalFiniteMomentumFrequencySquaredOverPi =
                            20 ∧
                          physicalAnderson1963NormalConductorPlasmaReadout.transverseFiniteMomentumFrequencySquaredOverPi =
                              25 ∧
                            physicalAnderson1963NormalConductorPlasmaReadout.brokenMatterSymmetryEstablished =
                                false ∧
                              physicalAnderson1963SuperconductingGoldstoneReadout.brokenMatterSymmetryEstablished =
                                  true ∧
                                (selectedModeConversionDataCalculation
                                  |>.NonvacuousGoldstoneOriginatedModeConversionAt) ∧
                                  (selectedModeConversionDataContext.spectrumContext
                                    |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
                                      selectedModeConversionDataCalculation.toUncoupledSpectrumModel
                                          () (fun _ : Unit => True)) ∧
                                    (selectedModeConversionDataCalculation
                                      |>.DirectSourceMechanisticModeConversionExplanationAt
                                        () (fun _ : Unit => True)) ∧
                                      ¬(selectedModeConversionDataContext
                                        |>.SourceSensitiveGoldstoneSupportedModeConversionAt
                                          selectedModeConversionDataCalculation
                                            () (fun _ : Unit => True)
                                            () (fun _ : Unit => True)
                                            () (fun _ : Unit => False)) := by
  let context := selectedModeConversionDataContext
  have established :=
    selected_mode_conversion_model_realizes_nonvacuous_originated_conversion.1
  have selectedSpectrum :
      context.spectrumContext.EstablishedGoldstoneSpectrumAt
        selectedModeConversionDataCalculation.toUncoupledSpectrumModel :=
    ⟨established.2.1, established.2.2.1⟩
  have goldstoneExplanation :=
    context.spectrumContext
      |>.source_derivation_and_applicable_route_realize_source_structural_goldstone_spectrum_explanation
        () (fun _ : Unit => True) trivial
          (context.spectrumContext
            |>.established_goldstone_spectrum_exposes_complete_route
              selectedSpectrum)
  have conversionExplanation :=
    selectedModeConversionDataCalculation
      |>.source_derivation_and_nonvacuous_mode_conversion_realize_source_mechanistic_explanation
        () (fun _ : Unit => True) trivial established.2.2.2
  refine
    ⟨by decide, by decide, by decide, by decide,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      established.2.2, goldstoneExplanation, conversionExplanation, ?_⟩
  intro composition
  exact
    context.source_sensitive_mode_conversion_exposes_handoff_derivation
      composition

end Countermodels

end BrokenSymmetryModeConversionContext

end PhysicsLogic.Framework
