import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.RandomDisplacementDiffusion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thermal-Drag Brownian Transport

Einstein 1905 and Smoluchowski 1906 independently connect stochastic
Brownian spreading to thermal agitation and hydrodynamic resistance.
Einstein uses osmotic equilibrium, Stokes mobility, and flux cancellation
before deriving point-source spread. Smoluchowski uses equipartition,
velocity relaxation, a random-flight replacement, and Stokes resistance to
derive spread before his later gas-kinetic diffusion coefficient. Both routes
calculate a transport-coefficient relation and an rms-spreading relation, but
they do not share an order between those calculations.

The neutral route extracts only that repeated inference. It composes with
`RandomDisplacementDiffusion`, but does not identify the two derivations,
their mobility and resistance conventions, or their numerical coefficients.
Separate source-valued countermodels retain the original osmotic, Stokes,
symmetric-step, Gaussian, collision-excess, persistent-flight, relaxation, and
approximation distinctions without adding them to the common inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uStep uCarrier uMedium uTime uRegime
  uDrag uCoefficient uSpread uTheory uWorld uDerivation

/--
The selected thermal-drag activity used by the mechanistic-explanation
projection. It retains the stochastic description, carrier and medium,
hydrodynamic drag datum, transport coefficient, and both regimes as separate
physical roles.
-/
structure ThermalDragMechanismActivity
    (Description : Type uDescription)
    (System : Type uSystem)
    (Carrier : Type uCarrier)
    (Medium : Type uMedium)
    (Drag : Type uDrag)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  description : Description
  system : System
  carrier : Carrier
  medium : Medium
  drag : Drag
  coefficient : Coefficient
  stochasticRegime : Regime
  dragRegime : Regime

/-!
The source-sensitive activity retains the same selected thermal-drag roles
together with one typed paper-local derivation and its proposition-valued
realization relation. It stores no proof that the mechanism or spread occurs.
-/
structure ThermalDragMechanismDerivationSourceActivity
    (Description : Type uDescription)
    (System : Type uSystem)
    (Carrier : Type uCarrier)
    (Medium : Type uMedium)
    (Drag : Type uDrag)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  thermalDragActivity :
    ThermalDragMechanismActivity
      Description System Carrier Medium Drag Coefficient Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The proof-free selected calculation retains the complete stochastic model,
the additional transport data, and every relation family used by the shared
route. The stochastic and hydrodynamic regimes remain distinct because the
benchmark papers connect different regimes.
-/
structure ThermalDragBrownianTransportModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Carrier : Type uCarrier)
    (Medium : Type uMedium)
    (Time : Type uTime)
    (Regime : Type uRegime)
    (Drag : Type uDrag)
    (Coefficient : Type uCoefficient)
    (Spread : Type uSpread) where
  stochasticModel :
    RandomDisplacementModel Description System StepModel Time Regime
  carrier : Carrier
  medium : Medium
  drag : Drag
  coefficient : Coefficient
  spread : Spread
  dragRegime : Regime
  thermalDriveControlledAt :
    Description → System → Carrier → Medium → Regime → Prop
  hydrodynamicDragCalculatedAt :
    Carrier → Medium → Drag → Regime → Prop
  coefficientRelatedToThermalDriveAndDragAt :
    Description → System → Carrier → Medium → Drag → Coefficient →
      Regime → Regime → Prop
  rmsSpreadRelatedToTransportAt :
    System → Coefficient → Time → Spread → Regime → Regime → Prop

namespace ThermalDragBrownianTransportModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {StepModel : Type uStep}
  {Carrier : Type uCarrier}
  {Medium : Type uMedium}
  {Time : Type uTime}
  {Regime : Type uRegime}
  {Drag : Type uDrag}
  {Coefficient : Type uCoefficient}
  {Spread : Type uSpread}

/--
The complete inhabited thermal-drag route, stated directly on the selected
stochastic model and all six additional transport values. Unlike the
implication-valued calculation contracts below, the diffusion controls,
drag-regime validity, thermal drive, drag law, coefficient relation, and
spreading relation all hold at one selected model.
-/
def NonvacuousThermalDragBrownianTransportAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  model.stochasticModel.NonvacuousRandomDisplacementDiffusionAt ∧
    model.stochasticModel.validAt
      model.stochasticModel.description model.dragRegime ∧
    model.thermalDriveControlledAt
      model.stochasticModel.description model.stochasticModel.system
        model.carrier model.medium model.dragRegime ∧
    model.hydrodynamicDragCalculatedAt
      model.carrier model.medium model.drag model.dragRegime ∧
    model.coefficientRelatedToThermalDriveAndDragAt
      model.stochasticModel.description model.stochasticModel.system
        model.carrier model.medium model.drag model.coefficient
          model.stochasticModel.regime model.dragRegime ∧
    model.rmsSpreadRelatedToTransportAt
      model.stochasticModel.system model.coefficient
        model.stochasticModel.time model.spread
          model.stochasticModel.regime model.dragRegime

/-- The exact thermal-drag activity retained by this model. -/
def selectedThermalDragMechanismActivity
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) :
    ThermalDragMechanismActivity
      Description System Carrier Medium Drag Coefficient Regime where
  description := model.stochasticModel.description
  system := model.stochasticModel.system
  carrier := model.carrier
  medium := model.medium
  drag := model.drag
  coefficient := model.coefficient
  stochasticRegime := model.stochasticModel.regime
  dragRegime := model.dragRegime

/-- The exact paper-local derivation selected for this thermal-drag mechanism. -/
def selectedThermalDragMechanismDerivationSourceActivity
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ThermalDragMechanismDerivationSourceActivity
      Description System Carrier Medium Drag Coefficient Regime Derivation where
  thermalDragActivity := model.selectedThermalDragMechanismActivity
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/--
Mechanistic-explanation semantics for thermal-drag Brownian spreading. The
carrier is the component, the selected thermal-drag tuple is its activity,
the suspension system is the organization, and the selected rms spread is the
phenomenon. The stochastic spread prediction remains distinct from the
thermal-drive, drag, and coefficient premises that realize the mechanism.
-/
def toMechanisticExplanationContext
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) :
    MechanisticExplanationContext
      Carrier
      (ThermalDragMechanismActivity
        Description System Carrier Medium Drag Coefficient Regime)
      System Spread Regime where
  componentIn := fun carrier organization regime =>
    carrier = model.carrier ∧
      organization = model.stochasticModel.system ∧
        regime = model.dragRegime ∧
          model.stochasticModel.validAt
              model.stochasticModel.description regime ∧
            model.thermalDriveControlledAt
              model.stochasticModel.description organization carrier
                model.medium regime
  activityOf := fun activity carrier regime =>
    activity = model.selectedThermalDragMechanismActivity ∧
      carrier = model.carrier ∧
        regime = model.dragRegime ∧
          model.hydrodynamicDragCalculatedAt
            carrier model.medium model.drag regime
  organizedAs := fun organization regime =>
    organization = model.stochasticModel.system ∧
      regime = model.dragRegime ∧
        model.coefficientRelatedToThermalDriveAndDragAt
          model.stochasticModel.description organization model.carrier
            model.medium model.drag model.coefficient
              model.stochasticModel.regime regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.stochasticModel.system ∧
      phenomenon = model.spread ∧
        regime = model.dragRegime ∧
          model.rmsSpreadRelatedToTransportAt
            organization model.coefficient model.stochasticModel.time
              phenomenon model.stochasticModel.regime regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.spread ∧
      regime = model.dragRegime ∧
        model.stochasticModel.rmsDisplacementSquareRoot
            model.stochasticModel.system model.stochasticModel.stepModel
              model.stochasticModel.time model.stochasticModel.regime ∧
          model.rmsSpreadRelatedToTransportAt
            model.stochasticModel.system model.coefficient
              model.stochasticModel.time phenomenon
                model.stochasticModel.regime regime

/--
The completed thermal-drag route realizes a mechanistic explanation of the
selected rms spreading relation.
-/
def DirectMechanisticThermalDragExplanationAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.spread model.dragRegime

/-!
Source-sensitive mechanistic semantics. The carrier, organization, produced
spread, and prediction are exactly those of the ordinary explanation, while
the activity additionally requires an independently realized paper-local
derivation. Identical drag and spread outputs therefore do not identify their
source mechanism.
-/
def toSourceSensitiveMechanisticExplanationContext
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MechanisticExplanationContext
      Carrier
      (ThermalDragMechanismDerivationSourceActivity
        Description System Carrier Medium Drag Coefficient Regime Derivation)
      System Spread Regime where
  componentIn := fun carrier organization regime =>
    carrier = model.carrier ∧
      organization = model.stochasticModel.system ∧
        regime = model.dragRegime ∧
          model.stochasticModel.validAt
              model.stochasticModel.description regime ∧
            model.thermalDriveControlledAt
              model.stochasticModel.description organization carrier
                model.medium regime
  activityOf := fun activity carrier regime =>
    activity =
        model.selectedThermalDragMechanismDerivationSourceActivity
          sourceDerivation derivationObtains ∧
      carrier = model.carrier ∧
        regime = model.dragRegime ∧
          derivationObtains sourceDerivation ∧
            model.hydrodynamicDragCalculatedAt
              carrier model.medium model.drag regime
  organizedAs := fun organization regime =>
    organization = model.stochasticModel.system ∧
      regime = model.dragRegime ∧
        model.coefficientRelatedToThermalDriveAndDragAt
          model.stochasticModel.description organization model.carrier
            model.medium model.drag model.coefficient
              model.stochasticModel.regime regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.stochasticModel.system ∧
      phenomenon = model.spread ∧
        regime = model.dragRegime ∧
          model.rmsSpreadRelatedToTransportAt
            organization model.coefficient model.stochasticModel.time
              phenomenon model.stochasticModel.regime regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.spread ∧
      regime = model.dragRegime ∧
        model.stochasticModel.rmsDisplacementSquareRoot
            model.stochasticModel.system model.stochasticModel.stepModel
              model.stochasticModel.time model.stochasticModel.regime ∧
          model.rmsSpreadRelatedToTransportAt
            model.stochasticModel.system model.coefficient
              model.stochasticModel.time phenomenon
                model.stochasticModel.regime regime

/-- A source-sensitive mechanistic explanation of the selected rms spread. -/
def DirectSourceMechanisticThermalDragExplanationAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      sourceDerivation derivationObtains).MechanisticallyExplains
    model.spread model.dragRegime

theorem nonvacuous_transport_realizes_mechanistic_explanation
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    (result : model.NonvacuousThermalDragBrownianTransportAt) :
    model.DirectMechanisticThermalDragExplanationAt := by
  rcases result with
    ⟨diffusion, dragValidity, thermalDrive, hydrodynamicDrag,
      coefficientRelation, spreadRelation⟩
  rcases diffusion with
    ⟨_stochasticValidity, _stepControl, _directionalControl,
      _dependenceControl, _meanSquare, rmsSquareRoot, _diffusiveTransport⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.carrier, model.selectedThermalDragMechanismActivity,
        model.stochasticModel.system, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, dragValidity, thermalDrive⟩
    · exact ⟨rfl, rfl, rfl, hydrodynamicDrag⟩
    · exact ⟨rfl, rfl, coefficientRelation⟩
    · exact ⟨rfl, rfl, rfl, spreadRelation⟩
  · exact ⟨rfl, rfl, rmsSquareRoot, spreadRelation⟩

/--
A realized source derivation and direct thermal-drag output yield the
source-sensitive mechanism without consuming an ordinary explanation.
-/
theorem source_derivation_and_nonvacuous_transport_realize_source_mechanistic_explanation
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (result : model.NonvacuousThermalDragBrownianTransportAt) :
    model.DirectSourceMechanisticThermalDragExplanationAt
      sourceDerivation derivationObtains := by
  rcases result with
    ⟨diffusion, dragValidity, thermalDrive, hydrodynamicDrag,
      coefficientRelation, spreadRelation⟩
  rcases diffusion with
    ⟨_stochasticValidity, _stepControl, _directionalControl,
      _dependenceControl, _meanSquare, rmsSquareRoot, _diffusiveTransport⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.carrier,
        model.selectedThermalDragMechanismDerivationSourceActivity
          sourceDerivation derivationObtains,
        model.stochasticModel.system, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, dragValidity, thermalDrive⟩
    · exact ⟨rfl, rfl, rfl, sourceRealized, hydrodynamicDrag⟩
    · exact ⟨rfl, rfl, coefficientRelation⟩
    · exact ⟨rfl, rfl, rfl, spreadRelation⟩
  · exact ⟨rfl, rfl, rmsSquareRoot, spreadRelation⟩

/-- A source-sensitive mechanism exposes its paper-local derivation. -/
theorem source_mechanistic_thermal_drag_explanation_exposes_derivation
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticThermalDragExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with
    ⟨⟨_component, _activity, _organization, _componentIn,
      activityOf, _organizedAs, _produces⟩, _prediction⟩
  exact activityOf.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
thermal-drag mechanism. The source-sensitive activity has the same carrier,
organization, drag calculation, production relation, and prediction as the
ordinary activity; only its independently realized derivation is discarded.
-/
theorem
    source_mechanistic_thermal_drag_explanation_entails_ordinary_explanation
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticThermalDragExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectMechanisticThermalDragExplanationAt := by
  rcases explanation with
    ⟨⟨component, _sourceActivity, organization, componentIn,
      activityOf, organizedAs, produces⟩, prediction⟩
  rcases activityOf with
    ⟨_sourceActivityEq, carrierEq, regimeEq, _sourceRealized,
      hydrodynamicDrag⟩
  exact
    ⟨⟨component, model.selectedThermalDragMechanismActivity, organization,
      componentIn, ⟨rfl, carrierEq, regimeEq, hydrodynamicDrag⟩,
      organizedAs, produces⟩, prediction⟩

end ThermalDragBrownianTransportModel

structure ThermalDragBrownianTransportTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Carrier : Type uCarrier)
    (Medium : Type uMedium)
    (Time : Type uTime)
    (Regime : Type uRegime)
    (Drag : Type uDrag)
    (Coefficient : Type uCoefficient)
    (Spread : Type uSpread) where
  theory : Theory
  calculation :
    ThermalDragBrownianTransportModel
      Description System StepModel Carrier Medium Time Regime
        Drag Coefficient Spread

structure ThermalDragBrownianTransportWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Carrier : Type uCarrier)
    (Medium : Type uMedium)
    (Time : Type uTime)
    (Regime : Type uRegime)
    (Drag : Type uDrag)
    (Coefficient : Type uCoefficient)
    (Spread : Type uSpread) where
  world : World
  calculation :
    ThermalDragBrownianTransportModel
      Description System StepModel Carrier Medium Time Regime
        Drag Coefficient Spread

inductive ThermalDragBrownianTransportClaim where
  | selectedThermalDragBrownianTransportSemantics
  | stochasticDiffusionEstablished
  | thermalDriveSetup
  | dragTransportCalculation
  | hydrodynamicDragCalculated
  | coefficientRelatedToThermalDriveAndDrag
  | spreadCalculation
  | rmsSpreadRelatedToTransport
  | establishedThermalDragTransport
deriving DecidableEq, Repr

structure ThermalDragBrownianTransportInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Carrier : Type uCarrier)
    (Medium : Type uMedium)
    (Time : Type uTime)
    (Regime : Type uRegime)
    (Drag : Type uDrag)
    (Coefficient : Type uCoefficient)
    (Spread : Type uSpread) where
  theoryUsesThermalDragModel :
    Theory →
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread →
      Prop
  thermalDragModelRepresentsWorld :
    ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread →
      World → Prop
  theoryClaim :
    Theory →
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread →
      ThermalDragBrownianTransportClaim → Prop
  physicalClaim :
    World →
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread →
      ThermalDragBrownianTransportClaim → Prop

/--
Shared semantics for obtaining a Brownian transport scale and spreading law
from a thermal setup and hydrodynamic drag calculation.
-/
structure ThermalDragBrownianTransportContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (StepModel : Type uStep)
    (Carrier : Type uCarrier)
    (Medium : Type uMedium)
    (Time : Type uTime)
    (Regime : Type uRegime)
    (Drag : Type uDrag)
    (Coefficient : Type uCoefficient)
    (Spread : Type uSpread) where
  diffusion :
    RandomDisplacementDiffusionContext
      Description System StepModel Time Regime
  selectedCarrier : Carrier
  selectedMedium : Medium
  selectedDrag : Drag
  selectedCoefficient : Coefficient
  selectedSpread : Spread
  selectedDragRegime : Regime
  thermalDriveControlledAt :
    Description → System → Carrier → Medium → Regime → Prop
  hydrodynamicDragCalculatedAt :
    Carrier → Medium → Drag → Regime → Prop
  coefficientRelatedToThermalDriveAndDragAt :
    Description → System → Carrier → Medium → Drag → Coefficient →
      Regime → Regime → Prop
  rmsSpreadRelatedToTransportAt :
    System → Coefficient → Time → Spread → Regime → Regime → Prop

namespace ThermalDragBrownianTransportContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {StepModel : Type uStep}
  {Carrier : Type uCarrier}
  {Medium : Type uMedium}
  {Time : Type uTime}
  {Regime : Type uRegime}
  {Drag : Type uDrag}
  {Coefficient : Type uCoefficient}
  {Spread : Type uSpread}
  (context :
    ThermalDragBrownianTransportContext
      Description System StepModel Carrier Medium Time Regime
        Drag Coefficient Spread)

def modelAt
    (description : Description) (system : System) (stepModel : StepModel)
    (carrier : Carrier) (medium : Medium) (time : Time)
    (stochasticRegime dragRegime : Regime)
    (drag : Drag) (coefficient : Coefficient) (spread : Spread) :
    ThermalDragBrownianTransportModel
      Description System StepModel Carrier Medium Time Regime
        Drag Coefficient Spread where
  stochasticModel :=
    context.diffusion.calculationModelAt
      description system stepModel time stochasticRegime
  carrier := carrier
  medium := medium
  drag := drag
  coefficient := coefficient
  spread := spread
  dragRegime := dragRegime
  thermalDriveControlledAt := context.thermalDriveControlledAt
  hydrodynamicDragCalculatedAt := context.hydrodynamicDragCalculatedAt
  coefficientRelatedToThermalDriveAndDragAt :=
    context.coefficientRelatedToThermalDriveAndDragAt
  rmsSpreadRelatedToTransportAt :=
    context.rmsSpreadRelatedToTransportAt

/--
The unique thermal-drag model composed from the nested diffusion context's
five selected values and the parent context's six selected transport values.
-/
def selectedModel :
    ThermalDragBrownianTransportModel
      Description System StepModel Carrier Medium Time Regime
        Drag Coefficient Spread :=
  context.modelAt
    context.diffusion.selectedDescription context.diffusion.selectedSystem
      context.diffusion.selectedStepModel context.selectedCarrier
        context.selectedMedium context.diffusion.selectedTime
          context.diffusion.selectedRegime context.selectedDragRegime
            context.selectedDrag context.selectedCoefficient
              context.selectedSpread

def SelectedThermalDragBrownianTransportSemanticsAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  model = context.selectedModel

/--
The joint input required when the shared endpoint is assembled. It retains an
already established stochastic-diffusion certificate and the selected thermal
drive in its drag regime, but does not claim that either paper derived those
ingredients in this order.
-/
def ThermalDragSetupAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.diffusion.EstablishedRandomDisplacementDiffusionAt
      model.stochasticModel ∧
    model.stochasticModel.validAt
        model.stochasticModel.description model.dragRegime ∧
      model.thermalDriveControlledAt
        model.stochasticModel.description model.stochasticModel.system
          model.carrier model.medium model.dragRegime

/--
The exact pre-output setup used for theory/model/world grounding. The nested
stochastic diffusion is an established input to this composed framework, but
neither child calculation nor any child output is assumed.
-/
def SelectedThermalDragSetupAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.SelectedThermalDragBrownianTransportSemanticsAt model ∧
    context.ThermalDragSetupAt model

/--
The paper-local thermal and hydrodynamic calculation. It must calculate the
drag law and relate the selected transport coefficient to the thermal drive
and drag. Merely having stochastic diffusion does not supply either result.
-/
def DragTransportCalculationAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.ThermalDragSetupAt model →
    model.hydrodynamicDragCalculatedAt
        model.carrier model.medium model.drag model.dragRegime ∧
      model.coefficientRelatedToThermalDriveAndDragAt
        model.stochasticModel.description model.stochasticModel.system
          model.carrier model.medium model.drag model.coefficient
            model.stochasticModel.regime model.dragRegime

/--
The separate paper-local rms-spreading calculation. It is a sibling of the
drag/coefficient calculation after the thermal setup, not its shared-layer
consequence: Einstein obtains the coefficient relation first, whereas
Smoluchowski obtains the large-particle spread first.
-/
def SpreadCalculationAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.ThermalDragSetupAt model →
    model.rmsSpreadRelatedToTransportAt
      model.stochasticModel.system model.coefficient
        model.stochasticModel.time model.spread
          model.stochasticModel.regime model.dragRegime

def TechnicalRouteApplicableAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.ThermalDragSetupAt model ∧
    context.DragTransportCalculationAt model ∧
      context.SpreadCalculationAt model

def ThermalDragBrownianTransportRouteApplicableAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.SelectedThermalDragBrownianTransportSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

def EstablishedThermalDragBrownianTransportAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.SelectedThermalDragBrownianTransportSemanticsAt model ∧
    model.NonvacuousThermalDragBrownianTransportAt

theorem established_transport_iff_selected_nonvacuous_semantics
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread} :
    context.EstablishedThermalDragBrownianTransportAt model ↔
      context.SelectedThermalDragBrownianTransportSemanticsAt model ∧
        model.NonvacuousThermalDragBrownianTransportAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (calculation :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) :
  ThermalDragBrownianTransportClaim → Prop
  | .selectedThermalDragBrownianTransportSemantics =>
      context.SelectedThermalDragBrownianTransportSemanticsAt calculation
  | .stochasticDiffusionEstablished =>
      context.diffusion.EstablishedRandomDisplacementDiffusionAt
        calculation.stochasticModel
  | .thermalDriveSetup =>
      context.ThermalDragSetupAt calculation
  | .dragTransportCalculation =>
      context.DragTransportCalculationAt calculation
  | .hydrodynamicDragCalculated =>
      calculation.hydrodynamicDragCalculatedAt
        calculation.carrier calculation.medium
          calculation.drag calculation.dragRegime
  | .coefficientRelatedToThermalDriveAndDrag =>
      calculation.coefficientRelatedToThermalDriveAndDragAt
        calculation.stochasticModel.description
          calculation.stochasticModel.system calculation.carrier
          calculation.medium calculation.drag calculation.coefficient
          calculation.stochasticModel.regime calculation.dragRegime
  | .spreadCalculation =>
      context.SpreadCalculationAt calculation
  | .rmsSpreadRelatedToTransport =>
      calculation.rmsSpreadRelatedToTransportAt
        calculation.stochasticModel.system calculation.coefficient
          calculation.stochasticModel.time calculation.spread
          calculation.stochasticModel.regime calculation.dragRegime
  | .establishedThermalDragTransport =>
      context.EstablishedThermalDragBrownianTransportAt calculation

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread) :
    TheoryModelContext
      (ThermalDragBrownianTransportWorld
        World Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
      (ThermalDragBrownianTransportTheory
        Theory Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
      (ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
      ThermalDragBrownianTransportClaim
      Unit where
  modelOf calculation theoryUse :=
    theoryUse.calculation = calculation ∧
      context.SelectedThermalDragSetupAt calculation ∧
        interpretation.theoryUsesThermalDragModel
          theoryUse.theory calculation
  represents calculation representedWorld _ :=
    representedWorld.calculation = calculation ∧
      context.SelectedThermalDragSetupAt calculation ∧
        interpretation.thermalDragModelRepresentsWorld
          calculation representedWorld.world
  modelEntails calculation claim _ :=
    context.SharedClaimHoldsAt calculation claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesThermalDragModel
        theoryUse.theory theoryUse.calculation ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.calculation claim
  trueIn representedWorld claim _ :=
    interpretation.thermalDragModelRepresentsWorld
        representedWorld.calculation representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.calculation claim

def transportTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (calculation :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) :
    ThermalDragBrownianTransportTheory
      Theory Description System StepModel Carrier Medium Time Regime
        Drag Coefficient Spread :=
  ⟨theory, calculation⟩

def transportWorldAt
    {World : Type uWorld}
    (world : World)
    (calculation :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) :
    ThermalDragBrownianTransportWorld
      World Description System StepModel Carrier Medium Time Regime
        Drag Coefficient Spread :=
  ⟨world, calculation⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread)
    (theory : Theory) (world : World)
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  let theoryUse := transportTheoryAt theory model
  let representedWorld := transportWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedThermalDragBrownianTransportAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread)
    (theory : Theory) (world : World)
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.EstablishedThermalDragBrownianTransportAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_route_applicable
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (selected :
      context.SelectedThermalDragBrownianTransportSemanticsAt model)
    (setup :
      context.ThermalDragSetupAt model)
    (transportCalculation :
      context.DragTransportCalculationAt model)
    (spreadCalculation :
      context.SpreadCalculationAt model) :
    context.ThermalDragBrownianTransportRouteApplicableAt model :=
  ⟨selected, setup, transportCalculation, spreadCalculation⟩

/-- Execute the complete route directly into its inhabited physical output. -/
theorem applicable_route_exhibits_nonvacuous_thermal_drag_brownian_transport
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (applicable :
      context.ThermalDragBrownianTransportRouteApplicableAt model) :
    model.NonvacuousThermalDragBrownianTransportAt := by
  rcases applicable with
    ⟨_selected, setup, transportCalculation, spreadCalculation⟩
  rcases transportCalculation setup with ⟨dragResult, coefficientResult⟩
  have spreadResult := spreadCalculation setup
  have diffusionNonvacuous :=
    context.diffusion
      |>.established_diffusion_exhibits_nonvacuous_random_displacement_route
        setup.1
  exact
    ⟨diffusionNonvacuous, setup.2.1, setup.2.2,
      dragResult, coefficientResult, spreadResult⟩

/--
A realized paper-local derivation and complete technical route establish the
source-sensitive mechanism without consuming an established transport result
or ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_mechanistic_thermal_drag_explanation
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.ThermalDragBrownianTransportRouteApplicableAt model) :
    model.DirectSourceMechanisticThermalDragExplanationAt
      sourceDerivation derivationObtains :=
  model.source_derivation_and_nonvacuous_transport_realize_source_mechanistic_explanation
    sourceDerivation derivationObtains sourceRealized
      (context
        |>.applicable_route_exhibits_nonvacuous_thermal_drag_brownian_transport
          applicable)

theorem applicable_route_establishes_thermal_drag_brownian_transport
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (applicable :
      context.ThermalDragBrownianTransportRouteApplicableAt model) :
    context.EstablishedThermalDragBrownianTransportAt model := by
  rcases applicable with
    ⟨selected, setup, transportCalculation, spreadCalculation⟩
  rcases transportCalculation setup with ⟨dragResult, coefficientResult⟩
  have spreadResult :=
    spreadCalculation setup
  have diffusionNonvacuous :=
    context.diffusion
      |>.established_diffusion_exhibits_nonvacuous_random_displacement_route
        setup.1
  exact
    ⟨selected, diffusionNonvacuous, setup.2.1, setup.2.2,
      dragResult, coefficientResult, spreadResult⟩

/-- Exact child selection also selects the nested stochastic model. -/
theorem selected_thermal_drag_semantics_exposes_selected_diffusion_semantics
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (selected :
      context.SelectedThermalDragBrownianTransportSemanticsAt model) :
    context.diffusion.SelectedRandomDisplacementSemanticsAt
      model.stochasticModel := by
  subst model
  rfl

/--
An established shared transport result exposes one inhabited route with the
complete stochastic setup and all thermal-drag outputs holding directly at
the selected model. This does not identify Einstein's equilibrium derivation
with Smoluchowski's relaxation derivation; it records only their repeated
semantic output.
-/
theorem established_transport_exhibits_nonvacuous_thermal_drag_brownian_transport
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    model.NonvacuousThermalDragBrownianTransportAt :=
  established.2

theorem established_transport_realizes_mechanistic_explanation
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    model.DirectMechanisticThermalDragExplanationAt :=
  model.nonvacuous_transport_realizes_mechanistic_explanation established.2

theorem established_transport_exposes_complete_route
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    context.ThermalDragBrownianTransportRouteApplicableAt model := by
  have selectedDiffusion :=
    context.selected_thermal_drag_semantics_exposes_selected_diffusion_semantics
      established.1
  have diffusionEstablished :
      context.diffusion.EstablishedRandomDisplacementDiffusionAt
        model.stochasticModel :=
    ⟨selectedDiffusion, established.2.1⟩
  have setup : context.ThermalDragSetupAt model :=
    ⟨diffusionEstablished, established.2.2.1,
      established.2.2.2.1⟩
  exact
    ⟨established.1, setup,
      (fun _setup =>
        ⟨established.2.2.2.2.1,
          established.2.2.2.2.2.1⟩),
      (fun _setup => established.2.2.2.2.2.2)⟩

theorem established_transport_exposes_selected_semantics
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    context.SelectedThermalDragBrownianTransportSemanticsAt model :=
  established.1

theorem established_transport_exposes_selected_setup
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    context.SelectedThermalDragSetupAt model := by
  have route := context.established_transport_exposes_complete_route established
  exact ⟨route.1, route.2.1⟩

theorem established_transport_exposes_stochastic_diffusion
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    context.diffusion.EstablishedRandomDisplacementDiffusionAt
      model.stochasticModel := by
  have selectedDiffusion :=
    context.selected_thermal_drag_semantics_exposes_selected_diffusion_semantics
      established.1
  exact ⟨selectedDiffusion, established.2.1⟩

theorem established_transport_exposes_drag_coefficient_and_spread
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    model.hydrodynamicDragCalculatedAt
        model.carrier model.medium model.drag model.dragRegime ∧
      model.coefficientRelatedToThermalDriveAndDragAt
          model.stochasticModel.description model.stochasticModel.system
            model.carrier model.medium model.drag model.coefficient
              model.stochasticModel.regime model.dragRegime ∧
        model.rmsSpreadRelatedToTransportAt
          model.stochasticModel.system model.coefficient
            model.stochasticModel.time model.spread
              model.stochasticModel.regime model.dragRegime :=
  ⟨established.2.2.2.2.1,
    established.2.2.2.2.2.1,
    established.2.2.2.2.2.2⟩

theorem established_transport_realizes_every_shared_claim
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model) :
    ∀ claim,
      context.SharedClaimHoldsAt model claim := by
  intro claim
  have route := context.established_transport_exposes_complete_route established
  cases claim with
  | selectedThermalDragBrownianTransportSemantics => exact established.1
  | stochasticDiffusionEstablished =>
      exact context.established_transport_exposes_stochastic_diffusion established
  | thermalDriveSetup => exact route.2.1
  | dragTransportCalculation => exact route.2.2.1
  | hydrodynamicDragCalculated => exact established.2.2.2.2.1
  | coefficientRelatedToThermalDriveAndDrag =>
      exact established.2.2.2.2.2.1
  | spreadCalculation => exact route.2.2.2
  | rmsSpreadRelatedToTransport => exact established.2.2.2.2.2.2
  | establishedThermalDragTransport => exact established

/--
Ground an exactly selected, inhabited thermal-drag setup through explicit
paper-local theory and world bridges. The nested established stochastic
diffusion is a composed setup input. No child drag/coefficient calculation,
child spread calculation, technical route, or established child result is
assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread)
    {theory : Theory} {world : World}
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (selectedSetup : context.SelectedThermalDragSetupAt model)
    (theoryUse :
      interpretation.theoryUsesThermalDragModel theory model)
    (worldRepresentation :
      interpretation.thermalDragModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (transportTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (transportWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact
        ⟨theoryUse,
          theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨worldRepresentation,
          physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread}
    {theory : Theory} {world : World}
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedThermalDragSetupAt model :=
  grounding.1.1.2.1

theorem established_transport_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread)
    {theory : Theory} {world : World}
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (established :
      context.EstablishedThermalDragBrownianTransportAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedThermalDragBrownianTransportAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_transport_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread}
    {theory : Theory} {world : World}
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (grounded :
      context.TheoryModelGroundedThermalDragBrownianTransportAt
        interpretation theory world model) :
    context.ThermalDragBrownianTransportRouteApplicableAt model :=
  context.established_transport_exposes_complete_route grounded.1

theorem grounded_transport_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread}
    {theory : Theory} {world : World}
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (grounded :
      context.TheoryModelGroundedThermalDragBrownianTransportAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_transport_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThermalDragBrownianTransportInterpretation
        Theory World Description System StepModel Carrier Medium Time
          Regime Drag Coefficient Spread)
    {theory : Theory} {world : World}
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (grounded :
      context.TheoryModelGroundedThermalDragBrownianTransportAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (transportTheoryAt theory model)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (transportWorldAt world model)
          claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_transport_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (transportTheoryAt theory model) claim ()
          modelClaim grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (transportWorldAt world model) claim ()
          modelClaim grounded.2.2⟩

namespace Countermodels

def completeDiffusion :
    RandomDisplacementDiffusionContext Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedStepModel := ()
  selectedTime := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  coarseStepDescriptionControlled := fun _ _ _ _ _ => True
  directionalBiasControlled := fun _ _ _ => True
  interStepDependenceControlled := fun _ _ _ _ => True
  meanSquareDisplacementLinear := fun _ _ _ _ => True
  rmsDisplacementSquareRoot := fun _ _ _ _ => True
  diffusiveTransport := fun _ _ _ => True

def completeDiffusionModel :=
  completeDiffusion.selectedModel

theorem complete_diffusion_is_established :
    completeDiffusion.EstablishedRandomDisplacementDiffusionAt
      completeDiffusionModel := by
  apply completeDiffusion.applicable_route_establishes_random_displacement_diffusion
  apply
    completeDiffusion
      |>.setup_spread_and_transport_calculations_make_route_applicable
  · exact
      ⟨rfl,
        trivial, trivial, trivial, trivial⟩
  · intro setup
    exact ⟨trivial, trivial⟩
  · intro setup
    trivial

def completeContext :
    ThermalDragBrownianTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  diffusion := completeDiffusion
  selectedCarrier := ()
  selectedMedium := ()
  selectedDrag := ()
  selectedCoefficient := ()
  selectedSpread := ()
  selectedDragRegime := ()
  thermalDriveControlledAt := fun _ _ _ _ _ => True
  hydrodynamicDragCalculatedAt := fun _ _ _ _ => True
  coefficientRelatedToThermalDriveAndDragAt :=
    fun _ _ _ _ _ _ _ _ => True
  rmsSpreadRelatedToTransportAt := fun _ _ _ _ _ _ => True

def completeModel :
    ThermalDragBrownianTransportModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  completeContext.selectedModel

def completeThermalDragRoute :
    completeContext.ThermalDragBrownianTransportRouteApplicableAt
      completeModel := by
  apply completeContext.setup_and_calculations_make_route_applicable
  · rfl
  · exact ⟨complete_diffusion_is_established, trivial, trivial⟩
  · intro _setup
    exact ⟨trivial, trivial⟩
  · intro _setup
    trivial

def completeThermalDragEstablished :
    completeContext.EstablishedThermalDragBrownianTransportAt
      completeModel :=
  completeContext.applicable_route_establishes_thermal_drag_brownian_transport
    completeThermalDragRoute

inductive BrownianDescription where
  | thermalSuspension
  | controlSuspension
  | excluded

inductive BrownianSystem where
  | suspendedParticle
  | controlSystem

inductive BrownianStep where
  | randomFlight
  | controlFlight

inductive BrownianCarrier where
  | colloid
  | controlCarrier

inductive BrownianMedium where
  | solvent
  | controlMedium

inductive BrownianTime where
  | lateTime
  | controlTime

inductive BrownianRegime where
  | stochastic
  | hydrodynamic
  | control

inductive BrownianDrag where
  | stokes
  | controlDrag

inductive BrownianCoefficient where
  | thermalEinstein
  | controlCoefficient

inductive BrownianSpread where
  | rootTime
  | controlSpread

def physicalBrownianDiffusion :
    RandomDisplacementDiffusionContext
      BrownianDescription BrownianSystem BrownianStep BrownianTime
        BrownianRegime where
  selectedDescription := .thermalSuspension
  selectedSystem := .suspendedParticle
  selectedStepModel := .randomFlight
  selectedTime := .lateTime
  selectedRegime := .stochastic
  validity.validAt
    | .thermalSuspension, .stochastic => True
    | .thermalSuspension, .hydrodynamic => True
    | .controlSuspension, .control => True
    | _, _ => False
  coarseStepDescriptionControlled
    | .thermalSuspension, .suspendedParticle, .randomFlight, .lateTime,
        .stochastic => True
    | .controlSuspension, .controlSystem, .controlFlight, .controlTime,
        .control => True
    | _, _, _, _, _ => False
  directionalBiasControlled
    | .suspendedParticle, .randomFlight, .stochastic => True
    | .controlSystem, .controlFlight, .control => True
    | _, _, _ => False
  interStepDependenceControlled
    | .suspendedParticle, .randomFlight, .lateTime, .stochastic => True
    | .controlSystem, .controlFlight, .controlTime, .control => True
    | _, _, _, _ => False
  meanSquareDisplacementLinear
    | .suspendedParticle, .randomFlight, .lateTime, .stochastic => True
    | .controlSystem, .controlFlight, .controlTime, .control => True
    | _, _, _, _ => False
  rmsDisplacementSquareRoot
    | .suspendedParticle, .randomFlight, .lateTime, .stochastic => True
    | .controlSystem, .controlFlight, .controlTime, .control => True
    | _, _, _, _ => False
  diffusiveTransport
    | .thermalSuspension, .suspendedParticle, .stochastic => True
    | .controlSuspension, .controlSystem, .control => True
    | _, _, _ => False

def physicalBrownianContext :
    ThermalDragBrownianTransportContext
      BrownianDescription BrownianSystem BrownianStep BrownianCarrier
        BrownianMedium BrownianTime BrownianRegime BrownianDrag
          BrownianCoefficient BrownianSpread where
  diffusion := physicalBrownianDiffusion
  selectedCarrier := .colloid
  selectedMedium := .solvent
  selectedDrag := .stokes
  selectedCoefficient := .thermalEinstein
  selectedSpread := .rootTime
  selectedDragRegime := .hydrodynamic
  thermalDriveControlledAt
    | .thermalSuspension, .suspendedParticle, .colloid, .solvent,
        .hydrodynamic => True
    | .controlSuspension, .controlSystem, .controlCarrier, .controlMedium,
        .control => True
    | _, _, _, _, _ => False
  hydrodynamicDragCalculatedAt
    | .colloid, .solvent, .stokes, .hydrodynamic => True
    | .controlCarrier, .controlMedium, .controlDrag, .control => True
    | _, _, _, _ => False
  coefficientRelatedToThermalDriveAndDragAt
    | .thermalSuspension, .suspendedParticle, .colloid, .solvent, .stokes,
        .thermalEinstein, .stochastic, .hydrodynamic => True
    | .controlSuspension, .controlSystem, .controlCarrier, .controlMedium,
        .controlDrag, .controlCoefficient, .control, .control => True
    | _, _, _, _, _, _, _, _ => False
  rmsSpreadRelatedToTransportAt
    | .suspendedParticle, .thermalEinstein, .lateTime, .rootTime,
        .stochastic, .hydrodynamic => True
    | .controlSystem, .controlCoefficient, .controlTime, .controlSpread,
        .control, .control => True
    | _, _, _, _, _, _ => False

def physicalBrownianModel := physicalBrownianContext.selectedModel

def physicalBrownianWithoutThermalDrive :=
  { physicalBrownianContext with
      thermalDriveControlledAt :=
        fun
          | .controlSuspension, .controlSystem, .controlCarrier,
              .controlMedium, .control => True
          | _, _, _, _, _ => False }

def physicalBrownianWithoutThermalDriveModel :=
  physicalBrownianWithoutThermalDrive.selectedModel

def physicalBrownianWithoutHydrodynamicDrag :=
  { physicalBrownianContext with
      hydrodynamicDragCalculatedAt :=
        fun
          | .controlCarrier, .controlMedium, .controlDrag, .control => True
          | _, _, _, _ => False }

def physicalBrownianWithoutHydrodynamicDragModel :=
  physicalBrownianWithoutHydrodynamicDrag.selectedModel

def controlBrownianDiffusion :
    RandomDisplacementDiffusionContext
      BrownianDescription BrownianSystem BrownianStep BrownianTime
        BrownianRegime :=
  { physicalBrownianDiffusion with
      selectedDescription := .controlSuspension
      selectedSystem := .controlSystem
      selectedStepModel := .controlFlight
      selectedTime := .controlTime
      selectedRegime := .control }

def controlBrownianContext :
    ThermalDragBrownianTransportContext
      BrownianDescription BrownianSystem BrownianStep BrownianCarrier
        BrownianMedium BrownianTime BrownianRegime BrownianDrag
          BrownianCoefficient BrownianSpread :=
  { physicalBrownianContext with
      diffusion := controlBrownianDiffusion
      selectedCarrier := .controlCarrier
      selectedMedium := .controlMedium
      selectedDrag := .controlDrag
      selectedCoefficient := .controlCoefficient
      selectedSpread := .controlSpread
      selectedDragRegime := .control }

def controlBrownianModel := controlBrownianContext.selectedModel

theorem brownian_transport_distinguishes_diffusion_drag_regimes_media_and_controls :
    physicalBrownianModel.stochasticModel.regime ≠
        physicalBrownianModel.dragRegime ∧
      physicalBrownianModel.carrier = .colloid ∧
        physicalBrownianModel.medium = .solvent ∧
          physicalBrownianModel.drag = .stokes ∧
            physicalBrownianModel.coefficient = .thermalEinstein ∧
              physicalBrownianModel.stochasticModel.system ≠
                  controlBrownianModel.stochasticModel.system ∧
                physicalBrownianWithoutThermalDriveModel.stochasticModel.NonvacuousRandomDisplacementDiffusionAt ∧
                  ¬physicalBrownianWithoutThermalDrive.ThermalDragSetupAt
                      physicalBrownianWithoutThermalDriveModel ∧
                    physicalBrownianWithoutHydrodynamicDrag.ThermalDragSetupAt
                        physicalBrownianWithoutHydrodynamicDragModel ∧
                      ¬physicalBrownianWithoutHydrodynamicDragModel.hydrodynamicDragCalculatedAt
                            .colloid .solvent .stokes .hydrodynamic ∧
                        physicalBrownianContext.EstablishedThermalDragBrownianTransportAt
                              physicalBrownianModel ∧
                          controlBrownianContext.EstablishedThermalDragBrownianTransportAt
                                controlBrownianModel := by
  simp [physicalBrownianModel, physicalBrownianContext,
    physicalBrownianDiffusion, physicalBrownianWithoutThermalDrive,
    physicalBrownianWithoutThermalDriveModel,
    physicalBrownianWithoutHydrodynamicDrag,
    physicalBrownianWithoutHydrodynamicDragModel,
    controlBrownianModel, controlBrownianContext, controlBrownianDiffusion,
    ThermalDragBrownianTransportContext.ThermalDragSetupAt,
    ThermalDragBrownianTransportContext.EstablishedThermalDragBrownianTransportAt,
    ThermalDragBrownianTransportContext.SelectedThermalDragBrownianTransportSemanticsAt,
    ThermalDragBrownianTransportModel.NonvacuousThermalDragBrownianTransportAt,
    RandomDisplacementDiffusionContext.EstablishedRandomDisplacementDiffusionAt,
    RandomDisplacementDiffusionContext.SelectedRandomDisplacementSemanticsAt,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    RandomDisplacementDiffusionContext.selectedModel,
    RandomDisplacementDiffusionContext.calculationModelAt,
    ThermalDragBrownianTransportContext.selectedModel,
    ThermalDragBrownianTransportContext.modelAt]

/-!
A completed selected route and ordinary mechanistic explanation do not
determine whether Einstein's osmotic/Stokes balance, Smoluchowski's
relaxation/random-flight construction, or another paper-local derivation
produced the same thermal-drag spread.
-/
theorem
    completed_thermal_drag_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    completeContext.EstablishedThermalDragBrownianTransportAt completeModel ∧
      completeContext.ThermalDragBrownianTransportRouteApplicableAt
          completeModel ∧
        completeModel.DirectMechanisticThermalDragExplanationAt ∧
          ¬completeModel.DirectSourceMechanisticThermalDragExplanationAt
            () (fun _ : Unit => False) := by
  have ordinary :=
    completeModel.nonvacuous_transport_realizes_mechanistic_explanation
      (completeContext
        |>.applicable_route_exhibits_nonvacuous_thermal_drag_brownian_transport
          completeThermalDragRoute)
  refine
    ⟨completeThermalDragEstablished, completeThermalDragRoute, ordinary, ?_⟩
  intro sourced
  exact
    completeModel.source_mechanistic_thermal_drag_explanation_exposes_derivation
      sourced

def noThermalDriveContext :
    ThermalDragBrownianTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      thermalDriveControlledAt := fun _ _ _ _ _ => False }

def noThermalDriveModel :
    ThermalDragBrownianTransportModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  noThermalDriveContext.selectedModel

theorem stochastic_diffusion_does_not_supply_a_thermal_drive_setup :
    completeDiffusion.EstablishedRandomDisplacementDiffusionAt
        completeDiffusionModel ∧
      ¬noThermalDriveContext.ThermalDragSetupAt noThermalDriveModel := by
  exact
    ⟨complete_diffusion_is_established,
      fun setup => setup.2.2⟩

/--
The stochastic square-root spread and selected rms relation can hold while
the thermal drive is absent. Predictive spreading therefore does not by
itself realize the shared thermal-drag mechanism.
-/
theorem stochastic_spread_prediction_without_thermal_drive_does_not_realize_mechanistic_explanation :
    (noThermalDriveModel.toMechanisticExplanationContext
      |>.predictsPhenomenon () ()) ∧
      ¬noThermalDriveModel.DirectMechanisticThermalDragExplanationAt := by
  constructor
  · exact ⟨rfl, rfl, trivial, trivial⟩
  · intro explanation
    obtain
      ⟨⟨_component, _activity, _organization, componentIn,
          _activityOf, _organizedAs, _produces⟩, _prediction⟩ := explanation
    exact componentIn.2.2.2.2

def noDragContext :
    ThermalDragBrownianTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      hydrodynamicDragCalculatedAt := fun _ _ _ _ => False }

def noDragModel :
    ThermalDragBrownianTransportModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  noDragContext.selectedModel

theorem thermal_setup_does_not_calculate_hydrodynamic_drag :
    noDragContext.ThermalDragSetupAt noDragModel ∧
      ¬noDragContext.DragTransportCalculationAt noDragModel := by
  constructor
  · exact ⟨complete_diffusion_is_established, trivial, trivial⟩
  · intro calculation
    exact
      (calculation
        ⟨complete_diffusion_is_established, trivial, trivial⟩).1

def noCoefficientContext :
    ThermalDragBrownianTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      coefficientRelatedToThermalDriveAndDragAt :=
        fun _ _ _ _ _ _ _ _ => False }

def noCoefficientModel :
    ThermalDragBrownianTransportModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  noCoefficientContext.selectedModel

theorem calculated_drag_does_not_supply_the_transport_relation :
    noCoefficientModel.hydrodynamicDragCalculatedAt () () () () ∧
      ¬noCoefficientContext.DragTransportCalculationAt
        noCoefficientModel := by
  constructor
  · trivial
  · intro calculation
    have setup :
        noCoefficientContext.ThermalDragSetupAt noCoefficientModel := by
      exact ⟨complete_diffusion_is_established, trivial, trivial⟩
    exact (calculation setup).2

def noSpreadContext :
    ThermalDragBrownianTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completeContext with
      rmsSpreadRelatedToTransportAt := fun _ _ _ _ _ _ => False }

def noSpreadModel :
    ThermalDragBrownianTransportModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  noSpreadContext.selectedModel

theorem a_drag_controlled_coefficient_does_not_supply_the_spread_relation :
    noSpreadModel.coefficientRelatedToThermalDriveAndDragAt
        () () () () () () () () ∧
      ¬noSpreadContext.SpreadCalculationAt
        noSpreadModel := by
  constructor
  · trivial
  · intro calculation
    have setup :
        noSpreadContext.ThermalDragSetupAt noSpreadModel := by
      exact ⟨complete_diffusion_is_established, trivial, trivial⟩
    exact calculation setup

theorem a_spread_relation_does_not_supply_the_drag_transport_calculation :
    noCoefficientContext.SpreadCalculationAt noCoefficientModel ∧
      ¬noCoefficientContext.DragTransportCalculationAt
        noCoefficientModel := by
  constructor
  · intro _setup
    trivial
  · intro calculation
    have setup :
        noCoefficientContext.ThermalDragSetupAt noCoefficientModel := by
      exact ⟨complete_diffusion_is_established, trivial, trivial⟩
    exact (calculation setup).2

def vacuousCalculationsWithoutDiffusion :
    ThermalDragBrownianTransportContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  diffusion :=
    { completeDiffusion with
        validity := { validAt := fun _ _ => False } }
  selectedCarrier := ()
  selectedMedium := ()
  selectedDrag := ()
  selectedCoefficient := ()
  selectedSpread := ()
  selectedDragRegime := ()
  thermalDriveControlledAt := fun _ _ _ _ _ => True
  hydrodynamicDragCalculatedAt := fun _ _ _ _ => True
  coefficientRelatedToThermalDriveAndDragAt :=
    fun _ _ _ _ _ _ _ _ => True
  rmsSpreadRelatedToTransportAt := fun _ _ _ _ _ _ => True

def vacuousCalculationsWithoutDiffusionModel :
    ThermalDragBrownianTransportModel
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  vacuousCalculationsWithoutDiffusion.selectedModel

theorem implication_valued_calculations_without_diffusion_are_not_applicable :
    vacuousCalculationsWithoutDiffusion.DragTransportCalculationAt
        vacuousCalculationsWithoutDiffusionModel ∧
      vacuousCalculationsWithoutDiffusion.SpreadCalculationAt
        vacuousCalculationsWithoutDiffusionModel ∧
      ¬(vacuousCalculationsWithoutDiffusion
        |>.ThermalDragBrownianTransportRouteApplicableAt
          vacuousCalculationsWithoutDiffusionModel) := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1.2.1
  · intro setup
    exact False.elim setup.1.2.1
  · intro applicable
    exact applicable.2.1.1.2.1

theorem implication_valued_calculations_without_diffusion_do_not_exhibit_nonvacuous_transport :
    vacuousCalculationsWithoutDiffusion.DragTransportCalculationAt
        vacuousCalculationsWithoutDiffusionModel ∧
      vacuousCalculationsWithoutDiffusion.SpreadCalculationAt
        vacuousCalculationsWithoutDiffusionModel ∧
      ¬(vacuousCalculationsWithoutDiffusionModel
        |>.NonvacuousThermalDragBrownianTransportAt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1.2.1
  · intro setup
    exact False.elim setup.1.2.1
  · intro nonvacuous
    exact nonvacuous.1.1

def rejectedInterpretation :
    ThermalDragBrownianTransportInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesThermalDragModel := fun _ _ => False
  thermalDragModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_transport_does_not_supply_theory_model_grounding :
    completeContext.EstablishedThermalDragBrownianTransportAt
        completeModel ∧
      ¬completeContext.TheoryModelGroundingAt
        rejectedInterpretation () () completeModel := by
  constructor
  · apply
      completeContext
        |>.applicable_route_establishes_thermal_drag_brownian_transport
    exact
      ⟨rfl,
        ⟨⟨complete_diffusion_is_established, trivial, trivial⟩,
        (fun setup => ⟨trivial, trivial⟩),
        (fun setup => trivial)⟩⟩
  · intro grounding
    exact grounding.1.1.2.2

def claimsTrueWithoutRoute :
    ThermalDragBrownianTransportInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesThermalDragModel := fun _ _ => True
  thermalDragModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedSetupWithoutDrag :
    noDragContext.SelectedThermalDragSetupAt noDragModel :=
  ⟨rfl, thermal_setup_does_not_calculate_hydrodynamic_drag.1⟩

def selectedSetupGroundingWithoutTechnicalRoute :
    noDragContext.TheoryModelGroundingAt
      claimsTrueWithoutRoute () () noDragModel := by
  apply
    noDragContext
      |>.theory_model_inputs_establish_grounding
        claimsTrueWithoutRoute
  · exact selectedSetupWithoutDrag
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_thermal_drag_route :
    noDragContext.TheoryModelGroundingAt
        claimsTrueWithoutRoute () () noDragModel ∧
      ¬noDragContext.ThermalDragBrownianTransportRouteApplicableAt
        noDragModel := by
  refine ⟨selectedSetupGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact
    thermal_setup_does_not_calculate_hydrodynamic_drag.2
      route.2.2.1

theorem exact_selection_without_thermal_drag_setup_cannot_ground_model :
    noThermalDriveContext.SelectedThermalDragBrownianTransportSemanticsAt
        noThermalDriveModel ∧
      ¬noThermalDriveContext.TheoryModelGroundingAt
        claimsTrueWithoutRoute () () noThermalDriveModel := by
  constructor
  · rfl
  · intro grounding
    have selectedSetup :=
      noThermalDriveContext
        |>.theory_model_grounding_exposes_selected_setup grounding
    exact selectedSetup.2.2.2

theorem inhabited_thermal_drag_setup_can_be_grounded_without_child_outputs :
    noDragContext.SelectedThermalDragSetupAt noDragModel ∧
      noDragContext.TheoryModelGroundingAt
          claimsTrueWithoutRoute () () noDragModel ∧
        ¬noDragContext.ThermalDragBrownianTransportRouteApplicableAt
          noDragModel :=
  ⟨selectedSetupWithoutDrag,
    theory_model_grounding_does_not_supply_thermal_drag_route⟩

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      claimsTrueWithoutRoute.theoryClaim ()
        noDragModel
        claim) ∧
    (∀ claim,
      claimsTrueWithoutRoute.physicalClaim ()
        noDragModel
        claim) ∧
    ¬noDragContext.ThermalDragBrownianTransportRouteApplicableAt
      noDragModel := by
  exact
    ⟨fun _ => trivial, fun _ => trivial,
      theory_model_grounding_does_not_supply_thermal_drag_route.2⟩

end Countermodels

namespace ModelSensitivity

def diffusionContext :
    RandomDisplacementDiffusionContext Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedStepModel := false
  selectedTime := false
  selectedRegime := false
  validity := { validAt := fun description regime =>
    description = false ∧ regime = false }
  coarseStepDescriptionControlled :=
    fun description system step time regime =>
      description = false ∧ system = false ∧ step = false ∧
        time = false ∧ regime = false
  directionalBiasControlled := fun system step regime =>
    system = false ∧ step = false ∧ regime = false
  interStepDependenceControlled := fun system step time regime =>
    system = false ∧ step = false ∧ time = false ∧ regime = false
  meanSquareDisplacementLinear := fun system step time regime =>
    system = false ∧ step = false ∧ time = false ∧ regime = false
  rmsDisplacementSquareRoot := fun system step time regime =>
    system = false ∧ step = false ∧ time = false ∧ regime = false
  diffusiveTransport := fun description system regime =>
    description = false ∧ system = false ∧ regime = false

def retainedContext :
    ThermalDragBrownianTransportContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  diffusion := diffusionContext
  selectedCarrier := false
  selectedMedium := false
  selectedDrag := false
  selectedCoefficient := false
  selectedSpread := false
  selectedDragRegime := false
  thermalDriveControlledAt := fun description system carrier medium regime =>
    description = false ∧ system = false ∧ carrier = false ∧
      medium = false ∧ regime = false
  hydrodynamicDragCalculatedAt := fun carrier medium drag regime =>
    carrier = false ∧ medium = false ∧ drag = false ∧ regime = false
  coefficientRelatedToThermalDriveAndDragAt :=
    fun description system carrier medium drag coefficient
        stochasticRegime dragRegime =>
      description = false ∧ system = false ∧ carrier = false ∧
        medium = false ∧ drag = false ∧ coefficient = false ∧
          stochasticRegime = false ∧ dragRegime = false
  rmsSpreadRelatedToTransportAt :=
    fun system coefficient time spread stochasticRegime dragRegime =>
      system = false ∧ coefficient = false ∧ time = false ∧
        spread = false ∧ stochasticRegime = false ∧ dragRegime = false

def retainedModel :
    ThermalDragBrownianTransportModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  retainedContext.selectedModel

def changedStochasticModel :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with description := true } }

def changedStochasticSystem :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with system := true } }

def changedStochasticStepModel :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with stepModel := true } }

def changedStochasticTime :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with time := true } }

def changedStochasticRegime :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with regime := true } }

def changedCarrier := { retainedModel with carrier := true }
def changedMedium := { retainedModel with medium := true }
def changedDrag := { retainedModel with drag := true }
def changedCoefficient := { retainedModel with coefficient := true }
def changedSpread := { retainedModel with spread := true }
def changedDragRegime := { retainedModel with dragRegime := true }

def changedThermalDrive :=
  { retainedModel with thermalDriveControlledAt := fun _ _ _ _ _ => False }

def changedHydrodynamicDrag :=
  { retainedModel with hydrodynamicDragCalculatedAt := fun _ _ _ _ => False }

def changedCoefficientRelation :=
  { retainedModel with
      coefficientRelatedToThermalDriveAndDragAt :=
        fun _ _ _ _ _ _ _ _ => False }

def changedSpreadRelation :=
  { retainedModel with
      rmsSpreadRelatedToTransportAt := fun _ _ _ _ _ _ => False }

def changedStochasticValidity :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with
            validAt := fun _ _ => False } }

def changedStochasticStepControl :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with
            coarseStepDescriptionControlled := fun _ _ _ _ _ => False } }

def changedStochasticDirectionalBias :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with
            directionalBiasControlled := fun _ _ _ => False } }

def changedStochasticDependence :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with
            interStepDependenceControlled := fun _ _ _ _ => False } }

def changedStochasticMeanSquare :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with
            meanSquareDisplacementLinear := fun _ _ _ _ => False } }

def changedStochasticRms :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with
            rmsDisplacementSquareRoot := fun _ _ _ _ => False } }

def changedStochasticTransport :=
  { retainedModel with
      stochasticModel :=
        { retainedModel.stochasticModel with
            diffusiveTransport := fun _ _ _ => False } }

theorem retained_model_exhibits_nonvacuous_thermal_drag_brownian_transport :
    retainedModel.NonvacuousThermalDragBrownianTransportAt := by
  simp [ThermalDragBrownianTransportModel.NonvacuousThermalDragBrownianTransportAt,
    RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
    retainedModel, retainedContext, diffusionContext, selectedModel, modelAt,
    RandomDisplacementDiffusionContext.calculationModelAt]

inductive SelectedThermalDragBrownianTransportIndex where
  | description
  | system
  | stepModel
  | time
  | stochasticRegime
  | carrier
  | medium
  | drag
  | coefficient
  | spread
  | dragRegime
deriving DecidableEq, Repr

def mutateSelectedThermalDragBrownianTransportIndex :
    SelectedThermalDragBrownianTransportIndex →
      ThermalDragBrownianTransportModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => changedStochasticModel
  | .system => changedStochasticSystem
  | .stepModel => changedStochasticStepModel
  | .time => changedStochasticTime
  | .stochasticRegime => changedStochasticRegime
  | .carrier => changedCarrier
  | .medium => changedMedium
  | .drag => changedDrag
  | .coefficient => changedCoefficient
  | .spread => changedSpread
  | .dragRegime => changedDragRegime

inductive ThermalDragBrownianTransportRelationComponent where
  | stochasticValidity
  | coarseStepControl
  | directionalBias
  | interStepDependence
  | meanSquareGrowth
  | stochasticRmsSpread
  | diffusiveTransport
  | thermalDrive
  | hydrodynamicDrag
  | coefficientRelation
  | rmsSpreadRelation
deriving DecidableEq, Repr

def mutateThermalDragBrownianTransportRelation :
    ThermalDragBrownianTransportRelationComponent →
      ThermalDragBrownianTransportModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .stochasticValidity => changedStochasticValidity
  | .coarseStepControl => changedStochasticStepControl
  | .directionalBias => changedStochasticDirectionalBias
  | .interStepDependence => changedStochasticDependence
  | .meanSquareGrowth => changedStochasticMeanSquare
  | .stochasticRmsSpread => changedStochasticRms
  | .diffusiveTransport => changedStochasticTransport
  | .thermalDrive => changedThermalDrive
  | .hydrodynamicDrag => changedHydrodynamicDrag
  | .coefficientRelation => changedCoefficientRelation
  | .rmsSpreadRelation => changedSpreadRelation

theorem all_eleven_selected_thermal_drag_indices_change_direct_semantics
    (index : SelectedThermalDragBrownianTransportIndex) :
    retainedModel.NonvacuousThermalDragBrownianTransportAt ∧
      ¬((mutateSelectedThermalDragBrownianTransportIndex index)
        |>.NonvacuousThermalDragBrownianTransportAt) := by
  refine
    ⟨retained_model_exhibits_nonvacuous_thermal_drag_brownian_transport,
      ?_⟩
  cases index <;>
    simp [mutateSelectedThermalDragBrownianTransportIndex,
      changedStochasticModel, changedStochasticSystem,
      changedStochasticStepModel, changedStochasticTime,
      changedStochasticRegime, changedCarrier, changedMedium, changedDrag,
      changedCoefficient, changedSpread, changedDragRegime,
      ThermalDragBrownianTransportModel.NonvacuousThermalDragBrownianTransportAt,
      RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      retainedModel, retainedContext, diffusionContext, selectedModel, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt]

theorem all_eleven_thermal_drag_relation_families_change_direct_semantics
    (component : ThermalDragBrownianTransportRelationComponent) :
    retainedModel.NonvacuousThermalDragBrownianTransportAt ∧
      ¬((mutateThermalDragBrownianTransportRelation component)
        |>.NonvacuousThermalDragBrownianTransportAt) := by
  refine
    ⟨retained_model_exhibits_nonvacuous_thermal_drag_brownian_transport,
      ?_⟩
  cases component <;>
    simp [mutateThermalDragBrownianTransportRelation,
      changedStochasticValidity, changedStochasticStepControl,
      changedStochasticDirectionalBias, changedStochasticDependence,
      changedStochasticMeanSquare, changedStochasticRms,
      changedStochasticTransport, changedThermalDrive,
      changedHydrodynamicDrag, changedCoefficientRelation,
      changedSpreadRelation,
      ThermalDragBrownianTransportModel.NonvacuousThermalDragBrownianTransportAt,
      RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      retainedModel, retainedContext, diffusionContext, selectedModel, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt]

theorem all_seven_selected_data_components_are_observable :
    (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
      changedStochasticModel) ∧
      (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
        changedCarrier) ∧
        (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
          changedMedium) ∧
          (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
            changedDrag) ∧
            (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
              changedCoefficient) ∧
              (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                changedSpread) ∧
                ¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                  changedDragRegime := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.stochasticModel.description) selected
    simp [changedStochasticModel, retainedModel, selectedModel,
      retainedContext, diffusionContext, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.carrier) selected
    simp [changedCarrier, retainedModel, selectedModel, retainedContext,
      diffusionContext, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.medium) selected
    simp [changedMedium, retainedModel, selectedModel, retainedContext,
      diffusionContext, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.drag) selected
    simp [changedDrag, retainedModel, selectedModel, retainedContext,
      diffusionContext, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.coefficient) selected
    simp [changedCoefficient, retainedModel, selectedModel, retainedContext,
      diffusionContext, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.spread) selected
    simp [changedSpread, retainedModel, selectedModel, retainedContext,
      diffusionContext, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.dragRegime) selected
    simp [changedDragRegime, retainedModel, selectedModel, retainedContext,
      diffusionContext, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt] at changed

/--
All eleven selected physical values occur in predicates consumed by the
composed stochastic-diffusion and thermal-drag route. This is stronger than
observability through exact whole-model equality.
-/
theorem all_eleven_selected_physical_values_are_semantically_active :
    (retainedModel.stochasticModel.diffusiveTransport
        retainedModel.stochasticModel.description
          retainedModel.stochasticModel.system
            retainedModel.stochasticModel.regime ∧
      ¬changedStochasticModel.stochasticModel.diffusiveTransport
        changedStochasticModel.stochasticModel.description
          changedStochasticModel.stochasticModel.system
            changedStochasticModel.stochasticModel.regime) ∧
    (retainedModel.stochasticModel.meanSquareDisplacementLinear
        retainedModel.stochasticModel.system
          retainedModel.stochasticModel.stepModel
            retainedModel.stochasticModel.time
              retainedModel.stochasticModel.regime ∧
      ¬changedStochasticSystem.stochasticModel.meanSquareDisplacementLinear
        changedStochasticSystem.stochasticModel.system
          changedStochasticSystem.stochasticModel.stepModel
            changedStochasticSystem.stochasticModel.time
              changedStochasticSystem.stochasticModel.regime) ∧
    (retainedModel.stochasticModel.directionalBiasControlled
        retainedModel.stochasticModel.system
          retainedModel.stochasticModel.stepModel
            retainedModel.stochasticModel.regime ∧
      ¬changedStochasticStepModel.stochasticModel.directionalBiasControlled
        changedStochasticStepModel.stochasticModel.system
          changedStochasticStepModel.stochasticModel.stepModel
            changedStochasticStepModel.stochasticModel.regime) ∧
    (retainedModel.stochasticModel.interStepDependenceControlled
        retainedModel.stochasticModel.system
          retainedModel.stochasticModel.stepModel
            retainedModel.stochasticModel.time
              retainedModel.stochasticModel.regime ∧
      ¬changedStochasticTime.stochasticModel.interStepDependenceControlled
        changedStochasticTime.stochasticModel.system
          changedStochasticTime.stochasticModel.stepModel
            changedStochasticTime.stochasticModel.time
              changedStochasticTime.stochasticModel.regime) ∧
    (retainedModel.stochasticModel.validAt
        retainedModel.stochasticModel.description
          retainedModel.stochasticModel.regime ∧
      ¬changedStochasticRegime.stochasticModel.validAt
        changedStochasticRegime.stochasticModel.description
          changedStochasticRegime.stochasticModel.regime) ∧
    (retainedModel.thermalDriveControlledAt
        retainedModel.stochasticModel.description
          retainedModel.stochasticModel.system retainedModel.carrier
            retainedModel.medium retainedModel.dragRegime ∧
      ¬changedCarrier.thermalDriveControlledAt
        changedCarrier.stochasticModel.description
          changedCarrier.stochasticModel.system changedCarrier.carrier
            changedCarrier.medium changedCarrier.dragRegime) ∧
    (retainedModel.thermalDriveControlledAt
        retainedModel.stochasticModel.description
          retainedModel.stochasticModel.system retainedModel.carrier
            retainedModel.medium retainedModel.dragRegime ∧
      ¬changedMedium.thermalDriveControlledAt
        changedMedium.stochasticModel.description
          changedMedium.stochasticModel.system changedMedium.carrier
            changedMedium.medium changedMedium.dragRegime) ∧
    (retainedModel.hydrodynamicDragCalculatedAt
        retainedModel.carrier retainedModel.medium retainedModel.drag
          retainedModel.dragRegime ∧
      ¬changedDrag.hydrodynamicDragCalculatedAt
        changedDrag.carrier changedDrag.medium changedDrag.drag
          changedDrag.dragRegime) ∧
    (retainedModel.coefficientRelatedToThermalDriveAndDragAt
        retainedModel.stochasticModel.description
          retainedModel.stochasticModel.system retainedModel.carrier
            retainedModel.medium retainedModel.drag retainedModel.coefficient
              retainedModel.stochasticModel.regime retainedModel.dragRegime ∧
      ¬changedCoefficient.coefficientRelatedToThermalDriveAndDragAt
        changedCoefficient.stochasticModel.description
          changedCoefficient.stochasticModel.system changedCoefficient.carrier
            changedCoefficient.medium changedCoefficient.drag
              changedCoefficient.coefficient
                changedCoefficient.stochasticModel.regime
                  changedCoefficient.dragRegime) ∧
    (retainedModel.rmsSpreadRelatedToTransportAt
        retainedModel.stochasticModel.system retainedModel.coefficient
          retainedModel.stochasticModel.time retainedModel.spread
            retainedModel.stochasticModel.regime retainedModel.dragRegime ∧
      ¬changedSpread.rmsSpreadRelatedToTransportAt
        changedSpread.stochasticModel.system changedSpread.coefficient
          changedSpread.stochasticModel.time changedSpread.spread
            changedSpread.stochasticModel.regime changedSpread.dragRegime) ∧
    (retainedModel.hydrodynamicDragCalculatedAt
        retainedModel.carrier retainedModel.medium retainedModel.drag
          retainedModel.dragRegime ∧
      ¬changedDragRegime.hydrodynamicDragCalculatedAt
        changedDragRegime.carrier changedDragRegime.medium
          changedDragRegime.drag changedDragRegime.dragRegime) := by
  simp [changedStochasticModel, changedStochasticSystem,
    changedStochasticStepModel, changedStochasticTime,
    changedStochasticRegime, changedCarrier, changedMedium, changedDrag,
    changedCoefficient, changedSpread, changedDragRegime, retainedModel,
    retainedContext, diffusionContext, selectedModel, modelAt,
    RandomDisplacementDiffusionContext.calculationModelAt]

theorem thermal_drive_relation_is_retained :
    ¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
      changedThermalDrive := by
  intro selected
  have selectedTrue :
      retainedContext.selectedModel.thermalDriveControlledAt
        false false false false false := by
    simp [retainedContext, diffusionContext, selectedModel, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt]
  have changedFalse :
      ¬changedThermalDrive.thermalDriveControlledAt
        false false false false false := by
    simp [changedThermalDrive]
  exact changedFalse (selected.symm ▸ selectedTrue)

theorem hydrodynamic_drag_relation_is_retained :
    ¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
      changedHydrodynamicDrag := by
  intro selected
  have selectedTrue :
      retainedContext.selectedModel.hydrodynamicDragCalculatedAt
        false false false false := by
    simp [retainedContext, diffusionContext, selectedModel, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt]
  have changedFalse :
      ¬changedHydrodynamicDrag.hydrodynamicDragCalculatedAt
        false false false false := by
    simp [changedHydrodynamicDrag]
  exact changedFalse (selected.symm ▸ selectedTrue)

theorem coefficient_relation_is_retained :
    ¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
      changedCoefficientRelation := by
  intro selected
  have selectedTrue :
      retainedContext.selectedModel.coefficientRelatedToThermalDriveAndDragAt
        false false false false false false false false := by
    simp [retainedContext, diffusionContext, selectedModel, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt]
  have changedFalse :
      ¬changedCoefficientRelation.coefficientRelatedToThermalDriveAndDragAt
        false false false false false false false false := by
    simp [changedCoefficientRelation]
  exact changedFalse (selected.symm ▸ selectedTrue)

theorem spread_relation_is_retained :
    ¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
      changedSpreadRelation := by
  intro selected
  have selectedTrue :
      retainedContext.selectedModel.rmsSpreadRelatedToTransportAt
        false false false false false false := by
    simp [retainedContext, diffusionContext, selectedModel, modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt]
  have changedFalse :
      ¬changedSpreadRelation.rmsSpreadRelatedToTransportAt
        false false false false false false := by
    simp [changedSpreadRelation]
  exact changedFalse (selected.symm ▸ selectedTrue)

theorem all_eleven_model_components_are_observable :
    (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
      changedStochasticModel) ∧
      (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
        changedCarrier) ∧
        (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
          changedMedium) ∧
          (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
            changedDrag) ∧
            (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
              changedCoefficient) ∧
              (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                changedSpread) ∧
                (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                  changedDragRegime) ∧
                  (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                    changedThermalDrive) ∧
                    (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                      changedHydrodynamicDrag) ∧
                      (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                        changedCoefficientRelation) ∧
                        (¬retainedContext.SelectedThermalDragBrownianTransportSemanticsAt
                          changedSpreadRelation) := by
  exact
    ⟨all_seven_selected_data_components_are_observable.1,
      all_seven_selected_data_components_are_observable.2.1,
      all_seven_selected_data_components_are_observable.2.2.1,
      all_seven_selected_data_components_are_observable.2.2.2.1,
      all_seven_selected_data_components_are_observable.2.2.2.2.1,
      all_seven_selected_data_components_are_observable.2.2.2.2.2.1,
      all_seven_selected_data_components_are_observable.2.2.2.2.2.2,
      thermal_drive_relation_is_retained,
      hydrodynamic_drag_relation_is_retained,
      coefficient_relation_is_retained,
      spread_relation_is_retained⟩

end ModelSensitivity

namespace Countermodels

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalBrownianSource where
  | einstein1905
  | smoluchowski1906
deriving DecidableEq, Repr

inductive PhysicalBrownianDerivation where
  | osmoticEquilibriumSymmetricStepsAndGaussianDiffusion
  | finiteCollisionExcessPersistentFlightAndApproximateRelaxation
deriving DecidableEq, Repr

inductive PhysicalBrownianSourceBranch where
  | einsteinOsmoticThermodynamicBalance
  | einsteinStokesFluxAndExactCoefficient
  | einsteinSymmetricStepVariance
  | einsteinGaussianRootTimeSpread
  | einsteinMolecularCountInference
  | smoluchowskiFiniteCollisionExcess
  | smoluchowskiPersistentSmallParticle
  | smoluchowskiLargeParticleRelaxationAndStokes
  | smoluchowskiApproximateCoefficientComparison
  | smoluchowskiSlowSettlingAndEvidenceScope
deriving DecidableEq, Repr

inductive PhysicalBrownianScopeClaim where
  | einsteinConditionalExactStokesDiffusionCoefficient
  | einsteinSymmetricStepGaussianPrediction
  | einsteinMolecularCountIsExperimentallyTestable
  | smoluchowskiBalancedDirectionsPermitFiniteExcess
  | smoluchowskiSeparateSmallAndLargeParticleModels
  | smoluchowskiCoefficientAgreementIsApproximate
  | molecularPredictionCouldReceiveLaterExperimentalSupport
  | balancedCollisionProbabilitiesForceExactCancellation
  | squareRootSpreadAloneSuppliesLocalDiffusionEquation
  | twoHistoricalCoefficientsAgreeExactly
  | slowSettlingResolvesParticleAggregation
  | originalSmoluchowskiPaperCompletesDirectExperimentalVerification
  | approximateLiquidCalculationIsUnconditionallyExact
  | predictiveBrownianSuccessUniquelyProvesMicroscopicOntology
deriving DecidableEq, Repr

/-- Historical Brownian calculations as physical values, never stored proofs. -/
structure PhysicalBrownianSourceReadout where
  source : PhysicalBrownianSource
  derivation : PhysicalBrownianDerivation
  branch : PhysicalBrownianSourceBranch
  model :
    ThermalDragBrownianTransportModel
      BrownianDescription BrownianSystem BrownianStep BrownianCarrier
        BrownianMedium BrownianTime BrownianRegime BrownianDrag
          BrownianCoefficient BrownianSpread
  gasConstantValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  molecularCountValue : Real
  numberDensityValue : Real
  densityGradientValue : Real
  appliedForceValue : Real
  osmoticPressureValue : Real
  viscosityValue : Real
  particleRadiusValue : Real
  stokesResistanceValue : Real
  stokesMobilityValue : Real
  diffusionCoefficientValue : Real
  driftFluxValue : Real
  diffusiveFluxValue : Real
  stepDurationValue : Real
  positiveStepProbabilityValue : Real
  negativeStepProbabilityValue : Real
  stepVarianceValue : Real
  observationTimeValue : Real
  meanSquareDisplacementValue : Real
  rmsDisplacementValue : Real
  gaussianPositionValue : Real
  gaussianPeakDensityValue : Real
  gaussianPositionDensityValue : Real
  positiveCollisionCountValue : Nat
  negativeCollisionCountValue : Nat
  collisionImpulseValue : Real
  molecularSpeedValue : Real
  molecularMassValue : Real
  smallParticleMassValue : Real
  smallParticleSpeedValue : Real
  collisionRateValue : Real
  persistentSegmentCountValue : Real
  persistentDeflectionValue : Real
  smallParticleDisplacementValue : Real
  largeParticleMassValue : Real
  relaxationTimeValue : Real
  relaxationInitialSpeedValue : Real
  relaxationObservationTimeValue : Real
  relaxationObservedSpeedValue : Real
  effectiveFlightLengthValue : Real
  largeParticleDisplacementValue : Real
  einsteinComparisonCoefficientValue : Real
  smoluchowskiComparisonCoefficientValue : Real
  coefficientAgreementToleranceValue : Real
  settlingDisplacementValue : Real
  observationResolutionValue : Real
  successiveStepsIndependent : Bool
  displacementDistributionSymmetric : Bool
  higherStepTermsControlled : Bool
  diffusionEquationBridgeSupplied : Bool
  directExperimentalVerificationCompleted : Bool
  aggregationMechanismResolved : Bool
  liquidApproximationDeclaredUnconditionallyExact : Bool
  microscopicOntologyUniquelyEstablished : Bool

def PhysicalEinsteinOsmoticThermodynamicBalanceAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .osmoticEquilibriumSymmetricStepsAndGaussianDiffusion ∧
      readout.branch = .einsteinOsmoticThermodynamicBalance ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.gasConstantValue ∧
            0 < readout.temperatureValue ∧
              0 < readout.molecularCountValue ∧
                readout.gasConstantValue =
                    readout.molecularCountValue *
                      readout.boltzmannConstantValue ∧
                  readout.osmoticPressureValue =
                      readout.numberDensityValue *
                        readout.boltzmannConstantValue *
                          readout.temperatureValue ∧
                    readout.appliedForceValue * readout.numberDensityValue =
                      readout.boltzmannConstantValue *
                        readout.temperatureValue * readout.densityGradientValue

def PhysicalEinsteinStokesFluxAndExactCoefficientAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .osmoticEquilibriumSymmetricStepsAndGaussianDiffusion ∧
      readout.branch = .einsteinStokesFluxAndExactCoefficient ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.viscosityValue ∧
            0 < readout.particleRadiusValue ∧
              readout.stokesResistanceValue =
                  6 * Real.pi * readout.viscosityValue *
                    readout.particleRadiusValue ∧
                readout.stokesMobilityValue * readout.stokesResistanceValue = 1 ∧
                  readout.driftFluxValue * readout.stokesResistanceValue =
                      readout.numberDensityValue * readout.appliedForceValue ∧
                    readout.diffusiveFluxValue =
                        readout.diffusionCoefficientValue *
                          readout.densityGradientValue ∧
                      readout.driftFluxValue = readout.diffusiveFluxValue ∧
                        readout.diffusionCoefficientValue *
                            (6 * Real.pi * readout.viscosityValue *
                              readout.particleRadiusValue) =
                          readout.boltzmannConstantValue * readout.temperatureValue

def PhysicalEinsteinSymmetricStepVarianceAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .osmoticEquilibriumSymmetricStepsAndGaussianDiffusion ∧
      readout.branch = .einsteinSymmetricStepVariance ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.stepDurationValue ∧
            0 < readout.diffusionCoefficientValue ∧
              readout.positiveStepProbabilityValue =
                  readout.negativeStepProbabilityValue ∧
                readout.positiveStepProbabilityValue +
                    readout.negativeStepProbabilityValue = 1 ∧
                  readout.stepVarianceValue =
                      2 * readout.diffusionCoefficientValue *
                        readout.stepDurationValue ∧
                    readout.successiveStepsIndependent = true ∧
                      readout.displacementDistributionSymmetric = true ∧
                        readout.higherStepTermsControlled = true ∧
                          readout.diffusionEquationBridgeSupplied = true

def PhysicalEinsteinGaussianRootTimeSpreadAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .osmoticEquilibriumSymmetricStepsAndGaussianDiffusion ∧
      readout.branch = .einsteinGaussianRootTimeSpread ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.observationTimeValue ∧
            0 < readout.diffusionCoefficientValue ∧
              readout.gaussianPeakDensityValue =
                  1 / Real.sqrt
                    (4 * Real.pi * readout.diffusionCoefficientValue *
                      readout.observationTimeValue) ∧
                readout.gaussianPositionDensityValue =
                    readout.gaussianPeakDensityValue *
                      Real.exp
                        (-(readout.gaussianPositionValue ^ 2) /
                          (4 * readout.diffusionCoefficientValue *
                            readout.observationTimeValue)) ∧
                  readout.meanSquareDisplacementValue =
                      2 * readout.diffusionCoefficientValue *
                        readout.observationTimeValue ∧
                    0 < readout.rmsDisplacementValue ∧
                      readout.rmsDisplacementValue ^ 2 =
                        readout.meanSquareDisplacementValue

def PhysicalEinsteinMolecularCountInferenceAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .osmoticEquilibriumSymmetricStepsAndGaussianDiffusion ∧
      readout.branch = .einsteinMolecularCountInference ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.molecularCountValue ∧
            readout.molecularCountValue * readout.diffusionCoefficientValue *
                (6 * Real.pi * readout.viscosityValue *
                  readout.particleRadiusValue) =
              readout.gasConstantValue * readout.temperatureValue ∧
              readout.microscopicOntologyUniquelyEstablished = false

def PhysicalSmoluchowskiFiniteCollisionExcessAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .smoluchowski1906 ∧
    readout.derivation =
        .finiteCollisionExcessPersistentFlightAndApproximateRelaxation ∧
      readout.branch = .smoluchowskiFiniteCollisionExcess ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.positiveStepProbabilityValue ∧
            readout.positiveStepProbabilityValue =
                readout.negativeStepProbabilityValue ∧
              readout.positiveStepProbabilityValue +
                  readout.negativeStepProbabilityValue = 1 ∧
                0 < readout.collisionImpulseValue ∧
                  readout.positiveCollisionCountValue ≠
                    readout.negativeCollisionCountValue ∧
                    (readout.positiveCollisionCountValue : Real) *
                        readout.collisionImpulseValue ≠
                      (readout.negativeCollisionCountValue : Real) *
                        readout.collisionImpulseValue

def PhysicalSmoluchowskiPersistentSmallParticleAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .smoluchowski1906 ∧
    readout.derivation =
        .finiteCollisionExcessPersistentFlightAndApproximateRelaxation ∧
      readout.branch = .smoluchowskiPersistentSmallParticle ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.molecularSpeedValue ∧
            0 < readout.collisionRateValue ∧
              0 < readout.smallParticleMassValue ∧
                0 < readout.molecularMassValue ∧
                  readout.smallParticleMassValue *
                      readout.smallParticleSpeedValue ^ 2 =
                    readout.molecularMassValue *
                      readout.molecularSpeedValue ^ 2 ∧
                    readout.persistentSegmentCountValue =
                        readout.collisionRateValue ∧
                      readout.persistentDeflectionValue =
                          9 / 32 *
                            (readout.molecularMassValue /
                              readout.smallParticleMassValue) ∧
                        1 < readout.persistentSegmentCountValue *
                            readout.persistentDeflectionValue ∧
                          readout.smallParticleDisplacementValue =
                            8 / 3 * readout.molecularSpeedValue /
                              Real.sqrt readout.collisionRateValue

def PhysicalSmoluchowskiLargeParticleRelaxationAndStokesAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .smoluchowski1906 ∧
    readout.derivation =
        .finiteCollisionExcessPersistentFlightAndApproximateRelaxation ∧
      readout.branch = .smoluchowskiLargeParticleRelaxationAndStokes ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.largeParticleMassValue ∧
            0 < readout.relaxationTimeValue ∧
              readout.stokesResistanceValue =
                  6 * Real.pi * readout.viscosityValue *
                    readout.particleRadiusValue ∧
                readout.relaxationTimeValue * readout.stokesResistanceValue =
                    readout.largeParticleMassValue ∧
                  readout.relaxationObservedSpeedValue =
                      readout.relaxationInitialSpeedValue *
                        Real.exp
                          (-(readout.relaxationObservationTimeValue /
                            readout.relaxationTimeValue)) ∧
                    readout.effectiveFlightLengthValue =
                        readout.relaxationInitialSpeedValue *
                          readout.relaxationTimeValue ∧
                      readout.largeParticleDisplacementValue ^ 2 =
                        2 * readout.relaxationInitialSpeedValue ^ 2 *
                          readout.relaxationTimeValue

def PhysicalSmoluchowskiApproximateCoefficientComparisonAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .smoluchowski1906 ∧
    readout.derivation =
        .finiteCollisionExcessPersistentFlightAndApproximateRelaxation ∧
      readout.branch = .smoluchowskiApproximateCoefficientComparison ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.einsteinComparisonCoefficientValue ∧
            0 < readout.smoluchowskiComparisonCoefficientValue ∧
              0 < readout.coefficientAgreementToleranceValue ∧
                |readout.smoluchowskiComparisonCoefficientValue -
                    readout.einsteinComparisonCoefficientValue| ≤
                  readout.coefficientAgreementToleranceValue ∧
                  readout.smoluchowskiComparisonCoefficientValue ≠
                    readout.einsteinComparisonCoefficientValue ∧
                    readout.liquidApproximationDeclaredUnconditionallyExact = false

def PhysicalSmoluchowskiSlowSettlingAndEvidenceScopeAt
    (readout : PhysicalBrownianSourceReadout) : Prop :=
  readout.source = .smoluchowski1906 ∧
    readout.derivation =
        .finiteCollisionExcessPersistentFlightAndApproximateRelaxation ∧
      readout.branch = .smoluchowskiSlowSettlingAndEvidenceScope ∧
        readout.model = physicalBrownianModel ∧
          0 < readout.settlingDisplacementValue ∧
            readout.settlingDisplacementValue <
                readout.observationResolutionValue ∧
              readout.aggregationMechanismResolved = false ∧
                readout.directExperimentalVerificationCompleted = false

def physicalEinsteinOsmoticReadout : PhysicalBrownianSourceReadout where
  source := .einstein1905
  derivation := .osmoticEquilibriumSymmetricStepsAndGaussianDiffusion
  branch := .einsteinOsmoticThermodynamicBalance
  model := physicalBrownianModel
  gasConstantValue := 12 * Real.pi
  boltzmannConstantValue := 6 * Real.pi
  temperatureValue := 1
  molecularCountValue := 2
  numberDensityValue := 2
  densityGradientValue := 1
  appliedForceValue := 3 * Real.pi
  osmoticPressureValue := 12 * Real.pi
  viscosityValue := 1
  particleRadiusValue := 1
  stokesResistanceValue := 6 * Real.pi
  stokesMobilityValue := 1 / (6 * Real.pi)
  diffusionCoefficientValue := 1
  driftFluxValue := 1
  diffusiveFluxValue := 1
  stepDurationValue := 2
  positiveStepProbabilityValue := 1 / 2
  negativeStepProbabilityValue := 1 / 2
  stepVarianceValue := 4
  observationTimeValue := 2
  meanSquareDisplacementValue := 4
  rmsDisplacementValue := 2
  gaussianPositionValue := 2
  gaussianPeakDensityValue := 1 / Real.sqrt (8 * Real.pi)
  gaussianPositionDensityValue :=
    1 / Real.sqrt (8 * Real.pi) * Real.exp (-(1 / 2 : Real))
  positiveCollisionCountValue := 3
  negativeCollisionCountValue := 1
  collisionImpulseValue := 1
  molecularSpeedValue := 3
  molecularMassValue := 1
  smallParticleMassValue := 4
  smallParticleSpeedValue := 3 / 2
  collisionRateValue := 256
  persistentSegmentCountValue := 256
  persistentDeflectionValue := 9 / 128
  smallParticleDisplacementValue := 1 / 2
  largeParticleMassValue := 12 * Real.pi
  relaxationTimeValue := 2
  relaxationInitialSpeedValue := 3
  relaxationObservationTimeValue := 2
  relaxationObservedSpeedValue := 3 * Real.exp (-1)
  effectiveFlightLengthValue := 6
  largeParticleDisplacementValue := 6
  einsteinComparisonCoefficientValue := 1
  smoluchowskiComparisonCoefficientValue := 11 / 10
  coefficientAgreementToleranceValue := 1 / 5
  settlingDisplacementValue := 1 / 10
  observationResolutionValue := 1
  successiveStepsIndependent := true
  displacementDistributionSymmetric := true
  higherStepTermsControlled := true
  diffusionEquationBridgeSupplied := true
  directExperimentalVerificationCompleted := false
  aggregationMechanismResolved := false
  liquidApproximationDeclaredUnconditionallyExact := false
  microscopicOntologyUniquelyEstablished := false

def physicalEinsteinStokesCoefficientReadout :=
  { physicalEinsteinOsmoticReadout with
    branch := .einsteinStokesFluxAndExactCoefficient }

def physicalEinsteinSymmetricStepReadout :=
  { physicalEinsteinOsmoticReadout with
    branch := .einsteinSymmetricStepVariance }

def physicalEinsteinGaussianSpreadReadout :=
  { physicalEinsteinOsmoticReadout with
    branch := .einsteinGaussianRootTimeSpread }

def physicalEinsteinMolecularCountReadout :=
  { physicalEinsteinOsmoticReadout with
    branch := .einsteinMolecularCountInference }

def physicalSmoluchowskiCollisionExcessReadout :=
  { physicalEinsteinOsmoticReadout with
    source := .smoluchowski1906
    derivation := .finiteCollisionExcessPersistentFlightAndApproximateRelaxation
    branch := .smoluchowskiFiniteCollisionExcess }

def physicalSmoluchowskiPersistentFlightReadout :=
  { physicalSmoluchowskiCollisionExcessReadout with
    branch := .smoluchowskiPersistentSmallParticle }

def physicalSmoluchowskiRelaxationStokesReadout :=
  { physicalSmoluchowskiCollisionExcessReadout with
    branch := .smoluchowskiLargeParticleRelaxationAndStokes }

def physicalSmoluchowskiCoefficientComparisonReadout :=
  { physicalSmoluchowskiCollisionExcessReadout with
    branch := .smoluchowskiApproximateCoefficientComparison }

def physicalSmoluchowskiSettlingScopeReadout :=
  { physicalSmoluchowskiCollisionExcessReadout with
    branch := .smoluchowskiSlowSettlingAndEvidenceScope }

def physicalEinsteinOsmoticPressureErasedControl :=
  { physicalEinsteinOsmoticReadout with osmoticPressureValue := 0 }

def physicalEinsteinThermodynamicForceSignReversedControl :=
  { physicalEinsteinOsmoticReadout with appliedForceValue := -3 * Real.pi }

def physicalEinsteinStokesSixPiFactorErasedControl :=
  { physicalEinsteinStokesCoefficientReadout with
    stokesResistanceValue := Real.pi }

def physicalEinsteinDiffusiveFluxChangedControl :=
  { physicalEinsteinStokesCoefficientReadout with diffusiveFluxValue := 2 }

def physicalEinsteinExactCoefficientChangedControl :=
  { physicalEinsteinStokesCoefficientReadout with
    diffusionCoefficientValue := 2 }

def physicalEinsteinBiasedStepDistributionControl :=
  { physicalEinsteinSymmetricStepReadout with
    positiveStepProbabilityValue := 3 / 4 }

def physicalEinsteinVarianceFactorTwoErasedControl :=
  { physicalEinsteinSymmetricStepReadout with stepVarianceValue := 2 }

def physicalEinsteinMissingDiffusionBridgeControl :=
  { physicalEinsteinSymmetricStepReadout with
    diffusionEquationBridgeSupplied := false }

def physicalEinsteinGaussianNormalizationErasedControl :=
  { physicalEinsteinGaussianSpreadReadout with gaussianPeakDensityValue := 0 }

def physicalEinsteinRootTimeFactorChangedControl :=
  { physicalEinsteinGaussianSpreadReadout with rmsDisplacementValue := 3 }

def physicalEinsteinMolecularCountChangedControl :=
  { physicalEinsteinMolecularCountReadout with molecularCountValue := 3 }

def physicalEinsteinMicroscopicOntologyAssertedControl :=
  { physicalEinsteinMolecularCountReadout with
    microscopicOntologyUniquelyEstablished := true }

def physicalSmoluchowskiExactCollisionCancellationControl :=
  { physicalSmoluchowskiCollisionExcessReadout with
    negativeCollisionCountValue := 3 }

def physicalSmoluchowskiPersistenceLargeNControl :=
  { physicalSmoluchowskiPersistentFlightReadout with
    persistentSegmentCountValue := 1 }

def physicalSmoluchowskiPersistentPrefactorChangedControl :=
  { physicalSmoluchowskiPersistentFlightReadout with
    smallParticleDisplacementValue := 1 }

def physicalSmoluchowskiRelaxationTimeChangedControl :=
  { physicalSmoluchowskiRelaxationStokesReadout with
    relaxationTimeValue := 1 }

def physicalSmoluchowskiExponentialDecayErasedControl :=
  { physicalSmoluchowskiRelaxationStokesReadout with
    relaxationObservedSpeedValue := 0 }

def physicalSmoluchowskiCoefficientEqualityAssertedControl :=
  { physicalSmoluchowskiCoefficientComparisonReadout with
    smoluchowskiComparisonCoefficientValue := 1 }

def physicalSmoluchowskiApproximationDeclaredExactControl :=
  { physicalSmoluchowskiCoefficientComparisonReadout with
    liquidApproximationDeclaredUnconditionallyExact := true }

def physicalSmoluchowskiAggregationResolutionAssertedControl :=
  { physicalSmoluchowskiSettlingScopeReadout with
    aggregationMechanismResolved := true }

def physicalSmoluchowskiDirectVerificationAssertedControl :=
  { physicalSmoluchowskiSettlingScopeReadout with
    directExperimentalVerificationCompleted := true }

def physicalBrownianPossibility :
    PossibilityStatusContext PhysicalBrownianScopeClaim PhysicalBrownianSource where
  consideredPossibleAt
    | .molecularPredictionCouldReceiveLaterExperimentalSupport,
        .smoluchowski1906 => True
    | _, _ => False

def physicalBrownianEstablishment :
    EstablishmentStatusContext PhysicalBrownianScopeClaim PhysicalBrownianSource where
  establishedAt
    | .einsteinConditionalExactStokesDiffusionCoefficient, .einstein1905 => True
    | .einsteinSymmetricStepGaussianPrediction, .einstein1905 => True
    | .einsteinMolecularCountIsExperimentallyTestable, .einstein1905 => True
    | .smoluchowskiBalancedDirectionsPermitFiniteExcess,
        .smoluchowski1906 => True
    | .smoluchowskiSeparateSmallAndLargeParticleModels,
        .smoluchowski1906 => True
    | .smoluchowskiCoefficientAgreementIsApproximate,
        .smoluchowski1906 => True
    | _, _ => False

theorem physical_einstein_osmotic_balance_retains_molecular_pressure_and_force :
    PhysicalEinsteinOsmoticThermodynamicBalanceAt
        physicalEinsteinOsmoticReadout ∧
      physicalEinsteinOsmoticReadout.osmoticPressureValue = 12 * Real.pi := by
  have piPositive := Real.pi_pos
  norm_num [PhysicalEinsteinOsmoticThermodynamicBalanceAt,
    physicalEinsteinOsmoticReadout]
  constructor
  · positivity
  constructor <;> ring

theorem physical_einstein_stokes_flux_balance_retains_the_exact_six_pi_coefficient :
    PhysicalEinsteinStokesFluxAndExactCoefficientAt
        physicalEinsteinStokesCoefficientReadout ∧
      physicalEinsteinStokesCoefficientReadout.diffusionCoefficientValue = 1 := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have mobility :
      (1 / (6 * Real.pi) : Real) * (6 * Real.pi) = 1 :=
    div_mul_cancel₀ 1 (mul_ne_zero (by norm_num) piNonzero)
  norm_num [PhysicalEinsteinStokesFluxAndExactCoefficientAt,
    physicalEinsteinStokesCoefficientReadout, physicalEinsteinOsmoticReadout,
    piNonzero]
  constructor
  · simpa using mobility
  · ring

theorem physical_einstein_symmetric_steps_retain_normalization_and_factor_two :
    PhysicalEinsteinSymmetricStepVarianceAt physicalEinsteinSymmetricStepReadout ∧
      physicalEinsteinSymmetricStepReadout.stepVarianceValue = 4 := by
  norm_num [PhysicalEinsteinSymmetricStepVarianceAt,
    physicalEinsteinSymmetricStepReadout, physicalEinsteinOsmoticReadout]

theorem physical_einstein_gaussian_retains_normalization_exponent_and_root_time :
    PhysicalEinsteinGaussianRootTimeSpreadAt physicalEinsteinGaussianSpreadReadout ∧
      physicalEinsteinGaussianSpreadReadout.rmsDisplacementValue = 2 := by
  have normalization :
      (1 / Real.sqrt (8 * Real.pi) : Real) =
        1 / Real.sqrt (4 * Real.pi * (1 : Real) * 2) := by
    congr 2
    ring
  norm_num [PhysicalEinsteinGaussianRootTimeSpreadAt,
    physicalEinsteinGaussianSpreadReadout, physicalEinsteinOsmoticReadout]
  simpa using normalization

theorem physical_einstein_molecular_count_is_conditional_not_unique_ontology :
    PhysicalEinsteinMolecularCountInferenceAt physicalEinsteinMolecularCountReadout ∧
      physicalEinsteinMolecularCountReadout.molecularCountValue = 2 := by
  norm_num [PhysicalEinsteinMolecularCountInferenceAt,
    physicalEinsteinMolecularCountReadout, physicalEinsteinOsmoticReadout]
  ring

theorem physical_smoluchowski_balanced_probabilities_allow_nonzero_finite_excess :
    PhysicalSmoluchowskiFiniteCollisionExcessAt
        physicalSmoluchowskiCollisionExcessReadout ∧
      physicalSmoluchowskiCollisionExcessReadout.positiveCollisionCountValue ≠
        physicalSmoluchowskiCollisionExcessReadout.negativeCollisionCountValue := by
  norm_num [PhysicalSmoluchowskiFiniteCollisionExcessAt,
    physicalSmoluchowskiCollisionExcessReadout, physicalEinsteinOsmoticReadout]

theorem physical_smoluchowski_persistent_flight_retains_original_eight_thirds_prefactor :
    PhysicalSmoluchowskiPersistentSmallParticleAt
        physicalSmoluchowskiPersistentFlightReadout ∧
      physicalSmoluchowskiPersistentFlightReadout.smallParticleDisplacementValue =
        1 / 2 := by
  have collisionRoot : Real.sqrt (256 : Real) = 16 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have manyCollisions : (1 : Real) < 18 := by norm_num
  norm_num [PhysicalSmoluchowskiPersistentSmallParticleAt,
    physicalSmoluchowskiPersistentFlightReadout,
    physicalSmoluchowskiCollisionExcessReadout, physicalEinsteinOsmoticReadout,
    collisionRoot]
  exact ⟨rfl, manyCollisions⟩

theorem physical_smoluchowski_relaxation_retains_exponential_decay_and_stokes_resistance :
    PhysicalSmoluchowskiLargeParticleRelaxationAndStokesAt
        physicalSmoluchowskiRelaxationStokesReadout ∧
      physicalSmoluchowskiRelaxationStokesReadout.effectiveFlightLengthValue = 6 := by
  have piPositive := Real.pi_pos
  norm_num [PhysicalSmoluchowskiLargeParticleRelaxationAndStokesAt,
    physicalSmoluchowskiRelaxationStokesReadout,
    physicalSmoluchowskiCollisionExcessReadout, physicalEinsteinOsmoticReadout]
  constructor
  · positivity
  ring

theorem physical_smoluchowski_near_coefficient_agreement_is_not_exact_equality :
    PhysicalSmoluchowskiApproximateCoefficientComparisonAt
        physicalSmoluchowskiCoefficientComparisonReadout ∧
      physicalSmoluchowskiCoefficientComparisonReadout.smoluchowskiComparisonCoefficientValue ≠
        physicalSmoluchowskiCoefficientComparisonReadout.einsteinComparisonCoefficientValue := by
  norm_num [PhysicalSmoluchowskiApproximateCoefficientComparisonAt,
    physicalSmoluchowskiCoefficientComparisonReadout,
    physicalSmoluchowskiCollisionExcessReadout, physicalEinsteinOsmoticReadout]

theorem einstein_osmotic_pressure_stokes_prefactor_flux_and_exact_coefficient_are_independent :
    PhysicalEinsteinOsmoticThermodynamicBalanceAt physicalEinsteinOsmoticReadout ∧
      ¬PhysicalEinsteinOsmoticThermodynamicBalanceAt
          physicalEinsteinOsmoticPressureErasedControl ∧
        ¬PhysicalEinsteinOsmoticThermodynamicBalanceAt
            physicalEinsteinThermodynamicForceSignReversedControl ∧
          PhysicalEinsteinStokesFluxAndExactCoefficientAt
              physicalEinsteinStokesCoefficientReadout ∧
            ¬PhysicalEinsteinStokesFluxAndExactCoefficientAt
                physicalEinsteinStokesSixPiFactorErasedControl ∧
              ¬PhysicalEinsteinStokesFluxAndExactCoefficientAt
                  physicalEinsteinDiffusiveFluxChangedControl ∧
                ¬PhysicalEinsteinStokesFluxAndExactCoefficientAt
                    physicalEinsteinExactCoefficientChangedControl := by
  have piPositive := Real.pi_pos
  refine ⟨physical_einstein_osmotic_balance_retains_molecular_pressure_and_force.1,
    ?_, ?_,
    physical_einstein_stokes_flux_balance_retains_the_exact_six_pi_coefficient.1,
    ?_, ?_, ?_⟩
  · intro balance
    rcases balance with ⟨_, _, _, _, _, _, _, _, pressure, _⟩
    norm_num [physicalEinsteinOsmoticPressureErasedControl,
      physicalEinsteinOsmoticReadout] at pressure
  · intro balance
    rcases balance with ⟨_, _, _, _, _, _, _, _, _, force⟩
    norm_num [physicalEinsteinThermodynamicForceSignReversedControl,
      physicalEinsteinOsmoticReadout] at force
    nlinarith
  · intro transport
    rcases transport with ⟨_, _, _, _, _, _, resistance, _⟩
    norm_num [physicalEinsteinStokesSixPiFactorErasedControl,
      physicalEinsteinStokesCoefficientReadout,
      physicalEinsteinOsmoticReadout] at resistance
  · intro transport
    rcases transport with ⟨_, _, _, _, _, _, _, _, _, _, cancellation, _⟩
    norm_num [physicalEinsteinDiffusiveFluxChangedControl,
      physicalEinsteinStokesCoefficientReadout,
      physicalEinsteinOsmoticReadout] at cancellation
  · intro transport
    rcases transport with ⟨_, _, _, _, _, _, _, _, _, diffusive, _⟩
    norm_num [physicalEinsteinExactCoefficientChangedControl,
      physicalEinsteinStokesCoefficientReadout,
      physicalEinsteinOsmoticReadout] at diffusive

theorem einstein_step_symmetry_variance_diffusion_bridge_gaussian_and_molecular_count_are_independent :
    PhysicalEinsteinSymmetricStepVarianceAt physicalEinsteinSymmetricStepReadout ∧
      ¬PhysicalEinsteinSymmetricStepVarianceAt
          physicalEinsteinBiasedStepDistributionControl ∧
        ¬PhysicalEinsteinSymmetricStepVarianceAt
            physicalEinsteinVarianceFactorTwoErasedControl ∧
          ¬PhysicalEinsteinSymmetricStepVarianceAt
              physicalEinsteinMissingDiffusionBridgeControl ∧
            PhysicalEinsteinGaussianRootTimeSpreadAt
                physicalEinsteinGaussianSpreadReadout ∧
              ¬PhysicalEinsteinGaussianRootTimeSpreadAt
                  physicalEinsteinGaussianNormalizationErasedControl ∧
                ¬PhysicalEinsteinGaussianRootTimeSpreadAt
                    physicalEinsteinRootTimeFactorChangedControl ∧
                  PhysicalEinsteinMolecularCountInferenceAt
                      physicalEinsteinMolecularCountReadout ∧
                    ¬PhysicalEinsteinMolecularCountInferenceAt
                        physicalEinsteinMolecularCountChangedControl ∧
                      ¬PhysicalEinsteinMolecularCountInferenceAt
                          physicalEinsteinMicroscopicOntologyAssertedControl := by
  have piPositive := Real.pi_pos
  refine ⟨physical_einstein_symmetric_steps_retain_normalization_and_factor_two.1,
    ?_, ?_, ?_,
    physical_einstein_gaussian_retains_normalization_exponent_and_root_time.1,
    ?_, ?_,
    physical_einstein_molecular_count_is_conditional_not_unique_ontology.1,
    ?_, ?_⟩
  · intro steps
    rcases steps with ⟨_, _, _, _, _, _, symmetric, _⟩
    norm_num [physicalEinsteinBiasedStepDistributionControl,
      physicalEinsteinSymmetricStepReadout,
      physicalEinsteinOsmoticReadout] at symmetric
  · intro steps
    rcases steps with ⟨_, _, _, _, _, _, _, _, variance, _⟩
    norm_num [physicalEinsteinVarianceFactorTwoErasedControl,
      physicalEinsteinSymmetricStepReadout,
      physicalEinsteinOsmoticReadout] at variance
  · intro steps
    rcases steps with ⟨_, _, _, _, _, _, _, _, _, _, _, _, bridge⟩
    norm_num [physicalEinsteinMissingDiffusionBridgeControl,
      physicalEinsteinSymmetricStepReadout,
      physicalEinsteinOsmoticReadout] at bridge
  · intro gaussian
    rcases gaussian with ⟨_, _, _, _, timePositive, diffusionPositive, peak, _⟩
    have peakPositive :
        0 < physicalEinsteinGaussianNormalizationErasedControl.gaussianPeakDensityValue := by
      rw [peak]
      apply one_div_pos.mpr
      apply Real.sqrt_pos.2
      exact mul_pos
        (mul_pos (mul_pos (by norm_num) piPositive) diffusionPositive)
        timePositive
    norm_num [physicalEinsteinGaussianNormalizationErasedControl,
      physicalEinsteinGaussianSpreadReadout,
      physicalEinsteinOsmoticReadout] at peakPositive
  · intro gaussian
    rcases gaussian with ⟨_, _, _, _, _, _, _, _, _, _, rootSquare⟩
    norm_num [physicalEinsteinRootTimeFactorChangedControl,
      physicalEinsteinGaussianSpreadReadout,
      physicalEinsteinOsmoticReadout] at rootSquare
  · intro molecular
    rcases molecular with ⟨_, _, _, _, _, coefficient, _⟩
    norm_num [physicalEinsteinMolecularCountChangedControl,
      physicalEinsteinMolecularCountReadout,
      physicalEinsteinOsmoticReadout] at coefficient
    nlinarith
  · intro molecular
    rcases molecular with ⟨_, _, _, _, _, _, ontology⟩
    norm_num [physicalEinsteinMicroscopicOntologyAssertedControl,
      physicalEinsteinMolecularCountReadout,
      physicalEinsteinOsmoticReadout] at ontology

theorem smoluchowski_collision_excess_persistence_relaxation_comparison_and_scope_are_independent :
    PhysicalSmoluchowskiFiniteCollisionExcessAt
        physicalSmoluchowskiCollisionExcessReadout ∧
      ¬PhysicalSmoluchowskiFiniteCollisionExcessAt
          physicalSmoluchowskiExactCollisionCancellationControl ∧
        PhysicalSmoluchowskiPersistentSmallParticleAt
            physicalSmoluchowskiPersistentFlightReadout ∧
          ¬PhysicalSmoluchowskiPersistentSmallParticleAt
              physicalSmoluchowskiPersistenceLargeNControl ∧
            ¬PhysicalSmoluchowskiPersistentSmallParticleAt
                physicalSmoluchowskiPersistentPrefactorChangedControl ∧
              PhysicalSmoluchowskiLargeParticleRelaxationAndStokesAt
                  physicalSmoluchowskiRelaxationStokesReadout ∧
                ¬PhysicalSmoluchowskiLargeParticleRelaxationAndStokesAt
                    physicalSmoluchowskiRelaxationTimeChangedControl ∧
                  ¬PhysicalSmoluchowskiLargeParticleRelaxationAndStokesAt
                      physicalSmoluchowskiExponentialDecayErasedControl ∧
                    PhysicalSmoluchowskiApproximateCoefficientComparisonAt
                        physicalSmoluchowskiCoefficientComparisonReadout ∧
                      ¬PhysicalSmoluchowskiApproximateCoefficientComparisonAt
                          physicalSmoluchowskiCoefficientEqualityAssertedControl ∧
                        ¬PhysicalSmoluchowskiApproximateCoefficientComparisonAt
                            physicalSmoluchowskiApproximationDeclaredExactControl ∧
                          PhysicalSmoluchowskiSlowSettlingAndEvidenceScopeAt
                              physicalSmoluchowskiSettlingScopeReadout ∧
                            ¬PhysicalSmoluchowskiSlowSettlingAndEvidenceScopeAt
                                physicalSmoluchowskiAggregationResolutionAssertedControl ∧
                              ¬PhysicalSmoluchowskiSlowSettlingAndEvidenceScopeAt
                                  physicalSmoluchowskiDirectVerificationAssertedControl := by
  have piPositive := Real.pi_pos
  have expPositive : 0 < Real.exp (-1 : Real) := Real.exp_pos _
  have collisionRoot : Real.sqrt (256 : Real) = 16 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  refine ⟨physical_smoluchowski_balanced_probabilities_allow_nonzero_finite_excess.1,
    ?_,
    physical_smoluchowski_persistent_flight_retains_original_eight_thirds_prefactor.1,
    ?_, ?_,
    physical_smoluchowski_relaxation_retains_exponential_decay_and_stokes_resistance.1,
    ?_, ?_,
    physical_smoluchowski_near_coefficient_agreement_is_not_exact_equality.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro excess
    rcases excess with ⟨_, _, _, _, _, _, _, _, distinct, _⟩
    norm_num [physicalSmoluchowskiExactCollisionCancellationControl,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at distinct
  · intro persistence
    rcases persistence with ⟨_, _, _, _, _, _, _, _, _, segmentCount, _⟩
    norm_num [physicalSmoluchowskiPersistenceLargeNControl,
      physicalSmoluchowskiPersistentFlightReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at segmentCount
  · intro persistence
    rcases persistence with ⟨_, _, _, _, _, _, _, _, _, _, _, _, displacement⟩
    norm_num [physicalSmoluchowskiPersistentPrefactorChangedControl,
      physicalSmoluchowskiPersistentFlightReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout, collisionRoot] at displacement
  · intro relaxation
    rcases relaxation with ⟨_, _, _, _, _, _, _, relaxationTime, _⟩
    norm_num [physicalSmoluchowskiRelaxationTimeChangedControl,
      physicalSmoluchowskiRelaxationStokesReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at relaxationTime
  · intro relaxation
    rcases relaxation with ⟨_, _, _, _, _, _, _, _, exponential, _⟩
    norm_num [physicalSmoluchowskiExponentialDecayErasedControl,
      physicalSmoluchowskiRelaxationStokesReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at exponential
  · intro comparison
    rcases comparison with ⟨_, _, _, _, _, _, _, _, distinct, _⟩
    norm_num [physicalSmoluchowskiCoefficientEqualityAssertedControl,
      physicalSmoluchowskiCoefficientComparisonReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at distinct
  · intro comparison
    rcases comparison with ⟨_, _, _, _, _, _, _, _, _, approximation⟩
    norm_num [physicalSmoluchowskiApproximationDeclaredExactControl,
      physicalSmoluchowskiCoefficientComparisonReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at approximation
  · norm_num [PhysicalSmoluchowskiSlowSettlingAndEvidenceScopeAt,
      physicalSmoluchowskiSettlingScopeReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout]
  · intro scope
    rcases scope with ⟨_, _, _, _, _, _, aggregation, _⟩
    norm_num [physicalSmoluchowskiAggregationResolutionAssertedControl,
      physicalSmoluchowskiSettlingScopeReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at aggregation
  · intro scope
    rcases scope with ⟨_, _, _, _, _, _, _, verification⟩
    norm_num [physicalSmoluchowskiDirectVerificationAssertedControl,
      physicalSmoluchowskiSettlingScopeReadout,
      physicalSmoluchowskiCollisionExcessReadout,
      physicalEinsteinOsmoticReadout] at verification

theorem brownian_source_overclaims_remain_epistemically_unestablished :
    ¬physicalBrownianEstablishment.establishedAt
        .balancedCollisionProbabilitiesForceExactCancellation
          .smoluchowski1906 ∧
      ¬physicalBrownianEstablishment.establishedAt
          .squareRootSpreadAloneSuppliesLocalDiffusionEquation
            .smoluchowski1906 ∧
        ¬physicalBrownianEstablishment.establishedAt
            .twoHistoricalCoefficientsAgreeExactly .smoluchowski1906 ∧
          ¬physicalBrownianEstablishment.establishedAt
              .slowSettlingResolvesParticleAggregation .smoluchowski1906 ∧
            ¬physicalBrownianEstablishment.establishedAt
                .originalSmoluchowskiPaperCompletesDirectExperimentalVerification
                  .smoluchowski1906 ∧
              ¬physicalBrownianEstablishment.establishedAt
                  .approximateLiquidCalculationIsUnconditionallyExact
                    .smoluchowski1906 ∧
                ¬physicalBrownianEstablishment.establishedAt
                    .predictiveBrownianSuccessUniquelyProvesMicroscopicOntology
                      .einstein1905 ∧
                  physicalBrownianPossibility.TentativeAt
                    physicalBrownianEstablishment
                      .molecularPredictionCouldReceiveLaterExperimentalSupport
                        .smoluchowski1906 := by
  simp [physicalBrownianPossibility, physicalBrownianEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    brownian_sources_distinguish_osmotic_stokes_gaussian_collision_persistence_and_scope :
    PhysicalEinsteinOsmoticThermodynamicBalanceAt physicalEinsteinOsmoticReadout ∧
      PhysicalEinsteinStokesFluxAndExactCoefficientAt
          physicalEinsteinStokesCoefficientReadout ∧
        PhysicalEinsteinSymmetricStepVarianceAt
            physicalEinsteinSymmetricStepReadout ∧
          PhysicalEinsteinGaussianRootTimeSpreadAt
              physicalEinsteinGaussianSpreadReadout ∧
            PhysicalEinsteinMolecularCountInferenceAt
                physicalEinsteinMolecularCountReadout ∧
              PhysicalSmoluchowskiFiniteCollisionExcessAt
                  physicalSmoluchowskiCollisionExcessReadout ∧
                PhysicalSmoluchowskiPersistentSmallParticleAt
                    physicalSmoluchowskiPersistentFlightReadout ∧
                  PhysicalSmoluchowskiLargeParticleRelaxationAndStokesAt
                      physicalSmoluchowskiRelaxationStokesReadout ∧
                    PhysicalSmoluchowskiApproximateCoefficientComparisonAt
                        physicalSmoluchowskiCoefficientComparisonReadout ∧
                      PhysicalSmoluchowskiSlowSettlingAndEvidenceScopeAt
                          physicalSmoluchowskiSettlingScopeReadout ∧
                        physicalEinsteinOsmoticReadout.source ≠
                            physicalSmoluchowskiCollisionExcessReadout.source ∧
                          ¬physicalBrownianEstablishment.establishedAt
                              .twoHistoricalCoefficientsAgreeExactly
                                .smoluchowski1906 := by
  refine ⟨physical_einstein_osmotic_balance_retains_molecular_pressure_and_force.1,
    physical_einstein_stokes_flux_balance_retains_the_exact_six_pi_coefficient.1,
    physical_einstein_symmetric_steps_retain_normalization_and_factor_two.1,
    physical_einstein_gaussian_retains_normalization_exponent_and_root_time.1,
    physical_einstein_molecular_count_is_conditional_not_unique_ontology.1,
    physical_smoluchowski_balanced_probabilities_allow_nonzero_finite_excess.1,
    physical_smoluchowski_persistent_flight_retains_original_eight_thirds_prefactor.1,
    physical_smoluchowski_relaxation_retains_exponential_decay_and_stokes_resistance.1,
    physical_smoluchowski_near_coefficient_agreement_is_not_exact_equality.1,
    smoluchowski_collision_excess_persistence_relaxation_comparison_and_scope_are_independent.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, brownian_source_overclaims_remain_epistemically_unestablished.2.2.1⟩
  decide

end

end Countermodels

/--
The actual stochastic-to-hydrodynamic calculation at the selected model.
The variance and root-time laws retain the stochastic regime, while the
thermal drive, drag calculation, coefficient relation, and spread relation
retain the separately selected drag regime.
-/
def SelectedDiffusionThermalDragCalculationHandoffAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread) : Prop :=
  context.diffusion.SelectedRandomDisplacementSemanticsAt
      model.stochasticModel ∧
    model.stochasticModel.meanSquareDisplacementLinear
        model.stochasticModel.system model.stochasticModel.stepModel
          model.stochasticModel.time model.stochasticModel.regime ∧
      model.stochasticModel.rmsDisplacementSquareRoot
          model.stochasticModel.system model.stochasticModel.stepModel
            model.stochasticModel.time model.stochasticModel.regime ∧
        model.thermalDriveControlledAt
            model.stochasticModel.description model.stochasticModel.system
              model.carrier model.medium model.dragRegime ∧
          model.hydrodynamicDragCalculatedAt
              model.carrier model.medium model.drag model.dragRegime ∧
            model.coefficientRelatedToThermalDriveAndDragAt
                model.stochasticModel.description
                  model.stochasticModel.system model.carrier model.medium
                    model.drag model.coefficient model.stochasticModel.regime
                      model.dragRegime ∧
              model.rmsSpreadRelatedToTransportAt
                model.stochasticModel.system model.coefficient
                  model.stochasticModel.time model.spread
                    model.stochasticModel.regime model.dragRegime

/--
Both source-sensitive child explanations and a third, independently
proposition-valued joining derivation are required. The selected diffusion
context is the exact context physically owned by the thermal-drag parent.
-/
def SourceSensitiveDiffusionThermalDragHandoffAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    (diffusionSource : DiffusionDerivation)
    (diffusionObtains : DiffusionDerivation -> Prop)
    (dragSource : DragDerivation)
    (dragObtains : DragDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop) : Prop :=
  context.SelectedThermalDragBrownianTransportSemanticsAt model ∧
    context.SelectedDiffusionThermalDragCalculationHandoffAt model ∧
      context.diffusion.RouteSourceStructuralRandomDisplacementExplanationAt
          model.stochasticModel diffusionSource diffusionObtains ∧
        model.DirectSourceMechanisticThermalDragExplanationAt
            dragSource dragObtains ∧
          handoffObtains handoffSource

/-- A completed transport result with all three independent source stages. -/
def SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt
    (model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread)
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    (diffusionSource : DiffusionDerivation)
    (diffusionObtains : DiffusionDerivation -> Prop)
    (dragSource : DragDerivation)
    (dragObtains : DragDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop) : Prop :=
  model.NonvacuousThermalDragBrownianTransportAt ∧
    context.SourceSensitiveDiffusionThermalDragHandoffAt
      model diffusionSource diffusionObtains dragSource dragObtains
        handoffSource handoffObtains

/-- Selected, inhabited transport supplies the actual two-regime handoff. -/
theorem nonvacuous_transport_realizes_diffusion_thermal_drag_calculation_handoff
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    (selected :
      context.SelectedThermalDragBrownianTransportSemanticsAt model)
    (transport : model.NonvacuousThermalDragBrownianTransportAt) :
    context.SelectedDiffusionThermalDragCalculationHandoffAt model := by
  rcases transport with
    ⟨diffusion, _dragValidity, thermalDrive, drag, coefficient, spread⟩
  exact
    ⟨context.selected_thermal_drag_semantics_exposes_selected_diffusion_semantics
        selected,
      diffusion.2.2.2.2.1, diffusion.2.2.2.2.2.1,
        thermalDrive, drag, coefficient, spread⟩

/-- Separate child sources do not remove the obligation to join them. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_brownian_handoff
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    (diffusionSource : DiffusionDerivation)
    (diffusionObtains : DiffusionDerivation -> Prop)
    (dragSource : DragDerivation)
    (dragObtains : DragDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop)
    (selected :
      context.SelectedThermalDragBrownianTransportSemanticsAt model)
    (transport : model.NonvacuousThermalDragBrownianTransportAt)
    (diffusionExplanation :
      context.diffusion.RouteSourceStructuralRandomDisplacementExplanationAt
        model.stochasticModel diffusionSource diffusionObtains)
    (dragExplanation :
      model.DirectSourceMechanisticThermalDragExplanationAt
        dragSource dragObtains)
    (handoffRealized : handoffObtains handoffSource) :
    context.SourceSensitiveDiffusionThermalDragHandoffAt
      model diffusionSource diffusionObtains dragSource dragObtains
        handoffSource handoffObtains :=
  ⟨selected,
    context
      |>.nonvacuous_transport_realizes_diffusion_thermal_drag_calculation_handoff
        selected transport,
    diffusionExplanation, dragExplanation, handoffRealized⟩

/-- Compose completed transport with both source stages and their join. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_brownian_composition
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    (diffusionSource : DiffusionDerivation)
    (diffusionObtains : DiffusionDerivation -> Prop)
    (dragSource : DragDerivation)
    (dragObtains : DragDerivation -> Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation -> Prop)
    (selected :
      context.SelectedThermalDragBrownianTransportSemanticsAt model)
    (transport : model.NonvacuousThermalDragBrownianTransportAt)
    (diffusionExplanation :
      context.diffusion.RouteSourceStructuralRandomDisplacementExplanationAt
        model.stochasticModel diffusionSource diffusionObtains)
    (dragExplanation :
      model.DirectSourceMechanisticThermalDragExplanationAt
        dragSource dragObtains)
    (handoffRealized : handoffObtains handoffSource) :
    context.SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt
      model diffusionSource diffusionObtains dragSource dragObtains
        handoffSource handoffObtains :=
  ⟨transport,
    context
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_brownian_handoff
        diffusionSource diffusionObtains dragSource dragObtains
          handoffSource handoffObtains selected transport
            diffusionExplanation dragExplanation handoffRealized⟩

/-- Forgetting provenance preserves the actual selected transport result. -/
theorem source_sensitive_brownian_composition_entails_nonvacuous_transport
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    {diffusionSource : DiffusionDerivation}
    {diffusionObtains : DiffusionDerivation -> Prop}
    {dragSource : DragDerivation}
    {dragObtains : DragDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt
        model diffusionSource diffusionObtains dragSource dragObtains
          handoffSource handoffObtains) :
    model.NonvacuousThermalDragBrownianTransportAt :=
  composition.1

/-- The composed stochastic stage still exposes its original derivation. -/
theorem source_sensitive_brownian_handoff_exposes_diffusion_derivation
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    {diffusionSource : DiffusionDerivation}
    {diffusionObtains : DiffusionDerivation -> Prop}
    {dragSource : DragDerivation}
    {dragObtains : DragDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (handoff :
      context.SourceSensitiveDiffusionThermalDragHandoffAt
        model diffusionSource diffusionObtains dragSource dragObtains
          handoffSource handoffObtains) :
    diffusionObtains diffusionSource :=
  context.diffusion
    |>.source_structural_random_displacement_explanation_exposes_derivation
      handoff.2.2.1

/-- The composed hydrodynamic stage still exposes its original derivation. -/
theorem source_sensitive_brownian_handoff_exposes_drag_derivation
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    {diffusionSource : DiffusionDerivation}
    {diffusionObtains : DiffusionDerivation -> Prop}
    {dragSource : DragDerivation}
    {dragObtains : DragDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (handoff :
      context.SourceSensitiveDiffusionThermalDragHandoffAt
        model diffusionSource diffusionObtains dragSource dragObtains
          handoffSource handoffObtains) :
    dragObtains dragSource :=
  model.source_mechanistic_thermal_drag_explanation_exposes_derivation
    handoff.2.2.2.1

/-- A completed pair of child sources cannot fabricate its joining source. -/
theorem source_sensitive_brownian_handoff_exposes_handoff_derivation
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    {diffusionSource : DiffusionDerivation}
    {diffusionObtains : DiffusionDerivation -> Prop}
    {dragSource : DragDerivation}
    {dragObtains : DragDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (handoff :
      context.SourceSensitiveDiffusionThermalDragHandoffAt
        model diffusionSource diffusionObtains dragSource dragObtains
          handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  handoff.2.2.2.2

/-- Stochastic variance and hydrodynamic transport retain both regime slots. -/
theorem source_sensitive_brownian_composition_retains_two_regime_relations
    {model :
      ThermalDragBrownianTransportModel
        Description System StepModel Carrier Medium Time Regime
          Drag Coefficient Spread}
    {DiffusionDerivation DragDerivation HandoffDerivation : Type uDerivation}
    {diffusionSource : DiffusionDerivation}
    {diffusionObtains : DiffusionDerivation -> Prop}
    {dragSource : DragDerivation}
    {dragObtains : DragDerivation -> Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation -> Prop}
    (composition :
      context.SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt
        model diffusionSource diffusionObtains dragSource dragObtains
          handoffSource handoffObtains) :
    model.stochasticModel.meanSquareDisplacementLinear
        model.stochasticModel.system model.stochasticModel.stepModel
          model.stochasticModel.time model.stochasticModel.regime ∧
      model.stochasticModel.rmsDisplacementSquareRoot
          model.stochasticModel.system model.stochasticModel.stepModel
            model.stochasticModel.time model.stochasticModel.regime ∧
        model.coefficientRelatedToThermalDriveAndDragAt
            model.stochasticModel.description model.stochasticModel.system
              model.carrier model.medium model.drag model.coefficient
                model.stochasticModel.regime model.dragRegime ∧
          model.rmsSpreadRelatedToTransportAt
            model.stochasticModel.system model.coefficient
              model.stochasticModel.time model.spread
                model.stochasticModel.regime model.dragRegime := by
  rcases composition.2.2.1 with
    ⟨_selectedDiffusion, meanSquare, rootTime,
      _thermalDrive, _drag, coefficient, spread⟩
  exact ⟨meanSquare, rootTime, coefficient, spread⟩

namespace Countermodels

/--
An inhabited, physically separated stochastic/hydrodynamic model has both
completed child explanations, yet does not acquire a third joining source
when that independently controlled proposition is false.
-/
theorem
    completed_brownian_transport_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalBrownianModel.stochasticModel.regime ≠
        physicalBrownianModel.dragRegime ∧
      physicalBrownianModel.NonvacuousThermalDragBrownianTransportAt ∧
        (physicalBrownianDiffusion
            |>.RouteSourceStructuralRandomDisplacementExplanationAt
              physicalBrownianModel.stochasticModel ()
                (fun _ : Unit => True)) ∧
          physicalBrownianModel.DirectSourceMechanisticThermalDragExplanationAt
              () (fun _ : Unit => True) ∧
            ¬(physicalBrownianContext
                |>.SourceSensitiveDiffusionGroundedThermalDragBrownianTransportAt
                  physicalBrownianModel () (fun _ : Unit => True)
                    () (fun _ : Unit => True)
                      () (fun _ : Unit => False)) := by
  have selected :
      physicalBrownianContext.SelectedThermalDragBrownianTransportSemanticsAt
        physicalBrownianModel := rfl
  have transport :
      physicalBrownianModel.NonvacuousThermalDragBrownianTransportAt := by
    simp [physicalBrownianModel, physicalBrownianContext,
      physicalBrownianDiffusion,
      ThermalDragBrownianTransportModel.NonvacuousThermalDragBrownianTransportAt,
      RandomDisplacementModel.NonvacuousRandomDisplacementDiffusionAt,
      ThermalDragBrownianTransportContext.selectedModel,
      ThermalDragBrownianTransportContext.modelAt,
      RandomDisplacementDiffusionContext.calculationModelAt]
  have diffusion := transport.1
  have selectedDiffusion :=
    physicalBrownianContext
      |>.selected_thermal_drag_semantics_exposes_selected_diffusion_semantics
        selected
  have diffusionSetup :
      physicalBrownianDiffusion.RandomDisplacementSetupAt
        physicalBrownianModel.stochasticModel :=
    ⟨selectedDiffusion, diffusion.1, diffusion.2.1,
      diffusion.2.2.1, diffusion.2.2.2.1⟩
  have diffusionRoute :=
    physicalBrownianDiffusion
      |>.setup_spread_and_transport_calculations_make_route_applicable
        diffusionSetup
          (fun _ =>
            ⟨diffusion.2.2.2.2.1,
              diffusion.2.2.2.2.2.1⟩)
          (fun _ => diffusion.2.2.2.2.2.2)
  have diffusionSource :=
    physicalBrownianDiffusion
      |>.source_derivation_and_applicable_route_realize_source_structural_random_displacement_explanation
        () (fun _ : Unit => True) trivial diffusionRoute
  have dragSource :=
    physicalBrownianModel
      |>.source_derivation_and_nonvacuous_transport_realize_source_mechanistic_explanation
        () (fun _ : Unit => True) trivial transport
  refine ⟨?_, transport, diffusionSource, dragSource, ?_⟩
  · change BrownianRegime.stochastic ≠ BrownianRegime.hydrodynamic
    intro equalRegimes
    cases equalRegimes
  · intro composition
    exact
      physicalBrownianContext
        |>.source_sensitive_brownian_handoff_exposes_handoff_derivation
          composition.2

end Countermodels

end ThermalDragBrownianTransportContext

end PhysicsLogic.Framework
