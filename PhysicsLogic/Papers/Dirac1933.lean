import PhysicsLogic.Framework.ActionPhaseComposition
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Formal Logic of Dirac 1933

This module parses P. A. M. Dirac's *The Lagrangian in Quantum Mechanics*.
It keeps the transformation-function calculation, action-phase
correspondence, intermediate-configuration composition, stationary-phase
limit, field-region generalization, and probability interpretations as
separate proposition-valued routes.

Dirac does not postulate Feynman's later sum over arbitrary paths. In this
module a transformation function is composed through intermediate
configuration values; no history measure or Schroedinger-equation
derivation is attributed to the paper.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1933

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uConfiguration uMomentum uRepresentation uTransformationFunction
  uGenerator uLagrangian uAction uInterval uPartition uFieldRegion
  uBoundary uFieldFunctional uProbability

inductive Regime where
  | quantumContact
  | finiteQuantumInterval
  | infinitesimalQuantumInterval
  | smallPlanckApproximation
  | classicalLimit
  | fieldDynamics
deriving DecidableEq, Repr

inductive Theory where
  | quantumLagrangianAnalogy
deriving DecidableEq, Repr

inductive World where
  | selectedQuantumProcess
deriving DecidableEq, Repr

/-- The paper-local transformation-function stationary-action derivation. -/
inductive DiracActionPhaseDerivation where
  | transformationFunctionStationaryAction

structure DiracTypes where
  System : Type uSystem
  Configuration : Type uConfiguration
  Momentum : Type uMomentum
  Representation : Type uRepresentation
  TransformationFunction : Type uTransformationFunction
  Generator : Type uGenerator
  Lagrangian : Type uLagrangian
  Action : Type uAction
  Interval : Type uInterval
  Partition : Type uPartition
  FieldRegion : Type uFieldRegion
  Boundary : Type uBoundary
  FieldFunctional : Type uFieldFunctional
  Probability : Type uProbability

/-!
The structure stores physical data and proposition-valued relation families.
It stores no proof of a desired conclusion.
-/
structure Framework (T : DiracTypes) where
  system : T.System
  initialConfiguration : T.Configuration
  intermediateConfiguration : T.Configuration
  finalConfiguration : T.Configuration
  initialMomentum : T.Momentum
  finalMomentum : T.Momentum
  initialRepresentation : T.Representation
  finalRepresentation : T.Representation
  transformationFunction : T.TransformationFunction
  contactGenerator : T.Generator
  lagrangian : T.Lagrangian
  action : T.Action
  finiteInterval : T.Interval
  infinitesimalInterval : T.Interval
  intervalPartition : T.Partition
  fieldRegion : T.FieldRegion
  firstSubregion : T.FieldRegion
  secondSubregion : T.FieldRegion
  commonBoundary : T.Boundary
  boundaryData : T.Boundary
  generalizedTransformationFunction : T.FieldFunctional
  conditionalProbability : T.Probability
  relativeAprioriProbability : T.Probability

  validity : ValidityContext T.System Regime

  configurationValueAt : T.Configuration -> Real
  intervalStartTimeValueAt : T.Interval -> Real
  intervalEndTimeValueAt : T.Interval -> Real
  partitionIntermediateTimeValueAt : T.Partition -> Real
  planckConstantValue : Real
  mixedTransformationAmplitudeValueAt :
    T.TransformationFunction -> Real -> Real -> Complex
  transformationAmplitudeValueAt :
    T.TransformationFunction -> Real -> Real -> Real -> Real -> Complex
  generatorValueAt : T.Generator -> Real -> Real -> Real
  actionValueAt :
    T.Action -> Real -> Real -> Real -> Real -> Real
  lagrangianHistoryValueAt :
    T.Lagrangian -> Real -> Real -> Real -> Real -> Real -> Real
  endpointLagrangianValueAt :
    T.Lagrangian -> Real -> Real -> Real -> Real

  quantumSystemAt : T.System -> Regime -> Prop
  representationDiagonalizesConfigurationAt :
    T.Representation -> T.Configuration -> T.System -> Regime -> Prop
  transformationFunctionConnectsRepresentationsAt :
    T.TransformationFunction -> T.Representation -> T.Representation ->
      T.System -> Regime -> Prop
  mixedRepresentativeWellOrderedAt :
    T.TransformationFunction -> T.Generator -> T.System -> Regime -> Prop
  transformationFunctionHasGeneratorPhaseAt :
    T.TransformationFunction -> T.Generator -> T.System -> Regime -> Prop
  generatorDerivativesRepresentMomentaAt :
    T.Generator -> T.Configuration -> T.Configuration -> T.Momentum ->
      T.Momentum -> T.System -> Regime -> Prop
  generatorIsClassicalContactAnalogueAt :
    T.Generator -> T.TransformationFunction -> T.System -> Regime -> Prop

  endpointDynamicsIsContactTransformationAt :
    T.Configuration -> T.Momentum -> T.Configuration -> T.Momentum ->
      T.Interval -> T.System -> Regime -> Prop
  actionIsLagrangianIntegralAt :
    T.Action -> T.Lagrangian -> T.Interval -> T.System -> Regime -> Prop
  transformationFunctionCorrespondsToActionPhaseAt :
    T.TransformationFunction -> T.Action -> T.Interval -> T.System ->
      Regime -> Prop
  intervalIsInfinitesimalAt : T.Interval -> T.System -> Regime -> Prop
  lagrangianUsesEndpointConfigurationsAt :
    T.Lagrangian -> T.Configuration -> T.Configuration -> T.Interval ->
      T.System -> Regime -> Prop
  shortTimeFunctionCorrespondsToLagrangianPhaseAt :
    T.TransformationFunction -> T.Lagrangian -> T.Interval -> T.System ->
      Regime -> Prop

  partitionDividesIntervalAt :
    T.Partition -> T.Interval -> T.System -> Regime -> Prop
  intermediateConfigurationIntegratedAt :
    T.Partition -> T.Configuration -> T.System -> Regime -> Prop
  actionAdditiveOverPartitionAt :
    T.Action -> T.Partition -> T.System -> Regime -> Prop
  transformationFunctionCompositionCalculatedAt :
    T.TransformationFunction -> T.Partition -> T.Configuration ->
      T.Configuration -> T.Configuration -> T.System -> Regime -> Prop
  composedFunctionEqualsEndpointFunctionAt :
    T.TransformationFunction -> T.Partition -> T.Interval -> T.System ->
      Regime -> Prop

  planckConstantSmallAt : T.System -> Regime -> Prop
  planckConstantTendsToZeroAt : T.System -> Regime -> Prop
  nonstationaryPhasesNearlyCancelAt :
    T.TransformationFunction -> T.Partition -> T.System -> Regime -> Prop
  nonstationaryPhasesCancelAt :
    T.TransformationFunction -> T.Partition -> T.System -> Regime -> Prop
  stationaryPhaseConfigurationsCalculatedAt :
    T.Partition -> T.Action -> T.System -> Regime -> Prop
  approximatelyStationaryConfigurationsSelectedAt :
    T.Partition -> T.Action -> T.System -> Regime -> Prop
  stationaryPhaseRepresentsStationaryActionAt :
    T.Partition -> T.Action -> T.System -> Regime -> Prop
  classicalActionPrincipleRecoveredAt :
    T.Action -> T.System -> Regime -> Prop

  lagrangianDensityIntegratedOverRegionAt :
    T.Lagrangian -> T.Action -> T.FieldRegion -> T.System -> Regime -> Prop
  fieldRegionSplitAt :
    T.FieldRegion -> T.FieldRegion -> T.FieldRegion -> T.Boundary ->
      T.System -> Regime -> Prop
  generalizedFunctionDependsOnBoundaryDataAt :
    T.FieldFunctional -> T.Boundary -> T.FieldRegion -> T.System ->
      Regime -> Prop
  fieldActionPhaseAnalogueExpectedAt :
    T.FieldFunctional -> T.Action -> T.FieldRegion -> T.System -> Regime ->
      Prop
  generalizedFunctionHasFieldActionPhaseAt :
    T.FieldFunctional -> T.Action -> T.FieldRegion -> T.System -> Regime ->
      Prop
  generalizedFunctionNotGenerallyTransformationAt :
    T.FieldFunctional -> T.FieldRegion -> T.System -> Regime -> Prop
  fieldBoundaryCompositionCalculatedAt :
    T.FieldFunctional -> T.FieldRegion -> T.FieldRegion -> T.Boundary ->
      T.System -> Regime -> Prop

  coordinateObservationsSelectedAt :
    T.Configuration -> T.Configuration -> T.System -> Regime -> Prop
  earlierObservationAffectsLaterObservationAt :
    T.Configuration -> T.Configuration -> T.System -> Regime -> Prop
  modulusSquareCalculatedAt :
    T.TransformationFunction -> T.Probability -> T.System -> Regime -> Prop
  generalizedModulusSquareCalculatedAt :
    T.FieldFunctional -> T.Probability -> T.Boundary -> T.FieldRegion ->
      T.System -> Regime -> Prop
  separatedSpacelikeBoundarySurfacesAt :
    T.Boundary -> T.FieldRegion -> T.System -> Regime -> Prop
  conditionalProbabilityInterpretationAt :
    T.Probability -> T.TransformationFunction -> T.Configuration ->
      T.Configuration -> T.System -> Regime -> Prop
  relativeAprioriProbabilityInterpretationAt :
    T.Probability -> T.TransformationFunction -> T.Configuration ->
      T.Configuration -> T.System -> Regime -> Prop
  conditionalBoundaryProbabilityInterpretationAt :
    T.Probability -> T.FieldFunctional -> T.Boundary -> T.FieldRegion ->
      T.System -> Regime -> Prop
  relativeAprioriBoundaryProbabilityInterpretationAt :
    T.Probability -> T.FieldFunctional -> T.Boundary -> T.FieldRegion ->
      T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : DiracTypes}

/-- The source phase formulas use a positive Planck scale. -/
def PlanckFormulaDomainAt (framework : Framework T) : Prop :=
  0 < framework.planckConstantValue

/-- Exact proportionality with an explicit nonzero complex normalization. -/
def ComplexValuesProportionalAt (left right : Complex) : Prop :=
  exists normalization : Complex,
    normalization ≠ 0 ∧ left = normalization * right

/-- Dirac's contact-generator phase e^(i U / h). -/
noncomputable def contactGeneratorPhaseValueAt
    (framework : Framework T) (finalValue initialValue : Real) : Complex :=
  Complex.exp
    (Complex.I *
      (((framework.generatorValueAt framework.contactGenerator
          finalValue initialValue / framework.planckConstantValue : Real) :
        Complex)))

/--
Journal p. 67, equation (7): the mixed transformation function is the
exponential phase of the quantum contact generator.
-/
def EquationSevenContactGeneratorPhaseFormulaAt
    (framework : Framework T) : Prop :=
  framework.PlanckFormulaDomainAt ∧
    forall finalValue initialValue,
      framework.mixedTransformationAmplitudeValueAt
          framework.transformationFunction finalValue initialValue =
        framework.contactGeneratorPhaseValueAt finalValue initialValue

/--
The selected finite-time action integral in equation (8), with the endpoint
values retained as arguments of the Lagrangian history.
-/
noncomputable def finiteActionIntegralValueAt
    (framework : Framework T) (finalValue initialValue : Real) : Real :=
  intervalIntegral
    (framework.lagrangianHistoryValueAt framework.lagrangian
      (framework.intervalEndTimeValueAt framework.finiteInterval)
      (framework.intervalStartTimeValueAt framework.finiteInterval)
      finalValue initialValue)
    (framework.intervalStartTimeValueAt framework.finiteInterval)
    (framework.intervalEndTimeValueAt framework.finiteInterval)
    MeasureTheory.volume

/-- The e^(i S / h) phase selected by equation (8). -/
noncomputable def finiteActionPhaseValueAt
    (framework : Framework T) (finalValue initialValue : Real) : Complex :=
  Complex.exp
    (Complex.I *
      (((framework.actionValueAt framework.action
          (framework.intervalEndTimeValueAt framework.finiteInterval)
          (framework.intervalStartTimeValueAt framework.finiteInterval)
          finalValue initialValue / framework.planckConstantValue : Real) :
        Complex)))

/--
Journal p. 68, equation (8): the endpoint transformation function is
proportional to the exponential of the action integral.
-/
def EquationEightFiniteActionPhaseFormulaAt
    (framework : Framework T) : Prop :=
  framework.PlanckFormulaDomainAt ∧
    framework.intervalStartTimeValueAt framework.finiteInterval <
        framework.intervalEndTimeValueAt framework.finiteInterval ∧
      forall finalValue initialValue,
        IntervalIntegrable
            (framework.lagrangianHistoryValueAt framework.lagrangian
              (framework.intervalEndTimeValueAt framework.finiteInterval)
              (framework.intervalStartTimeValueAt framework.finiteInterval)
              finalValue initialValue)
            MeasureTheory.volume
            (framework.intervalStartTimeValueAt framework.finiteInterval)
            (framework.intervalEndTimeValueAt framework.finiteInterval) ∧
          framework.actionValueAt framework.action
              (framework.intervalEndTimeValueAt framework.finiteInterval)
              (framework.intervalStartTimeValueAt framework.finiteInterval)
              finalValue initialValue =
            framework.finiteActionIntegralValueAt finalValue initialValue ∧
            ComplexValuesProportionalAt
              (framework.transformationAmplitudeValueAt
                framework.transformationFunction
                (framework.intervalEndTimeValueAt framework.finiteInterval)
                (framework.intervalStartTimeValueAt framework.finiteInterval)
                finalValue initialValue)
              (framework.finiteActionPhaseValueAt finalValue initialValue)

/-- The infinitesimal endpoint-Lagrangian phase in equation (9). -/
noncomputable def infinitesimalLagrangianPhaseValueAt
    (framework : Framework T) (finalValue initialValue : Real) : Complex :=
  Complex.exp
    (Complex.I *
      (((framework.endpointLagrangianValueAt framework.lagrangian
          finalValue initialValue
          (framework.intervalEndTimeValueAt framework.infinitesimalInterval -
            framework.intervalStartTimeValueAt framework.infinitesimalInterval) *
          (framework.intervalEndTimeValueAt framework.infinitesimalInterval -
            framework.intervalStartTimeValueAt framework.infinitesimalInterval) /
            framework.planckConstantValue : Real) : Complex)))

/--
Journal p. 68, equation (9): for the selected infinitesimal interval, the
transformation function is proportional to exp(i L dt / h).
-/
def EquationNineInfinitesimalLagrangianPhaseFormulaAt
    (framework : Framework T) : Prop :=
  framework.PlanckFormulaDomainAt ∧
    framework.intervalStartTimeValueAt framework.infinitesimalInterval <
        framework.intervalEndTimeValueAt framework.infinitesimalInterval ∧
      forall finalValue initialValue,
        ComplexValuesProportionalAt
          (framework.transformationAmplitudeValueAt
            framework.transformationFunction
            (framework.intervalEndTimeValueAt framework.infinitesimalInterval)
            (framework.intervalStartTimeValueAt framework.infinitesimalInterval)
            finalValue initialValue)
          (framework.infinitesimalLagrangianPhaseValueAt
            finalValue initialValue)

/--
One intermediate-configuration integrand of Dirac's equation (11). The
selected partition time marks the two adjacent factors.
-/
noncomputable def equationElevenCompositionIntegrandValueAt
    (framework : Framework T) (finalValue initialValue intermediateValue :
      Real) : Complex :=
  framework.transformationAmplitudeValueAt framework.transformationFunction
      (framework.intervalEndTimeValueAt framework.finiteInterval)
      (framework.partitionIntermediateTimeValueAt framework.intervalPartition)
      finalValue intermediateValue *
    framework.transformationAmplitudeValueAt framework.transformationFunction
      (framework.partitionIntermediateTimeValueAt framework.intervalPartition)
      (framework.intervalStartTimeValueAt framework.finiteInterval)
      intermediateValue initialValue

/--
Journal pp. 68-69, equation (11), specialized to one selected intermediate
time: endpoint composition is integration over the intermediate coordinate.
-/
def EquationElevenIntermediateCompositionFormulaAt
    (framework : Framework T) : Prop :=
  framework.intervalStartTimeValueAt framework.finiteInterval <
      framework.partitionIntermediateTimeValueAt framework.intervalPartition ∧
    framework.partitionIntermediateTimeValueAt framework.intervalPartition <
        framework.intervalEndTimeValueAt framework.finiteInterval ∧
      forall finalValue initialValue,
        MeasureTheory.Integrable
            (framework.equationElevenCompositionIntegrandValueAt
              finalValue initialValue)
            MeasureTheory.volume ∧
          framework.transformationAmplitudeValueAt
              framework.transformationFunction
              (framework.intervalEndTimeValueAt framework.finiteInterval)
              (framework.intervalStartTimeValueAt framework.finiteInterval)
              finalValue initialValue =
            MeasureTheory.integral MeasureTheory.volume
              (framework.equationElevenCompositionIntegrandValueAt
                finalValue initialValue)

/--
Selected two-segment action as a function of the intermediate configuration.
This is the finite-dimensional action whose stationary point survives the
h-to-zero cancellation argument.
-/
noncomputable def selectedComposedActionValueAt
    (framework : Framework T) (intermediateValue : Real) : Real :=
  framework.actionValueAt framework.action
      (framework.intervalEndTimeValueAt framework.finiteInterval)
      (framework.partitionIntermediateTimeValueAt framework.intervalPartition)
      (framework.configurationValueAt framework.finalConfiguration)
      intermediateValue +
    framework.actionValueAt framework.action
      (framework.partitionIntermediateTimeValueAt framework.intervalPartition)
      (framework.intervalStartTimeValueAt framework.finiteInterval)
      intermediateValue
      (framework.configurationValueAt framework.initialConfiguration)

/--
Journal pp. 69-70: the selected classical intermediate configuration makes
the composed action stationary.
-/
def SelectedStationaryIntermediateActionFormulaAt
    (framework : Framework T) : Prop :=
  DifferentiableAt Real framework.selectedComposedActionValueAt
      (framework.configurationValueAt framework.intermediateConfiguration) ∧
    deriv framework.selectedComposedActionValueAt
        (framework.configurationValueAt framework.intermediateConfiguration) =
      0

/-- Literal source formulas retained by the action-phase route. -/
def EquationsSevenThroughElevenAndStationaryActionFormulaAt
    (framework : Framework T) : Prop :=
  framework.EquationSevenContactGeneratorPhaseFormulaAt ∧
    framework.EquationEightFiniteActionPhaseFormulaAt ∧
      framework.EquationNineInfinitesimalLagrangianPhaseFormulaAt ∧
        framework.EquationElevenIntermediateCompositionFormulaAt ∧
          framework.SelectedStationaryIntermediateActionFormulaAt

/-! ## Contact-transformation analogy, journal pp. 65-67 -/

def ContactTransformationSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .quantumContact ∧
    framework.quantumSystemAt framework.system .quantumContact ∧
      framework.representationDiagonalizesConfigurationAt
          framework.initialRepresentation framework.initialConfiguration
            framework.system .quantumContact ∧
        framework.representationDiagonalizesConfigurationAt
            framework.finalRepresentation framework.finalConfiguration
              framework.system .quantumContact ∧
          framework.transformationFunctionConnectsRepresentationsAt
            framework.transformationFunction framework.initialRepresentation
              framework.finalRepresentation framework.system .quantumContact

def ContactTransformationCalculation (framework : Framework T) : Prop :=
  framework.ContactTransformationSetup ->
    framework.mixedRepresentativeWellOrderedAt
        framework.transformationFunction framework.contactGenerator
          framework.system .quantumContact ∧
      framework.transformationFunctionHasGeneratorPhaseAt
          framework.transformationFunction framework.contactGenerator
            framework.system .quantumContact ∧
      framework.generatorDerivativesRepresentMomentaAt
          framework.contactGenerator framework.initialConfiguration
            framework.finalConfiguration framework.initialMomentum
              framework.finalMomentum framework.system .quantumContact ∧
        framework.EquationSevenContactGeneratorPhaseFormulaAt

def ContactAnalogyBridge (framework : Framework T) : Prop :=
  framework.ContactTransformationSetup ->
    framework.transformationFunctionHasGeneratorPhaseAt
        framework.transformationFunction framework.contactGenerator
          framework.system .quantumContact ->
      framework.generatorDerivativesRepresentMomentaAt
          framework.contactGenerator framework.initialConfiguration
            framework.finalConfiguration framework.initialMomentum
              framework.finalMomentum framework.system .quantumContact ->
        framework.generatorIsClassicalContactAnalogueAt
          framework.contactGenerator framework.transformationFunction
            framework.system .quantumContact

def EstablishedContactTransformationAnalogy
    (framework : Framework T) : Prop :=
  framework.ContactTransformationSetup ∧
    framework.ContactTransformationCalculation ∧
      framework.ContactAnalogyBridge ∧
        framework.mixedRepresentativeWellOrderedAt
          framework.transformationFunction framework.contactGenerator
            framework.system .quantumContact ∧
          framework.transformationFunctionHasGeneratorPhaseAt
            framework.transformationFunction framework.contactGenerator
              framework.system .quantumContact ∧
            framework.generatorDerivativesRepresentMomentaAt
              framework.contactGenerator framework.initialConfiguration
                framework.finalConfiguration framework.initialMomentum
                  framework.finalMomentum framework.system .quantumContact ∧
              framework.generatorIsClassicalContactAnalogueAt
                framework.contactGenerator framework.transformationFunction
                  framework.system .quantumContact ∧
                framework.EquationSevenContactGeneratorPhaseFormulaAt

theorem ordered_mixed_representation_establishes_contact_analogy
    (framework : Framework T)
    (setup : framework.ContactTransformationSetup)
    (calculation : framework.ContactTransformationCalculation)
    (bridge : framework.ContactAnalogyBridge) :
    framework.EstablishedContactTransformationAnalogy := by
  rcases calculation setup with ⟨ordered, phase, derivatives, equationSeven⟩
  exact
    ⟨setup, calculation, bridge, ordered, phase, derivatives,
      bridge setup phase derivatives, equationSeven⟩

/--
Dirac's journal pp. 66-67 conclusion retains the well-ordered mixed
representative and the two momentum-derivative relations, rather than only
the later analogy label.
-/
theorem contact_analogy_retains_ordered_phase_and_momentum_route
    (framework : Framework T)
    (analogy : framework.EstablishedContactTransformationAnalogy) :
    framework.mixedRepresentativeWellOrderedAt
        framework.transformationFunction framework.contactGenerator
          framework.system .quantumContact ∧
      framework.transformationFunctionHasGeneratorPhaseAt
        framework.transformationFunction framework.contactGenerator
          framework.system .quantumContact ∧
      framework.generatorDerivativesRepresentMomentaAt
        framework.contactGenerator framework.initialConfiguration
          framework.finalConfiguration framework.initialMomentum
            framework.finalMomentum framework.system .quantumContact ∧
      framework.generatorIsClassicalContactAnalogueAt
        framework.contactGenerator framework.transformationFunction
          framework.system .quantumContact ∧
        framework.EquationSevenContactGeneratorPhaseFormulaAt :=
  analogy.2.2.2

/-! ## Finite and infinitesimal action phase, journal p. 68 -/

def ActionPhaseSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .finiteQuantumInterval ∧
    framework.endpointDynamicsIsContactTransformationAt
        framework.initialConfiguration framework.initialMomentum
          framework.finalConfiguration framework.finalMomentum
            framework.finiteInterval framework.system
              .finiteQuantumInterval ∧
      framework.actionIsLagrangianIntegralAt
        framework.action framework.lagrangian framework.finiteInterval
          framework.system .finiteQuantumInterval

def ActionPhaseCalculation (framework : Framework T) : Prop :=
  framework.EstablishedContactTransformationAnalogy ->
    framework.ActionPhaseSetup ->
      framework.transformationFunctionCorrespondsToActionPhaseAt
          framework.transformationFunction framework.action
            framework.finiteInterval framework.system .finiteQuantumInterval ∧
        framework.validity.validAt
            framework.system .infinitesimalQuantumInterval ∧
          framework.intervalIsInfinitesimalAt
              framework.infinitesimalInterval framework.system
                .infinitesimalQuantumInterval ∧
            framework.lagrangianUsesEndpointConfigurationsAt
                framework.lagrangian framework.initialConfiguration
                  framework.finalConfiguration framework.infinitesimalInterval
                    framework.system .infinitesimalQuantumInterval ∧
              framework.shortTimeFunctionCorrespondsToLagrangianPhaseAt
                framework.transformationFunction framework.lagrangian
                  framework.infinitesimalInterval framework.system
                    .infinitesimalQuantumInterval ∧
                framework.EquationEightFiniteActionPhaseFormulaAt ∧
                  framework.EquationNineInfinitesimalLagrangianPhaseFormulaAt

def EstablishedActionPhaseCorrespondence
    (framework : Framework T) : Prop :=
  framework.EstablishedContactTransformationAnalogy ∧
    framework.ActionPhaseSetup ∧
      framework.ActionPhaseCalculation ∧
        framework.validity.validAt
            framework.system .finiteQuantumInterval ∧
          framework.endpointDynamicsIsContactTransformationAt
              framework.initialConfiguration framework.initialMomentum
                framework.finalConfiguration framework.finalMomentum
                  framework.finiteInterval framework.system
                    .finiteQuantumInterval ∧
            framework.actionIsLagrangianIntegralAt
              framework.action framework.lagrangian framework.finiteInterval
                framework.system .finiteQuantumInterval ∧
              framework.transformationFunctionCorrespondsToActionPhaseAt
                framework.transformationFunction framework.action
                  framework.finiteInterval framework.system
                    .finiteQuantumInterval ∧
                framework.validity.validAt
                  framework.system .infinitesimalQuantumInterval ∧
                  framework.intervalIsInfinitesimalAt
                    framework.infinitesimalInterval framework.system
                      .infinitesimalQuantumInterval ∧
                    framework.lagrangianUsesEndpointConfigurationsAt
                      framework.lagrangian framework.initialConfiguration
                        framework.finalConfiguration
                          framework.infinitesimalInterval framework.system
                            .infinitesimalQuantumInterval ∧
                      framework.shortTimeFunctionCorrespondsToLagrangianPhaseAt
                        framework.transformationFunction framework.lagrangian
                          framework.infinitesimalInterval framework.system
                            .infinitesimalQuantumInterval ∧
                        framework.EquationEightFiniteActionPhaseFormulaAt ∧
                          framework.EquationNineInfinitesimalLagrangianPhaseFormulaAt

theorem endpoint_contact_transformation_establishes_action_phase
    (framework : Framework T)
    (contact : framework.EstablishedContactTransformationAnalogy)
    (setup : framework.ActionPhaseSetup)
    (calculation : framework.ActionPhaseCalculation) :
    framework.EstablishedActionPhaseCorrespondence := by
  rcases calculation contact setup with
    ⟨finitePhase, validShort, short, endpointLagrangian, shortPhase,
      equationEight, equationNine⟩
  exact
    ⟨contact, setup, calculation, setup.1, setup.2.1, setup.2.2,
      finitePhase, validShort, short, endpointLagrangian, shortPhase,
      equationEight, equationNine⟩

/--
Dirac's journal p. 68 correspondence keeps both the finite endpoint contact
transformation and the separately scoped infinitesimal Lagrangian form.
-/
theorem action_phase_result_retains_finite_and_infinitesimal_scopes
    (framework : Framework T)
    (result : framework.EstablishedActionPhaseCorrespondence) :
    framework.validity.validAt framework.system .finiteQuantumInterval ∧
      framework.endpointDynamicsIsContactTransformationAt
        framework.initialConfiguration framework.initialMomentum
          framework.finalConfiguration framework.finalMomentum
            framework.finiteInterval framework.system .finiteQuantumInterval ∧
      framework.actionIsLagrangianIntegralAt
        framework.action framework.lagrangian framework.finiteInterval
          framework.system .finiteQuantumInterval ∧
      framework.transformationFunctionCorrespondsToActionPhaseAt
        framework.transformationFunction framework.action
          framework.finiteInterval framework.system .finiteQuantumInterval ∧
      framework.validity.validAt
        framework.system .infinitesimalQuantumInterval ∧
      framework.intervalIsInfinitesimalAt
        framework.infinitesimalInterval framework.system
          .infinitesimalQuantumInterval ∧
      framework.lagrangianUsesEndpointConfigurationsAt
        framework.lagrangian framework.initialConfiguration
          framework.finalConfiguration framework.infinitesimalInterval
            framework.system .infinitesimalQuantumInterval ∧
      framework.shortTimeFunctionCorrespondsToLagrangianPhaseAt
        framework.transformationFunction framework.lagrangian
          framework.infinitesimalInterval framework.system
            .infinitesimalQuantumInterval ∧
      framework.EquationEightFiniteActionPhaseFormulaAt ∧
        framework.EquationNineInfinitesimalLagrangianPhaseFormulaAt :=
  result.2.2.2

/-! ## Intermediate-configuration composition, journal pp. 68-70 -/

def TransformationCompositionSetup (framework : Framework T) : Prop :=
  framework.partitionDividesIntervalAt
      framework.intervalPartition framework.finiteInterval framework.system
        .finiteQuantumInterval ∧
    framework.intermediateConfigurationIntegratedAt
      framework.intervalPartition framework.intermediateConfiguration
        framework.system .finiteQuantumInterval

def TransformationCompositionCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedActionPhaseCorrespondence ->
    framework.TransformationCompositionSetup ->
      framework.actionAdditiveOverPartitionAt
          framework.action framework.intervalPartition framework.system
            .finiteQuantumInterval ∧
        framework.transformationFunctionCompositionCalculatedAt
          framework.transformationFunction framework.intervalPartition
            framework.initialConfiguration framework.intermediateConfiguration
              framework.finalConfiguration framework.system
                .finiteQuantumInterval ∧
        framework.composedFunctionEqualsEndpointFunctionAt
          framework.transformationFunction framework.intervalPartition
            framework.finiteInterval framework.system .finiteQuantumInterval ∧
          framework.EquationElevenIntermediateCompositionFormulaAt

def EstablishedTransformationComposition
    (framework : Framework T) : Prop :=
  framework.EstablishedActionPhaseCorrespondence ∧
    framework.TransformationCompositionSetup ∧
      framework.TransformationCompositionCalculation ∧
        framework.partitionDividesIntervalAt
            framework.intervalPartition framework.finiteInterval
              framework.system .finiteQuantumInterval ∧
          framework.intermediateConfigurationIntegratedAt
            framework.intervalPartition framework.intermediateConfiguration
              framework.system .finiteQuantumInterval ∧
            framework.actionAdditiveOverPartitionAt
              framework.action framework.intervalPartition framework.system
                .finiteQuantumInterval ∧
              framework.transformationFunctionCompositionCalculatedAt
                framework.transformationFunction framework.intervalPartition
                  framework.initialConfiguration
                    framework.intermediateConfiguration
                      framework.finalConfiguration framework.system
                        .finiteQuantumInterval ∧
                framework.composedFunctionEqualsEndpointFunctionAt
                  framework.transformationFunction framework.intervalPartition
                    framework.finiteInterval framework.system
                      .finiteQuantumInterval ∧
                  framework.EquationElevenIntermediateCompositionFormulaAt

theorem intermediate_configuration_integration_establishes_composition
    (framework : Framework T)
    (action : framework.EstablishedActionPhaseCorrespondence)
    (setup : framework.TransformationCompositionSetup)
    (calculation : framework.TransformationCompositionCalculation) :
    framework.EstablishedTransformationComposition := by
  rcases calculation action setup with
    ⟨additive, composition, endpoint, equationEleven⟩
  exact
    ⟨action, setup, calculation, setup.1, setup.2, additive, composition,
      endpoint, equationEleven⟩

theorem composition_result_retains_partition_and_intermediate_integration
    (framework : Framework T)
    (result : framework.EstablishedTransformationComposition) :
    framework.partitionDividesIntervalAt
        framework.intervalPartition framework.finiteInterval framework.system
          .finiteQuantumInterval ∧
      framework.intermediateConfigurationIntegratedAt
        framework.intervalPartition framework.intermediateConfiguration
          framework.system .finiteQuantumInterval ∧
      framework.actionAdditiveOverPartitionAt
        framework.action framework.intervalPartition framework.system
          .finiteQuantumInterval ∧
      framework.transformationFunctionCompositionCalculatedAt
        framework.transformationFunction framework.intervalPartition
          framework.initialConfiguration framework.intermediateConfiguration
            framework.finalConfiguration framework.system
              .finiteQuantumInterval ∧
      framework.composedFunctionEqualsEndpointFunctionAt
        framework.transformationFunction framework.intervalPartition
          framework.finiteInterval framework.system .finiteQuantumInterval ∧
      framework.EquationElevenIntermediateCompositionFormulaAt :=
  result.2.2.2

/-! ## Finite-small-h approximation and h-to-zero limit, pp. 69-70 -/

def FiniteSmallPlanckSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .smallPlanckApproximation ∧
    framework.quantumSystemAt framework.system .smallPlanckApproximation ∧
      framework.planckConstantSmallAt
        framework.system .smallPlanckApproximation

def FiniteSmallStationaryPhaseCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedTransformationComposition ->
    framework.FiniteSmallPlanckSetup ->
      framework.nonstationaryPhasesNearlyCancelAt
          framework.transformationFunction framework.intervalPartition
            framework.system .smallPlanckApproximation ∧
        framework.stationaryPhaseConfigurationsCalculatedAt
          framework.intervalPartition framework.action framework.system
            .smallPlanckApproximation

def FiniteSmallApproximationBridge (framework : Framework T) : Prop :=
  framework.EstablishedTransformationComposition ->
    framework.FiniteSmallPlanckSetup ->
      framework.stationaryPhaseConfigurationsCalculatedAt
          framework.intervalPartition framework.action framework.system
            .smallPlanckApproximation ->
        framework.approximatelyStationaryConfigurationsSelectedAt
          framework.intervalPartition framework.action framework.system
            .smallPlanckApproximation

def EstablishedFiniteSmallPlanckApproximation
    (framework : Framework T) : Prop :=
  framework.EstablishedTransformationComposition ∧
    framework.FiniteSmallPlanckSetup ∧
      framework.FiniteSmallStationaryPhaseCalculation ∧
        framework.FiniteSmallApproximationBridge ∧
          framework.nonstationaryPhasesNearlyCancelAt
              framework.transformationFunction framework.intervalPartition
                framework.system .smallPlanckApproximation ∧
            framework.stationaryPhaseConfigurationsCalculatedAt
              framework.intervalPartition framework.action framework.system
                .smallPlanckApproximation ∧
              framework.approximatelyStationaryConfigurationsSelectedAt
                framework.intervalPartition framework.action framework.system
                  .smallPlanckApproximation

theorem finite_small_planck_stationary_phase_selects_approximate_stationary_configurations
    (framework : Framework T)
    (composition : framework.EstablishedTransformationComposition)
    (setup : framework.FiniteSmallPlanckSetup)
    (calculation : framework.FiniteSmallStationaryPhaseCalculation)
    (bridge : framework.FiniteSmallApproximationBridge) :
    framework.EstablishedFiniteSmallPlanckApproximation := by
  rcases calculation composition setup with ⟨cancellation, stationary⟩
  exact
    ⟨composition, setup, calculation, bridge, cancellation, stationary,
      bridge composition setup stationary⟩

def ClassicalLimitSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .classicalLimit ∧
    framework.quantumSystemAt framework.system .classicalLimit ∧
      framework.planckConstantTendsToZeroAt framework.system .classicalLimit

def StationaryPhaseCalculation (framework : Framework T) : Prop :=
  framework.EstablishedTransformationComposition ->
    framework.ClassicalLimitSetup ->
      framework.nonstationaryPhasesCancelAt
          framework.transformationFunction framework.intervalPartition
            framework.system .classicalLimit ∧
        framework.stationaryPhaseConfigurationsCalculatedAt
          framework.intervalPartition framework.action framework.system
            .classicalLimit ∧
          framework.SelectedStationaryIntermediateActionFormulaAt

def StationaryActionBridge (framework : Framework T) : Prop :=
  framework.EstablishedTransformationComposition ->
    framework.ClassicalLimitSetup ->
      framework.stationaryPhaseConfigurationsCalculatedAt
          framework.intervalPartition framework.action framework.system
            .classicalLimit ->
        framework.stationaryPhaseRepresentsStationaryActionAt
            framework.intervalPartition framework.action framework.system
              .classicalLimit ∧
          framework.classicalActionPrincipleRecoveredAt
            framework.action framework.system .classicalLimit

def EstablishedClassicalActionLimit (framework : Framework T) : Prop :=
  framework.EstablishedTransformationComposition ∧
    framework.ClassicalLimitSetup ∧
      framework.StationaryPhaseCalculation ∧
        framework.StationaryActionBridge ∧
          framework.planckConstantTendsToZeroAt
              framework.system .classicalLimit ∧
            framework.nonstationaryPhasesCancelAt
              framework.transformationFunction framework.intervalPartition
                framework.system .classicalLimit ∧
              framework.stationaryPhaseConfigurationsCalculatedAt
                framework.intervalPartition framework.action framework.system
                  .classicalLimit ∧
                framework.stationaryPhaseRepresentsStationaryActionAt
                  framework.intervalPartition framework.action framework.system
                    .classicalLimit ∧
                  framework.classicalActionPrincipleRecoveredAt
                    framework.action framework.system .classicalLimit ∧
                    framework.SelectedStationaryIntermediateActionFormulaAt

theorem stationary_phase_recovers_classical_action_principle
    (framework : Framework T)
    (composition : framework.EstablishedTransformationComposition)
    (setup : framework.ClassicalLimitSetup)
    (calculation : framework.StationaryPhaseCalculation)
    (bridge : framework.StationaryActionBridge) :
    framework.EstablishedClassicalActionLimit := by
  rcases calculation composition setup with
    ⟨cancellation, stationary, stationaryFormula⟩
  rcases bridge composition setup stationary with ⟨identification, recovered⟩
  exact
    ⟨composition, setup, calculation, bridge, setup.2.2, cancellation,
      stationary, identification, recovered, stationaryFormula⟩

/--
Dirac's journal pp. 69-70 action principle uses the h-to-zero limit. The
finite-small-h stationary-phase dominance remains a separate approximation
route rather than becoming this exact limiting conclusion.
-/
theorem classical_limit_retains_zero_limit_cancellation_and_stationary_action
    (framework : Framework T)
    (result : framework.EstablishedClassicalActionLimit) :
    framework.planckConstantTendsToZeroAt framework.system .classicalLimit ∧
      framework.nonstationaryPhasesCancelAt
        framework.transformationFunction framework.intervalPartition
          framework.system .classicalLimit ∧
      framework.stationaryPhaseConfigurationsCalculatedAt
        framework.intervalPartition framework.action framework.system
          .classicalLimit ∧
      framework.stationaryPhaseRepresentsStationaryActionAt
        framework.intervalPartition framework.action framework.system
          .classicalLimit ∧
      framework.classicalActionPrincipleRecoveredAt
        framework.action framework.system .classicalLimit ∧
      framework.SelectedStationaryIntermediateActionFormulaAt :=
  result.2.2.2.2

/--
The completed classical-limit route retains Dirac's literal contact phase,
finite and infinitesimal action phases, intermediate composition integral,
and selected stationary-action derivative.
-/
theorem classical_limit_retains_equations_seven_through_eleven_and_stationary_action
    (framework : Framework T)
    (result : framework.EstablishedClassicalActionLimit) :
    framework.EquationsSevenThroughElevenAndStationaryActionFormulaAt := by
  rcases result with
    ⟨composition, _classicalSetup, _stationaryCalculation,
      _stationaryBridge, _zeroLimit, _cancellation, _stationary,
      _identification, _recovered, stationaryFormula⟩
  rcases composition with
    ⟨actionPhase, _compositionSetup, _compositionCalculation, _partition,
      _intermediate, _additive, _composition, _endpoint, equationEleven⟩
  rcases actionPhase with
    ⟨contact, _actionSetup, _actionCalculation, _finiteValid, _endpoint,
      _actionIntegral, _finitePhase, _shortValid, _shortInterval,
      _endpointLagrangian, _shortPhase, equationEight, equationNine⟩
  rcases contact with
    ⟨_contactSetup, _contactCalculation, _contactBridge, _ordered, _phase,
      _derivatives, _analogy, equationSeven⟩
  exact
    ⟨equationSeven, equationEight, equationNine, equationEleven,
      stationaryFormula⟩

/-! ## Four-dimensional field-region generalization, journal pp. 70-72 -/

def FieldGeneralizationSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .fieldDynamics ∧
    framework.quantumSystemAt framework.system .fieldDynamics ∧
      framework.lagrangianDensityIntegratedOverRegionAt
          framework.lagrangian framework.action framework.fieldRegion
            framework.system .fieldDynamics ∧
        framework.generalizedFunctionDependsOnBoundaryDataAt
            framework.generalizedTransformationFunction framework.boundaryData
              framework.fieldRegion framework.system .fieldDynamics ∧
          framework.fieldRegionSplitAt
            framework.fieldRegion framework.firstSubregion
              framework.secondSubregion framework.commonBoundary
                framework.system .fieldDynamics

def FieldCompositionCalculation (framework : Framework T) : Prop :=
  framework.FieldGeneralizationSetup ->
    framework.fieldActionPhaseAnalogueExpectedAt
        framework.generalizedTransformationFunction framework.action
          framework.fieldRegion framework.system .fieldDynamics ∧
      framework.generalizedFunctionHasFieldActionPhaseAt
          framework.generalizedTransformationFunction framework.action
            framework.fieldRegion framework.system .fieldDynamics ∧
        framework.generalizedFunctionNotGenerallyTransformationAt
          framework.generalizedTransformationFunction framework.fieldRegion
            framework.system .fieldDynamics ∧
          framework.fieldBoundaryCompositionCalculatedAt
            framework.generalizedTransformationFunction
              framework.firstSubregion framework.secondSubregion
                framework.commonBoundary framework.system .fieldDynamics

def EstablishedFieldGeneralization (framework : Framework T) : Prop :=
  framework.FieldGeneralizationSetup ∧
    framework.FieldCompositionCalculation ∧
      framework.generalizedFunctionDependsOnBoundaryDataAt
          framework.generalizedTransformationFunction framework.boundaryData
            framework.fieldRegion framework.system .fieldDynamics ∧
        framework.fieldRegionSplitAt
          framework.fieldRegion framework.firstSubregion
            framework.secondSubregion framework.commonBoundary
              framework.system .fieldDynamics ∧
          framework.fieldActionPhaseAnalogueExpectedAt
            framework.generalizedTransformationFunction framework.action
              framework.fieldRegion framework.system .fieldDynamics ∧
            framework.generalizedFunctionHasFieldActionPhaseAt
              framework.generalizedTransformationFunction framework.action
                framework.fieldRegion framework.system .fieldDynamics ∧
              framework.generalizedFunctionNotGenerallyTransformationAt
                framework.generalizedTransformationFunction
                  framework.fieldRegion framework.system .fieldDynamics ∧
                framework.fieldBoundaryCompositionCalculatedAt
                  framework.generalizedTransformationFunction
                    framework.firstSubregion framework.secondSubregion
                      framework.commonBoundary framework.system .fieldDynamics

theorem boundary_data_and_region_split_establish_field_composition
    (framework : Framework T)
    (setup : framework.FieldGeneralizationSetup)
    (calculation : framework.FieldCompositionCalculation) :
    framework.EstablishedFieldGeneralization := by
  rcases calculation setup with
    ⟨expected, phase, notTransformation, composition⟩
  exact
    ⟨setup, calculation, setup.2.2.2.1, setup.2.2.2.2, expected, phase,
      notTransformation, composition⟩

/--
Dirac's journal pp. 71-72 field construction is an expected analogue whose
boundary functional is not generally an ordinary transformation function.
Those qualifications remain in the established result beside composition.
-/
theorem field_generalization_retains_expected_nontransformation_scope
    (framework : Framework T)
    (result : framework.EstablishedFieldGeneralization) :
    framework.generalizedFunctionDependsOnBoundaryDataAt
        framework.generalizedTransformationFunction framework.boundaryData
          framework.fieldRegion framework.system .fieldDynamics ∧
      framework.fieldRegionSplitAt
        framework.fieldRegion framework.firstSubregion
          framework.secondSubregion framework.commonBoundary framework.system
            .fieldDynamics ∧
      framework.fieldActionPhaseAnalogueExpectedAt
        framework.generalizedTransformationFunction framework.action
          framework.fieldRegion framework.system .fieldDynamics ∧
      framework.generalizedFunctionHasFieldActionPhaseAt
        framework.generalizedTransformationFunction framework.action
          framework.fieldRegion framework.system .fieldDynamics ∧
      framework.generalizedFunctionNotGenerallyTransformationAt
        framework.generalizedTransformationFunction framework.fieldRegion
          framework.system .fieldDynamics ∧
      framework.fieldBoundaryCompositionCalculatedAt
        framework.generalizedTransformationFunction framework.firstSubregion
          framework.secondSubregion framework.commonBoundary framework.system
            .fieldDynamics :=
  result.2.2

/-! ## Probability interpretations, journal p. 72 -/

def ProbabilityInterpretationSetup (framework : Framework T) : Prop :=
  framework.coordinateObservationsSelectedAt
    framework.initialConfiguration framework.finalConfiguration
      framework.system .finiteQuantumInterval

def ProbabilityWeightCalculation (framework : Framework T) : Prop :=
  framework.EstablishedContactTransformationAnalogy ->
    framework.EstablishedFieldGeneralization ->
      framework.ProbabilityInterpretationSetup ->
        framework.modulusSquareCalculatedAt
          framework.transformationFunction framework.conditionalProbability
            framework.system .finiteQuantumInterval ∧
          framework.generalizedModulusSquareCalculatedAt
            framework.generalizedTransformationFunction
              framework.conditionalProbability framework.boundaryData
                framework.fieldRegion framework.system .fieldDynamics

def ProbabilityInterpretationBridge (framework : Framework T) : Prop :=
  framework.EstablishedContactTransformationAnalogy ->
    framework.EstablishedFieldGeneralization ->
      framework.ProbabilityInterpretationSetup ->
        framework.modulusSquareCalculatedAt
            framework.transformationFunction framework.conditionalProbability
              framework.system .finiteQuantumInterval ->
          framework.generalizedModulusSquareCalculatedAt
              framework.generalizedTransformationFunction
                framework.conditionalProbability framework.boundaryData
                  framework.fieldRegion framework.system .fieldDynamics ->
            framework.conditionalProbabilityInterpretationAt
                framework.conditionalProbability framework.transformationFunction
                  framework.initialConfiguration framework.finalConfiguration
                    framework.system .finiteQuantumInterval ∧
              framework.relativeAprioriProbabilityInterpretationAt
                framework.relativeAprioriProbability
                  framework.transformationFunction framework.initialConfiguration
                    framework.finalConfiguration framework.system
                      .finiteQuantumInterval ∧
                framework.earlierObservationAffectsLaterObservationAt
                  framework.initialConfiguration framework.finalConfiguration
                    framework.system .finiteQuantumInterval ∧
                  (framework.separatedSpacelikeBoundarySurfacesAt
                      framework.boundaryData framework.fieldRegion
                        framework.system .fieldDynamics ->
                    framework.conditionalBoundaryProbabilityInterpretationAt
                      framework.conditionalProbability
                        framework.generalizedTransformationFunction
                          framework.boundaryData framework.fieldRegion
                            framework.system .fieldDynamics) ∧
                    framework.relativeAprioriBoundaryProbabilityInterpretationAt
                      framework.relativeAprioriProbability
                        framework.generalizedTransformationFunction
                          framework.boundaryData framework.fieldRegion
                            framework.system .fieldDynamics

def EstablishedProbabilityInterpretations
    (framework : Framework T) : Prop :=
  framework.EstablishedContactTransformationAnalogy ∧
    framework.EstablishedFieldGeneralization ∧
      framework.ProbabilityInterpretationSetup ∧
        framework.ProbabilityWeightCalculation ∧
          framework.ProbabilityInterpretationBridge ∧
            framework.modulusSquareCalculatedAt
                framework.transformationFunction framework.conditionalProbability
                  framework.system .finiteQuantumInterval ∧
              framework.generalizedModulusSquareCalculatedAt
                framework.generalizedTransformationFunction
                  framework.conditionalProbability framework.boundaryData
                    framework.fieldRegion framework.system .fieldDynamics ∧
                framework.conditionalProbabilityInterpretationAt
                  framework.conditionalProbability
                    framework.transformationFunction
                      framework.initialConfiguration framework.finalConfiguration
                        framework.system .finiteQuantumInterval ∧
                  framework.relativeAprioriProbabilityInterpretationAt
                    framework.relativeAprioriProbability
                      framework.transformationFunction
                        framework.initialConfiguration framework.finalConfiguration
                          framework.system .finiteQuantumInterval ∧
                    framework.earlierObservationAffectsLaterObservationAt
                      framework.initialConfiguration framework.finalConfiguration
                        framework.system .finiteQuantumInterval ∧
                      (framework.separatedSpacelikeBoundarySurfacesAt
                          framework.boundaryData framework.fieldRegion
                            framework.system .fieldDynamics ->
                        framework.conditionalBoundaryProbabilityInterpretationAt
                          framework.conditionalProbability
                            framework.generalizedTransformationFunction
                              framework.boundaryData framework.fieldRegion
                                framework.system .fieldDynamics) ∧
                        framework.relativeAprioriBoundaryProbabilityInterpretationAt
                          framework.relativeAprioriProbability
                            framework.generalizedTransformationFunction
                              framework.boundaryData framework.fieldRegion
                                framework.system .fieldDynamics

theorem modulus_square_supports_both_probability_readings
    (framework : Framework T)
    (contact : framework.EstablishedContactTransformationAnalogy)
    (field : framework.EstablishedFieldGeneralization)
    (setup : framework.ProbabilityInterpretationSetup)
    (calculation : framework.ProbabilityWeightCalculation)
    (bridge : framework.ProbabilityInterpretationBridge) :
    framework.EstablishedProbabilityInterpretations := by
  rcases calculation contact field setup with ⟨particleWeight, boundaryWeight⟩
  rcases bridge contact field setup particleWeight boundaryWeight with
    ⟨conditional, relative, disturbance, guardedBoundary, generalBoundary⟩
  exact
    ⟨contact, field, setup, calculation, bridge, particleWeight,
      boundaryWeight, conditional, relative, disturbance, guardedBoundary,
      generalBoundary⟩

/--
Dirac's journal p. 72 gives the ordinary transformation function both
readings while retaining the earlier-observation disturbance, but gives the
generalized boundary functional a conditional time-ordered reading only under
the separated-spacelike-surface restriction. The relative-a-priori boundary
reading remains general.
-/
theorem probability_result_retains_spacelike_guard_and_general_relative_reading
    (framework : Framework T)
    (result : framework.EstablishedProbabilityInterpretations) :
    framework.modulusSquareCalculatedAt
        framework.transformationFunction framework.conditionalProbability
          framework.system .finiteQuantumInterval ∧
      framework.generalizedModulusSquareCalculatedAt
        framework.generalizedTransformationFunction
          framework.conditionalProbability framework.boundaryData
            framework.fieldRegion framework.system .fieldDynamics ∧
      framework.conditionalProbabilityInterpretationAt
        framework.conditionalProbability framework.transformationFunction
          framework.initialConfiguration framework.finalConfiguration
            framework.system .finiteQuantumInterval ∧
      framework.relativeAprioriProbabilityInterpretationAt
        framework.relativeAprioriProbability framework.transformationFunction
          framework.initialConfiguration framework.finalConfiguration
            framework.system .finiteQuantumInterval ∧
      framework.earlierObservationAffectsLaterObservationAt
        framework.initialConfiguration framework.finalConfiguration
          framework.system .finiteQuantumInterval ∧
      (framework.separatedSpacelikeBoundarySurfacesAt
          framework.boundaryData framework.fieldRegion framework.system
            .fieldDynamics ->
        framework.conditionalBoundaryProbabilityInterpretationAt
          framework.conditionalProbability
            framework.generalizedTransformationFunction framework.boundaryData
              framework.fieldRegion framework.system .fieldDynamics) ∧
      framework.relativeAprioriBoundaryProbabilityInterpretationAt
        framework.relativeAprioriProbability
          framework.generalizedTransformationFunction framework.boundaryData
            framework.fieldRegion framework.system .fieldDynamics :=
  result.2.2.2.2.2

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedContactTransformationAnalogy ∧
    framework.EstablishedActionPhaseCorrespondence ∧
      framework.EstablishedTransformationComposition ∧
        framework.EstablishedFiniteSmallPlanckApproximation ∧
          framework.EstablishedClassicalActionLimit ∧
            framework.EstablishedFieldGeneralization ∧
              framework.EstablishedProbabilityInterpretations

theorem complete_dirac_1933_logic
    (framework : Framework T)
    (contact : framework.EstablishedContactTransformationAnalogy)
    (actionPhase : framework.EstablishedActionPhaseCorrespondence)
    (composition : framework.EstablishedTransformationComposition)
    (finiteSmall : framework.EstablishedFiniteSmallPlanckApproximation)
    (classicalLimit : framework.EstablishedClassicalActionLimit)
    (field : framework.EstablishedFieldGeneralization)
    (probability : framework.EstablishedProbabilityInterpretations) :
    framework.CompleteResult :=
  ⟨contact, actionPhase, composition, finiteSmall, classicalLimit, field,
    probability⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem .quantumLagrangianAnalogy framework.system ∧
    framework.systemRepresentsWorld framework.system .selectedQuantumProcess

def GroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

/-! ## Shared action-phase composition realization -/

def selectedActionPhaseCompositionContext
    (framework : Framework T) :
    ActionPhaseCompositionContext
      T.System T.Configuration T.Partition T.Partition T.Action
        T.TransformationFunction T.TransformationFunction Regime where
  selectedSystem := framework.system
  selectedInitialConfiguration := framework.initialConfiguration
  selectedIntermediateConfiguration := framework.intermediateConfiguration
  selectedFinalConfiguration := framework.finalConfiguration
  selectedHistory := framework.intervalPartition
  selectedPartition := framework.intervalPartition
  selectedAction := framework.action
  selectedLocalAmplitude := framework.transformationFunction
  selectedComposedAmplitude := framework.transformationFunction
  selectedRegime := .classicalLimit
  validAt := fun system regime =>
    system = framework.system ∧ regime = .classicalLimit ∧
      framework.validity.validAt system regime
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .classicalLimit ∧
      framework.quantumSystemAt system regime
  endpointsSelectedAt := fun initial final system regime =>
    initial = framework.initialConfiguration ∧
      final = framework.finalConfiguration ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.endpointDynamicsIsContactTransformationAt
            initial framework.initialMomentum final framework.finalMomentum
              framework.finiteInterval system .finiteQuantumInterval
  partitionSelectsIntermediateAt := fun partition intermediate system regime =>
    partition = framework.intervalPartition ∧
      intermediate = framework.intermediateConfiguration ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.partitionDividesIntervalAt
              partition framework.finiteInterval system
                .finiteQuantumInterval ∧
            framework.intermediateConfigurationIntegratedAt
              partition intermediate system .finiteQuantumInterval
  historyConnectsEndpointsAt := fun history initial final system regime =>
    history = framework.intervalPartition ∧
      initial = framework.initialConfiguration ∧
        final = framework.finalConfiguration ∧
          system = framework.system ∧ regime = .classicalLimit ∧
            framework.partitionDividesIntervalAt
                history framework.finiteInterval system
                  .finiteQuantumInterval ∧
              framework.endpointDynamicsIsContactTransformationAt
                initial framework.initialMomentum final framework.finalMomentum
                  framework.finiteInterval system .finiteQuantumInterval
  actionAssignedToHistoryAt := fun action history system regime =>
    action = framework.action ∧ history = framework.intervalPartition ∧
      system = framework.system ∧ regime = .classicalLimit ∧
        framework.actionIsLagrangianIntegralAt
          action framework.lagrangian framework.finiteInterval system
            .finiteQuantumInterval
  actionAdditiveOverPartitionAt := fun action history partition system regime =>
    action = framework.action ∧ history = framework.intervalPartition ∧
      partition = framework.intervalPartition ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.actionAdditiveOverPartitionAt
            action partition system .finiteQuantumInterval
  localAmplitudeHasActionPhaseAt :=
    fun localAmplitude action history system regime =>
      localAmplitude = framework.transformationFunction ∧
        action = framework.action ∧ history = framework.intervalPartition ∧
          system = framework.system ∧ regime = .classicalLimit ∧
            framework.transformationFunctionCorrespondsToActionPhaseAt
              localAmplitude action framework.finiteInterval system
                .finiteQuantumInterval
  intermediateCompositionCalculatedAt :=
    fun composed localAmplitude partition intermediate system regime =>
      composed = framework.transformationFunction ∧
        localAmplitude = framework.transformationFunction ∧
          partition = framework.intervalPartition ∧
            intermediate = framework.intermediateConfiguration ∧
              system = framework.system ∧ regime = .classicalLimit ∧
                framework.transformationFunctionCompositionCalculatedAt
                  composed partition framework.initialConfiguration
                    intermediate framework.finalConfiguration system
                      .finiteQuantumInterval
  composedAmplitudeRepresentsEndpointTransitionAt :=
    fun composed initial final system regime =>
      composed = framework.transformationFunction ∧
        initial = framework.initialConfiguration ∧
          final = framework.finalConfiguration ∧
            system = framework.system ∧ regime = .classicalLimit ∧
              framework.composedFunctionEqualsEndpointFunctionAt
                composed framework.intervalPartition framework.finiteInterval
                  system .finiteQuantumInterval
  zeroParameterLimitAt := fun system regime =>
    system = framework.system ∧ regime = .classicalLimit ∧
      framework.planckConstantTendsToZeroAt system regime
  nonstationaryContributionsCancelAt :=
    fun composed partition system regime =>
      composed = framework.transformationFunction ∧
        partition = framework.intervalPartition ∧
          system = framework.system ∧ regime = .classicalLimit ∧
            framework.nonstationaryPhasesCancelAt
              composed partition system regime
  stationaryContributionCalculatedAt :=
    fun history action partition system regime =>
      history = framework.intervalPartition ∧ action = framework.action ∧
        partition = framework.intervalPartition ∧
          system = framework.system ∧ regime = .classicalLimit ∧
            framework.stationaryPhaseConfigurationsCalculatedAt
              partition action system regime
  stationaryContributionRepresentsStationaryActionAt :=
    fun history action system regime =>
      history = framework.intervalPartition ∧ action = framework.action ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.stationaryPhaseRepresentsStationaryActionAt
            history action system regime
  stationaryHistoryAt := fun history action system regime =>
    history = framework.intervalPartition ∧ action = framework.action ∧
      system = framework.system ∧ regime = .classicalLimit ∧
        framework.classicalActionPrincipleRecoveredAt action system regime

def selectedActionPhaseCompositionModel
    (framework : Framework T) :
    ActionPhaseCompositionModel
      T.System T.Configuration T.Partition T.Partition T.Action
        T.TransformationFunction T.TransformationFunction Regime :=
  framework.selectedActionPhaseCompositionContext.selectedModel

theorem action_phase_composition_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedActionPhaseCompositionContext
      |>.SelectedActionPhaseSemanticsAt
        framework.selectedActionPhaseCompositionModel :=
  rfl

/--
The source derivation retains the ordered contact analogy, finite action
phase, intermediate-coordinate composition, and exact zero-parameter
stationary-action calculation, but no shared or paper-level terminal result.
-/
def diracActionPhaseDerivationObtains
    (framework : Framework T) : DiracActionPhaseDerivation -> Prop
  | .transformationFunctionStationaryAction =>
      framework.ContactTransformationSetup ∧
        framework.ContactTransformationCalculation ∧
          framework.ContactAnalogyBridge ∧
            framework.ActionPhaseSetup ∧
              framework.ActionPhaseCalculation ∧
                framework.TransformationCompositionSetup ∧
                  framework.TransformationCompositionCalculation ∧
                    framework.ClassicalLimitSetup ∧
                      framework.StationaryPhaseCalculation ∧
                        framework.StationaryActionBridge

/--
The paper-local premises needed to ground the shared model before using any
action-phase, composition, cancellation, or stationary-action output.
-/
def SharedActionPhaseGroundingSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .classicalLimit ∧
    framework.quantumSystemAt framework.system .classicalLimit ∧
      framework.endpointDynamicsIsContactTransformationAt
          framework.initialConfiguration framework.initialMomentum
            framework.finalConfiguration framework.finalMomentum
              framework.finiteInterval framework.system
                .finiteQuantumInterval ∧
        framework.partitionDividesIntervalAt
            framework.intervalPartition framework.finiteInterval
              framework.system .finiteQuantumInterval ∧
          framework.intermediateConfigurationIntegratedAt
              framework.intervalPartition framework.intermediateConfiguration
                framework.system .finiteQuantumInterval ∧
            framework.planckConstantTendsToZeroAt
              framework.system .classicalLimit

theorem paper_setups_supply_shared_action_phase_grounding_setup
    (framework : Framework T)
    (actionSetup : framework.ActionPhaseSetup)
    (compositionSetup : framework.TransformationCompositionSetup)
    (classicalSetup : framework.ClassicalLimitSetup) :
    framework.SharedActionPhaseGroundingSetup :=
  ⟨classicalSetup.1, classicalSetup.2.1, actionSetup.2.1,
    compositionSetup.1, compositionSetup.2, classicalSetup.2.2⟩

theorem paper_setups_realize_shared_selected_action_phase_setup
    (framework : Framework T)
    (groundingSetup : framework.SharedActionPhaseGroundingSetup) :
    framework.selectedActionPhaseCompositionContext
      |>.SelectedActionPhaseCompositionSetupAt
        framework.selectedActionPhaseCompositionModel := by
  rcases groundingSetup with
    ⟨classicalValid, quantumSystem, endpointDynamics, partition, intermediate,
      zeroLimit⟩
  exact
    ⟨framework.action_phase_composition_model_retains_paper_semantics,
      ⟨⟨⟨rfl, rfl, classicalValid⟩,
          ⟨rfl, rfl, quantumSystem⟩,
          ⟨rfl, rfl, rfl, rfl, endpointDynamics⟩,
          ⟨rfl, rfl, rfl, rfl, partition, intermediate⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, partition, endpointDynamics⟩⟩,
        ⟨rfl, rfl, zeroLimit⟩⟩⟩

def selectedActionPhaseCompositionInterpretation
    (framework : Framework T) :
    ActionPhaseCompositionInterpretation
      Theory World T.System T.Configuration T.Partition T.Partition T.Action
        T.TransformationFunction T.TransformationFunction Regime where
  theoryUsesActionPhaseModel := fun theory model =>
    theory = .quantumLagrangianAnalogy ∧
      framework.theoryUsesSystem theory model.system
  actionPhaseModelRepresentsWorld := fun model world =>
    world = .selectedQuantumProcess ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .quantumLagrangianAnalogy ∧
      (framework.selectedActionPhaseCompositionContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedQuantumProcess ∧
      (framework.selectedActionPhaseCompositionContext
        |>.SharedClaimHoldsAt model claim)

theorem dirac_routes_make_shared_action_phase_route_applicable
    (framework : Framework T)
    (actionPhase : framework.EstablishedActionPhaseCorrespondence)
    (composition : framework.EstablishedTransformationComposition)
    (classical : framework.EstablishedClassicalActionLimit) :
    framework.selectedActionPhaseCompositionContext
      |>.ActionPhaseCompositionRouteApplicableAt
        framework.selectedActionPhaseCompositionModel := by
  rcases actionPhase with
    ⟨_contact, actionSetup, actionCalculation, _finiteValidityResult,
      _endpointResult, _integralResult, finitePhase, _shortValid,
      _shortInterval, _endpointLagrangian, _shortPhase, _equationEight,
      _equationNine⟩
  rcases actionSetup with
    ⟨_finiteValid, endpointDynamics, actionIntegral⟩
  rcases composition with
    ⟨_actionResult, compositionSetup, compositionCalculation,
      _partitionResult, _intermediateResult, additive, composed, endpoint,
      _equationEleven⟩
  rcases compositionSetup with ⟨partition, intermediate⟩
  rcases classical with
    ⟨paperComposition, classicalSetup, stationaryCalculation,
      stationaryBridge, _zeroLimitResult, _cancellationResult,
      _stationaryResult, stationaryIdentification, recovered,
      _stationaryFormula⟩
  have paperClassicalSetup := classicalSetup
  rcases classicalSetup with
    ⟨classicalValid, quantumSystem, zeroLimit⟩
  have sharedSetup :
      framework.selectedActionPhaseCompositionContext
        |>.ActionPhaseSetupAt
          framework.selectedActionPhaseCompositionModel :=
    ⟨⟨rfl, rfl, classicalValid⟩,
      ⟨rfl, rfl, quantumSystem⟩,
      ⟨rfl, rfl, rfl, rfl, endpointDynamics⟩,
      ⟨rfl, rfl, rfl, rfl, partition, intermediate⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, partition, endpointDynamics⟩⟩
  have sharedActionPhase :
      framework.selectedActionPhaseCompositionContext
        |>.ActionPhaseCalculationAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, actionIntegral⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, finitePhase⟩⟩
  have sharedComposition :
      framework.selectedActionPhaseCompositionContext
        |>.IntermediateCompositionCalculationAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup _assigned _phase
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, additive⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, composed⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, endpoint⟩⟩
  have sharedClassicalSetup :
      framework.selectedActionPhaseCompositionContext
        |>.ClassicalLimitSetupAt
          framework.selectedActionPhaseCompositionModel :=
    ⟨sharedSetup, ⟨rfl, rfl, zeroLimit⟩⟩
  have sharedStationaryPhase :
      framework.selectedActionPhaseCompositionContext
        |>.StationaryPhaseCalculationAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup _phase _composition
    exact
      ⟨⟨rfl, rfl, rfl, rfl,
          (stationaryCalculation paperComposition paperClassicalSetup).1⟩,
        ⟨rfl, rfl, rfl, rfl, rfl,
          (stationaryCalculation paperComposition paperClassicalSetup).2.1⟩⟩
  have sharedStationaryAction :
      framework.selectedActionPhaseCompositionContext
        |>.StationaryActionBridgeAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup _stationary
    exact
      ⟨⟨rfl, rfl, rfl, rfl, stationaryIdentification⟩,
        ⟨rfl, rfl, rfl, rfl, recovered⟩⟩
  exact
    framework.selectedActionPhaseCompositionContext
      |>.setup_and_calculations_make_action_phase_route_applicable
        framework.action_phase_composition_model_retains_paper_semantics
          sharedSetup sharedActionPhase sharedComposition sharedClassicalSetup
            sharedStationaryPhase sharedStationaryAction

/--
Dirac's journal pp. 65-70 source chain constructs the shared action-phase
route from granular setup, calculation, and physical-analogy premises without
accepting any of the three paper-level terminal results.
-/
theorem dirac_source_inputs_make_shared_action_phase_route_applicable
    (framework : Framework T)
    (contactSetup : framework.ContactTransformationSetup)
    (contactCalculation : framework.ContactTransformationCalculation)
    (contactBridge : framework.ContactAnalogyBridge)
    (actionSetup : framework.ActionPhaseSetup)
    (actionCalculation : framework.ActionPhaseCalculation)
    (compositionSetup : framework.TransformationCompositionSetup)
    (compositionCalculation : framework.TransformationCompositionCalculation)
    (classicalSetup : framework.ClassicalLimitSetup)
    (stationaryCalculation : framework.StationaryPhaseCalculation)
    (stationaryBridge : framework.StationaryActionBridge) :
    framework.selectedActionPhaseCompositionContext
      |>.ActionPhaseCompositionRouteApplicableAt
        framework.selectedActionPhaseCompositionModel := by
  have contact :=
    framework.ordered_mixed_representation_establishes_contact_analogy
      contactSetup contactCalculation contactBridge
  have actionPhase :=
    framework.endpoint_contact_transformation_establishes_action_phase
      contact actionSetup actionCalculation
  have composition :=
    framework.intermediate_configuration_integration_establishes_composition
      actionPhase compositionSetup compositionCalculation
  have classical :=
    framework.stationary_phase_recovers_classical_action_principle
      composition classicalSetup stationaryCalculation stationaryBridge
  exact
    framework.dirac_routes_make_shared_action_phase_route_applicable
      actionPhase composition classical

/--
Dirac's source inputs execute the shared route to give the ordinary
stationary-action explanation without requiring paper provenance or consuming
an established action-phase, composition, classical-limit, or shared endpoint.
-/
theorem dirac_source_inputs_realize_structural_stationary_action_recovery
    (framework : Framework T)
    (contactSetup : framework.ContactTransformationSetup)
    (contactCalculation : framework.ContactTransformationCalculation)
    (contactBridge : framework.ContactAnalogyBridge)
    (actionSetup : framework.ActionPhaseSetup)
    (actionCalculation : framework.ActionPhaseCalculation)
    (compositionSetup : framework.TransformationCompositionSetup)
    (compositionCalculation : framework.TransformationCompositionCalculation)
    (classicalSetup : framework.ClassicalLimitSetup)
    (stationaryCalculation : framework.StationaryPhaseCalculation)
    (stationaryBridge : framework.StationaryActionBridge) :
    framework.selectedActionPhaseCompositionContext
      |>.DirectStructuralStationaryActionRecoveryExplanationAt
        framework.selectedActionPhaseCompositionModel := by
  exact
    framework.selectedActionPhaseCompositionContext
      |>.applicable_route_realizes_structural_stationary_action_recovery
        framework.selectedActionPhaseCompositionModel
        (framework.dirac_source_inputs_make_shared_action_phase_route_applicable
          contactSetup contactCalculation contactBridge actionSetup
            actionCalculation compositionSetup compositionCalculation
              classicalSetup stationaryCalculation stationaryBridge)

/--
Dirac's typed transformation-function derivation refines the ordinary
explanation without identifying it with Feynman's path-amplitude route.
-/
theorem
    dirac_source_inputs_realize_source_structural_stationary_action_recovery
    (framework : Framework T)
    (contactSetup : framework.ContactTransformationSetup)
    (contactCalculation : framework.ContactTransformationCalculation)
    (contactBridge : framework.ContactAnalogyBridge)
    (actionSetup : framework.ActionPhaseSetup)
    (actionCalculation : framework.ActionPhaseCalculation)
    (compositionSetup : framework.TransformationCompositionSetup)
    (compositionCalculation : framework.TransformationCompositionCalculation)
    (classicalSetup : framework.ClassicalLimitSetup)
    (stationaryCalculation : framework.StationaryPhaseCalculation)
    (stationaryBridge : framework.StationaryActionBridge) :
    framework.selectedActionPhaseCompositionContext
      |>.DirectSourceStructuralStationaryActionRecoveryExplanationAt
        framework.selectedActionPhaseCompositionModel
        .transformationFunctionStationaryAction
        framework.diracActionPhaseDerivationObtains := by
  exact
    framework.selectedActionPhaseCompositionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_stationary_action_recovery
        framework.selectedActionPhaseCompositionModel
        DiracActionPhaseDerivation.transformationFunctionStationaryAction
        framework.diracActionPhaseDerivationObtains
        ⟨contactSetup, contactCalculation, contactBridge, actionSetup,
          actionCalculation, compositionSetup, compositionCalculation,
          classicalSetup, stationaryCalculation, stationaryBridge⟩
        (framework.dirac_source_inputs_make_shared_action_phase_route_applicable
          contactSetup contactCalculation contactBridge actionSetup
            actionCalculation compositionSetup compositionCalculation
              classicalSetup stationaryCalculation stationaryBridge)

theorem dirac_routes_establish_shared_action_phase_composition
    (framework : Framework T)
    (actionPhase : framework.EstablishedActionPhaseCorrespondence)
    (composition : framework.EstablishedTransformationComposition)
    (classical : framework.EstablishedClassicalActionLimit) :
    framework.selectedActionPhaseCompositionContext
      |>.EstablishedActionPhaseCompositionAt
        framework.selectedActionPhaseCompositionModel :=
  framework.selectedActionPhaseCompositionContext
    |>.applicable_route_establishes_action_phase_composition
      (framework.dirac_routes_make_shared_action_phase_route_applicable
        actionPhase composition classical)

/--
Dirac's journal pp. 68-70 route supplies one inhabited action-phase,
composition, and stationary-action model, not merely implication-valued
calculation contracts.
-/
theorem dirac_routes_exhibit_nonvacuous_shared_action_phase_composition
    (framework : Framework T)
    (actionPhase : framework.EstablishedActionPhaseCorrespondence)
    (composition : framework.EstablishedTransformationComposition)
    (classical : framework.EstablishedClassicalActionLimit) :
    framework.selectedActionPhaseCompositionModel
      |>.NonvacuousActionPhaseCompositionAt :=
  framework.selectedActionPhaseCompositionContext
    |>.established_action_phase_exhibits_nonvacuous_action_phase_composition
      (framework.dirac_routes_establish_shared_action_phase_composition
        actionPhase composition classical)

/--
Dirac's explicit `h -> 0` stationary-action branch realizes the neutral
controlled-classical-recovery contract. His finite-small-`h` approximate
stationary selection remains a separate paper-local result.
-/
theorem dirac_zero_parameter_limit_realizes_controlled_classical_recovery
    (framework : Framework T)
    (actionPhase : framework.EstablishedActionPhaseCorrespondence)
    (composition : framework.EstablishedTransformationComposition)
    (classical : framework.EstablishedClassicalActionLimit) :
    framework.selectedActionPhaseCompositionModel
      |>.DirectZeroLimitClassicalRecoveryAt :=
  framework.selectedActionPhaseCompositionContext
    |>.established_action_phase_realizes_zero_limit_classical_recovery
      (framework.dirac_routes_establish_shared_action_phase_composition
        actionPhase composition classical)

theorem action_phase_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (groundingSetup : framework.SharedActionPhaseGroundingSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedActionPhaseCompositionContext
      |>.TheoryModelGroundingAt
        framework.selectedActionPhaseCompositionInterpretation
          .quantumLagrangianAnalogy .selectedQuantumProcess
            framework.selectedActionPhaseCompositionModel := by
  apply
    framework.selectedActionPhaseCompositionContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedActionPhaseCompositionInterpretation
  · exact framework.paper_setups_realize_shared_selected_action_phase_setup
      groundingSetup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem dirac_routes_establish_grounded_shared_action_phase_composition
    (framework : Framework T)
    (groundingSetup : framework.SharedActionPhaseGroundingSetup)
    (actionPhase : framework.EstablishedActionPhaseCorrespondence)
    (composition : framework.EstablishedTransformationComposition)
    (classical : framework.EstablishedClassicalActionLimit)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedActionPhaseCompositionContext
      |>.TheoryModelGroundedActionPhaseCompositionAt
        framework.selectedActionPhaseCompositionInterpretation
          .quantumLagrangianAnalogy .selectedQuantumProcess
            framework.selectedActionPhaseCompositionModel := by
  apply
    framework.selectedActionPhaseCompositionContext
      |>.established_action_phase_and_grounding_establish_grounded_result
        framework.selectedActionPhaseCompositionInterpretation
  · exact framework.dirac_routes_establish_shared_action_phase_composition
      actionPhase composition classical
  · exact framework.action_phase_model_inputs_establish_theory_model_grounding
      groundingSetup grounding

theorem grounded_dirac_action_phase_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedActionPhaseCompositionContext
        |>.TheoryModelGroundedActionPhaseCompositionAt
          framework.selectedActionPhaseCompositionInterpretation
            .quantumLagrangianAnalogy .selectedQuantumProcess
              framework.selectedActionPhaseCompositionModel) :
    forall claim : ActionPhaseCompositionClaim,
      ((framework.selectedActionPhaseCompositionContext
        |>.toTheoryModelContext
          framework.selectedActionPhaseCompositionInterpretation)
        |>.theoryEntails
          (ActionPhaseCompositionContext.actionPhaseTheoryAt
            Theory.quantumLagrangianAnalogy
              framework.selectedActionPhaseCompositionModel) claim ()) ∧
        ((framework.selectedActionPhaseCompositionContext
          |>.toTheoryModelContext
            framework.selectedActionPhaseCompositionInterpretation)
          |>.trueIn
            (ActionPhaseCompositionContext.actionPhaseWorldAt
              World.selectedQuantumProcess
                framework.selectedActionPhaseCompositionModel) claim ()) :=
  framework.selectedActionPhaseCompositionContext
    |>.grounded_action_phase_transfers_all_claims_to_theory_and_world
      framework.selectedActionPhaseCompositionInterpretation grounded

namespace Countermodels

structure ContactTransformationReadout where
  planckValue : Real
  generatorValue : Real
  transformationValue : Complex
  initialMomentumValue : Real
  finalMomentumValue : Real
  initialGeneratorDerivativeValue : Real
  finalGeneratorDerivativeValue : Real
  orderingDefectValue : Real

def HasTransformationPhaseAt
    (readout : ContactTransformationReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.transformationValue =
      Complex.exp
        (Complex.I * (readout.generatorValue : Complex) /
          (readout.planckValue : Complex))

def HasOrderedMomentumDerivativesAt
    (readout : ContactTransformationReadout) : Prop :=
  readout.orderingDefectValue = 0 ∧
    readout.initialMomentumValue =
      readout.initialGeneratorDerivativeValue ∧
        readout.finalMomentumValue =
          -readout.finalGeneratorDerivativeValue

noncomputable def phaseWithoutOrderedDerivatives :
    ContactTransformationReadout where
  planckValue := 1
  generatorValue := 0
  transformationValue := 1
  initialMomentumValue := 1
  finalMomentumValue := 0
  initialGeneratorDerivativeValue := 0
  finalGeneratorDerivativeValue := 0
  orderingDefectValue := 1

theorem phase_form_alone_does_not_supply_contact_transformation_calculation :
    HasTransformationPhaseAt phaseWithoutOrderedDerivatives ∧
      ¬HasOrderedMomentumDerivativesAt phaseWithoutOrderedDerivatives := by
  norm_num [HasTransformationPhaseAt, HasOrderedMomentumDerivativesAt,
    phaseWithoutOrderedDerivatives]

noncomputable def diracPhaseWithoutCompositionReadout :
    ActionPhaseCompositionBoundaryReadout where
  planckValue := 1
  actionValue := 0
  phaseNormalizationValue := 1
  localAmplitudeValue := 1
  composedEndpointAmplitudeValue := 0
  intermediateCompositionValue := 1

theorem action_phase_does_not_by_itself_supply_composition_integral :
    diracPhaseWithoutCompositionReadout.HasLocalActionPhaseAt ∧
      ¬diracPhaseWithoutCompositionReadout.HasIntermediateCompositionAt := by
  norm_num [ActionPhaseCompositionBoundaryReadout.HasLocalActionPhaseAt,
    ActionPhaseCompositionBoundaryReadout.HasIntermediateCompositionAt,
    diracPhaseWithoutCompositionReadout]

structure ActionEndpointScopeReadout where
  planckValue : Real
  finiteActionValue : Real
  finiteNormalizationValue : Complex
  finiteTransformationValue : Complex
  timeStepValue : Real
  endpointLagrangianValue : Real
  infinitesimalNormalizationValue : Complex
  infinitesimalTransformationValue : Complex

def HasFiniteActionPhaseAt
    (readout : ActionEndpointScopeReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.finiteNormalizationValue ≠ 0 ∧
      readout.finiteTransformationValue =
        readout.finiteNormalizationValue *
          Complex.exp
            (Complex.I * (readout.finiteActionValue : Complex) /
              (readout.planckValue : Complex))

def HasInfinitesimalEndpointLagrangianPhaseAt
    (readout : ActionEndpointScopeReadout) : Prop :=
  0 < readout.timeStepValue ∧
    readout.infinitesimalNormalizationValue ≠ 0 ∧
      readout.infinitesimalTransformationValue =
        readout.infinitesimalNormalizationValue *
          Complex.exp
            (Complex.I *
                ((readout.endpointLagrangianValue *
                  readout.timeStepValue : Real) : Complex) /
              (readout.planckValue : Complex))

noncomputable def finitePhaseWithoutEndpointForm :
    ActionEndpointScopeReadout where
  planckValue := 1
  finiteActionValue := 0
  finiteNormalizationValue := 1
  finiteTransformationValue := 1
  timeStepValue := 1 / 10
  endpointLagrangianValue := 0
  infinitesimalNormalizationValue := 1
  infinitesimalTransformationValue := 0

theorem finite_action_phase_does_not_supply_infinitesimal_endpoint_form :
    HasFiniteActionPhaseAt finitePhaseWithoutEndpointForm ∧
      ¬HasInfinitesimalEndpointLagrangianPhaseAt
        finitePhaseWithoutEndpointForm := by
  norm_num [HasFiniteActionPhaseAt,
    HasInfinitesimalEndpointLagrangianPhaseAt,
    finitePhaseWithoutEndpointForm]

structure ClassicalQuantumCancellationReadout where
  stationarityResidualValue : Real
  planckValue : Real
  nonstationaryActionVariationValue : Real
  cancellationResidualValue : Real
  cancellationToleranceValue : Real

def HasStationaryActionAt
    (readout : ClassicalQuantumCancellationReadout) : Prop :=
  readout.stationarityResidualValue = 0

def HasQuantumPhaseCancellationAt
    (readout : ClassicalQuantumCancellationReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.planckValue <
      |readout.nonstationaryActionVariationValue| ∧
        0 ≤ readout.cancellationToleranceValue ∧
          |readout.cancellationResidualValue| ≤
            readout.cancellationToleranceValue

noncomputable def stationaryActionWithoutCancellation :
    ClassicalQuantumCancellationReadout where
  stationarityResidualValue := 0
  planckValue := 1
  nonstationaryActionVariationValue := 2
  cancellationResidualValue := 1
  cancellationToleranceValue := 1 / 10

theorem stationary_action_does_not_reconstruct_quantum_phase_cancellation :
    HasStationaryActionAt stationaryActionWithoutCancellation ∧
      ¬HasQuantumPhaseCancellationAt stationaryActionWithoutCancellation := by
  norm_num [HasStationaryActionAt, HasQuantumPhaseCancellationAt,
    stationaryActionWithoutCancellation]

def diracFiniteSmallActionPhaseModel :
    ActionPhaseCompositionModel Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  initialConfiguration := ()
  intermediateConfiguration := ()
  finalConfiguration := ()
  history := ()
  partition := ()
  action := ()
  localAmplitude := ()
  composedAmplitude := ()
  regime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  endpointsSelectedAt := fun _ _ _ _ => True
  partitionSelectsIntermediateAt := fun _ _ _ _ => True
  historyConnectsEndpointsAt := fun _ _ _ _ _ => True
  actionAssignedToHistoryAt := fun _ _ _ _ => True
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => True
  localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => True
  intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => True
  composedAmplitudeRepresentsEndpointTransitionAt := fun _ _ _ _ _ => True
  zeroParameterLimitAt := fun _ _ => False
  nonstationaryContributionsCancelAt := fun _ _ _ _ => True
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => True
  stationaryContributionRepresentsStationaryActionAt := fun _ _ _ _ => False
  stationaryHistoryAt := fun _ _ _ _ => False

noncomputable def diracFiniteSmallActionPhaseReadout :
    ActionPhaseLimitBoundaryReadout Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  initialConfiguration := ()
  intermediateConfiguration := ()
  finalConfiguration := ()
  history := ()
  partition := ()
  action := ()
  localAmplitude := ()
  composedAmplitude := ()
  regime := ()
  finitePlanckValue := 1 / 100
  actionScaleValue := 1
  nonstationaryActionVariationValue := 1
  cancellationResidualValue := 1 / 100
  finiteStationarityResidualValue := 1 / 100
  approximationToleranceValue := 1 / 100
  limitPlanckValue := 1 / 100
  limitStationarityResidualValue := 1 / 100

theorem finite_small_planck_approximation_does_not_supply_zero_limit_action_principle :
    diracFiniteSmallActionPhaseModel.MatchesActionPhaseLimitBoundaryAt
        diracFiniteSmallActionPhaseReadout ∧
      diracFiniteSmallActionPhaseReadout.HasFiniteSmallStationaryPhaseAt ∧
        ¬diracFiniteSmallActionPhaseReadout.HasZeroParameterStationaryActionAt ∧
          ¬diracFiniteSmallActionPhaseModel.zeroParameterLimitAt
            diracFiniteSmallActionPhaseModel.system
              diracFiniteSmallActionPhaseModel.regime ∧
            ¬diracFiniteSmallActionPhaseModel.NonvacuousActionPhaseCompositionAt := by
  norm_num [ActionPhaseCompositionModel.MatchesActionPhaseLimitBoundaryAt,
    ActionPhaseLimitBoundaryReadout.HasFiniteSmallStationaryPhaseAt,
    ActionPhaseLimitBoundaryReadout.HasZeroParameterStationaryActionAt,
    ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    diracFiniteSmallActionPhaseModel, diracFiniteSmallActionPhaseReadout]

structure FieldBoundaryPhaseReadout where
  planckValue : Real
  boundaryActionValue : Real
  phaseNormalizationValue : Complex
  boundaryFunctionalValue : Complex
  spacetimeDimensionValue : Nat
  boundaryComponentCountValue : Nat
  spacelikeMarginValue : Real

def HasFieldActionPhaseAt
    (readout : FieldBoundaryPhaseReadout) : Prop :=
  readout.spacetimeDimensionValue = 4 ∧
    0 < readout.planckValue ∧
      readout.phaseNormalizationValue ≠ 0 ∧
        readout.boundaryFunctionalValue =
          readout.phaseNormalizationValue *
            Complex.exp
              (Complex.I * (readout.boundaryActionValue : Complex) /
                (readout.planckValue : Complex))

def HasExpectedNonTransformationScopeAt
    (readout : FieldBoundaryPhaseReadout) : Prop :=
  readout.boundaryComponentCountValue ≠ 2 ∨
    readout.spacelikeMarginValue ≤ 0

noncomputable def fieldPhaseOnSeparatedSurfaces :
    FieldBoundaryPhaseReadout where
  planckValue := 1
  boundaryActionValue := 0
  phaseNormalizationValue := 1
  boundaryFunctionalValue := 1
  spacetimeDimensionValue := 4
  boundaryComponentCountValue := 2
  spacelikeMarginValue := 1

theorem field_action_phase_does_not_supply_expected_nontransformation_scope :
    HasFieldActionPhaseAt fieldPhaseOnSeparatedSurfaces ∧
      ¬HasExpectedNonTransformationScopeAt
        fieldPhaseOnSeparatedSurfaces := by
  norm_num [HasFieldActionPhaseAt, HasExpectedNonTransformationScopeAt,
    fieldPhaseOnSeparatedSurfaces]

structure BoundaryProbabilityReadout where
  boundaryComponentCountValue : Nat
  timeSeparationValue : Real
  spacelikeMarginValue : Real
  generalizedAmplitudeValue : Complex
  relativeProbabilityValue : Real
  conditionalProbabilityValue : Real

def HasGeneralizedRelativeProbabilityAt
    (readout : BoundaryProbabilityReadout) : Prop :=
  readout.relativeProbabilityValue =
    Complex.normSq readout.generalizedAmplitudeValue

def HasConditionalTimeOrderedProbabilityAt
    (readout : BoundaryProbabilityReadout) : Prop :=
  readout.boundaryComponentCountValue = 2 ∧
    0 < readout.timeSeparationValue ∧
      0 < readout.spacelikeMarginValue ∧
        readout.conditionalProbabilityValue =
          Complex.normSq readout.generalizedAmplitudeValue

def arbitraryBoundaryProbabilityReadout :
    BoundaryProbabilityReadout where
  boundaryComponentCountValue := 1
  timeSeparationValue := 0
  spacelikeMarginValue := 0
  generalizedAmplitudeValue := 1
  relativeProbabilityValue := 1
  conditionalProbabilityValue := 0

theorem generalized_boundary_function_does_not_always_have_conditional_reading :
    HasGeneralizedRelativeProbabilityAt
        arbitraryBoundaryProbabilityReadout ∧
      ¬HasConditionalTimeOrderedProbabilityAt
        arbitraryBoundaryProbabilityReadout := by
  norm_num [HasGeneralizedRelativeProbabilityAt,
    HasConditionalTimeOrderedProbabilityAt,
    arbitraryBoundaryProbabilityReadout, Complex.normSq]

structure ActionPhaseGroundingReadout where
  phaseCompositionResidualValue : Real
  stationaryActionResidualValue : Real
  theoryPredictionValue : Real
  worldObservationValue : Real
  observationToleranceValue : Real

def HasCompleteTechnicalRouteAt
    (readout : ActionPhaseGroundingReadout) : Prop :=
  readout.phaseCompositionResidualValue = 0 ∧
    readout.stationaryActionResidualValue = 0

def HasTheoryWorldGroundingAt
    (readout : ActionPhaseGroundingReadout) : Prop :=
  0 ≤ readout.observationToleranceValue ∧
    |readout.theoryPredictionValue - readout.worldObservationValue| ≤
      readout.observationToleranceValue

def technicalRouteWithoutGrounding : ActionPhaseGroundingReadout where
  phaseCompositionResidualValue := 0
  stationaryActionResidualValue := 0
  theoryPredictionValue := 0
  worldObservationValue := 1
  observationToleranceValue := 0

def groundingWithoutTechnicalRoute : ActionPhaseGroundingReadout where
  phaseCompositionResidualValue := 1
  stationaryActionResidualValue := 1
  theoryPredictionValue := 1
  worldObservationValue := 1
  observationToleranceValue := 0

theorem technical_completion_does_not_supply_theory_world_grounding :
    HasCompleteTechnicalRouteAt technicalRouteWithoutGrounding ∧
      ¬HasTheoryWorldGroundingAt technicalRouteWithoutGrounding := by
  norm_num [HasCompleteTechnicalRouteAt, HasTheoryWorldGroundingAt,
    technicalRouteWithoutGrounding]

theorem theory_world_grounding_does_not_reconstruct_technical_route :
    HasTheoryWorldGroundingAt groundingWithoutTechnicalRoute ∧
      ¬HasCompleteTechnicalRouteAt groundingWithoutTechnicalRoute := by
  norm_num [HasCompleteTechnicalRouteAt, HasTheoryWorldGroundingAt,
    groundingWithoutTechnicalRoute]

end Countermodels

end Framework

end PhysicsLogic.Papers.Dirac1933
