import PhysicsLogic.Papers.Ozawa2003.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Ozawa's 2003 Measurement-Disturbance Argument

Prepared-state Robertson dispersion, apparatus error/disturbance, universal
correlations, the generalized inequality, independent-intervention product
bounds, a dependent transducer, and an unperformed optical proposal differ.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ozawa2003

open PhysicsLogic.Logic

namespace Fidelity

def formulationDependencySteps : List StepId :=
  [.deriveFormulationDistinction, .stateFormulationSetup,
    .supplySequentialAssessment]

def operationalDefinitionsDependencySteps : List StepId :=
  [.deriveOperationalDefinitions, .stateMeasurementSetup,
    .supplyDefinitionsCalculation]

def universalSetupDependencySteps : List StepId :=
  [.deriveUniversalSetup] ++ operationalDefinitionsDependencySteps ++
    [.stateUniversalLocalSetup]

def universalTradeoffDependencySteps : List StepId :=
  [.deriveUniversalTradeoff] ++ universalSetupDependencySteps ++
    [.supplyUniversalCalculation]

def universalFormulaDependencySteps : List StepId :=
  [.retainUniversalFormula] ++ universalSetupDependencySteps ++
    [.supplyUniversalCalculation]

def independentInterventionSetupDependencySteps : List StepId :=
  [.deriveIndependentSetup] ++ universalTradeoffDependencySteps ++
    [.stateIndependentLocalSetup]

def independentProductDependencySteps : List StepId :=
  [.deriveIndependentProductLaw] ++
    independentInterventionSetupDependencySteps ++
    [.supplyIndependentCalculation]

def independentProductFormulaDependencySteps : List StepId :=
  [.retainIndependentProductFormula] ++
    independentInterventionSetupDependencySteps ++
    [.supplyIndependentCalculation]

def generalizedSetupDependencySteps : List StepId :=
  [.deriveGeneralizedSetup] ++ universalTradeoffDependencySteps ++
    [.stateGeneralizedLocalSetup]

def generalizedTradeoffDependencySteps : List StepId :=
  [.deriveGeneralizedTradeoff] ++ generalizedSetupDependencySteps ++
    [.supplyGeneralizedCalculation]

def generalizedFormulaDependencySteps : List StepId :=
  [.retainGeneralizedFormula] ++ generalizedSetupDependencySteps ++
    [.supplyGeneralizedCalculation]

def baeSetupDependencySteps : List StepId :=
  [.deriveBaeSetup] ++ independentProductDependencySteps ++
    [.stateBaeLocalSetup]

def baeBenchmarkDependencySteps : List StepId :=
  [.deriveBaeBenchmark] ++ baeSetupDependencySteps ++ [.supplyBaeCalculation]

def transducerSetupDependencySteps : List StepId :=
  [.deriveTransducerSetup] ++ generalizedTradeoffDependencySteps ++
    [.stateTransducerLocalSetup]

def dependentTransducerDependencySteps : List StepId :=
  [.deriveDependentViolation] ++ transducerSetupDependencySteps ++
    [.supplyTransducerCalculation]

def opticalSetupDependencySteps : List StepId :=
  [.deriveOpticalSetup] ++ dependentTransducerDependencySteps ++
    [.stateOpticalLocalSetup]

def opticalProposalDependencySteps : List StepId :=
  [.deriveOpticalProposal] ++ opticalSetupDependencySteps ++
    [.supplyOpticalCalculation]

def completeScopedDependencySteps : List StepId :=
  [.combineCompleteResult, .deriveFormulationDistinction,
    .stateFormulationSetup, .supplySequentialAssessment,
    .deriveOperationalDefinitions, .stateMeasurementSetup,
    .supplyDefinitionsCalculation, .deriveUniversalTradeoff,
    .deriveUniversalSetup, .stateUniversalLocalSetup,
    .supplyUniversalCalculation, .deriveIndependentProductLaw,
    .deriveIndependentSetup, .stateIndependentLocalSetup,
    .supplyIndependentCalculation, .deriveGeneralizedTradeoff,
    .deriveGeneralizedSetup, .stateGeneralizedLocalSetup,
    .supplyGeneralizedCalculation, .deriveBaeBenchmark, .deriveBaeSetup,
    .stateBaeLocalSetup, .supplyBaeCalculation, .deriveDependentViolation,
    .deriveTransducerSetup, .stateTransducerLocalSetup,
    .supplyTransducerCalculation, .deriveOpticalProposal, .deriveOpticalSetup,
    .stateOpticalLocalSetup, .supplyOpticalCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .formulationSetup,
     expectedSteps := [.stateFormulationSetup] },
   { claim := .sequentialAssessment,
     expectedSteps := [.supplySequentialAssessment] },
   { claim := .formulationDistinction,
     expectedSteps := formulationDependencySteps },
   { claim := .measurementSetup, expectedSteps := [.stateMeasurementSetup] },
   { claim := .definitionsCalculation,
     expectedSteps := [.supplyDefinitionsCalculation] },
   { claim := .operationalDefinitions,
     expectedSteps := operationalDefinitionsDependencySteps },
   { claim := .universalLocalSetup,
     expectedSteps := [.stateUniversalLocalSetup] },
   { claim := .universalSetup, expectedSteps := universalSetupDependencySteps },
   { claim := .universalCalculation,
     expectedSteps := [.supplyUniversalCalculation] },
   { claim := .universalFormula,
     expectedSteps := universalFormulaDependencySteps },
   { claim := .universalTradeoff,
     expectedSteps := universalTradeoffDependencySteps },
   { claim := .independentLocalSetup,
     expectedSteps := [.stateIndependentLocalSetup] },
   { claim := .independentSetup,
     expectedSteps := independentInterventionSetupDependencySteps },
   { claim := .independentCalculation,
     expectedSteps := [.supplyIndependentCalculation] },
   { claim := .independentProductFormula,
     expectedSteps := independentProductFormulaDependencySteps },
   { claim := .independentProductLaw,
     expectedSteps := independentProductDependencySteps },
   { claim := .generalizedLocalSetup,
     expectedSteps := [.stateGeneralizedLocalSetup] },
   { claim := .generalizedSetup,
     expectedSteps := generalizedSetupDependencySteps },
   { claim := .generalizedCalculation,
     expectedSteps := [.supplyGeneralizedCalculation] },
   { claim := .generalizedFormula,
     expectedSteps := generalizedFormulaDependencySteps },
   { claim := .generalizedTradeoff,
     expectedSteps := generalizedTradeoffDependencySteps },
   { claim := .baeLocalSetup, expectedSteps := [.stateBaeLocalSetup] },
   { claim := .baeSetup, expectedSteps := baeSetupDependencySteps },
   { claim := .baeCalculation, expectedSteps := [.supplyBaeCalculation] },
   { claim := .baeBenchmark, expectedSteps := baeBenchmarkDependencySteps },
   { claim := .transducerLocalSetup,
     expectedSteps := [.stateTransducerLocalSetup] },
   { claim := .transducerSetup,
     expectedSteps := transducerSetupDependencySteps },
   { claim := .transducerCalculation,
     expectedSteps := [.supplyTransducerCalculation] },
   { claim := .dependentViolation,
     expectedSteps := dependentTransducerDependencySteps },
   { claim := .opticalLocalSetup,
     expectedSteps := [.stateOpticalLocalSetup] },
   { claim := .opticalSetup, expectedSteps := opticalSetupDependencySteps },
   { claim := .opticalCalculation,
     expectedSteps := [.supplyOpticalCalculation] },
   { claim := .opticalProposal,
     expectedSteps := opticalProposalDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .formulationSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .sequentialAssessment,
     expectedStatuses := [.paperDerivation] },
   { claim := .formulationDistinction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .measurementSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .definitionsCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .operationalDefinitions,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .universalLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .universalSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .universalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .universalFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .universalTradeoff,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .independentLocalSetup, expectedStatuses := [.definition] },
   { claim := .independentSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition] },
   { claim := .independentCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .independentProductFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition] },
   { claim := .independentProductLaw,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition] },
   { claim := .generalizedLocalSetup,
     expectedStatuses := [.importedResult] },
   { claim := .generalizedSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .generalizedCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .generalizedFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .generalizedTradeoff,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .baeLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .baeSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .definition] },
   { claim := .baeCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .baeBenchmark,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .definition] },
   { claim := .transducerLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .transducerSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .transducerCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .dependentViolation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .opticalLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .opticalSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .importedResult] },
   { claim := .opticalCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .opticalProposal,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .physicalPrinciple, .importedResult] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition,
       .importedResult, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .uncertaintyFormulations, expectedRoutes := [] },
   { route := .operationalDefinitions, expectedRoutes := [] },
   { route := .universalCorrelationTradeoff,
     expectedRoutes := [.operationalDefinitions] },
   { route := .independentIntervention,
     expectedRoutes := [.universalCorrelationTradeoff] },
   { route := .generalizedTradeoff,
     expectedRoutes := [.universalCorrelationTradeoff] },
   { route := .baeBenchmark, expectedRoutes := [.independentIntervention] },
   { route := .dependentTransducer,
     expectedRoutes := [.generalizedTradeoff] },
   { route := .opticalImplementation,
     expectedRoutes := [.dependentTransducer] },
   { route := .completeAssessment,
     expectedRoutes := [.uncertaintyFormulations, .operationalDefinitions,
       .universalCorrelationTradeoff, .independentIntervention,
       .generalizedTradeoff, .baeBenchmark, .dependentTransducer,
       .opticalImplementation] }]

open Framework.Countermodels
open TradeoffFormulaReadout.Countermodels

inductive BoundaryId where
  | namedTradeoffNotPrintedProductEquation
  | namedTradeoffNotPrintedUniversalEquation
  | namedTradeoffNotPrintedGeneralizedEquation
  | preparedStateDispersionNotDeviceErrorDisturbance
  | noiselessFollowupNotJointUnbiasedness
  | generalizedTradeoffNotProductOnlyLaw
  | universalCorrelationTradeoffNotProductOnlyLaw
  | linearInterventionNotIndependentIntervention
  | opticalProposalNotExperimentalConfirmation
  | errorFreeMeasurementNotDisturbanceFree
  | zeroPreparedDispersionNotZeroDeviceDisturbance
  | generalizedTradeoffNotIndependentIntervention
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedTradeoffNotPrintedProductEquation =>
      PaperFidelity.Separates
        (TradeoffFormulaReadout.Countermodels.NamedTradeoffOutputsAt
          TradeoffFormulaReadout.Countermodels.zeroTradeoffOutputs)
        (TradeoffFormulaReadout.Countermodels.zeroTradeoffOutputs
          |>.EquationTwoProductOnlyTradeoffAt)
  | .namedTradeoffNotPrintedUniversalEquation =>
      PaperFidelity.Separates
        (TradeoffFormulaReadout.Countermodels.NamedTradeoffOutputsAt
          TradeoffFormulaReadout.Countermodels.zeroTradeoffOutputs)
        (TradeoffFormulaReadout.Countermodels.zeroTradeoffOutputs
          |>.EquationFourteenUniversalCorrelationTradeoffAt)
  | .namedTradeoffNotPrintedGeneralizedEquation =>
      PaperFidelity.Separates
        (TradeoffFormulaReadout.Countermodels.NamedTradeoffOutputsAt
          TradeoffFormulaReadout.Countermodels.zeroTradeoffOutputs)
        (TradeoffFormulaReadout.Countermodels.zeroTradeoffOutputs
          |>.EquationFifteenGeneralizedTradeoffAt)
  | .preparedStateDispersionNotDeviceErrorDisturbance =>
      PaperFidelity.Separates
        preparedDispersionWithoutDeviceTradeoff.PreparedStateDispersionRelation
        preparedDispersionWithoutDeviceTradeoff.DeviceProductTradeoff
  | .noiselessFollowupNotJointUnbiasedness =>
      PaperFidelity.Separates
        noiselessButBiasedJointMeasurement.NoiselessFollowup
        noiselessButBiasedJointMeasurement.JointlyUnbiased
  | .generalizedTradeoffNotProductOnlyLaw =>
      PaperFidelity.Separates
        generalizedButNotProductTradeoff.EquationFifteenGeneralizedTradeoffAt
        generalizedButNotProductTradeoff.EquationTwoProductOnlyTradeoffAt
  | .universalCorrelationTradeoffNotProductOnlyLaw =>
      PaperFidelity.Separates
        (generalizedButNotProductTradeoff
          |>.EquationFourteenUniversalCorrelationTradeoffAt)
        generalizedButNotProductTradeoff.EquationTwoProductOnlyTradeoffAt
  | .linearInterventionNotIndependentIntervention =>
      PaperFidelity.Separates
        linearButObjectDependentIntervention.LinearInteraction
        linearButObjectDependentIntervention.IndependentIntervention
  | .opticalProposalNotExperimentalConfirmation =>
      PaperFidelity.Separates
        fiveStepProposalWithoutConfirmation.ImplementationProposed
        fiveStepProposalWithoutConfirmation.ExperimentallyConfirmed
  | .errorFreeMeasurementNotDisturbanceFree =>
      PaperFidelity.Separates
        (generalizedButNotProductTradeoff.EquationFifteenGeneralizedTradeoffAt ∧
          generalizedButNotProductTradeoff.error = 0)
        (generalizedButNotProductTradeoff.disturbance = 0)
  | .zeroPreparedDispersionNotZeroDeviceDisturbance =>
      PaperFidelity.Separates
        (generalizedButNotProductTradeoff.EquationFifteenGeneralizedTradeoffAt ∧
          generalizedButNotProductTradeoff.disturbedDispersion = 0)
        (generalizedButNotProductTradeoff.disturbance = 0)
  | .generalizedTradeoffNotIndependentIntervention =>
      PaperFidelity.Separates
        (generalizedButNotProductTradeoff.EquationFifteenGeneralizedTradeoffAt ∧
          linearButObjectDependentIntervention.LinearInteraction)
        linearButObjectDependentIntervention.IndependentIntervention

set_option maxRecDepth 250000 in
set_option maxHeartbeats 90000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedTradeoffNotPrintedProductEquation =>
      exact
        ⟨named_tradeoff_outputs_do_not_supply_equations_two_fourteen_and_fifteen.1,
          named_tradeoff_outputs_do_not_supply_equations_two_fourteen_and_fifteen.2.1⟩
  | namedTradeoffNotPrintedUniversalEquation =>
      exact
        ⟨named_tradeoff_outputs_do_not_supply_equations_two_fourteen_and_fifteen.1,
          named_tradeoff_outputs_do_not_supply_equations_two_fourteen_and_fifteen.2.2.1⟩
  | namedTradeoffNotPrintedGeneralizedEquation =>
      exact
        ⟨named_tradeoff_outputs_do_not_supply_equations_two_fourteen_and_fifteen.1,
          named_tradeoff_outputs_do_not_supply_equations_two_fourteen_and_fifteen.2.2.2⟩
  | preparedStateDispersionNotDeviceErrorDisturbance =>
      exact prepared_state_dispersion_does_not_supply_device_error_tradeoff
  | noiselessFollowupNotJointUnbiasedness =>
      exact noiseless_followup_does_not_force_joint_unbiasedness
  | generalizedTradeoffNotProductOnlyLaw =>
      exact
        ⟨product_only_violation_does_not_refute_generalized_tradeoff.2.2,
          product_only_violation_does_not_refute_generalized_tradeoff.1⟩
  | universalCorrelationTradeoffNotProductOnlyLaw =>
      exact
        ⟨product_only_violation_does_not_refute_generalized_tradeoff.2.1,
          product_only_violation_does_not_refute_generalized_tradeoff.1⟩
  | linearInterventionNotIndependentIntervention =>
      exact linear_interaction_does_not_force_independent_intervention
  | opticalProposalNotExperimentalConfirmation =>
      exact implementation_proposal_does_not_supply_experimental_confirmation
  | errorFreeMeasurementNotDisturbanceFree =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        TradeoffFormulaReadout.EquationFifteenGeneralizedTradeoffAt,
        TradeoffFormulaReadout.RmsAndMagnitudeDomainAt,
        generalizedButNotProductTradeoff]
  | zeroPreparedDispersionNotZeroDeviceDisturbance =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        TradeoffFormulaReadout.EquationFifteenGeneralizedTradeoffAt,
        TradeoffFormulaReadout.RmsAndMagnitudeDomainAt,
        generalizedButNotProductTradeoff]
  | generalizedTradeoffNotIndependentIntervention =>
      exact
        ⟨⟨product_only_violation_does_not_refute_generalized_tradeoff.2.2,
            linear_interaction_does_not_force_independent_intervention.1⟩,
          linear_interaction_does_not_force_independent_intervention.2⟩

theorem fidelity_certificate
    {T : OzawaTypes}
    (context : SemanticContext T)
    (formulation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uncertaintyFormulations)
    (definitions :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .operationalDefinitions)
    (universal :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelationTradeoff)
    (generalized :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedTradeoff)
    (independent :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .independentIntervention)
    (bae :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .baeBenchmark)
    (transducer :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dependentTransducer)
    (optical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .opticalImplementation)
    (complete :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact context.route_semantic_realization_is_exhaustive formulation definitions
    universal generalized independent bae transducer optical complete route.id

end Fidelity

end PhysicsLogic.Papers.Ozawa2003
