import PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for HughesRobinsonBeltranLopez1960

Selected galactic P2 anisotropy, distinct orientation scans, atomic and lithium nuclear readouts, finite model-dependent bounds, strict sensitivity improvement, and separately required theory-evidence transfer remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

open PhysicsLogic.Logic

namespace Fidelity

open HughesFramework.Countermodels

def atomicBoundDependencySteps : List StepId :=
  [.deriveAtomicBound, .stateModelSetup, .stateAtomicP2EnergyFormula, .stateAtomicSetup,
   .recordAtomicNull, .supplyAtomicCalculation]

def atomicReadoutDependencySteps : List StepId :=
  [.retainPrintedAtomicReadout, .deriveAtomicBound, .stateModelSetup,
   .stateAtomicP2EnergyFormula, .stateAtomicSetup, .recordAtomicNull,
   .supplyAtomicCalculation]

def oxygenReadoutDependencySteps : List StepId :=
  [.retainPrintedOxygenReadout, .recordOxygenComparison]

def signatureExclusionDependencySteps : List StepId :=
  [.deriveSignatureExclusion, .stateModelSetup, .stateNuclearSetup, .recordNuclearLine,
   .supplyNuclearSignatureCalculation]

def nuclearBoundDependencySteps : List StepId :=
  [.deriveNuclearBound, .stateModelSetup, .stateNuclearSetup, .recordNuclearLine,
   .deriveSignatureExclusion, .supplyNuclearSignatureCalculation,
   .supplyNuclearCalculation]

def nuclearReadoutDependencySteps : List StepId :=
  [.retainPrintedNuclearReadout, .deriveNuclearBound, .stateModelSetup,
   .stateNuclearSetup, .recordNuclearLine, .deriveSignatureExclusion,
   .supplyNuclearSignatureCalculation, .supplyNuclearCalculation]

def scopedAssessmentDependencySteps : List StepId :=
  [.deriveScopedAssessment, .deriveAtomicBound, .stateModelSetup,
   .stateAtomicP2EnergyFormula, .stateAtomicSetup, .recordAtomicNull,
   .supplyAtomicCalculation, .recordOxygenComparison, .deriveNuclearBound,
   .stateNuclearSetup, .recordNuclearLine, .deriveSignatureExclusion,
   .supplyNuclearSignatureCalculation, .supplyNuclearCalculation, .compareBounds,
   .stateExclusionBridge, .identifyBoundedModel, .retainScope]

def modelSupportDependencySteps : List StepId :=
  [.deriveModelSupport, .deriveScopedAssessment, .deriveAtomicBound, .stateModelSetup,
   .stateAtomicP2EnergyFormula, .stateAtomicSetup, .recordAtomicNull,
   .supplyAtomicCalculation, .recordOxygenComparison, .deriveNuclearBound,
   .stateNuclearSetup, .recordNuclearLine, .deriveSignatureExclusion,
   .supplyNuclearSignatureCalculation, .supplyNuclearCalculation, .compareBounds,
   .stateExclusionBridge, .identifyBoundedModel, .retainScope, .stateSupportBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .modelSetup, expectedSteps := [.stateModelSetup] },
   { claim := .atomicEnergyFormula, expectedSteps := [.stateAtomicP2EnergyFormula] },
   { claim := .atomicSetup, expectedSteps := [.stateAtomicSetup] },
   { claim := .atomicNull, expectedSteps := [.recordAtomicNull] },
   { claim := .atomicCalculation, expectedSteps := [.supplyAtomicCalculation] },
   { claim := .atomicBound, expectedSteps := atomicBoundDependencySteps },
   { claim := .atomicReadout, expectedSteps := atomicReadoutDependencySteps },
   { claim := .oxygenAssessment, expectedSteps := [.recordOxygenComparison] },
   { claim := .oxygenReadout, expectedSteps := oxygenReadoutDependencySteps },
   { claim := .nuclearSetup, expectedSteps := [.stateNuclearSetup] },
   { claim := .nuclearObservation, expectedSteps := [.recordNuclearLine] },
   { claim := .nuclearSignatureCalculation, expectedSteps := [.supplyNuclearSignatureCalculation] },
   { claim := .signatureExclusion, expectedSteps := signatureExclusionDependencySteps },
   { claim := .nuclearCalculation, expectedSteps := [.supplyNuclearCalculation] },
   { claim := .nuclearBound, expectedSteps := nuclearBoundDependencySteps },
   { claim := .nuclearReadout, expectedSteps := nuclearReadoutDependencySteps },
   { claim := .strongerBound, expectedSteps := [.compareBounds] },
   { claim := .exclusionBridge, expectedSteps := [.stateExclusionBridge] },
   { claim := .boundedModelRelation, expectedSteps := [.identifyBoundedModel] },
   { claim := .scope, expectedSteps := [.retainScope] },
   { claim := .scopedAssessment, expectedSteps := scopedAssessmentDependencySteps },
   { claim := .supportBridge, expectedSteps := [.stateSupportBridge] },
   { claim := .modelSupport, expectedSteps := modelSupportDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .modelSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .atomicEnergyFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .atomicSetup,
     expectedStatuses := [.importedResult] },
   { claim := .atomicNull,
     expectedStatuses := [.importedResult] },
   { claim := .atomicCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .atomicBound,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .atomicReadout,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .oxygenAssessment,
     expectedStatuses := [.importedResult] },
   { claim := .oxygenReadout,
     expectedStatuses := [.logicalRule, .importedResult] },
   { claim := .nuclearSetup,
     expectedStatuses := [.importedResult] },
   { claim := .nuclearObservation,
     expectedStatuses := [.importedResult] },
   { claim := .nuclearSignatureCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .signatureExclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .nuclearCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .nuclearBound,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .nuclearReadout,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation] },
   { claim := .strongerBound,
     expectedStatuses := [.paperDerivation] },
   { claim := .exclusionBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .boundedModelRelation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .scopedAssessment,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation, .interpretiveInference, .openObligation] },
   { claim := .supportBridge,
     expectedStatuses := [.interpretiveInference] },
   { claim := .modelSupport,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .physicalPrinciple, .importedResult, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .selectedModel, expectedRoutes := [] },
   { route := .atomicBound, expectedRoutes := [.selectedModel] },
   { route := .oxygenComparison, expectedRoutes := [.selectedModel] },
   { route := .nuclearBound, expectedRoutes := [.selectedModel] },
   { route := .scopedAssessment, expectedRoutes := [.atomicBound, .oxygenComparison, .nuclearBound] },
   { route := .evidenceSupport, expectedRoutes := [.scopedAssessment] }]

inductive BoundaryId where
  | namedOrientationNotDistinctAngles
  | namedOrientationNotAtomicScan
  | namedOrientationNotNuclearScan
  | namedStrengthNotStrictImprovement
  | atomicNullNotAtomicAnisotropyBound
  | nuclearNullNotNuclearAnisotropyBound
  | singleLithiumLineNotTripletExclusion
  | finiteNuclearBoundNotExactIsotropy
  | finiteNuclearBoundNotOtherAngularTests
  | modelSupportNotTheorySupport
  | modelSupportNotTheoryEvidenceTransfer
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedOrientationNotDistinctAngles =>
      PaperFidelity.Separates
        (HasNamedOrientationPredictionAt collapsedOrientationCountermodel ∧ HasNamedEarthRotationAt collapsedOrientationCountermodel)
        (HasDistinctGalacticOrientationsAt collapsedOrientationCountermodel)
  | .namedOrientationNotAtomicScan =>
      PaperFidelity.Separates
        (HasNamedOrientationPredictionAt collapsedOrientationCountermodel ∧ HasNamedEarthRotationAt collapsedOrientationCountermodel)
        (HasAtomicScanAt collapsedOrientationCountermodel)
  | .namedOrientationNotNuclearScan =>
      PaperFidelity.Separates
        (HasNamedOrientationPredictionAt collapsedOrientationCountermodel ∧ HasNamedEarthRotationAt collapsedOrientationCountermodel)
        (HasNuclearScanAt collapsedOrientationCountermodel)
  | .namedStrengthNotStrictImprovement =>
      PaperFidelity.Separates
        (HasNamedStrengthRelationAt equalBoundSensitivityCountermodel)
        (HasStrictNuclearSensitivityAt equalBoundSensitivityCountermodel)
  | .atomicNullNotAtomicAnisotropyBound =>
      PaperFidelity.Separates
        (HasSelectedP2SetupAt nullSignalsWithoutStructureModels ∧ HasAtomicSetupAt nullSignalsWithoutStructureModels ∧ HasAtomicNullAt nullSignalsWithoutStructureModels)
        (HasAtomicBoundAt nullSignalsWithoutStructureModels)
  | .nuclearNullNotNuclearAnisotropyBound =>
      PaperFidelity.Separates
        (HasSelectedP2SetupAt nullSignalsWithoutStructureModels ∧ HasNuclearSetupAt nullSignalsWithoutStructureModels ∧ HasNuclearLineAt nullSignalsWithoutStructureModels)
        (HasNuclearBoundAt nullSignalsWithoutStructureModels)
  | .singleLithiumLineNotTripletExclusion =>
      PaperFidelity.Separates
        (HasSelectedP2SetupAt singleLineWithoutSignatureExclusion ∧ HasNuclearSetupAt singleLineWithoutSignatureExclusion ∧ HasNuclearLineAt singleLineWithoutSignatureExclusion)
        (HasExcludedTripletOrBroadeningAt singleLineWithoutSignatureExclusion)
  | .finiteNuclearBoundNotExactIsotropy =>
      PaperFidelity.Separates
        (HasNuclearBoundAt reportedFiniteP2Experiment ∧ HasSelectedP2ExclusionAt reportedFiniteP2Experiment)
        (EstablishesExactMassIsotropyAt reportedFiniteP2Experiment)
  | .finiteNuclearBoundNotOtherAngularTests =>
      PaperFidelity.Separates
        (HasNuclearBoundAt reportedFiniteP2Experiment ∧ HasSelectedP2ExclusionAt reportedFiniteP2Experiment)
        (TestsOtherAngularDependenceAt reportedFiniteP2Experiment)
  | .modelSupportNotTheorySupport =>
      PaperFidelity.Separates
        (boundedModelSupportWithoutTheoryTransfer.SupportsModel 0 0 0)
        (boundedModelSupportWithoutTheoryTransfer.SupportsTheory 0 0 0)
  | .modelSupportNotTheoryEvidenceTransfer =>
      PaperFidelity.Separates
        (boundedModelSupportWithoutTheoryTransfer.SupportsModel 0 0 0)
        (boundedModelSupportWithoutTheoryTransfer.ModelEvidenceTransfersToTheory 0 0 0)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedOrientationNotDistinctAngles =>
      exact by have w := collapsed_orientation_pair_does_not_realize_selected_model_or_scans; exact ⟨⟨w.1, w.2.1⟩, w.2.2.1⟩
  | namedOrientationNotAtomicScan =>
      exact by have w := collapsed_orientation_pair_does_not_realize_selected_model_or_scans; exact ⟨⟨w.1, w.2.1⟩, w.2.2.2.1⟩
  | namedOrientationNotNuclearScan =>
      exact by have w := collapsed_orientation_pair_does_not_realize_selected_model_or_scans; exact ⟨⟨w.1, w.2.1⟩, w.2.2.2.2⟩
  | namedStrengthNotStrictImprovement =>
      exact by have w := named_strength_relation_without_distinct_bounds_is_not_strict_improvement; exact ⟨w.1, w.2.1⟩
  | atomicNullNotAtomicAnisotropyBound =>
      exact by have w := null_signals_without_structure_models_do_not_supply_anisotropy_bounds; exact ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2.2.2.2.1⟩
  | nuclearNullNotNuclearAnisotropyBound =>
      exact by have w := null_signals_without_structure_models_do_not_supply_anisotropy_bounds; exact ⟨⟨w.1, w.2.2.2.2.1, w.2.2.2.2.2.1⟩, w.2.2.2.2.2.2.2⟩
  | singleLithiumLineNotTripletExclusion =>
      exact by have w := single_lithium_line_without_signature_calculation_does_not_supply_exclusion; exact ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2⟩
  | finiteNuclearBoundNotExactIsotropy =>
      exact by have w := finite_nuclear_p2_bound_does_not_establish_unrestricted_isotropy; exact ⟨⟨w.2.2.1, w.2.2.2.1⟩, w.2.2.2.2.1⟩
  | finiteNuclearBoundNotOtherAngularTests =>
      exact by have w := finite_nuclear_p2_bound_does_not_establish_unrestricted_isotropy; exact ⟨⟨w.2.2.1, w.2.2.2.1⟩, w.2.2.2.2.2.1⟩
  | modelSupportNotTheorySupport =>
      exact by have w := bounded_model_support_does_not_supply_machian_theory_support_without_transfer; exact ⟨w.1, w.2.1⟩
  | modelSupportNotTheoryEvidenceTransfer =>
      exact by have w := bounded_model_support_does_not_supply_machian_theory_support_without_transfer; exact ⟨w.1, w.2.2⟩

theorem fidelity_certificate
    {T : HughesTypes}
    (context : SemanticContext T)
    (selectedModel : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .selectedModel)
    (atomicBound : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .atomicBound)
    (oxygenComparison : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oxygenComparison)
    (nuclearBound : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nuclearBound)
    (scopedAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedAssessment)
    (evidenceSupport : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .evidenceSupport)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | selectedModel => exact selectedModel
  | atomicBound => exact atomicBound
  | oxygenComparison => exact oxygenComparison
  | nuclearBound => exact nuclearBound
  | scopedAssessment => exact scopedAssessment
  | evidenceSupport => exact evidenceSupport

end Fidelity

end PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960
