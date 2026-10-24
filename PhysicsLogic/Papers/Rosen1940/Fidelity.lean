import PhysicsLogic.Papers.Rosen1940.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Rosen1940

Printed two-metric tensor equations, formal flat auxiliary status, physical background assignment, selected gravitational predictions, inequivalent interpretations, and open foundational scope remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rosen1940

open PhysicsLogic.Logic

namespace Fidelity

open PartITensorFormulaReadout.Countermodels
open RosenFramework.Countermodels

def formalResultDependencySteps : List StepId :=
  [.deriveFormalResult, .stateFormalSetup, .supplyCovarianceCalculation]

def tensorFormulaDependencySteps : List StepId :=
  [.retainTensorFormula, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .supplyTensorCalculation]

def tensorResultDependencySteps : List StepId :=
  [.deriveTensorResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .supplyTensorCalculation, .retainTensorFormula]

def conditionResultDependencySteps : List StepId :=
  [.deriveConditionResult, .deriveTensorResult, .deriveFormalResult,
   .stateFormalSetup, .supplyCovarianceCalculation, .supplyTensorCalculation,
   .retainTensorFormula, .supplyConditionCalculation]

def physicalResultDependencySteps : List StepId :=
  [.derivePhysicalResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .statePhysicalAssessment]

def fixedBackgroundResultDependencySteps : List StepId :=
  [.deriveFixedBackgroundResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .derivePhysicalResult, .statePhysicalAssessment]

def motionResultDependencySteps : List StepId :=
  [.deriveMotionResult, .derivePhysicalResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .statePhysicalAssessment, .supplyMotionCalculation]

def motionFormulaDependencySteps : List StepId :=
  [.retainMotionFormula, .deriveMotionResult, .derivePhysicalResult,
   .deriveFormalResult, .stateFormalSetup, .supplyCovarianceCalculation,
   .statePhysicalAssessment, .supplyMotionCalculation]

def agreementResultDependencySteps : List StepId :=
  [.deriveAgreementResult, .deriveMotionResult, .derivePhysicalResult,
   .deriveFormalResult, .stateFormalSetup, .supplyCovarianceCalculation,
   .statePhysicalAssessment, .supplyMotionCalculation, .supplyAgreementCalculation]

def discriminationResultDependencySteps : List StepId :=
  [.deriveDiscriminationResult, .deriveAgreementResult, .deriveMotionResult,
   .derivePhysicalResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .statePhysicalAssessment, .supplyMotionCalculation,
   .supplyAgreementCalculation, .stateDiscriminationAssessment]

def millerSuggestionDependencySteps : List StepId :=
  [.retainMillerSuggestion, .deriveDiscriminationResult, .deriveAgreementResult,
   .deriveMotionResult, .derivePhysicalResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .statePhysicalAssessment, .supplyMotionCalculation,
   .supplyAgreementCalculation, .stateDiscriminationAssessment]

def millerDeferredDependencySteps : List StepId :=
  [.retainMillerDeferral, .deriveDiscriminationResult, .deriveAgreementResult,
   .deriveMotionResult, .derivePhysicalResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .statePhysicalAssessment, .supplyMotionCalculation,
   .supplyAgreementCalculation, .stateDiscriminationAssessment]

def cosmologyResultDependencySteps : List StepId :=
  [.deriveCosmologyResult, .derivePhysicalResult, .deriveFormalResult,
   .stateFormalSetup, .supplyCovarianceCalculation, .statePhysicalAssessment,
   .stateCosmologyAssessment]

def openFoundationsDependencySteps : List StepId :=
  [.assembleOpenFoundations, .retainAlternativeEquationScope,
   .retainIndependentFoundationScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveFormalResult, .stateFormalSetup,
   .supplyCovarianceCalculation, .deriveTensorResult, .supplyTensorCalculation,
   .retainTensorFormula, .deriveConditionResult, .supplyConditionCalculation,
   .derivePhysicalResult, .statePhysicalAssessment, .deriveMotionResult,
   .supplyMotionCalculation, .deriveAgreementResult, .supplyAgreementCalculation,
   .deriveDiscriminationResult, .stateDiscriminationAssessment,
   .deriveCosmologyResult, .stateCosmologyAssessment, .assembleOpenFoundations,
   .retainAlternativeEquationScope, .retainIndependentFoundationScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .formalSetup, expectedSteps := [.stateFormalSetup] },
   { claim := .covarianceCalculation, expectedSteps := [.supplyCovarianceCalculation] },
   { claim := .formalResult, expectedSteps := formalResultDependencySteps },
   { claim := .tensorCalculation, expectedSteps := [.supplyTensorCalculation] },
   { claim := .tensorFormula, expectedSteps := tensorFormulaDependencySteps },
   { claim := .tensorResult, expectedSteps := tensorResultDependencySteps },
   { claim := .conditionCalculation, expectedSteps := [.supplyConditionCalculation] },
   { claim := .conditionResult, expectedSteps := conditionResultDependencySteps },
   { claim := .physicalAssessment, expectedSteps := [.statePhysicalAssessment] },
   { claim := .physicalResult, expectedSteps := physicalResultDependencySteps },
   { claim := .fixedBackgroundResult, expectedSteps := fixedBackgroundResultDependencySteps },
   { claim := .motionCalculation, expectedSteps := [.supplyMotionCalculation] },
   { claim := .motionResult, expectedSteps := motionResultDependencySteps },
   { claim := .motionFormula, expectedSteps := motionFormulaDependencySteps },
   { claim := .agreementCalculation, expectedSteps := [.supplyAgreementCalculation] },
   { claim := .agreementResult, expectedSteps := agreementResultDependencySteps },
   { claim := .discriminationAssessment, expectedSteps := [.stateDiscriminationAssessment] },
   { claim := .discriminationResult, expectedSteps := discriminationResultDependencySteps },
   { claim := .millerSuggestion, expectedSteps := millerSuggestionDependencySteps },
   { claim := .millerDeferred, expectedSteps := millerDeferredDependencySteps },
   { claim := .cosmologyAssessment, expectedSteps := [.stateCosmologyAssessment] },
   { claim := .cosmologyResult, expectedSteps := cosmologyResultDependencySteps },
   { claim := .alternativeEquations, expectedSteps := [.retainAlternativeEquationScope] },
   { claim := .independentFoundations, expectedSteps := [.retainIndependentFoundationScope] },
   { claim := .openFoundations, expectedSteps := openFoundationsDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .formalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .covarianceCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .formalResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .tensorCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .tensorFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .tensorResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .conditionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .conditionResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .physicalAssessment, expectedStatuses := [.interpretiveInference] },
   { claim := .physicalResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .fixedBackgroundResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .motionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .motionResult, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .interpretiveInference] },
   { claim := .motionFormula,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .agreementCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .agreementResult, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .interpretiveInference] },
   { claim := .discriminationAssessment, expectedStatuses := [.interpretiveInference] },
   { claim := .discriminationResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .millerSuggestion, expectedStatuses := [.authorExpectation, .logicalRule, .paperDerivation, .physicalPrinciple,
     .interpretiveInference] },
   { claim := .millerDeferred, expectedStatuses := [.openObligation, .logicalRule, .paperDerivation, .physicalPrinciple,
     .interpretiveInference] },
   { claim := .cosmologyAssessment, expectedStatuses := [.interpretiveInference] },
   { claim := .cosmologyResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .alternativeEquations, expectedStatuses := [.openObligation] },
   { claim := .independentFoundations, expectedStatuses := [.openObligation] },
   { claim := .openFoundations, expectedStatuses := [.logicalRule, .openObligation] },
   { claim := .completeResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference,
     .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .formalTwoMetric, expectedRoutes := [] },
   { route := .tensorReformulation, expectedRoutes := [.formalTwoMetric] },
   { route := .covariantConditions, expectedRoutes := [.tensorReformulation] },
   { route := .physicalReinterpretation, expectedRoutes := [.formalTwoMetric] },
   { route := .motionAndMass, expectedRoutes := [.physicalReinterpretation] },
   { route := .empiricalAgreement, expectedRoutes := [.motionAndMass] },
   { route := .discriminatingPredictions, expectedRoutes := [.empiricalAgreement] },
   { route := .cosmologicalConsequences, expectedRoutes := [.physicalReinterpretation] },
   { route := .completeAssessment, expectedRoutes := [.formalTwoMetric, .tensorReformulation, .covariantConditions,
     .physicalReinterpretation, .motionAndMass, .empiricalAgreement,
     .discriminatingPredictions, .cosmologicalConsequences] }]

inductive BoundaryId where
  | namedTensorReformulationNotPrintedEquations
  | selectedPredictionAgreementNotPhysicalIdentity
  | formalAuxiliaryMetricNotPhysicalGeometry
  | determinantSquareRootDomainNotNondegenerateMetric
  | equalMassLabelsNotPrintedRestFrameFormula
  | equalInertialGravitationalMassNotConstantMass
  | weakFieldApproximationNotExactStrongFieldMass
  | covariantDynamicalGravityNotBackgroundIndependence
  | dynamicalGravitationalMetricNotGeometrizedGravity
  | sharedCoordinateMotionNotIdenticalIntervals
  | forceFreePotentialNotExcludedAbsoluteFrameDrag
  | matterExpansionInFlatSpaceNotExpandingGeometry
  | flatAuxiliaryNotZeroCoordinateConnection
  | formalFlatRewriteNotVacuumEquation
  | connectionDifferenceNotFlatAuxiliary
  | flatAuxiliaryNotFlatGravitationalMetric
deriving DecidableEq, Repr

open PhysicsLogic.Framework.FiniteMetricGeometry

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedTensorReformulationNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedTensorReformulationAt wrongNamedPartITensorFormula)
        (wrongNamedPartITensorFormula.SourceFormulaAt)
  | .selectedPredictionAgreementNotPhysicalIdentity =>
      PaperFidelity.Separates
        (sameSelectedPredictions .einstein .flatSpace scopedPredictionAgreement)
        (physicallyEquivalent .einstein .flatSpace)
  | .formalAuxiliaryMetricNotPhysicalGeometry =>
      PaperFidelity.Separates
        (formalFlatMetricWithoutPhysicalAssignment.HasFormalFlatAuxiliaryMetric)
        (formalFlatMetricWithoutPhysicalAssignment.HasAssignedPhysicalFlatGeometry)
  | .determinantSquareRootDomainNotNondegenerateMetric =>
      PaperFidelity.Separates
        (HasOnlySquareRootDeterminantDomain
            degenerateGravitationalMetricReadout ∧
          degenerateGravitationalMetricReadout.EquationSevenAt ∧
          degenerateGravitationalMetricReadout.EquationEightAt ∧
          degenerateGravitationalMetricReadout.EquationNineAt ∧
          degenerateGravitationalMetricReadout.EquationTenAt)
        (degenerateGravitationalMetricReadout.FormulaDomainAt)
  | .equalMassLabelsNotPrintedRestFrameFormula =>
      PaperFidelity.Separates
        (equalMassesWithoutPrintedRestFrameFormula.HasEqualInertialAndGravitationalMass)
        (equalMassesWithoutPrintedRestFrameFormula.HasRestFrameMassLaw)
  | .equalInertialGravitationalMassNotConstantMass =>
      PaperFidelity.Separates
        (equalInertialAndGravitationalButVariableMass.HasRestFrameMassLaw ∧
          equalInertialAndGravitationalButVariableMass.HasEqualInertialAndGravitationalMass)
        (equalInertialAndGravitationalButVariableMass.HasConstantProperMass)
  | .weakFieldApproximationNotExactStrongFieldMass =>
      PaperFidelity.Separates
        (sourcePartIIVariableMassFormula.SourceFormulaAt)
        (sourcePartIIVariableMassFormula.weakFieldMassApproximationValue =
          sourcePartIIVariableMassFormula.properMassValue)
  | .covariantDynamicalGravityNotBackgroundIndependence =>
      PaperFidelity.Separates
        (physicalFlatBackgroundWithDynamicalGravitationalField.HasCovariantTwoMetricLaw ∧
          physicalFlatBackgroundWithDynamicalGravitationalField.HasFixedPhysicalFlatGeometry ∧
          physicalFlatBackgroundWithDynamicalGravitationalField.HasDynamicalNongeometricGravitationalField)
        (physicalFlatBackgroundWithDynamicalGravitationalField.HasBackgroundIndependence)
  | .dynamicalGravitationalMetricNotGeometrizedGravity =>
      PaperFidelity.Separates
        (physicalFlatBackgroundWithDynamicalGravitationalField.HasDynamicalNongeometricGravitationalField)
        (physicalFlatBackgroundWithDynamicalGravitationalField.HasGeometrizedGravitationalMetric)
  | .sharedCoordinateMotionNotIdenticalIntervals =>
      PaperFidelity.Separates
        (commonCoordinateMotionWithDifferentIntervals.HasSharedCoordinateMotion)
        (commonCoordinateMotionWithDifferentIntervals.HasIdenticalPhysicalIntervals)
  | .forceFreePotentialNotExcludedAbsoluteFrameDrag =>
      PaperFidelity.Separates
        (forceFreePotentialWithAbsoluteFrameLightDrag.HasForceFreeNontrivialPotential)
        (Not forceFreePotentialWithAbsoluteFrameLightDrag.HasAbsoluteFrameLightDrag)
  | .matterExpansionInFlatSpaceNotExpandingGeometry =>
      PaperFidelity.Separates
        (expandingMatterDistributionInFixedFlatSpace.HasMatterExpansionInFlatSpace)
        (expandingMatterDistributionInFixedFlatSpace.HasExpandingPhysicalSpace)
  | .flatAuxiliaryNotZeroCoordinateConnection =>
      PaperFidelity.Separates
        ((PointwiseGeometry.partIReadout sphericalFlatJet sphericalFlatJet).SourceFormulaAt ∧
          sphericalFlatJet.FullCurvatureZero)
        sphericalFlatJet.ConnectionZero
  | .formalFlatRewriteNotVacuumEquation =>
      PaperFidelity.Separates
        ((PointwiseGeometry.partIReadout nonvacuumCurvatureJet cartesianFlatJet).SourceFormulaAt ∧
          ((nonvacuumCurvatureJet.toFormalFlatContext cartesianFlatJet 3 3)
            |>.NonvacuousMetricConnectionCurvatureAt))
        nonvacuumCurvatureJet.ContractedVacuum
  | .connectionDifferenceNotFlatAuxiliary =>
      PaperFidelity.Separates
        (nonvacuumCurvatureJet.Coherent ∧
          nonvacuumCurvatureJet.ConnectionDifferenceFormula nonvacuumCurvatureJet)
        (nonvacuumCurvatureJet.FlatDifferenceRicciFormula nonvacuumCurvatureJet)
  | .flatAuxiliaryNotFlatGravitationalMetric =>
      PaperFidelity.Separates
        ((PointwiseGeometry.partIReadout nonvacuumCurvatureJet cartesianFlatJet).SourceFormulaAt ∧
          cartesianFlatJet.FullCurvatureZero)
        nonvacuumCurvatureJet.FullCurvatureZero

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
  | namedTensorReformulationNotPrintedEquations =>
      exact named_tensor_reformulation_does_not_supply_part_i_equations_seven_through_ten
  | selectedPredictionAgreementNotPhysicalIdentity =>
      exact scoped_prediction_agreement_does_not_identify_physical_interpretations
  | formalAuxiliaryMetricNotPhysicalGeometry =>
      exact formal_auxiliary_status_does_not_supply_physical_geometry
  | determinantSquareRootDomainNotNondegenerateMetric =>
      have witness := square_root_domain_does_not_supply_nondegenerate_gravitational_metric
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1,
        witness.2.2.2.1, witness.2.2.2.2.1⟩, witness.2.2.2.2.2⟩
  | equalMassLabelsNotPrintedRestFrameFormula =>
      exact equal_mass_labels_do_not_supply_printed_rest_frame_mass_formula
  | equalInertialGravitationalMassNotConstantMass =>
      have witness := equal_inertial_and_gravitational_mass_does_not_imply_constant_mass
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | weakFieldApproximationNotExactStrongFieldMass =>
      exact weak_field_mass_approximation_is_not_an_exact_strong_field_mass
  | covariantDynamicalGravityNotBackgroundIndependence =>
      have witness := covariant_dynamical_gravity_does_not_remove_a_fixed_physical_background
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | dynamicalGravitationalMetricNotGeometrizedGravity =>
      exact dynamical_gravitational_metric_does_not_restore_geometrized_gravity
  | sharedCoordinateMotionNotIdenticalIntervals =>
      exact shared_coordinate_motion_does_not_identify_physical_intervals
  | forceFreePotentialNotExcludedAbsoluteFrameDrag =>
      have witness :=
        vanishing_gravitational_force_does_not_exclude_absolute_frame_light_drag
      exact ⟨witness.1, fun excluded => excluded witness.2⟩
  | matterExpansionInFlatSpaceNotExpandingGeometry =>
      exact expanding_matter_in_flat_space_does_not_imply_expanding_geometry
  | flatAuxiliaryNotZeroCoordinateConnection =>
      have witness := PointwiseGeometry.original_spherical_auxiliary_has_nonzero_coordinate_connection
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | formalFlatRewriteNotVacuumEquation =>
      have witness := PointwiseGeometry.original_formal_flat_rewrite_does_not_impose_vacuum 3 3
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | connectionDifferenceNotFlatAuxiliary =>
      have witness := PointwiseGeometry.connection_difference_alone_cannot_erase_auxiliary_curvature
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | flatAuxiliaryNotFlatGravitationalMetric =>
      have witness := PointwiseGeometry.original_formal_flat_rewrite_does_not_impose_vacuum 3 3
      exact ⟨⟨witness.1, cartesian_flat_metric_jet_is_coherent_and_flat.2⟩,
        fun flat => witness.2.2
          (nonvacuumCurvatureJet.full_curvature_zero_implies_contracted_vacuum flat)⟩

theorem fidelity_certificate
    {T : Rosen1940Types}
    (context : SemanticContext T)
    (formalTwoMetric : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .formalTwoMetric)
    (tensorReformulation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tensorReformulation)
    (covariantConditions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .covariantConditions)
    (physicalReinterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .physicalReinterpretation)
    (motionAndMass : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .motionAndMass)
    (empiricalAgreement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .empiricalAgreement)
    (discriminatingPredictions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .discriminatingPredictions)
    (cosmologicalConsequences : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalConsequences)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | formalTwoMetric => exact formalTwoMetric
  | tensorReformulation => exact tensorReformulation
  | covariantConditions => exact covariantConditions
  | physicalReinterpretation => exact physicalReinterpretation
  | motionAndMass => exact motionAndMass
  | empiricalAgreement => exact empiricalAgreement
  | discriminatingPredictions => exact discriminatingPredictions
  | cosmologicalConsequences => exact cosmologicalConsequences
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.Rosen1940
