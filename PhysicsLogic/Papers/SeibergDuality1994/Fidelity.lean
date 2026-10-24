import PhysicsLogic.Papers.SeibergDuality1994.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for SeibergDuality1994

Conjectural electric-magnetic dictionaries, independently calculated anomalies, conformal-window bounds, rank involution, generic and exceptional mass deformations, instanton contributions, and theory-model grounding remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergDuality1994

open PhysicsLogic.Logic

universe u

namespace Fidelity

open Framework.Countermodels

def descriptionValidityDependencySteps : List StepId :=
  [.stateDescriptionValidity, .stateElectricTheory, .stateMagneticRange]

def dictionaryDependencySteps : List StepId :=
  [.establishDictionary, .stateDescriptionValidity, .stateElectricTheory,
   .stateMagneticRange, .stateDictionaryProposal, .stateSuperpotential,
   .calculateOperatorCharges, .calculateRepresentations,
   .calculateSuperpotentialCharges]

def anomalyMatchDependencySteps : List StepId :=
  [.establishAnomalyMatching, .establishDictionary, .stateDescriptionValidity,
   .stateElectricTheory, .stateMagneticRange, .stateDictionaryProposal,
   .stateSuperpotential, .calculateOperatorCharges, .calculateRepresentations,
   .calculateSuperpotentialCharges, .calculateElectricAnomalies,
   .calculateMagneticAnomalies]

def lowerWindowDependencySteps : List StepId :=
  [.deriveLowerWindow, .statePositiveFlavors, .stateFixedPointExpectation,
   .calculateMesonDimension, .importScalarUnitarity]

def secondDualDependencySteps : List StepId :=
  [.stateSecondDualSetup, .establishDictionary, .stateDescriptionValidity,
   .stateElectricTheory, .stateMagneticRange, .stateDictionaryProposal,
   .stateSuperpotential, .calculateOperatorCharges, .calculateRepresentations,
   .calculateSuperpotentialCharges, .stateSecondDualLocalSetup]

def recoveredRankDependencySteps : List StepId :=
  [.recoverElectricRank, .stateSecondDualSetup, .establishDictionary,
   .stateDescriptionValidity, .stateElectricTheory, .stateMagneticRange,
   .stateDictionaryProposal, .stateSuperpotential, .calculateOperatorCharges,
   .calculateRepresentations, .calculateSuperpotentialCharges,
   .stateSecondDualLocalSetup]

def reducedMesonsDependencySteps : List StepId :=
  [.reduceSecondDualMesons, .calculateSecondDualFTerms]

def involutionDependencySteps : List StepId :=
  [.establishInvolution, .stateSecondDualSetup, .establishDictionary,
   .stateDescriptionValidity, .stateElectricTheory, .stateMagneticRange,
   .stateDictionaryProposal, .stateSuperpotential, .calculateOperatorCharges,
   .calculateRepresentations, .calculateSuperpotentialCharges,
   .stateSecondDualLocalSetup, .stateSecondDualSuperpotential,
   .calculateSecondDualFTerms, .recoverElectricRank, .reduceSecondDualMesons]

def massSetupDependencySteps : List StepId :=
  [.stateMassSetup, .establishDictionary, .stateDescriptionValidity,
   .stateElectricTheory, .stateMagneticRange, .stateDictionaryProposal,
   .stateSuperpotential, .calculateOperatorCharges, .calculateRepresentations,
   .calculateSuperpotentialCharges, .stateMassLocalSetup]

def condensateDependencySteps : List StepId :=
  [.deriveCondensate, .stateMassSetup, .establishDictionary,
   .stateDescriptionValidity, .stateElectricTheory, .stateMagneticRange,
   .stateDictionaryProposal, .stateSuperpotential, .calculateOperatorCharges,
   .calculateRepresentations, .calculateSuperpotentialCharges, .stateMassLocalSetup,
   .calculateMassFTerms]

def massFlowDependencySteps : List StepId :=
  [.establishMassFlow, .stateMassSetup, .establishDictionary,
   .stateDescriptionValidity, .stateElectricTheory, .stateMagneticRange,
   .stateDictionaryProposal, .stateSuperpotential, .calculateOperatorCharges,
   .calculateRepresentations, .calculateSuperpotentialCharges, .stateMassLocalSetup,
   .calculateMassFTerms, .deriveCondensate, .supplyHiggsingCalculation,
   .calculateHeavyMesonFTerms, .calculateLowEnergyFields]

def qualifiedAssessmentDependencySteps : List StepId :=
  [.deriveQualifiedAssessment, .stateDualityProposal, .establishDictionary,
   .stateDescriptionValidity, .stateElectricTheory, .stateMagneticRange,
   .stateDictionaryProposal, .stateSuperpotential, .calculateOperatorCharges,
   .calculateRepresentations, .calculateSuperpotentialCharges,
   .establishAnomalyMatching, .calculateElectricAnomalies,
   .calculateMagneticAnomalies, .deriveLowerWindow, .statePositiveFlavors,
   .stateFixedPointExpectation, .calculateMesonDimension, .importScalarUnitarity,
   .establishInvolution, .stateSecondDualSetup, .stateSecondDualLocalSetup,
   .stateSecondDualSuperpotential, .calculateSecondDualFTerms, .recoverElectricRank,
   .reduceSecondDualMesons, .establishMassFlow, .stateMassSetup, .stateMassLocalSetup,
   .calculateMassFTerms, .deriveCondensate, .supplyHiggsingCalculation,
   .calculateHeavyMesonFTerms, .calculateLowEnergyFields, .retainExceptionalMassCase,
   .retainFixedPointScope, .retainDualityScope, .stateGrounding]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .electricTheory, expectedSteps := [.stateElectricTheory] },
   { claim := .magneticRange, expectedSteps := [.stateMagneticRange] },
   { claim := .descriptionValidity, expectedSteps := descriptionValidityDependencySteps },
   { claim := .proposal, expectedSteps := [.stateDualityProposal] },
   { claim := .dictionaryProposal, expectedSteps := [.stateDictionaryProposal] },
   { claim := .superpotential, expectedSteps := [.stateSuperpotential] },
   { claim := .operatorCharges, expectedSteps := [.calculateOperatorCharges] },
   { claim := .representations, expectedSteps := [.calculateRepresentations] },
   { claim := .superpotentialCharges, expectedSteps := [.calculateSuperpotentialCharges] },
   { claim := .dictionary, expectedSteps := dictionaryDependencySteps },
   { claim := .electricAnomalies, expectedSteps := [.calculateElectricAnomalies] },
   { claim := .magneticAnomalies, expectedSteps := [.calculateMagneticAnomalies] },
   { claim := .anomalyMatch, expectedSteps := anomalyMatchDependencySteps },
   { claim := .fixedPoint, expectedSteps := [.stateFixedPointExpectation] },
   { claim := .positiveFlavors, expectedSteps := [.statePositiveFlavors] },
   { claim := .mesonDimension, expectedSteps := [.calculateMesonDimension] },
   { claim := .scalarUnitarity, expectedSteps := [.importScalarUnitarity] },
   { claim := .lowerWindow, expectedSteps := lowerWindowDependencySteps },
   { claim := .secondDual, expectedSteps := secondDualDependencySteps },
   { claim := .secondDualLocal, expectedSteps := [.stateSecondDualLocalSetup] },
   { claim := .secondSuperpotential, expectedSteps := [.stateSecondDualSuperpotential] },
   { claim := .secondFTerms, expectedSteps := [.calculateSecondDualFTerms] },
   { claim := .recoveredRank, expectedSteps := recoveredRankDependencySteps },
   { claim := .reducedMesons, expectedSteps := reducedMesonsDependencySteps },
   { claim := .involution, expectedSteps := involutionDependencySteps },
   { claim := .massSetup, expectedSteps := massSetupDependencySteps },
   { claim := .massLocal, expectedSteps := [.stateMassLocalSetup] },
   { claim := .massFTerms, expectedSteps := [.calculateMassFTerms] },
   { claim := .condensate, expectedSteps := condensateDependencySteps },
   { claim := .higgsing, expectedSteps := [.supplyHiggsingCalculation] },
   { claim := .heavyMesons, expectedSteps := [.calculateHeavyMesonFTerms] },
   { claim := .lowEnergyFields, expectedSteps := [.calculateLowEnergyFields] },
   { claim := .massFlow, expectedSteps := massFlowDependencySteps },
   { claim := .exceptionalMassCase, expectedSteps := [.retainExceptionalMassCase] },
   { claim := .fixedPointScope, expectedSteps := [.retainFixedPointScope] },
   { claim := .dualityScope, expectedSteps := [.retainDualityScope] },
   { claim := .grounding, expectedSteps := [.stateGrounding] },
   { claim := .qualifiedAssessment, expectedSteps := qualifiedAssessmentDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .electricTheory, expectedStatuses := [.physicalPrinciple] },
   { claim := .magneticRange, expectedStatuses := [.paperDerivation] },
   { claim := .descriptionValidity, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .proposal, expectedStatuses := [.conjecture] },
   { claim := .dictionaryProposal, expectedStatuses := [.conjecture] },
   { claim := .superpotential, expectedStatuses := [.conjecture] },
   { claim := .operatorCharges, expectedStatuses := [.paperDerivation] },
   { claim := .representations, expectedStatuses := [.paperDerivation] },
   { claim := .superpotentialCharges, expectedStatuses := [.paperDerivation] },
   { claim := .dictionary, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture] },
   { claim := .electricAnomalies, expectedStatuses := [.paperDerivation] },
   { claim := .magneticAnomalies, expectedStatuses := [.paperDerivation] },
   { claim := .anomalyMatch, expectedStatuses := [.paperDerivation, .physicalPrinciple, .conjecture] },
   { claim := .fixedPoint, expectedStatuses := [.authorExpectation] },
   { claim := .positiveFlavors, expectedStatuses := [.physicalPrinciple] },
   { claim := .mesonDimension, expectedStatuses := [.importedResult] },
   { claim := .scalarUnitarity, expectedStatuses := [.importedResult] },
   { claim := .lowerWindow, expectedStatuses := [.paperDerivation, .physicalPrinciple, .authorExpectation, .importedResult] },
   { claim := .secondDual, expectedStatuses := [.conjecture, .paperDerivation, .physicalPrinciple] },
   { claim := .secondDualLocal, expectedStatuses := [.conjecture] },
   { claim := .secondSuperpotential, expectedStatuses := [.conjecture] },
   { claim := .secondFTerms, expectedStatuses := [.paperDerivation] },
   { claim := .recoveredRank, expectedStatuses := [.paperDerivation, .conjecture, .physicalPrinciple] },
   { claim := .reducedMesons, expectedStatuses := [.paperDerivation] },
   { claim := .involution, expectedStatuses := [.paperDerivation, .conjecture, .physicalPrinciple] },
   { claim := .massSetup, expectedStatuses := [.deformationArgument, .paperDerivation, .physicalPrinciple, .conjecture] },
   { claim := .massLocal, expectedStatuses := [.deformationArgument] },
   { claim := .massFTerms, expectedStatuses := [.paperDerivation] },
   { claim := .condensate, expectedStatuses := [.paperDerivation, .deformationArgument, .physicalPrinciple, .conjecture] },
   { claim := .higgsing, expectedStatuses := [.importedResult] },
   { claim := .heavyMesons, expectedStatuses := [.paperDerivation] },
   { claim := .lowEnergyFields, expectedStatuses := [.paperDerivation] },
   { claim := .massFlow, expectedStatuses := [.paperDerivation, .deformationArgument, .physicalPrinciple, .conjecture,
     .importedResult] },
   { claim := .exceptionalMassCase, expectedStatuses := [.paperDerivation] },
   { claim := .fixedPointScope, expectedStatuses := [.openObligation] },
   { claim := .dualityScope, expectedStatuses := [.openObligation] },
   { claim := .grounding, expectedStatuses := [.physicalPrinciple] },
   { claim := .qualifiedAssessment, expectedStatuses := [.paperDerivation, .conjecture, .physicalPrinciple, .authorExpectation,
     .importedResult, .deformationArgument, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .dualDictionary, expectedRoutes := [] },
   { route := .anomalyMatching, expectedRoutes := [.dualDictionary] },
   { route := .conformalWindow, expectedRoutes := [] },
   { route := .dualOfDual, expectedRoutes := [.dualDictionary] },
   { route := .massDeformation, expectedRoutes := [.dualDictionary] },
   { route := .qualifiedAssessment, expectedRoutes := [.dualDictionary, .anomalyMatching, .conformalWindow, .dualOfDual, .massDeformation] }]

inductive BoundaryId where
  | anomalyMatchingNotDualityProof
  | rankInvolutionNotOperatorDictionary
  | massDeformationNotExactDuality
  | unitarityCompatibilityNotFixedPoint
  | dualityProposalNotAnomalyCalculation
  | completedAssessmentNotTheoryWorldGrounding
  | genericMassFlowNotExceptionalInstanton
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .anomalyMatchingNotDualityProof =>
      PaperFidelity.Separates
        (HasAnomalyMatchingAt completeReducedSeibergDualityReadout)
        (HasProvedDualityAt completeReducedSeibergDualityReadout)
  | .rankInvolutionNotOperatorDictionary =>
      PaperFidelity.Separates
        (HasDualRankInvolutionAt involutionWithoutOperatorDictionary)
        (HasOperatorDictionaryAt involutionWithoutOperatorDictionary)
  | .massDeformationNotExactDuality =>
      PaperFidelity.Separates
        (HasMassDeformationConsistencyAt completeReducedSeibergDualityReadout)
        (HasProvedDualityAt completeReducedSeibergDualityReadout)
  | .unitarityCompatibilityNotFixedPoint =>
      PaperFidelity.Separates
        (HasUnitarityCompatibilityAt completeReducedSeibergDualityReadout)
        (HasEstablishedFixedPointAt completeReducedSeibergDualityReadout)
  | .dualityProposalNotAnomalyCalculation =>
      PaperFidelity.Separates
        (HasDualityProposalAt proposalWithoutAnomalyCalculation)
        (HasAnomalyMatchingAt proposalWithoutAnomalyCalculation)
  | .completedAssessmentNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (HasCompletedAssessmentAt completeReducedSeibergDualityReadout)
        (HasTheoryModelGroundingAt completeReducedSeibergDualityReadout)
  | .genericMassFlowNotExceptionalInstanton =>
      PaperFidelity.Separates
        (HasMassDeformationConsistencyAt genericMassFlowWithoutExceptionalInstanton)
        (HasExceptionalInstantonResultAt genericMassFlowWithoutExceptionalInstanton)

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
  | anomalyMatchingNotDualityProof =>
      exact anomaly_matching_does_not_prove_duality
  | rankInvolutionNotOperatorDictionary =>
      exact dual_rank_involution_does_not_supply_operator_dictionary
  | massDeformationNotExactDuality =>
      exact mass_deformation_consistency_does_not_prove_exact_duality
  | unitarityCompatibilityNotFixedPoint =>
      exact unitarity_compatibility_does_not_establish_fixed_point
  | dualityProposalNotAnomalyCalculation =>
      exact duality_proposal_does_not_perform_consistency_calculations
  | completedAssessmentNotTheoryWorldGrounding =>
      exact completed_assessment_does_not_supply_theory_model_grounding
  | genericMassFlowNotExceptionalInstanton =>
      exact one_flavor_mass_test_does_not_cover_exceptional_boundary_case

theorem fidelity_certificate
    {FieldValue : Type u} [Field FieldValue]
    (context : SemanticContext FieldValue)
    (dualDictionary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualDictionary)
    (anomalyMatching : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .anomalyMatching)
    (conformalWindow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conformalWindow)
    (dualOfDual : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dualOfDual)
    (massDeformation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .massDeformation)
    (qualifiedAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | dualDictionary => exact dualDictionary
  | anomalyMatching => exact anomalyMatching
  | conformalWindow => exact conformalWindow
  | dualOfDual => exact dualOfDual
  | massDeformation => exact massDeformation
  | qualifiedAssessment => exact qualifiedAssessment

end Fidelity

end PhysicsLogic.Papers.SeibergDuality1994

