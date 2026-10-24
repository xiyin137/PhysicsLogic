import PhysicsLogic.Papers.KutasovSchwimmer1995.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for KutasovSchwimmer1995

Adjoint-SQCD magnetic rank and operator dictionary, exact anomaly values, one-flavor Higgsing, polynomial-vacuum matching, conjectural marginality, and theory-model grounding remain independently qualified.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KutasovSchwimmer1995

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def adjointResultDependencySteps : List StepId :=
  [.deriveAdjointResult, .stateAdjointSetup, .supplyAdjointAssessment]

def stabilitySetupDependencySteps : List StepId :=
  [.deriveStabilitySetup, .deriveAdjointResult, .stateAdjointSetup,
   .supplyAdjointAssessment, .supplyStabilityLocalSetup]

def stabilityResultDependencySteps : List StepId :=
  [.deriveStabilityResult, .deriveStabilitySetup, .deriveAdjointResult,
   .stateAdjointSetup, .supplyAdjointAssessment, .supplyStabilityLocalSetup,
   .supplyStabilityCalculation]

def dictionarySetupDependencySteps : List StepId :=
  [.deriveDictionarySetup, .deriveAdjointResult, .stateAdjointSetup,
   .supplyAdjointAssessment, .supplyDictionaryLocalSetup]

def dictionaryResultDependencySteps : List StepId :=
  [.deriveDictionaryResult, .stateDualityProposal, .deriveDictionarySetup,
   .deriveAdjointResult, .stateAdjointSetup, .supplyAdjointAssessment,
   .supplyDictionaryLocalSetup, .supplyDictionaryCalculation]

def anomalySetupDependencySteps : List StepId :=
  [.deriveAnomalySetup, .deriveDictionaryResult, .stateDualityProposal,
   .deriveDictionarySetup, .deriveAdjointResult, .stateAdjointSetup,
   .supplyAdjointAssessment, .supplyDictionaryLocalSetup,
   .supplyDictionaryCalculation]

def anomalyResultDependencySteps : List StepId :=
  [.deriveAnomalyResult, .deriveAnomalySetup, .deriveDictionaryResult,
   .stateDualityProposal, .deriveDictionarySetup, .deriveAdjointResult,
   .stateAdjointSetup, .supplyAdjointAssessment, .supplyDictionaryLocalSetup,
   .supplyDictionaryCalculation, .supplyAnomalyCalculation]

def massSetupDependencySteps : List StepId :=
  [.deriveMassSetup, .deriveDictionaryResult, .stateDualityProposal,
   .deriveDictionarySetup, .deriveAdjointResult, .stateAdjointSetup,
   .supplyAdjointAssessment, .supplyDictionaryLocalSetup,
   .supplyDictionaryCalculation, .supplyMassLocalSetup]

def massResultDependencySteps : List StepId :=
  [.deriveMassResult, .deriveMassSetup, .deriveDictionaryResult,
   .stateDualityProposal, .deriveDictionarySetup, .deriveAdjointResult,
   .stateAdjointSetup, .supplyAdjointAssessment, .supplyDictionaryLocalSetup,
   .supplyDictionaryCalculation, .supplyMassLocalSetup, .supplyMassCalculation]

def polynomialSetupDependencySteps : List StepId :=
  [.derivePolynomialSetup, .deriveStabilityResult, .deriveStabilitySetup,
   .deriveAdjointResult, .stateAdjointSetup, .supplyAdjointAssessment,
   .supplyStabilityLocalSetup, .supplyStabilityCalculation,
   .deriveDictionaryResult, .stateDualityProposal, .deriveDictionarySetup,
   .supplyDictionaryLocalSetup, .supplyDictionaryCalculation,
   .supplyPolynomialLocalSetup]

def polynomialResultDependencySteps : List StepId :=
  [.derivePolynomialResult, .derivePolynomialSetup, .deriveStabilityResult,
   .deriveStabilitySetup, .deriveAdjointResult, .stateAdjointSetup,
   .supplyAdjointAssessment, .supplyStabilityLocalSetup,
   .supplyStabilityCalculation, .deriveDictionaryResult, .stateDualityProposal,
   .deriveDictionarySetup, .supplyDictionaryLocalSetup,
   .supplyDictionaryCalculation, .supplyPolynomialLocalSetup,
   .supplyPolynomialCalculation]

def commentsSetupDependencySteps : List StepId :=
  [.deriveCommentsSetup, .deriveDictionaryResult, .stateDualityProposal,
   .deriveDictionarySetup, .deriveAdjointResult, .stateAdjointSetup,
   .supplyAdjointAssessment, .supplyDictionaryLocalSetup,
   .supplyDictionaryCalculation, .supplyCommentsLocalSetup]

def commentsResultDependencySteps : List StepId :=
  [.deriveCommentsResult, .deriveCommentsSetup, .deriveDictionaryResult,
   .stateDualityProposal, .deriveDictionarySetup, .deriveAdjointResult,
   .stateAdjointSetup, .supplyAdjointAssessment, .supplyDictionaryLocalSetup,
   .supplyDictionaryCalculation, .supplyCommentsLocalSetup,
   .supplyCommentsAssessment]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .deriveAdjointResult, .stateAdjointSetup,
   .supplyAdjointAssessment, .deriveStabilityResult, .deriveStabilitySetup,
   .supplyStabilityLocalSetup, .supplyStabilityCalculation,
   .deriveDictionaryResult, .stateDualityProposal, .deriveDictionarySetup,
   .supplyDictionaryLocalSetup, .supplyDictionaryCalculation,
   .deriveAnomalyResult, .deriveAnomalySetup, .supplyAnomalyCalculation,
   .deriveMassResult, .deriveMassSetup, .supplyMassLocalSetup,
   .supplyMassCalculation, .derivePolynomialResult, .derivePolynomialSetup,
   .supplyPolynomialLocalSetup, .supplyPolynomialCalculation,
   .deriveCommentsResult, .deriveCommentsSetup, .supplyCommentsLocalSetup,
   .supplyCommentsAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .adjointSetup, expectedSteps := [.stateAdjointSetup] },
   { claim := .adjointAssessment, expectedSteps := [.supplyAdjointAssessment] },
   { claim := .adjointResult, expectedSteps := adjointResultDependencySteps },
   { claim := .stabilityLocal, expectedSteps := [.supplyStabilityLocalSetup] },
   { claim := .stabilitySetup, expectedSteps := stabilitySetupDependencySteps },
   { claim := .stabilityCalculation, expectedSteps := [.supplyStabilityCalculation] },
   { claim := .stabilityResult, expectedSteps := stabilityResultDependencySteps },
   { claim := .proposal, expectedSteps := [.stateDualityProposal] },
   { claim := .dictionaryLocal, expectedSteps := [.supplyDictionaryLocalSetup] },
   { claim := .dictionarySetup, expectedSteps := dictionarySetupDependencySteps },
   { claim := .dictionaryCalculation, expectedSteps := [.supplyDictionaryCalculation] },
   { claim := .dictionaryResult, expectedSteps := dictionaryResultDependencySteps },
   { claim := .anomalySetup, expectedSteps := anomalySetupDependencySteps },
   { claim := .anomalyCalculation, expectedSteps := [.supplyAnomalyCalculation] },
   { claim := .anomalyResult, expectedSteps := anomalyResultDependencySteps },
   { claim := .massLocal, expectedSteps := [.supplyMassLocalSetup] },
   { claim := .massSetup, expectedSteps := massSetupDependencySteps },
   { claim := .massCalculation, expectedSteps := [.supplyMassCalculation] },
   { claim := .massResult, expectedSteps := massResultDependencySteps },
   { claim := .polynomialLocal, expectedSteps := [.supplyPolynomialLocalSetup] },
   { claim := .polynomialSetup, expectedSteps := polynomialSetupDependencySteps },
   { claim := .polynomialCalculation, expectedSteps := [.supplyPolynomialCalculation] },
   { claim := .polynomialResult, expectedSteps := polynomialResultDependencySteps },
   { claim := .commentsLocal, expectedSteps := [.supplyCommentsLocalSetup] },
   { claim := .commentsSetup, expectedSteps := commentsSetupDependencySteps },
   { claim := .commentsAssessment, expectedSteps := [.supplyCommentsAssessment] },
   { claim := .commentsResult, expectedSteps := commentsResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .adjointSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .adjointAssessment, expectedStatuses := [.paperDerivation] },
   { claim := .adjointResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .stabilityLocal, expectedStatuses := [.deformationArgument] },
   { claim := .stabilitySetup, expectedStatuses := [.deformationArgument, .paperDerivation, .physicalPrinciple] },
   { claim := .stabilityCalculation, expectedStatuses := [.importedResult] },
   { claim := .stabilityResult, expectedStatuses := [.paperDerivation, .deformationArgument, .physicalPrinciple, .importedResult] },
   { claim := .proposal, expectedStatuses := [.conjecture] },
   { claim := .dictionaryLocal, expectedStatuses := [.physicalPrinciple] },
   { claim := .dictionarySetup, expectedStatuses := [.physicalPrinciple, .paperDerivation] },
   { claim := .dictionaryCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .dictionaryResult, expectedStatuses := [.paperDerivation, .conjecture, .physicalPrinciple] },
   { claim := .anomalySetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .conjecture] },
   { claim := .anomalyCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .anomalyResult, expectedStatuses := [.interpretiveInference, .physicalPrinciple, .paperDerivation, .conjecture] },
   { claim := .massLocal, expectedStatuses := [.deformationArgument] },
   { claim := .massSetup, expectedStatuses := [.deformationArgument, .paperDerivation, .conjecture, .physicalPrinciple] },
   { claim := .massCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .massResult, expectedStatuses := [.deformationArgument, .paperDerivation, .conjecture, .physicalPrinciple] },
   { claim := .polynomialLocal, expectedStatuses := [.deformationArgument] },
   { claim := .polynomialSetup, expectedStatuses := [.deformationArgument, .paperDerivation, .physicalPrinciple, .importedResult,
       .conjecture] },
   { claim := .polynomialCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .polynomialResult, expectedStatuses := [.interpretiveInference, .deformationArgument, .paperDerivation,
       .physicalPrinciple, .importedResult, .conjecture] },
   { claim := .commentsLocal, expectedStatuses := [.physicalPrinciple] },
   { claim := .commentsSetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .conjecture] },
   { claim := .commentsAssessment, expectedStatuses := [.authorExpectation] },
   { claim := .commentsResult, expectedStatuses := [.openObligation, .physicalPrinciple, .paperDerivation, .conjecture,
       .authorExpectation] },
   { claim := .completeResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .deformationArgument, .importedResult,
       .conjecture, .interpretiveInference, .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .adjointTheory, expectedRoutes := [] },
   { route := .stableVacuum, expectedRoutes := [.adjointTheory] },
   { route := .proposedDictionary, expectedRoutes := [.adjointTheory] },
   { route := .anomalyChecks, expectedRoutes := [.proposedDictionary] },
   { route := .oneFlavorMassFlow, expectedRoutes := [.proposedDictionary] },
   { route := .polynomialVacuumFlow, expectedRoutes := [.stableVacuum, .proposedDictionary] },
   { route := .qualifiedComments, expectedRoutes := [.proposedDictionary] },
   { route := .completeAssessment, expectedRoutes := [.adjointTheory, .stableVacuum, .proposedDictionary, .anomalyChecks,
       .oneFlavorMassFlow, .polynomialVacuumFlow, .qualifiedComments] }]

inductive BoundaryId where
  | anomalyMatchingNotDualityProof
  | massDeformationNotDualityProof
  | polynomialVacuaNotDualityProof
  | expectedMarginalityNotEstablishedFixedPoint
  | stableVacuumNotMagneticDictionary
  | completedRoutesNotTheoryModelGrounding
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .anomalyMatchingNotDualityProof =>
      PaperFidelity.Separates
        (completeReducedAdjointDualityReadout.HasAnomalyMatchingAt)
        (completeReducedAdjointDualityReadout.HasProvedDualityAt)
  | .massDeformationNotDualityProof =>
      PaperFidelity.Separates
        (completeReducedAdjointDualityReadout.HasMassDeformationConsistencyAt)
        (completeReducedAdjointDualityReadout.HasProvedDualityAt)
  | .polynomialVacuaNotDualityProof =>
      PaperFidelity.Separates
        (completeReducedAdjointDualityReadout.HasPolynomialVacuumMatchingAt)
        (completeReducedAdjointDualityReadout.HasProvedDualityAt)
  | .expectedMarginalityNotEstablishedFixedPoint =>
      PaperFidelity.Separates
        (completeReducedAdjointDualityReadout.HasExpectedMarginalityAt)
        (completeReducedAdjointDualityReadout.HasEstablishedFixedPointAt)
  | .stableVacuumNotMagneticDictionary =>
      PaperFidelity.Separates
        (stableVacuumWithoutMagneticDictionary.HasStableVacuumCriterionAt)
        (stableVacuumWithoutMagneticDictionary.HasMagneticDictionaryAt)
  | .completedRoutesNotTheoryModelGrounding =>
      PaperFidelity.Separates
        (completeReducedAdjointDualityReadout.HasCompletedRoutesAt)
        (completeReducedAdjointDualityReadout.HasTheoryModelGroundingAt)

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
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
  | massDeformationNotDualityProof =>
      exact mass_deformation_consistency_does_not_prove_duality
  | polynomialVacuaNotDualityProof =>
      exact polynomial_vacuum_matching_does_not_prove_duality
  | expectedMarginalityNotEstablishedFixedPoint =>
      exact expected_exact_marginality_is_not_an_established_fixed_point
  | stableVacuumNotMagneticDictionary =>
      exact stable_vacuum_criterion_does_not_supply_magnetic_dictionary
  | completedRoutesNotTheoryModelGrounding =>
      exact completed_routes_do_not_supply_theory_model_grounding

theorem fidelity_certificate
    {T : KutasovSchwimmerTypes}
    (context : SemanticContext T)
    (adjointTheory : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adjointTheory)
    (stableVacuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stableVacuum)
    (proposedDictionary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proposedDictionary)
    (anomalyChecks : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .anomalyChecks)
    (oneFlavorMassFlow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneFlavorMassFlow)
    (polynomialVacuumFlow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .polynomialVacuumFlow)
    (qualifiedComments : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedComments)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | adjointTheory => exact adjointTheory
  | stableVacuum => exact stableVacuum
  | proposedDictionary => exact proposedDictionary
  | anomalyChecks => exact anomalyChecks
  | oneFlavorMassFlow => exact oneFlavorMassFlow
  | polynomialVacuumFlow => exact polynomialVacuumFlow
  | qualifiedComments => exact qualifiedComments
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.KutasovSchwimmer1995
