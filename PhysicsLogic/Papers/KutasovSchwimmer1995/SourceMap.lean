import PhysicsLogic.Logic.Route

/-!
# Kutasov-Schwimmer 1995 Source Map

Auxiliary provenance and paper-order graph. Proposition-valued physics lives
in `PhysicsLogic.Papers.KutasovSchwimmer1995`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KutasovSchwimmer1995

open PhysicsLogic.Logic

inductive Atom where
  | adjointTheorySetup
  | adjointConsequencesAssessment
  | adjointTheoryConsequences
  | stabilityLocalSetup
  | stabilitySetup
  | stabilityCalculation
  | stableVacuumCriterion
  | dualityProposal
  | magneticDictionaryLocalSetup
  | magneticDictionarySetup
  | magneticDictionaryCalculation
  | proposedMagneticDictionary
  | anomalyMatchingSetup
  | anomalyMatchingCalculation
  | anomalyAndOperatorChecks
  | oneFlavorMassLocalSetup
  | oneFlavorMassSetup
  | oneFlavorMassCalculation
  | oneFlavorMassConsistency
  | polynomialVacuumFlowLocalSetup
  | polynomialVacuumFlowSetup
  | polynomialVacuumFlowCalculation
  | polynomialVacuumFlow
  | qualifiedCommentsLocalSetup
  | qualifiedCommentsSetup
  | qualifiedCommentsAssessment
  | qualifiedComments
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | adjointSetup
  | adjointAssessment
  | adjointResult
  | stabilityLocal
  | stabilitySetup
  | stabilityCalculation
  | stabilityResult
  | proposal
  | dictionaryLocal
  | dictionarySetup
  | dictionaryCalculation
  | dictionaryResult
  | anomalySetup
  | anomalyCalculation
  | anomalyResult
  | massLocal
  | massSetup
  | massCalculation
  | massResult
  | polynomialLocal
  | polynomialSetup
  | polynomialCalculation
  | polynomialResult
  | commentsLocal
  | commentsSetup
  | commentsAssessment
  | commentsResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateAdjointSetup
  | supplyAdjointAssessment
  | deriveAdjointResult
  | supplyStabilityLocalSetup
  | deriveStabilitySetup
  | supplyStabilityCalculation
  | deriveStabilityResult
  | stateDualityProposal
  | supplyDictionaryLocalSetup
  | deriveDictionarySetup
  | supplyDictionaryCalculation
  | deriveDictionaryResult
  | deriveAnomalySetup
  | supplyAnomalyCalculation
  | deriveAnomalyResult
  | supplyMassLocalSetup
  | deriveMassSetup
  | supplyMassCalculation
  | deriveMassResult
  | supplyPolynomialLocalSetup
  | derivePolynomialSetup
  | supplyPolynomialCalculation
  | derivePolynomialResult
  | supplyCommentsLocalSetup
  | deriveCommentsSetup
  | supplyCommentsAssessment
  | deriveCommentsResult
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | adjointTheory
  | stableVacuum
  | proposedDictionary
  | anomalyChecks
  | oneFlavorMassFlow
  | polynomialVacuumFlow
  | qualifiedComments
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | adjointSuperpotentialConsequences
  | polynomialStabilityReduction
  | conjecturalMagneticDictionary
  | anomalyAndOperatorEvidence
  | massDeformationConsistency
  | polynomialVacuumConsistency
  | qualifiedFixedPointInterpretation
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. Kutasov and A. Schwimmer, On Duality in Supersymmetric Yang-Mills Theory, Physics Letters B 354 (1995) 315-321"
    locator := "arXiv v1 PDF p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .adjointSetup .adjointTheorySetup .setupPremise
      [originalPaper 2
        "select asymptotically free SU(Nc) theory with adjoint X, Nf fundamental pairs, and W = g_k Tr X^(k+1)"],
    paperClaim .adjointAssessment .adjointConsequencesAssessment .intermediate
      [originalPaper 2
        "state the conditional fixed-point flow, lifting of adjoint flat directions, and chiral-ring truncation",
       originalPaper 3
        "define meson and dressed-baryon towers and retain the selected anomaly-free R symmetry"],
    paperClaim .adjointResult .adjointTheoryConsequences .mainConclusion
      [originalPaper 2
        "retain the superpotential consequences while noting that the W=0 fixed point lacks detailed understanding"
        .normalizedStatement],

    paperClaim .stabilityLocal .stabilityLocalSetup .setupPremise
      [originalPaper 4
        "deform by lower polynomial terms without changing the large-field behavior and select an eigenvalue vacuum"],
    paperClaim .stabilitySetup .stabilitySetup .intermediate
      [originalPaper 4
        "combine the checked adjoint consequences with the selected polynomial deformation"
        .reconstructedStep],
    paperClaim .stabilityCalculation .stabilityCalculation .intermediate
      [originalPaper 4
        "break the gauge group into k SQCD factors and import their stability criterion"
        .reconstructedStep,
       originalPaper 5
        "extend the criterion to coincident polynomial roots"],
    paperClaim .stabilityResult .stableVacuumCriterion .mainConclusion
      [originalPaper 4
        "derive stable vacuum existence iff N_c <= k N_f and leave the direct destabilizing superpotential open"],

    paperClaim .proposal .dualityProposal .setupPremise
      [originalPaper 5
        "it is natural to propose the SU(k N_f - N_c) magnetic description"
        .normalizedStatement],
    paperClaim .dictionaryLocal .magneticDictionaryLocalSetup .setupPremise
      [originalPaper 5
        "select magnetic quarks, adjoint Y, meson singlets, global charges, and magnetic rank"],
    paperClaim .dictionarySetup .magneticDictionarySetup .intermediate
      [originalPaper 5
        "combine checked adjoint consequences with the local magnetic matter and rank data"
        .reconstructedStep],
    paperClaim .dictionaryCalculation .magneticDictionaryCalculation
      .intermediate
      [originalPaper 5
        "check the magnetic superpotential R charge and map mesons and adjoint traces",
       originalPaper 6
        "calculate the dressed-baryon map and its charge compatibility"],
    paperClaim .dictionaryResult .proposedMagneticDictionary .mainConclusion
      [originalPaper 5
        "establish the complete proposed magnetic dictionary without converting the proposal into a proof"
        .normalizedStatement],

    paperClaim .anomalySetup .anomalyMatchingSetup .intermediate
      [originalPaper 6
        "reuse the checked proposed electric and magnetic dictionary in the same parameter regime"
        .reconstructedStep],
    paperClaim .anomalyCalculation .anomalyMatchingCalculation .intermediate
      [originalPaper 6
        "calculate and match the six displayed continuous anomalies"],
    paperClaim .anomalyResult .anomalyAndOperatorChecks .evidence
      [originalPaper 6
        "treat anomaly and baryon-charge compatibility as non-trivial checks of the proposal"
        .normalizedStatement],

    paperClaim .massLocal .oneFlavorMassLocalSetup .setupPremise
      [originalPaper 6
        "add a nonzero mass for one electric flavor and the corresponding linear magnetic meson term",
       originalPaper 7
        "expect the magnetic color count to drop by k when one flavor is removed"],
    paperClaim .massSetup .oneFlavorMassSetup .intermediate
      [originalPaper 6
        "combine the checked magnetic dictionary with the selected one-flavor mass deformation"
        .reconstructedStep],
    paperClaim .massCalculation .oneFlavorMassCalculation .intermediate
      [originalPaper 7
        "calculate the magnetic F-term tower, explicit nilpotent vacuum, and k-color Higgsing"
        .reconstructedStep],
    paperClaim .massResult .oneFlavorMassConsistency .mainConclusion
      [originalPaper 7
        "recover the magnetic rank k(N_f-1)-N_c and state the dressed-mass extension"],

    paperClaim .polynomialLocal .polynomialVacuumFlowLocalSetup
      .setupPremise
      [originalPaper 7
        "turn on lower adjoint-polynomial terms and select corresponding electric and magnetic vacua"],
    paperClaim .polynomialSetup .polynomialVacuumFlowSetup .intermediate
      [originalPaper 7
        "combine checked stability and dictionary results with the selected polynomial vacua"
        .reconstructedStep],
    paperClaim .polynomialCalculation .polynomialVacuumFlowCalculation
      .intermediate
      [originalPaper 8
        "exclude unstable magnetic vacua, match the stable vacuum count, and analyze the special unbroken electric vacuum",
       originalPaper 9
        "calculate the general root-multiplicity vacuum map and product-theory reduction"
        .reconstructedStep],
    paperClaim .polynomialResult .polynomialVacuumFlow .evidence
      [originalPaper 9
        "conclude that the polynomial flows connect lower-k dualities and provide further evidence for the proposal"],

    paperClaim .commentsLocal .qualifiedCommentsLocalSetup .setupPremise
      [originalPaper 10
        "select the self-dual rank and the new R-charge-two operators"],
    paperClaim .commentsSetup .qualifiedCommentsSetup .intermediate
      [originalPaper 10
        "combine the checked magnetic dictionary with the selected self-dual data"
        .reconstructedStep],
    paperClaim .commentsAssessment .qualifiedCommentsAssessment .intermediate
      [originalPaper 10
        "qualify exact marginality and the coupling-space duality action as expectations and suggest an N=2 connection",
       originalPaper 11
        "leave relevance thresholds and the role of decoupled free fields unresolved"],
    paperClaim .commentsResult .qualifiedComments .mainConclusion
      [originalPaper 11
        "retain fixed-point, recoupling, and free-field claims with their expected or open status"
        .normalizedStatement],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper 11
        "combine the proposed dictionary and all consistency routes while preserving conjectural, expected, imported, and open inputs"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateAdjointSetup, premises := [], conclusion := .adjointSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyAdjointAssessment, premises := [],
      conclusion := .adjointAssessment, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveAdjointResult,
      premises := [.adjointSetup, .adjointAssessment],
      conclusion := .adjointResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyStabilityLocalSetup, premises := [],
      conclusion := .stabilityLocal, inference := .deformation,
      justification := .deformationArgument },
    { id := .deriveStabilitySetup,
      premises := [.adjointResult, .stabilityLocal],
      conclusion := .stabilitySetup, inference := .deformation,
      justification := .deformationArgument },
    { id := .supplyStabilityCalculation, premises := [],
      conclusion := .stabilityCalculation, inference := .reduction,
      justification := .importedResult },
    { id := .deriveStabilityResult,
      premises := [.stabilitySetup, .stabilityCalculation],
      conclusion := .stabilityResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDualityProposal, premises := [], conclusion := .proposal,
      inference := .introduce, justification := .conjecture },
    { id := .supplyDictionaryLocalSetup, premises := [],
      conclusion := .dictionaryLocal, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveDictionarySetup,
      premises := [.adjointResult, .dictionaryLocal],
      conclusion := .dictionarySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDictionaryCalculation, premises := [],
      conclusion := .dictionaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDictionaryResult,
      premises := [.proposal, .dictionarySetup, .dictionaryCalculation],
      conclusion := .dictionaryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .deriveAnomalySetup, premises := [.dictionaryResult],
      conclusion := .anomalySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAnomalyCalculation, premises := [],
      conclusion := .anomalyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAnomalyResult,
      premises := [.anomalySetup, .anomalyCalculation],
      conclusion := .anomalyResult, inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .supplyMassLocalSetup, premises := [],
      conclusion := .massLocal, inference := .deformation,
      justification := .deformationArgument },
    { id := .deriveMassSetup,
      premises := [.dictionaryResult, .massLocal],
      conclusion := .massSetup, inference := .deformation,
      justification := .deformationArgument },
    { id := .supplyMassCalculation, premises := [],
      conclusion := .massCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMassResult,
      premises := [.massSetup, .massCalculation],
      conclusion := .massResult, inference := .logicalComposition,
      justification := .deformationArgument },

    { id := .supplyPolynomialLocalSetup, premises := [],
      conclusion := .polynomialLocal, inference := .deformation,
      justification := .deformationArgument },
    { id := .derivePolynomialSetup,
      premises := [.stabilityResult, .dictionaryResult, .polynomialLocal],
      conclusion := .polynomialSetup, inference := .deformation,
      justification := .deformationArgument },
    { id := .supplyPolynomialCalculation, premises := [],
      conclusion := .polynomialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePolynomialResult,
      premises := [.polynomialSetup, .polynomialCalculation],
      conclusion := .polynomialResult, inference := .evidentialSupport,
      justification := .interpretiveInference },

    { id := .supplyCommentsLocalSetup, premises := [],
      conclusion := .commentsLocal, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveCommentsSetup,
      premises := [.dictionaryResult, .commentsLocal],
      conclusion := .commentsSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCommentsAssessment, premises := [],
      conclusion := .commentsAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveCommentsResult,
      premises := [.commentsSetup, .commentsAssessment],
      conclusion := .commentsResult, inference := .logicalComposition,
      justification := .openObligation },

    { id := .combineCompleteResult,
      premises := [.adjointResult, .stabilityResult, .dictionaryResult,
        .anomalyResult, .massResult, .polynomialResult, .commentsResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateAdjointSetup => [originalPaper 2 "equation (1.1) and matter setup"]
  | .supplyAdjointAssessment =>
      [originalPaper 2 "superpotential consequences",
       originalPaper 3 "equations (1.2)-(1.6) and R symmetry"]
  | .deriveAdjointResult =>
      [originalPaper 2 "conditional fixed-point and truncation scope"]
  | .supplyStabilityLocalSetup => [originalPaper 4 "equation (2.2)"]
  | .deriveStabilitySetup =>
      [originalPaper 4 "attach the polynomial deformation to the checked adjoint theory"
        .reconstructedStep]
  | .supplyStabilityCalculation =>
      [originalPaper 4 "equations (2.3)-(2.5) and imported SQCD stability"]
  | .deriveStabilityResult =>
      [originalPaper 4 "equation (2.1)",
       originalPaper 5 "coincident-root extension"]
  | .stateDualityProposal => [originalPaper 5 "natural magnetic proposal"]
  | .supplyDictionaryLocalSetup => [originalPaper 5 "equations (3.1)-(3.4)"]
  | .deriveDictionarySetup =>
      [originalPaper 5 "attach the proposed magnetic content to the checked adjoint theory"
        .reconstructedStep]
  | .supplyDictionaryCalculation =>
      [originalPaper 5 "magnetic superpotential check",
       originalPaper 6 "equation (3.6) baryon map"]
  | .deriveDictionaryResult =>
      [originalPaper 6 "complete proposed operator dictionary"]
  | .deriveAnomalySetup =>
      [originalPaper 6 "reuse the checked electric and magnetic dictionary"
        .reconstructedStep]
  | .supplyAnomalyCalculation =>
      [originalPaper 6 "equation (3.5) six anomalies"]
  | .deriveAnomalyResult => [originalPaper 6 "non-trivial check"]
  | .supplyMassLocalSetup => [originalPaper 6 "equation (4.1)"]
  | .deriveMassSetup =>
      [originalPaper 6 "attach the mass deformation to the checked magnetic dictionary"
        .reconstructedStep]
  | .supplyMassCalculation =>
      [originalPaper 7 "equations (4.2)-(4.4)"]
  | .deriveMassResult =>
      [originalPaper 7 "k-color Higgsing and dressed-mass extension"]
  | .supplyPolynomialLocalSetup =>
      [originalPaper 7 "second deformation"]
  | .derivePolynomialSetup =>
      [originalPaper 7 "attach selected polynomial vacua to checked stability and dictionary results"
        .reconstructedStep]
  | .supplyPolynomialCalculation =>
      [originalPaper 8 "k=2 vacuum and baryon-condensate analysis",
       originalPaper 9 "general root-multiplicity map"]
  | .derivePolynomialResult =>
      [originalPaper 9 "further evidence conclusion"]
  | .supplyCommentsLocalSetup => [originalPaper 10 "self-dual point"]
  | .deriveCommentsSetup =>
      [originalPaper 10 "attach self-dual data to the checked magnetic dictionary"
        .reconstructedStep]
  | .supplyCommentsAssessment =>
      [originalPaper 10 "likely marginality and presumed duality action",
       originalPaper 11 "threshold and free-field discussion"]
  | .deriveCommentsResult =>
      [originalPaper 11 "open role of decoupled fields"]
  | .combineCompleteResult =>
      [originalPaper 11 "scoped end of original article"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kutasov-Schwimmer adjoint-SQCD duality argument (1995)"
    sources := [originalPaper 2 "complete original article, pp. 2-11"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def adjointRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .adjointTheory, kind := .adjointSuperpotentialConsequences,
    dependsOn := [],
    steps := [.stateAdjointSetup, .supplyAdjointAssessment,
      .deriveAdjointResult],
    outputs := [.adjointResult] }

def stabilityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stableVacuum, kind := .polynomialStabilityReduction,
    dependsOn := [.adjointTheory],
    steps := [.supplyStabilityLocalSetup, .deriveStabilitySetup,
      .supplyStabilityCalculation,
      .deriveStabilityResult],
    outputs := [.stabilityResult] }

def dictionaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .proposedDictionary, kind := .conjecturalMagneticDictionary,
    dependsOn := [.adjointTheory],
    steps := [.stateDualityProposal, .supplyDictionaryLocalSetup,
      .deriveDictionarySetup,
      .supplyDictionaryCalculation, .deriveDictionaryResult],
    outputs := [.dictionaryResult] }

def anomalyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .anomalyChecks, kind := .anomalyAndOperatorEvidence,
    dependsOn := [.proposedDictionary],
    steps := [.deriveAnomalySetup, .supplyAnomalyCalculation,
      .deriveAnomalyResult],
    outputs := [.anomalyResult] }

def massRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneFlavorMassFlow, kind := .massDeformationConsistency,
    dependsOn := [.proposedDictionary],
    steps := [.supplyMassLocalSetup, .deriveMassSetup,
      .supplyMassCalculation, .deriveMassResult],
    outputs := [.massResult] }

def polynomialRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .polynomialVacuumFlow, kind := .polynomialVacuumConsistency,
    dependsOn := [.stableVacuum, .proposedDictionary],
    steps := [.supplyPolynomialLocalSetup, .derivePolynomialSetup,
      .supplyPolynomialCalculation,
      .derivePolynomialResult],
    outputs := [.polynomialResult] }

def commentsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedComments, kind := .qualifiedFixedPointInterpretation,
    dependsOn := [.proposedDictionary],
    steps := [.supplyCommentsLocalSetup, .deriveCommentsSetup,
      .supplyCommentsAssessment,
      .deriveCommentsResult],
    outputs := [.commentsResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.adjointTheory, .stableVacuum, .proposedDictionary,
      .anomalyChecks, .oneFlavorMassFlow, .polynomialVacuumFlow,
      .qualifiedComments],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [adjointRoute, stabilityRoute, dictionaryRoute, anomalyRoute, massRoute,
    polynomialRoute, commentsRoute, completeRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    adjointRoute.dependsOn = [] ∧
      stabilityRoute.dependsOn = [.adjointTheory] ∧
      dictionaryRoute.dependsOn = [.adjointTheory] ∧
      anomalyRoute.dependsOn = [.proposedDictionary] ∧
      massRoute.dependsOn = [.proposedDictionary] ∧
      polynomialRoute.dependsOn =
        [.stableVacuum, .proposedDictionary] ∧
      commentsRoute.dependsOn = [.proposedDictionary] ∧
      completeRoute.dependsOn =
        [.adjointTheory, .stableVacuum, .proposedDictionary,
          .anomalyChecks, .oneFlavorMassFlow, .polynomialVacuumFlow,
          .qualifiedComments] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateAdjointSetup =
        some ([], .adjointSetup) ∧
      argument.stepRule? .supplyAdjointAssessment =
        some ([], .adjointAssessment) ∧
      argument.stepRule? .supplyStabilityLocalSetup =
        some ([], .stabilityLocal) ∧
      argument.stepRule? .supplyStabilityCalculation =
        some ([], .stabilityCalculation) ∧
      argument.stepRule? .stateDualityProposal =
        some ([], .proposal) ∧
      argument.stepRule? .supplyDictionaryLocalSetup =
        some ([], .dictionaryLocal) ∧
      argument.stepRule? .supplyDictionaryCalculation =
        some ([], .dictionaryCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyAnomalyCalculation =
        some ([], .anomalyCalculation) ∧
      argument.stepRule? .supplyMassLocalSetup =
        some ([], .massLocal) ∧
      argument.stepRule? .supplyMassCalculation =
        some ([], .massCalculation) ∧
      argument.stepRule? .supplyPolynomialLocalSetup =
        some ([], .polynomialLocal) ∧
      argument.stepRule? .supplyPolynomialCalculation =
        some ([], .polynomialCalculation) ∧
      argument.stepRule? .supplyCommentsLocalSetup =
        some ([], .commentsLocal) ∧
      argument.stepRule? .supplyCommentsAssessment =
        some ([], .commentsAssessment) := by
  native_decide

theorem dependent_setups_apply_exact_predecessor_outputs_and_local_inputs :
    argument.stepRule? .deriveStabilitySetup =
        some ([.adjointResult, .stabilityLocal], .stabilitySetup) ∧
      argument.stepRule? .deriveDictionarySetup =
        some ([.adjointResult, .dictionaryLocal], .dictionarySetup) ∧
      argument.stepRule? .deriveAnomalySetup =
        some ([.dictionaryResult], .anomalySetup) ∧
      argument.stepRule? .deriveMassSetup =
        some ([.dictionaryResult, .massLocal], .massSetup) ∧
      argument.stepRule? .derivePolynomialSetup =
        some ([.stabilityResult, .dictionaryResult, .polynomialLocal],
          .polynomialSetup) ∧
      argument.stepRule? .deriveCommentsSetup =
        some ([.dictionaryResult, .commentsLocal], .commentsSetup) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveAdjointResult =
        some ([.adjointSetup, .adjointAssessment], .adjointResult) ∧
      argument.stepRule? .deriveStabilityResult =
        some ([.stabilitySetup, .stabilityCalculation],
          .stabilityResult) ∧
      argument.stepRule? .deriveDictionaryResult =
        some ([.proposal, .dictionarySetup, .dictionaryCalculation],
          .dictionaryResult) ∧
      argument.stepRule? .deriveAnomalyResult =
        some ([.anomalySetup, .anomalyCalculation], .anomalyResult) ∧
      argument.stepRule? .deriveMassResult =
        some ([.massSetup, .massCalculation], .massResult) ∧
      argument.stepRule? .derivePolynomialResult =
        some ([.polynomialSetup, .polynomialCalculation],
          .polynomialResult) ∧
      argument.stepRule? .deriveCommentsResult =
        some ([.commentsSetup, .commentsAssessment], .commentsResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.adjointResult, .stabilityResult, .dictionaryResult,
          .anomalyResult, .massResult, .polynomialResult,
          .commentsResult], .completeResult) := by
  native_decide

theorem dictionary_retains_conjectural_status :
    argument.ClaimReliesOnJustification .dictionaryResult .conjecture := by
  decide

theorem stability_retains_imported_sqcd_input :
    argument.ClaimReliesOnJustification .stabilityResult .importedResult := by
  decide

theorem mass_flow_retains_deformation_status :
    argument.ClaimReliesOnJustification .massResult .deformationArgument := by
  decide

theorem comments_retain_expectation_and_open_status :
    argument.ClaimReliesOnJustification
        .commentsResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .commentsResult .openObligation := by
  decide

theorem complete_result_retains_all_epistemic_qualifiers :
    argument.ClaimReliesOnJustification .completeResult .conjecture ∧
      argument.ClaimReliesOnJustification
          .completeResult .importedResult ∧
        argument.ClaimReliesOnJustification
            .completeResult .deformationArgument ∧
          argument.ClaimReliesOnJustification
              .completeResult .authorExpectation ∧
            argument.ClaimReliesOnJustification
              .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.KutasovSchwimmer1995
