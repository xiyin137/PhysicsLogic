import PhysicsLogic.Logic.Route

/-!
# Adams et al. 2006 Source Map

Auxiliary provenance and route order for the primary semantic formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AdamsEtAl2006

open PhysicsLogic.Logic

inductive Atom where
  | controlledScalarEFTSetup
  | controlledBackgroundLocalData
  | controlledNontrivialBackground
  | leadingCoefficientHasWrongSign
  | superluminalBackgroundCalculation
  | fluctuationEquationCalculated
  | backgroundFluctuationsAreSuperluminal
  | causalityDiagnosisCalculation
  | LorentzInvariantCausalityFails
  | localEvolutionIsObstructed
  | completeInfraredPathology
  | regulatedForwardAmplitudeSetup
  | analyticDispersionCalculation
  | opticalTheoremCalculation
  | positiveWeightedIntegralCalculation
  | weightedIntegralIsStrictlyPositive
  | sumRuleSignCalculation
  | forwardCoefficientIsStrictlyPositive
  | standardCompletionSuppliesDispersiveInputs
  | wrongSignRegimeTransport
  | wrongSignPersistsInRegulatedRegime
  | standardCompletionDispersiveCalculation
  | wrongSignExcludesPositiveSign
  | uvCompletionObstructionCalculation
  | wrongSignObstructsStandardCompletion
  | infraredCompletionAlternativesCalculation
  | infraredModificationOrNonlocalityIsRequired
  | applicationsAndScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | scalarSetup
  | backgroundLocalData
  | backgroundSetup
  | wrongSign
  | backgroundCalculation
  | fluctuationEquation
  | superluminality
  | causalityDiagnosis
  | causalityFailure
  | localEvolutionObstruction
  | infraredPathology
  | forwardSetup
  | dispersionCalculation
  | opticalCalculation
  | positiveIntegralCalculation
  | positiveIntegral
  | signCalculation
  | coefficientPositivity
  | completionPrinciple
  | wrongSignTransport
  | regulatedWrongSign
  | completionCalculation
  | signConflict
  | obstructionCalculation
  | completionObstruction
  | alternativesCalculation
  | infraredAlternatives
  | applicationScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateScalarSetup
  | stateBackgroundLocalData
  | deriveControlledBackground
  | assumeWrongSign
  | supplySuperluminalBackgroundCalculation
  | deriveFluctuationEquation
  | deriveSuperluminality
  | supplyCausalityDiagnosis
  | diagnoseCausalityFailure
  | diagnoseLocalEvolutionObstruction
  | assembleInfraredPathology
  | stateForwardSetup
  | performDispersionCalculation
  | supplyOpticalTheoremCalculation
  | supplyPositiveIntegralCalculation
  | derivePositiveIntegral
  | supplySumRuleSignCalculation
  | deriveCoefficientPositivity
  | stateCompletionPrinciple
  | supplyWrongSignRegimeTransport
  | deriveRegulatedWrongSign
  | supplyCompletionDispersiveCalculation
  | supplySignConflict
  | supplyObstructionCalculation
  | deriveCompletionObstruction
  | supplyInfraredAlternativesCalculation
  | deriveInfraredAlternatives
  | assessApplicationsAndScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | backgroundSuperluminality
  | forwardAmplitudePositivity
  | uvCompletionObstruction
  | applicationsAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | controlledBackgroundDiagnosis
  | regulatedDispersivePositivity
  | wrongSignUVObstruction
  | applicationAndScopeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. Adams, N. Arkani-Hamed, S. Dubovsky, A. Nicolis, and R. Rattazzi, Causality, Analyticity and an IR Obstruction to UV Completion, arXiv:hep-th/0602178v2 (2006)"
    locator := locator ++ ": " ++ description
    relation := relation }

def paperSection
    (number description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("paperSection " ++ number) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .scalarSetup .controlledScalarEFTSetup .setupPremise
      [paperSection "2-3"
        "select a local Lorentz-invariant derivative EFT and its leading irrelevant coefficient"],
    paperClaim .backgroundLocalData .controlledBackgroundLocalData
      .setupPremise
      [paperSection "3"
        "expand around a sufficiently small translationally invariant background"],
    paperClaim .backgroundSetup .controlledNontrivialBackground .intermediate
      [paperSection "3"
        "combine the controlled scalar EFT with the selected small background"
        .reconstructedStep],
    paperClaim .wrongSign .leadingCoefficientHasWrongSign .setupPremise
      [paperSection "3"
        "consider the positivity-violating sign of the leading derivative interaction"],
    paperClaim .backgroundCalculation .superluminalBackgroundCalculation
      .intermediate
      [paperSection "3"
        "linearize the Goldstone equation around partial_mu pi = C_mu, eqs. following the section opening"
        .reconstructedStep],
    paperClaim .fluctuationEquation .fluctuationEquationCalculated
      .intermediate
      [paperSection "3"
        "apply the checked background and wrong-sign inputs to the linearized fluctuation calculation"
        .reconstructedStep],
    paperClaim .superluminality .backgroundFluctuationsAreSuperluminal
      .mainConclusion
      [paperSection "3"
        "negative c3 broadens the effective cone and gives superluminal fluctuations"],
    paperClaim .causalityDiagnosis .causalityDiagnosisCalculation
      .intermediate
      [paperSection "3.1-3.3"
        "supply the causal-ordering and local-evolution diagnosis conditional on the superluminal cone"],
    paperClaim .causalityFailure .LorentzInvariantCausalityFails
      .mainConclusion
      [paperSection "3.1-3.3"
        "boosted observers disagree on causal ordering and retarded evolution"],
    paperClaim .localEvolutionObstruction .localEvolutionIsObstructed
      .mainConclusion
      [paperSection "3.1-3.2"
        "constraint shells and closed effective timelike curves obstruct local Hamiltonian evolution"],
    paperClaim .infraredPathology .completeInfraredPathology
      .mainConclusion
      [paperSection "3.3"
        "summarize the infrared obstruction from wrong-sign backgrounds"
        .reconstructedStep],

    paperClaim .forwardSetup .regulatedForwardAmplitudeSetup .setupPremise
      [paperSection "4"
        "select forward 2-to-2 scattering and introduce a small mass regulator around an intermediate scale"],
    paperClaim .dispersionCalculation .analyticDispersionCalculation
      .intermediate
      [paperSection "4"
        "use A(s) = A(4m^2 - s), equivalently evenness about s = 2m^2, physical-sheet analyticity, the Froissart bound, and the contour integral in eqs. (31)-(34)"
        .reconstructedStep],
    paperClaim .opticalCalculation .opticalTheoremCalculation
      .intermediate
      [paperSection "4"
        "identify the discontinuity with s times the total cross section by the optical theorem"],
    paperClaim .positiveIntegralCalculation
      .positiveWeightedIntegralCalculation .intermediate
      [paperSection "4"
        "supply the strictness calculation from nonnegative and nonzero interacting cross sections"],
    paperClaim .positiveIntegral .weightedIntegralIsStrictlyPositive
      .intermediate
      [paperSection "4"
        "nonnegative and nonzero scattering makes the weighted cross-section integral strictly positive"
        .reconstructedStep],
    paperClaim .signCalculation .sumRuleSignCalculation .intermediate
      [paperSection "4"
        "supply the sign inference from the contour sum rule and positive weighted integral"],
    paperClaim .coefficientPositivity .forwardCoefficientIsStrictlyPositive
      .mainConclusion
      [paperSection "4"
        "the regulated forward expansion begins quadratically with a strictly positive coefficient"],

    paperClaim .completionPrinciple
      .standardCompletionSuppliesDispersiveInputs .setupPremise
      [paperSection "1 and 4"
        "local QFT and perturbative string completions have the standard S-matrix analyticity inputs"],
    paperClaim .wrongSignTransport .wrongSignRegimeTransport .intermediate
      [paperSection "4"
        "supply the mild-regulator sign-transport contract"],
    paperClaim .regulatedWrongSign
      .wrongSignPersistsInRegulatedRegime .intermediate
      [paperSection "4"
        "the mild infrared mass deformation regulates cuts without reversing the selected low-energy Wilson coefficient"
        .reconstructedStep],
    paperClaim .completionCalculation
      .standardCompletionDispersiveCalculation .intermediate
      [paperSection "4"
        "supply the completion-to-positive-coefficient dispersive calculation"],
    paperClaim .signConflict .wrongSignExcludesPositiveSign .intermediate
      [paperSection "3.3 and 4"
        "supply the incompatibility of negative and positive regulated signs"],
    paperClaim .obstructionCalculation
      .uvCompletionObstructionCalculation .intermediate
      [paperSection "3.3, 4, and 8"
        "supply the obstruction rule from failure of standard completion"],
    paperClaim .completionObstruction
      .wrongSignObstructsStandardCompletion .mainConclusion
      [paperSection "3.3, 4, and 8"
        "a wrong-sign EFT cannot be embedded in a standard local analytic UV completion"
        .reconstructedStep],
    paperClaim .alternativesCalculation
      .infraredCompletionAlternativesCalculation .intermediate
      [paperSection "3.3"
        "supply the implication from infrared pathology and UV obstruction to infrared modification or macroscopic nonlocality"],
    paperClaim .infraredAlternatives
      .infraredModificationOrNonlocalityIsRequired .intermediate
      [paperSection "3.3"
        "retain the alternatives of an infrared-modified domain or macroscopic nonlocality"
        .reconstructedStep],
    paperClaim .applicationScope .applicationsAndScope .intermediate
      [paperSection "5-8"
        "assess DGP, chiral couplings, perturbative strings, the gravity limitation, and open extensions"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [paperSection "8"
        "combine the infrared diagnosis, dispersive positivity, UV obstruction, applications, and stated limits"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateScalarSetup, premises := [], conclusion := .scalarSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateBackgroundLocalData, premises := [],
      conclusion := .backgroundLocalData, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveControlledBackground,
      premises := [.scalarSetup, .backgroundLocalData],
      conclusion := .backgroundSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .assumeWrongSign, premises := [],
      conclusion := .wrongSign, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySuperluminalBackgroundCalculation, premises := [],
      conclusion := .backgroundCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFluctuationEquation,
      premises := [.backgroundSetup, .wrongSign, .backgroundCalculation],
      conclusion := .fluctuationEquation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSuperluminality,
      premises := [.backgroundSetup, .wrongSign, .backgroundCalculation],
      conclusion := .superluminality, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCausalityDiagnosis, premises := [],
      conclusion := .causalityDiagnosis, inference := .computation,
      justification := .paperDerivation },
    { id := .diagnoseCausalityFailure,
      premises := [.superluminality, .causalityDiagnosis],
      conclusion := .causalityFailure, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .diagnoseLocalEvolutionObstruction,
      premises := [.superluminality, .causalityDiagnosis],
      conclusion := .localEvolutionObstruction,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .assembleInfraredPathology,
      premises := [.backgroundSetup, .wrongSign, .fluctuationEquation,
        .superluminality, .causalityFailure, .localEvolutionObstruction],
      conclusion := .infraredPathology, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateForwardSetup, premises := [], conclusion := .forwardSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .performDispersionCalculation, premises := [],
      conclusion := .dispersionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyOpticalTheoremCalculation, premises := [],
      conclusion := .opticalCalculation, inference := .computation,
      justification := .physicalPrinciple },
    { id := .supplyPositiveIntegralCalculation, premises := [],
      conclusion := .positiveIntegralCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePositiveIntegral,
      premises := [.forwardSetup, .opticalCalculation,
        .positiveIntegralCalculation],
      conclusion := .positiveIntegral,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplySumRuleSignCalculation, premises := [],
      conclusion := .signCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCoefficientPositivity,
      premises := [.forwardSetup, .dispersionCalculation,
        .opticalCalculation, .positiveIntegral, .signCalculation],
      conclusion := .coefficientPositivity,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateCompletionPrinciple,
      premises := [],
      conclusion := .completionPrinciple, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyWrongSignRegimeTransport, premises := [],
      conclusion := .wrongSignTransport, inference := .deformation,
      justification := .deformationArgument },
    { id := .deriveRegulatedWrongSign,
      premises := [.wrongSign, .wrongSignTransport],
      conclusion := .regulatedWrongSign,
      inference := .deformation,
      justification := .deformationArgument },
    { id := .supplyCompletionDispersiveCalculation, premises := [],
      conclusion := .completionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplySignConflict, premises := [],
      conclusion := .signConflict, inference := .obstruction,
      justification := .paperDerivation },
    { id := .supplyObstructionCalculation, premises := [],
      conclusion := .obstructionCalculation, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveCompletionObstruction,
      premises := [.regulatedWrongSign, .completionPrinciple,
        .completionCalculation, .signConflict, .obstructionCalculation],
      conclusion := .completionObstruction,
      inference := .obstruction, justification := .paperDerivation },

    { id := .supplyInfraredAlternativesCalculation, premises := [],
      conclusion := .alternativesCalculation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveInfraredAlternatives,
      premises := [.infraredPathology, .completionObstruction,
        .alternativesCalculation],
      conclusion := .infraredAlternatives,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .assessApplicationsAndScope,
      premises := [],
      conclusion := .applicationScope, inference := .logicalComposition,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.infraredPathology, .coefficientPositivity,
        .completionObstruction, .infraredAlternatives, .applicationScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateScalarSetup =>
      [paperSection "2-3" "select the derivative EFT and leading coefficient"]
  | .stateBackgroundLocalData =>
      [paperSection "3" "choose a small nontrivial background"]
  | .deriveControlledBackground =>
      [paperSection "3"
        "combine the controlled EFT with the selected small background"
        .reconstructedStep]
  | .assumeWrongSign =>
      [paperSection "3" "select the positivity-violating sign"]
  | .supplySuperluminalBackgroundCalculation =>
      [paperSection "3" "linearize the background equation"
        .reconstructedStep]
  | .deriveFluctuationEquation =>
      [paperSection "3"
        "apply the linearized calculation to the checked background and sign"
        .reconstructedStep]
  | .deriveSuperluminality =>
      [paperSection "3" "read the enlarged effective cone"]
  | .supplyCausalityDiagnosis =>
      [paperSection "3.1-3.3"
        "supply the conditional causal-ordering and local-evolution diagnosis"]
  | .diagnoseCausalityFailure =>
      [paperSection "3.1-3.3" "compare causal ordering across frames"]
  | .diagnoseLocalEvolutionObstruction =>
      [paperSection "3.1-3.2" "identify constraint surfaces and CTC backgrounds"]
  | .assembleInfraredPathology =>
      [paperSection "3.3" "assemble the infrared diagnosis"
        .reconstructedStep]
  | .stateForwardSetup =>
      [paperSection "4" "introduce the regulated forward channel"]
  | .performDispersionCalculation =>
      [paperSection "4" "evaluate the contour and crossed cuts"
        .reconstructedStep]
  | .supplyOpticalTheoremCalculation =>
      [paperSection "4" "replace the discontinuity by total cross section"]
  | .supplyPositiveIntegralCalculation =>
      [paperSection "4"
        "supply strict positivity from nonnegative interacting cross sections"]
  | .derivePositiveIntegral =>
      [paperSection "4" "use interacting cross-section positivity"
        .reconstructedStep]
  | .supplySumRuleSignCalculation =>
      [paperSection "4"
        "supply the coefficient-sign inference from the sum rule"]
  | .deriveCoefficientPositivity =>
      [paperSection "4" "infer the strictly positive quadratic coefficient"]
  | .stateCompletionPrinciple =>
      [paperSection "1 and 4" "state the standard analytic completion inputs"]
  | .supplyWrongSignRegimeTransport =>
      [paperSection "4" "supply mild-regulator sign transport"]
  | .deriveRegulatedWrongSign =>
      [paperSection "4" "transport the coefficient sign through the mild infrared deformation"
        .reconstructedStep]
  | .supplyCompletionDispersiveCalculation =>
      [paperSection "4"
        "supply the completion-to-positive-coefficient calculation"]
  | .supplySignConflict =>
      [paperSection "3.3 and 4"
        "supply the regulated-sign incompatibility"]
  | .supplyObstructionCalculation =>
      [paperSection "3.3, 4, and 8"
        "supply the standard-completion obstruction rule"]
  | .deriveCompletionObstruction =>
      [paperSection "3.3, 4, and 8" "exclude a standard completion by sign conflict"
        .reconstructedStep]
  | .supplyInfraredAlternativesCalculation =>
      [paperSection "3.3"
        "supply the infrared-alternatives implication"]
  | .deriveInfraredAlternatives =>
      [paperSection "3.3" "retain infrared modification and nonlocality alternatives"]
  | .assessApplicationsAndScope =>
      [paperSection "5-8" "record applications, limitations, and open extensions"]
  | .assembleCompleteResult =>
      [paperSection "8" "assemble the scoped conclusion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def infraredRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .backgroundSuperluminality,
    kind := .controlledBackgroundDiagnosis,
    dependsOn := [],
    steps := [.stateScalarSetup, .stateBackgroundLocalData,
      .deriveControlledBackground, .assumeWrongSign,
      .supplySuperluminalBackgroundCalculation,
      .deriveFluctuationEquation, .deriveSuperluminality,
      .supplyCausalityDiagnosis, .diagnoseCausalityFailure,
      .diagnoseLocalEvolutionObstruction, .assembleInfraredPathology],
    outputs := [.scalarSetup, .backgroundLocalData, .backgroundSetup,
      .wrongSign, .backgroundCalculation, .fluctuationEquation,
      .superluminality, .causalityDiagnosis, .causalityFailure,
      .localEvolutionObstruction, .infraredPathology] }

def positivityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .forwardAmplitudePositivity,
    kind := .regulatedDispersivePositivity,
    dependsOn := [],
    steps := [.stateForwardSetup, .performDispersionCalculation,
      .supplyOpticalTheoremCalculation,
      .supplyPositiveIntegralCalculation, .derivePositiveIntegral,
      .supplySumRuleSignCalculation, .deriveCoefficientPositivity],
    outputs := [.forwardSetup, .dispersionCalculation,
      .opticalCalculation, .positiveIntegralCalculation, .positiveIntegral,
      .signCalculation, .coefficientPositivity] }

def obstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .uvCompletionObstruction,
    kind := .wrongSignUVObstruction,
    dependsOn := [.backgroundSuperluminality],
    steps := [.stateCompletionPrinciple,
      .supplyWrongSignRegimeTransport, .deriveRegulatedWrongSign,
      .supplyCompletionDispersiveCalculation, .supplySignConflict,
      .supplyObstructionCalculation,
      .deriveCompletionObstruction],
    outputs := [.completionPrinciple, .wrongSignTransport,
      .regulatedWrongSign, .completionCalculation, .signConflict,
      .obstructionCalculation, .completionObstruction] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .applicationsAndScope,
    kind := .applicationAndScopeAssessment,
    dependsOn := [.backgroundSuperluminality,
      .forwardAmplitudePositivity, .uvCompletionObstruction],
    steps := [.supplyInfraredAlternativesCalculation,
      .deriveInfraredAlternatives, .assessApplicationsAndScope,
      .assembleCompleteResult],
    outputs := [.alternativesCalculation, .infraredAlternatives,
      .applicationScope, .completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [infraredRoute, positivityRoute, obstructionRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Adams et al. causality, analyticity, and UV-completion obstruction (2006)"
    sources :=
      [originalPaper "complete arXiv v2 paper"
        "primary source, including improved analyticity argument"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  decide

theorem argument_auditable : argument.auditable = true := by
  decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  decide

theorem routes_have_exact_predecessor_graph :
    infraredRoute.dependsOn = [] ∧
      positivityRoute.dependsOn = [] ∧
      obstructionRoute.dependsOn = [.backgroundSuperluminality] ∧
      scopeRoute.dependsOn =
        [.backgroundSuperluminality, .forwardAmplitudePositivity,
          .uvCompletionObstruction] := by
  native_decide

theorem early_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .stateScalarSetup =
        some ([], .scalarSetup) ∧
      argument.stepRule? .stateBackgroundLocalData =
        some ([], .backgroundLocalData) ∧
      argument.stepRule? .assumeWrongSign =
        some ([], .wrongSign) ∧
      argument.stepRule? .supplySuperluminalBackgroundCalculation =
        some ([], .backgroundCalculation) ∧
      argument.stepRule? .supplyCausalityDiagnosis =
        some ([], .causalityDiagnosis) ∧
      argument.stepRule? .stateForwardSetup =
        some ([], .forwardSetup) := by
  native_decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .performDispersionCalculation =
        some ([], .dispersionCalculation) ∧
      argument.stepRule? .supplyOpticalTheoremCalculation =
        some ([], .opticalCalculation) ∧
      argument.stepRule? .supplyPositiveIntegralCalculation =
        some ([], .positiveIntegralCalculation) ∧
      argument.stepRule? .supplySumRuleSignCalculation =
        some ([], .signCalculation) ∧
      argument.stepRule? .stateCompletionPrinciple =
        some ([], .completionPrinciple) ∧
      argument.stepRule? .supplyWrongSignRegimeTransport =
        some ([], .wrongSignTransport) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyCompletionDispersiveCalculation =
        some ([], .completionCalculation) ∧
      argument.stepRule? .supplySignConflict =
        some ([], .signConflict) ∧
      argument.stepRule? .supplyObstructionCalculation =
        some ([], .obstructionCalculation) ∧
      argument.stepRule? .supplyInfraredAlternativesCalculation =
        some ([], .alternativesCalculation) ∧
      argument.stepRule? .assessApplicationsAndScope =
        some ([], .applicationScope) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveControlledBackground =
        some ([.scalarSetup, .backgroundLocalData],
          .backgroundSetup) ∧
      argument.stepRule? .deriveFluctuationEquation =
        some ([.backgroundSetup, .wrongSign, .backgroundCalculation],
          .fluctuationEquation) ∧
      argument.stepRule? .deriveSuperluminality =
        some ([.backgroundSetup, .wrongSign, .backgroundCalculation],
          .superluminality) ∧
      argument.stepRule? .diagnoseCausalityFailure =
        some ([.superluminality, .causalityDiagnosis],
          .causalityFailure) ∧
      argument.stepRule? .diagnoseLocalEvolutionObstruction =
        some ([.superluminality, .causalityDiagnosis],
          .localEvolutionObstruction) ∧
      argument.stepRule? .assembleInfraredPathology =
        some ([.backgroundSetup, .wrongSign, .fluctuationEquation,
          .superluminality, .causalityFailure,
          .localEvolutionObstruction], .infraredPathology) := by
  native_decide

theorem middle_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .derivePositiveIntegral =
        some ([.forwardSetup, .opticalCalculation,
          .positiveIntegralCalculation], .positiveIntegral) ∧
      argument.stepRule? .deriveCoefficientPositivity =
        some ([.forwardSetup, .dispersionCalculation,
          .opticalCalculation, .positiveIntegral, .signCalculation],
          .coefficientPositivity) ∧
      argument.stepRule? .deriveRegulatedWrongSign =
        some ([.wrongSign, .wrongSignTransport],
          .regulatedWrongSign) ∧
      argument.stepRule? .deriveCompletionObstruction =
        some ([.regulatedWrongSign, .completionPrinciple,
          .completionCalculation, .signConflict,
          .obstructionCalculation], .completionObstruction) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveInfraredAlternatives =
        some ([.infraredPathology, .completionObstruction,
          .alternativesCalculation], .infraredAlternatives) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.infraredPathology, .coefficientPositivity,
          .completionObstruction, .infraredAlternatives,
          .applicationScope], .completeResult) := by
  native_decide

theorem superluminality_result_retains_controlled_background_status :
    argument.ClaimReliesOnJustification
      .superluminality .controlledApproximation := by
  decide

theorem completion_obstruction_retains_analyticity_principle :
    argument.ClaimReliesOnJustification
      .completionObstruction .physicalPrinciple := by
  decide

theorem complete_result_retains_open_extension_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.AdamsEtAl2006
