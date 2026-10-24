import PhysicsLogic.Logic.Route

/-!
# Robertson 1929 Source Map

This auxiliary module records provenance, route order, and epistemic status
for *The Uncertainty Principle*. Proposition-valued physics remains in
`PhysicsLogic.Papers.Robertson1929`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Robertson1929

open PhysicsLogic.Logic

inductive Atom where
  | meanRmsSetup
  | meanRmsFormulaPackage
  | oneParticleLinearProofSetup
  | schwarzCommutatorCalculation
  | generalCommutatorUncertainty
  | generalCommutatorFormulaPackage
  | sharedStateDispersionUncertainty
  | conjugateSpecializationSetup
  | conjugateSpecializationCalculation
  | conjugateSpecialization
  | heisenbergLowerBoundFormula
  | angularMomentumSetup
  | angularMomentumCalculation
  | angularMomentumUncertainty
  | angularMomentumFormulaPackage
  | extremalMagneticState
  | angularSaturationCalculation
  | angularSaturationAndOptimality
  | polynomialOperatorExpansion
  | polynomialScopeAssessment
  | polynomialScopeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | meanRms
  | meanRmsFormula
  | proofSetup
  | schwarzCalculation
  | generalResult
  | generalFormula
  | sharedResult
  | conjugateSetup
  | conjugateCalculation
  | conjugateResult
  | heisenbergFormula
  | angularSetup
  | angularCalculation
  | angularResult
  | angularFormula
  | extremalState
  | saturationCalculation
  | saturationResult
  | polynomialExpansion
  | polynomialAssessment
  | polynomialResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMeanRms
  | retainMeanRmsFormulaPackage
  | stateProofSetup
  | supplySchwarzCalculation
  | deriveGeneralResult
  | retainGeneralFormulaPackage
  | realizeSharedResult
  | stateConjugateSetup
  | supplyConjugateCalculation
  | deriveConjugateResult
  | retainHeisenbergFormula
  | stateAngularSetup
  | supplyAngularCalculation
  | deriveAngularResult
  | retainAngularFormulaPackage
  | stateExtremalState
  | supplySaturationCalculation
  | deriveSaturationResult
  | statePolynomialExpansion
  | statePolynomialAssessment
  | derivePolynomialResult
deriving DecidableEq, Repr

inductive RouteId where
  | meanRmsDefinitions
  | generalCommutatorProof
  | conjugateSpecialization
  | angularMomentumApplication
  | angularSaturation
  | polynomialOperatorScope
deriving DecidableEq, Repr

inductive RouteKind where
  | statisticalOperatorDefinitions
  | integrationByPartsAndSchwarz
  | canonicalPairRecovery
  | angularMomentumCommutatorApplication
  | extremalStateOptimality
  | statedGeneralOperatorExtension
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. P. Robertson, The Uncertainty Principle, Physical Review 34 (1929) 163-164"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .meanRms .meanRmsSetup .setupPremise
      [originalPaper 163
        "choose a normalized wavefunction and define the conjugate-weighted expectation mean and squared rms deviation from that mean"],
    paperClaim .meanRmsFormula .meanRmsFormulaPackage .intermediate
      [originalPaper 163
        "retain the normalized conjugate-wavefunction integral, Hermitian expectation means, and centered-square rms formula package"],
    paperClaim .proofSetup .oneParticleLinearProofSetup .setupPremise
      [originalPaper 164
        "restrict to one-particle operators linear in momenta, retain Hermiticity and surface-term obligations, and apply Schwarz to the doubled centered vectors with twice-variance norms"],
    paperClaim .schwarzCalculation .schwarzCommutatorCalculation
      .intermediate
      [originalPaper 164
        "calibrate the ordered commutator and its half-absolute readout after integration by parts identifies the doubled antisymmetric overlap; the final dispersion-product inequality is deduced separately"
        .reconstructedStep],
    paperClaim .generalResult .generalCommutatorUncertainty
      .mainConclusion
      [originalPaper 163
        "the dispersion product is at least half the absolute commutator mean, equivalently h times the absolute normalized coefficient mean over 4 pi"],
    paperClaim .generalFormula .generalCommutatorFormulaPackage
      .intermediate
      [originalPaper 163
        "retain the normalized commutator action, coefficient mean, half-commutator bound, and h times absolute C0 over 4 pi formula package"],
    paperClaim .sharedResult .sharedStateDispersionUncertainty
      .mainConclusion
      [originalPaper 163
        "the selected state dispersions obey the state-dependent commutator lower bound"
        .normalizedStatement],

    paperClaim .conjugateSetup .conjugateSpecializationSetup
      .setupPremise
      [originalPaper 164
        "select conjugate variables whose normalized commutator coefficient mean has unit magnitude"],
    paperClaim .conjugateCalculation .conjugateSpecializationCalculation
      .intermediate
      [originalPaper 164
        "substitute the conjugate commutator into the general formula"
        .reconstructedStep],
    paperClaim .conjugateResult .conjugateSpecialization
      .mainConclusion
      [originalPaper 164
        "the general formula recovers the h over 4 pi conjugate-variable bound"],
    paperClaim .heisenbergFormula .heisenbergLowerBoundFormula
      .intermediate
      [originalPaper 164
        "retain the explicit h over 4 pi conjugate-variable lower-bound formula"],

    paperClaim .angularSetup .angularMomentumSetup .setupPremise
      [originalPaper 164
        "select angular-momentum components, retain the Mx My minus My Mx commutator action formula, and choose the state f(r) exp(i m phi) P_l^m"],
    paperClaim .angularCalculation .angularMomentumCalculation
      .intermediate
      [originalPaper 164
        "calculate Mz, M squared, component means, rms squares, the oriented bound, and the l-m reduction in the selected angular state"
        .reconstructedStep],
    paperClaim .angularResult .angularMomentumUncertainty
      .mainConclusion
      [originalPaper 164
        "the angular uncertainty principle reduces to l(l+1) greater than or equal to m(m+1)"],
    paperClaim .angularFormula .angularMomentumFormulaPackage
      .intermediate
      [originalPaper 164
        "retain the displayed angular means, rms squares, oriented bound, and l-m formula package, including the zero-bound m = 0 and extremally saturated m = l branches"],

    paperClaim .extremalState .extremalMagneticState .setupPremise
      [originalPaper 164
        "select the extremal magnetic state with the retained value equality m = l"],
    paperClaim .saturationCalculation .angularSaturationCalculation
      .intermediate
      [originalPaper 164
        "substitute m = l into the angular dispersions, bound, and reduced l-m relation"
        .reconstructedStep],
    paperClaim .saturationResult .angularSaturationAndOptimality
      .interpretation
      [originalPaper 164
        "equality is reached, so the angular-momentum inequality is the most restrictive bound of this form"],

    paperClaim .polynomialExpansion .polynomialOperatorExpansion
      .setupPremise
      [originalPaper 164
        "consider operators expandable in powers of the momenta"],
    paperClaim .polynomialAssessment .polynomialScopeAssessment
      .intermediate
      [originalPaper 164
        "the author states that the general proof can be made along exactly the same lines"],
    paperClaim .polynomialResult .polynomialScopeResult
      .mainConclusion
      [originalPaper 164
        "retain the claimed extension beyond the explicitly sketched linear-momentum case"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMeanRms, premises := [],
      conclusion := .meanRms, inference := .introduce,
      justification := .definition },
    { id := .retainMeanRmsFormulaPackage,
      premises := [.meanRms],
      conclusion := .meanRmsFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateProofSetup, premises := [],
      conclusion := .proofSetup, inference := .introduce,
      justification := .importedResult },
    { id := .supplySchwarzCalculation,
      premises := [],
      conclusion := .schwarzCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGeneralResult,
      premises := [.meanRms, .proofSetup, .schwarzCalculation],
      conclusion := .generalResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainGeneralFormulaPackage,
      premises := [.generalResult],
      conclusion := .generalFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedResult,
      premises := [.generalResult],
      conclusion := .sharedResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateConjugateSetup, premises := [],
      conclusion := .conjugateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConjugateCalculation,
      premises := [],
      conclusion := .conjugateCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConjugateResult,
      premises := [.generalResult, .conjugateSetup, .conjugateCalculation],
      conclusion := .conjugateResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainHeisenbergFormula,
      premises := [.conjugateResult],
      conclusion := .heisenbergFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAngularSetup, premises := [],
      conclusion := .angularSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAngularCalculation,
      premises := [],
      conclusion := .angularCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAngularResult,
      premises := [.generalResult, .angularSetup, .angularCalculation],
      conclusion := .angularResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainAngularFormulaPackage,
      premises := [.angularResult],
      conclusion := .angularFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateExtremalState, premises := [],
      conclusion := .extremalState, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySaturationCalculation,
      premises := [],
      conclusion := .saturationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSaturationResult,
      premises := [.angularResult, .extremalState, .saturationCalculation],
      conclusion := .saturationResult,
      inference := .interpretation,
      justification := .interpretiveInference },

    { id := .statePolynomialExpansion, premises := [],
      conclusion := .polynomialExpansion, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .statePolynomialAssessment,
      premises := [],
      conclusion := .polynomialAssessment,
      inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .derivePolynomialResult,
      premises := [.polynomialExpansion, .polynomialAssessment],
      conclusion := .polynomialResult,
      inference := .logicalComposition,
      justification := .authorExpectation }
  ]

def stepSources : StepId → List SourceRef
  | .stateMeanRms =>
      [originalPaper 163 "define expectation-integral mean and squared rms uncertainty"]
  | .retainMeanRmsFormulaPackage =>
      [originalPaper 163
        "retain the printed mean and rms formula package"
        .reconstructedStep]
  | .stateProofSetup =>
      [originalPaper 164 "state the proof scope and imported Schwarz input"]
  | .supplySchwarzCalculation =>
      [originalPaper 164 "retain commutator calibration without assuming the final dispersion-product bound"]
  | .deriveGeneralResult =>
      [originalPaper 163 "state the general commutator inequality and h times absolute C0 over 4 pi bound"]
  | .retainGeneralFormulaPackage =>
      [originalPaper 163
        "retain the printed normalized commutator and lower-bound formula package"
        .reconstructedStep]
  | .realizeSharedResult =>
      [originalPaper 163 "read the formula as a state-dispersion lower bound"]
  | .stateConjugateSetup =>
      [originalPaper 164 "select a canonical conjugate pair"]
  | .supplyConjugateCalculation =>
      [originalPaper 164 "specialize the commutator coefficient"]
  | .deriveConjugateResult =>
      [originalPaper 164 "recover Heisenberg's result"]
  | .retainHeisenbergFormula =>
      [originalPaper 164
        "retain the explicit h over 4 pi lower-bound formula"
        .reconstructedStep]
  | .stateAngularSetup =>
      [originalPaper 164 "select angular components and eigenstate"]
  | .supplyAngularCalculation =>
      [originalPaper 164 "calculate angular means, total square, dispersions, bound, and l-m reduction"]
  | .deriveAngularResult =>
      [originalPaper 164 "derive the l-m inequality"]
  | .retainAngularFormulaPackage =>
      [originalPaper 164
        "retain the printed angular component and l-m formula package"
        .reconstructedStep]
  | .stateExtremalState =>
      [originalPaper 164 "set m equal to l"]
  | .supplySaturationCalculation =>
      [originalPaper 164 "verify equality in the extremal state"]
  | .deriveSaturationResult =>
      [originalPaper 164 "interpret saturation as optimality"]
  | .statePolynomialExpansion =>
      [originalPaper 164 "consider momentum-polynomial operators"]
  | .statePolynomialAssessment =>
      [originalPaper 164 "assert that the proof follows the same lines"]
  | .derivePolynomialResult =>
      [originalPaper 164 "retain the asserted broader scope"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def definitionsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .meanRmsDefinitions,
    kind := .statisticalOperatorDefinitions,
    dependsOn := [],
    steps := [.stateMeanRms, .retainMeanRmsFormulaPackage],
    outputs := [.meanRms, .meanRmsFormula] }

def generalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalCommutatorProof,
    kind := .integrationByPartsAndSchwarz,
    dependsOn := [.meanRmsDefinitions],
    steps := [.stateProofSetup, .supplySchwarzCalculation,
      .deriveGeneralResult, .retainGeneralFormulaPackage,
      .realizeSharedResult],
    outputs := [.generalResult, .generalFormula, .sharedResult] }

def conjugateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conjugateSpecialization,
    kind := .canonicalPairRecovery,
    dependsOn := [.generalCommutatorProof],
    steps := [.stateConjugateSetup, .supplyConjugateCalculation,
      .deriveConjugateResult, .retainHeisenbergFormula],
    outputs := [.conjugateResult, .heisenbergFormula] }

def angularRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .angularMomentumApplication,
    kind := .angularMomentumCommutatorApplication,
    dependsOn := [.generalCommutatorProof],
    steps := [.stateAngularSetup, .supplyAngularCalculation,
      .deriveAngularResult, .retainAngularFormulaPackage],
    outputs := [.angularResult, .angularFormula] }

def saturationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .angularSaturation,
    kind := .extremalStateOptimality,
    dependsOn := [.angularMomentumApplication],
    steps := [.stateExtremalState, .supplySaturationCalculation,
      .deriveSaturationResult],
    outputs := [.saturationResult] }

def polynomialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .polynomialOperatorScope,
    kind := .statedGeneralOperatorExtension,
    dependsOn := [.generalCommutatorProof],
    steps := [.statePolynomialExpansion, .statePolynomialAssessment,
      .derivePolynomialResult],
    outputs := [.polynomialResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [definitionsRoute, generalRoute, conjugateRoute, angularRoute,
    saturationRoute, polynomialRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Robertson general uncertainty argument (1929)"
    sources :=
      [originalPaper 163 "complete original article, pp. 163-164"]
    claims := claims
    steps := steps
    mainConclusion := .generalResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem formula_routes_expose_checked_printed_packages :
    definitionsRoute.outputs = [.meanRms, .meanRmsFormula] ∧
      generalRoute.outputs =
        [.generalResult, .generalFormula, .sharedResult] ∧
      conjugateRoute.outputs =
        [.conjugateResult, .heisenbergFormula] ∧
      angularRoute.outputs = [.angularResult, .angularFormula] ∧
      argument.stepRule? .retainMeanRmsFormulaPackage =
        some ([.meanRms], .meanRmsFormula) ∧
      argument.stepRule? .retainGeneralFormulaPackage =
        some ([.generalResult], .generalFormula) ∧
      argument.stepRule? .retainHeisenbergFormula =
        some ([.conjugateResult], .heisenbergFormula) ∧
      argument.stepRule? .retainAngularFormulaPackage =
        some ([.angularResult], .angularFormula) ∧
      argument.ClaimReliesOnStep
        .generalFormula .deriveGeneralResult ∧
      argument.ClaimReliesOnStep
        .heisenbergFormula .deriveConjugateResult ∧
      argument.ClaimReliesOnStep
        .angularFormula .deriveAngularResult := by
  decide

theorem routes_have_exact_predecessor_graph :
    definitionsRoute.dependsOn = [] ∧
      generalRoute.dependsOn = [.meanRmsDefinitions] ∧
      conjugateRoute.dependsOn = [.generalCommutatorProof] ∧
      angularRoute.dependsOn = [.generalCommutatorProof] ∧
      saturationRoute.dependsOn = [.angularMomentumApplication] ∧
      polynomialRoute.dependsOn = [.generalCommutatorProof] := by
  native_decide

theorem local_input_steps_are_premise_free :
    argument.stepRule? .stateMeanRms =
        some ([], .meanRms) ∧
      argument.stepRule? .stateProofSetup =
        some ([], .proofSetup) ∧
      argument.stepRule? .stateConjugateSetup =
        some ([], .conjugateSetup) ∧
      argument.stepRule? .stateAngularSetup =
        some ([], .angularSetup) ∧
      argument.stepRule? .stateExtremalState =
        some ([], .extremalState) ∧
      argument.stepRule? .statePolynomialExpansion =
        some ([], .polynomialExpansion) ∧
      argument.stepRule? .statePolynomialAssessment =
        some ([], .polynomialAssessment) := by
  native_decide

theorem calculation_contracts_are_premise_free :
    argument.stepRule? .supplySchwarzCalculation =
        some ([], .schwarzCalculation) ∧
      argument.stepRule? .supplyConjugateCalculation =
        some ([], .conjugateCalculation) ∧
      argument.stepRule? .supplyAngularCalculation =
        some ([], .angularCalculation) ∧
      argument.stepRule? .supplySaturationCalculation =
        some ([], .saturationCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
      argument.stepRule? .deriveGeneralResult =
        some ([.meanRms, .proofSetup, .schwarzCalculation],
          .generalResult) ∧
      argument.stepRule? .retainGeneralFormulaPackage =
        some ([.generalResult], .generalFormula) ∧
      argument.stepRule? .realizeSharedResult =
        some ([.generalResult], .sharedResult) ∧
      argument.stepRule? .deriveConjugateResult =
        some ([.generalResult, .conjugateSetup, .conjugateCalculation],
          .conjugateResult) ∧
      argument.stepRule? .retainHeisenbergFormula =
        some ([.conjugateResult], .heisenbergFormula) ∧
      argument.stepRule? .deriveAngularResult =
        some ([.generalResult, .angularSetup, .angularCalculation],
          .angularResult) ∧
      argument.stepRule? .retainAngularFormulaPackage =
        some ([.angularResult], .angularFormula) ∧
      argument.stepRule? .deriveSaturationResult =
        some ([.angularResult, .extremalState, .saturationCalculation],
          .saturationResult) ∧
      argument.stepRule? .derivePolynomialResult =
        some ([.polynomialExpansion, .polynomialAssessment],
          .polynomialResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .conjugateResult .deriveGeneralResult ∧
      argument.ClaimReliesOnStep
        .angularResult .deriveGeneralResult ∧
      argument.ClaimReliesOnStep
        .saturationResult .deriveAngularResult := by
  decide

theorem general_result_retains_imported_schwarz_input :
    argument.ClaimReliesOnJustification
      .generalResult .importedResult := by
  decide

theorem saturation_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .saturationResult .interpretiveInference := by
  decide

theorem polynomial_extension_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .polynomialResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.Robertson1929
