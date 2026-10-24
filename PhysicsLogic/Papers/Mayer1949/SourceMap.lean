import PhysicsLogic.Logic.Route

/-!
# Mayer 1949 Source Map

Auxiliary provenance and paper order for
`PhysicsLogic.Papers.Mayer1949`. The graph records no physical premise or
conclusion by itself.

Journal page 1969 also contains the end of Feenberg, Hammack, and Nordheim's
separate letter. Only Mayer's text after her title, its continuation, and
her Tables I-II supply the claims below; the neighboring theory-scope
discussion and the erratum on page 1970 are excluded.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Mayer1949

open PhysicsLogic.Logic

inductive Atom where
  | spinEvidenceSetup
  | spinEvidenceCalculation
  | highJOrderingEvidence
  | shellClosureSetup
  | levelOrderQualification
  | spinOrbitLevelCalculation
  | spinOrbitLevelOrderOutputs
  | higherJBindingEnergyPreference
  | shellFillingCalculation
  | higherMagicClosures
  | tableOneHighJCapacityFormulae
  | observedHigherClosureStability
  | empiricalAssessmentSetup
  | empiricalDataScopeQualification
  | isotopeAssignmentCalculation
  | empiricalOrderingQualificationCalculation
  | qualifiedOrderingEvidence
  | qualifiedEmpiricalAgreement
  | interpretationAndScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | spinSetup
  | spinCalculation
  | spinResult
  | shellSetup
  | tableOrderQualification
  | levelCalculation
  | levelResult
  | bindingEnergyOrder
  | fillingCalculation
  | shellResult
  | tableOneCapacityFormulae
  | observedStability
  | empiricalSetup
  | dataScopeQualification
  | isotopeCalculation
  | orderingQualificationCalculation
  | orderingQualificationEvidence
  | empiricalResult
  | interpretationScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateSpinSetup
  | supplySpinCalculation
  | deriveSpinResult
  | stateShellSetup
  | stateTableOrderQualification
  | supplyLevelCalculation
  | deriveLevelResult
  | deriveBindingEnergyOrder
  | supplyFillingCalculation
  | deriveShellResult
  | retainTableOneHighJCapacityFormulae
  | stateObservedStability
  | assembleEmpiricalSetup
  | stateDataScopeQualification
  | supplyIsotopeCalculation
  | supplyOrderingQualificationCalculation
  | deriveOrderingQualificationEvidence
  | deriveEmpiricalResult
  | supplyInterpretationScopeCalculation
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | spinMomentEvidence
  | spinOrbitShellClosure
  | isotopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | oddNucleusSpinEvidence
  | strongSpinOrbitLevelFilling
  | isotopeAssignmentComparison
  | qualifiedShellAndIsomerismInterpretation
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Maria Goeppert Mayer, On Closed Shells in Nuclei. II, Physical Review 75 (1949), 1969-1970"
    locator := locator ++ ": " ++ description
    relation := relation }

def page
    (number description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ number) description relation

def pageRange
    (numbers description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal pages " ++ numbers) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .spinSetup .spinEvidenceSetup .setupPremise
      [page "1969"
        "use compiled spins and magnetic moments of even-odd nuclei; retain sodium-23 and manganese-55 spin discrepancies, cobalt-59 and europium-153 moment-based orbital assignments, niobium-93 g9/2, and the experimentally doubtful molybdenum-95 spin report"],
    paperClaim .spinCalculation .spinEvidenceCalculation .evidence
      [page "1969"
        "interpret the compiled spin and moment evidence as a whole; manganese-55 spin alone does not fix orbital l, cobalt-59 has the expected spin but a different moment-based orbital assignment, and doubtful molybdenum-95 is not a confirmed exception"
        .reconstructedStep],
    paperClaim .spinResult .highJOrderingEvidence .mainConclusion
      [page "1969"
        "the tabulations indicate that spin-orbit coupling favors the state of higher total angular momentum"],

    paperClaim .shellSetup .shellClosureSetup .setupPremise
      [page "1969"
        "start from the square-well ordering and use the individual-particle shell approximation"],
    paperClaim .tableOrderQualification .levelOrderQualification
      .intermediate
      [page "1969"
        "within-shell levels are close and need not follow Table I, while same-l spin-partner order is maintained"],
    paperClaim .levelCalculation .spinOrbitLevelCalculation .intermediate
      [page "1969"
        "assume positive f/g/h/i spin-orbit partner binding-energy gaps strictly increasing with orbital angular momentum, retain common-l and doubled-j values, and avoid major non-spin-orbit crossings"
        .reconstructedStep,
       page "1969"
        "realize each partner pair by a common effective E0 plus c L.S interaction and binding B=-E; the angular-Casimir formula is a formal reconstruction of the assumed splitting, not a microscopic force or radial calculation in the letter"
        .reconstructedStep],
    paperClaim .levelResult .spinOrbitLevelOrderOutputs .intermediate
      [page "1969"
        "apply the spin-orbit calculation to the square-well setup and retain strictly increasing actual f/g/h/i binding-energy splittings before using the higher-j partner order"
        .reconstructedStep],
    paperClaim .bindingEnergyOrder .higherJBindingEnergyPreference
      .mainConclusion
      [page "1969"
        "each favored partner has the same orbital angular momentum, strictly greater total j, and strictly greater actual binding energy; increasing partner gaps remain a separate premise"],
    paperClaim .fillingCalculation .shellFillingCalculation .intermediate
      [page "1969"
        "use Table I level capacities and ordered filling to assemble the full displayed shell sequence, then project its higher subset for the shared route"
        .reconstructedStep],
    paperClaim .shellResult .higherMagicClosures .mainConclusion
      [page "1969"
        "obtain the full displayed shell sequence and the higher closures 28, 50, 82, and 126 at high-angular-momentum spin-orbit breaks",
       page "1969"
        "project the Mayer/HJS common higher subset from the displayed shell sequence rather than treating it as an independent filling calculation"
        .reconstructedStep],
    paperClaim .tableOneCapacityFormulae
      .tableOneHighJCapacityFormulae .intermediate
      [page "1969"
        "retain Table I's f7/2, g9/2, h11/2, and i13/2 state counts as the 2j+1 multiplicities attached to the selected high-j orbitals"],

    paperClaim .observedStability .observedHigherClosureStability .evidence
      [page "1969"
        "retain the empirical enhanced-stability pattern separately from the calculated shell sequence"],
    paperClaim .empiricalSetup .empiricalAssessmentSetup .intermediate
      [pageRange "1969-1970"
        "assemble the calculated shell closure and observed stability inputs for comparison"
        .reconstructedStep],
    paperClaim .dataScopeQualification
      .empiricalDataScopeQualification .evidence
      [page "1969"
        "Table II lists known and unambiguous odd-nucleus assignments only through particle number 83; later data are limited, so no reported exception does not establish a complete tail"],
    paperClaim .isotopeCalculation .isotopeAssignmentCalculation
      .evidence
      [pageRange "1969-1970"
        "track the f7/2, g9/2, h11/2, and terminal-shell assignments, including manganese-55, cobalt-59, europium-153, and contrary or doubtful cases"
        .reconstructedStep],
    paperClaim .orderingQualificationCalculation
      .empiricalOrderingQualificationCalculation .evidence
      [page "1970"
        "assess the thallium-203/thallium-205 h11/2-3s1/2 crossing, distinct spin, opposite orbital parity, and pair-only h11/2 appearance"
        .reconstructedStep],
    paperClaim .orderingQualificationEvidence .qualifiedOrderingEvidence
      .mainConclusion
      [page "1970"
        "retain the thallium-203/thallium-205 h11/2-3s1/2 crossing and pair-filling caveat as qualified evidence"],
    paperClaim .empiricalResult .qualifiedEmpiricalAgreement
      .mainConclusion
      [pageRange "1969-1970"
        "the agreement is satisfactory while the named doubtful or contrary assignments remain explicit"],

    paperClaim .interpretationScope .interpretationAndScope .intermediate
      [pageRange "1969-1970"
        "Mayer's opening paragraph relates the higher closures to spin-orbit breaks; her final paragraph interprets shell-end isomerism through adjacent levels of very different spins and expects different parity"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [pageRange "1969-1970"
        "combine the calculated closures and qualified isotope agreement with the spin-orbit and shell-end isomerism interpretations, retaining Mayer's ordering, exception, pairing, and limited-data qualifications"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSpinSetup, premises := [], conclusion := .spinSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplySpinCalculation, premises := [],
      conclusion := .spinCalculation, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .deriveSpinResult,
      premises := [.spinSetup, .spinCalculation],
      conclusion := .spinResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateShellSetup, premises := [], conclusion := .shellSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateTableOrderQualification, premises := [],
      conclusion := .tableOrderQualification,
      inference := .introduce, justification := .controlledApproximation },
    { id := .supplyLevelCalculation, premises := [],
      conclusion := .levelCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLevelResult,
      premises := [.shellSetup, .levelCalculation],
      conclusion := .levelResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveBindingEnergyOrder,
      premises := [.levelResult],
      conclusion := .bindingEnergyOrder,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyFillingCalculation, premises := [],
      conclusion := .fillingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveShellResult,
      premises :=
        [.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation],
      conclusion := .shellResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainTableOneHighJCapacityFormulae,
      premises := [.shellResult],
      conclusion := .tableOneCapacityFormulae,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateObservedStability, premises := [],
      conclusion := .observedStability, inference := .evidentialSupport,
      justification := .physicalPrinciple },
    { id := .assembleEmpiricalSetup,
      premises := [.shellResult, .observedStability],
      conclusion := .empiricalSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateDataScopeQualification, premises := [],
      conclusion := .dataScopeQualification,
      inference := .evidentialSupport, justification := .paperDerivation },
    { id := .supplyIsotopeCalculation, premises := [],
      conclusion := .isotopeCalculation, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .supplyOrderingQualificationCalculation,
      premises := [],
      conclusion := .orderingQualificationCalculation,
      inference := .evidentialSupport, justification := .paperDerivation },
    { id := .deriveOrderingQualificationEvidence,
      premises := [.empiricalSetup, .orderingQualificationCalculation],
      conclusion := .orderingQualificationEvidence,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveEmpiricalResult,
      premises :=
        [.empiricalSetup, .dataScopeQualification, .isotopeCalculation,
          .orderingQualificationEvidence],
      conclusion := .empiricalResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyInterpretationScopeCalculation, premises := [],
      conclusion := .interpretationScope, inference := .introduce,
      justification := .interpretiveInference },
    { id := .assembleCompleteResult,
      premises := [.spinResult, .shellResult, .empiricalResult,
        .interpretationScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateSpinSetup =>
      [page "1969" "select source-valued spin reports, optional moment-derived orbital assignments, and the doubtful molybdenum-95 qualifier"]
  | .supplySpinCalculation =>
      [page "1969" "supply the global compiled-data interpretation independently of the six selected report records; derive the reported exception distinctions from those records"
        .reconstructedStep]
  | .deriveSpinResult =>
      [page "1969" "infer preference for the higher-j state"]
  | .stateShellSetup =>
      [page "1969" "select the square-well individual-particle ordering"]
  | .stateTableOrderQualification =>
      [page "1969"
        "retain close within-shell energies, nonfixed table order, and same-l partner order"]
  | .supplyLevelCalculation =>
      [page "1969" "apply strong angular-momentum-dependent spin-orbit splitting with explicit selected-partner l and doubled-j values, common parent-level coefficients, and effective angular-Casimir energies"
        .reconstructedStep]
  | .deriveLevelResult =>
      [page "1969"
        "apply the level-ordering contract to the selected square-well setup"
        .reconstructedStep]
  | .deriveBindingEnergyOrder =>
      [page "1969"
        "combine the selected doubled-j values with the strict higher-j binding-energy inequalities for all four spin-orbit partner pairs; within the effective realization, this fixes a negative coupling sign but does not identify increasing gaps with increasing coefficient magnitude"
        .reconstructedStep]
  | .supplyFillingCalculation =>
      [page "1969" "sum Table I capacities, assemble the displayed sequence, and project the common higher subset"
        .reconstructedStep]
  | .deriveShellResult =>
      [page "1969" "identify the full displayed sequence and the projected higher magic-number breaks"
        .reconstructedStep]
  | .retainTableOneHighJCapacityFormulae =>
      [page "1969"
        "retain Table I's selected high-j state counts as twice-j plus one"]
  | .stateObservedStability =>
      [page "1969" "retain the empirical enhanced-stability pattern"]
  | .assembleEmpiricalSetup =>
      [pageRange "1969-1970"
        "combine the calculated closure and observed stability inputs for isotope comparison"
        .reconstructedStep]
  | .stateDataScopeQualification =>
      [page "1969"
        "retain known and unambiguous assignments through 83 together with the limited later data"]
  | .supplyIsotopeCalculation =>
      [pageRange "1969-1970" "evaluate the listed orbital assignments"
        .reconstructedStep]
  | .supplyOrderingQualificationCalculation =>
      [page "1970"
        "evaluate the thallium crossing and pair-only h11/2 appearance"
        .reconstructedStep]
  | .deriveOrderingQualificationEvidence =>
      [page "1970"
        "retain the near-degenerate crossing and pair-filling caveat"]
  | .deriveEmpiricalResult =>
      [page "1970" "state satisfactory agreement with exceptions"]
  | .supplyInterpretationScopeCalculation =>
      [pageRange "1969-1970"
        "supply Mayer's closure interpretation and final shell-end isomerism and parity interpretation"]
  | .assembleCompleteResult =>
      [pageRange "1969-1970" "assemble the qualified conclusion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def spinEvidenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinMomentEvidence, kind := .oddNucleusSpinEvidence,
    dependsOn := [],
    steps := [.stateSpinSetup, .supplySpinCalculation,
      .deriveSpinResult],
    outputs := [.spinSetup, .spinCalculation, .spinResult] }

def shellClosureRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spinOrbitShellClosure, kind := .strongSpinOrbitLevelFilling,
    dependsOn := [],
    steps := [.stateShellSetup, .stateTableOrderQualification,
      .supplyLevelCalculation,
      .deriveLevelResult, .deriveBindingEnergyOrder,
      .supplyFillingCalculation, .deriveShellResult,
      .retainTableOneHighJCapacityFormulae],
    outputs := [.shellSetup, .tableOrderQualification, .levelCalculation,
      .levelResult, .bindingEnergyOrder, .fillingCalculation, .shellResult,
      .tableOneCapacityFormulae] }

def empiricalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .isotopeAssessment, kind := .isotopeAssignmentComparison,
    dependsOn := [.spinOrbitShellClosure],
    steps := [.stateObservedStability, .assembleEmpiricalSetup,
      .stateDataScopeQualification,
      .supplyIsotopeCalculation,
      .supplyOrderingQualificationCalculation,
      .deriveOrderingQualificationEvidence, .deriveEmpiricalResult],
    outputs := [.observedStability, .empiricalSetup, .dataScopeQualification,
      .isotopeCalculation, .orderingQualificationCalculation,
      .orderingQualificationEvidence, .empiricalResult] }

def qualifiedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedConclusion,
    kind := .qualifiedShellAndIsomerismInterpretation,
    dependsOn := [.spinMomentEvidence, .spinOrbitShellClosure,
      .isotopeAssessment],
    steps := [.supplyInterpretationScopeCalculation, .assembleCompleteResult],
    outputs := [.interpretationScope, .completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [spinEvidenceRoute, shellClosureRoute, empiricalRoute, qualifiedRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Mayer strong-spin-orbit nuclear shell ordering (1949)"
    sources :=
      [originalPaper "complete original article, journal pages 1969-1970"
        "primary source"]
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
    spinEvidenceRoute.dependsOn = [] ∧
      shellClosureRoute.dependsOn = [] ∧
      empiricalRoute.dependsOn = [.spinOrbitShellClosure] ∧
      qualifiedRoute.dependsOn =
        [.spinMomentEvidence, .spinOrbitShellClosure,
          .isotopeAssessment] := by
  decide

theorem local_inputs_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateSpinSetup =
        some ([], .spinSetup) ∧
      argument.stepRule? .stateShellSetup =
        some ([], .shellSetup) ∧
      argument.stepRule? .stateTableOrderQualification =
        some ([], .tableOrderQualification) ∧
      argument.stepRule? .stateObservedStability =
        some ([], .observedStability) ∧
      argument.stepRule? .stateDataScopeQualification =
        some ([], .dataScopeQualification) := by
  decide

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySpinCalculation =
        some ([], .spinCalculation) ∧
      argument.stepRule? .supplyLevelCalculation =
        some ([], .levelCalculation) ∧
      argument.stepRule? .supplyFillingCalculation =
        some ([], .fillingCalculation) ∧
      argument.stepRule? .supplyIsotopeCalculation =
        some ([], .isotopeCalculation) ∧
      argument.stepRule? .supplyOrderingQualificationCalculation =
        some ([], .orderingQualificationCalculation) ∧
      argument.stepRule? .supplyInterpretationScopeCalculation =
        some ([], .interpretationScope) := by
  decide

theorem source_ordered_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSpinResult =
        some ([.spinSetup, .spinCalculation], .spinResult) ∧
      argument.stepRule? .deriveLevelResult =
        some ([.shellSetup, .levelCalculation], .levelResult) ∧
      argument.stepRule? .deriveBindingEnergyOrder =
        some ([.levelResult], .bindingEnergyOrder) ∧
      argument.stepRule? .deriveShellResult =
        some ([.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation],
          .shellResult) ∧
      argument.stepRule? .assembleEmpiricalSetup =
        some ([.shellResult, .observedStability], .empiricalSetup) ∧
      argument.stepRule? .deriveOrderingQualificationEvidence =
        some ([.empiricalSetup, .orderingQualificationCalculation],
          .orderingQualificationEvidence) ∧
      argument.stepRule? .deriveEmpiricalResult =
        some ([.empiricalSetup, .dataScopeQualification,
          .isotopeCalculation, .orderingQualificationEvidence],
          .empiricalResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.spinResult, .shellResult, .empiricalResult,
          .interpretationScope], .completeResult) := by
  decide

theorem table_one_high_j_capacity_formulae_are_retained_from_shell_result :
    argument.stepRule? .retainTableOneHighJCapacityFormulae =
      some ([.shellResult], .tableOneCapacityFormulae) := by
  decide

theorem filling_and_empirical_routes_consume_established_intermediates :
    argument.ClaimReliesOnStep
        .shellResult .deriveLevelResult ∧
      argument.ClaimReliesOnStep
        .shellResult .deriveBindingEnergyOrder ∧
      argument.ClaimReliesOnStep
        .empiricalSetup .deriveShellResult ∧
      argument.ClaimReliesOnStep
        .empiricalResult .assembleEmpiricalSetup ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSpinResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveShellResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveEmpiricalResult := by
  decide

theorem shell_result_retains_controlled_model_status :
    argument.ClaimReliesOnJustification
      .shellResult .controlledApproximation := by
  decide

theorem shell_result_retains_qualified_table_order :
    argument.ClaimReliesOnStep
      .shellResult .stateTableOrderQualification := by
  decide

theorem empirical_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .empiricalResult .interpretiveInference := by
  decide

theorem empirical_result_retains_crossing_and_pairing_qualification :
    argument.ClaimReliesOnStep
      .empiricalResult .deriveOrderingQualificationEvidence := by
  decide

theorem empirical_result_retains_data_scope_qualification :
    argument.ClaimReliesOnStep
      .empiricalResult .stateDataScopeQualification := by
  decide

theorem complete_result_retains_interpretation_without_neighboring_open_obligations :
    argument.ClaimReliesOnJustification
        .completeResult .interpretiveInference ∧
      ¬argument.ClaimReliesOnJustification
        .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Mayer1949
