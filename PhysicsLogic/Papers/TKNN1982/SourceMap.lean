import PhysicsLogic.Logic.Route

/-!
# TKNN 1982 Source Map

Auxiliary provenance, paper order, and epistemic status for
`PhysicsLogic.Papers.TKNN1982`.  This graph is not the semantic
formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TKNN1982

open PhysicsLogic.Logic

inductive Atom where
  | magneticBlochSetup
  | magneticBlochCalculation
  | magneticBlochResult
  | KuboCurvatureSetup
  | KuboCurvatureCalculation
  | KuboCurvatureResult
  | integerQuantizationSetup
  | integerQuantizationCalculation
  | integerQuantizedHallResult
  | weakPotentialSetup
  | weakPotentialCalculation
  | weakPotentialResult
  | tightBindingSetup
  | tightBindingCalculation
  | tightBindingResult
  | deformationStabilitySetup
  | conditionalDeformationCalculation
  | gapNonclosureExpectation
  | deformationAssessment
  | scopeCalculation
  | scopeAndIrrationalFluxResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | magneticBlochSetup
  | magneticBlochCalculation
  | magneticBlochResult
  | KuboCurvatureSetup
  | KuboCurvatureCalculation
  | KuboCurvatureResult
  | integerQuantizationSetup
  | integerQuantizationCalculation
  | integerQuantizedHallResult
  | weakPotentialSetup
  | weakPotentialCalculation
  | weakPotentialResult
  | tightBindingSetup
  | tightBindingCalculation
  | tightBindingResult
  | deformationStabilitySetup
  | conditionalDeformationCalculation
  | gapNonclosureExpectation
  | deformationAssessment
  | scopeCalculation
  | scopeAndIrrationalFluxResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMagneticBlochSetup
  | calculateMagneticBlochFamily
  | deriveMagneticBlochResult
  | stateKuboCurvatureSetup
  | calculateKuboCurvature
  | deriveKuboCurvatureResult
  | stateIntegerQuantizationSetup
  | calculateIntegerQuantization
  | deriveIntegerQuantizedHallResult
  | stateWeakPotentialSetup
  | calculateWeakPotentialValues
  | deriveWeakPotentialResult
  | stateTightBindingSetup
  | calculateTightBindingValues
  | deriveTightBindingResult
  | stateDeformationStabilitySetup
  | calculateConditionalDeformationStability
  | recordGapNonclosureExpectation
  | deriveDeformationAssessment
  | calculateScopeAndIrrationalLimit
  | deriveScopeAndIrrationalFluxResult
  | assembleCompleteScopedResult
deriving DecidableEq, Repr

inductive RouteId where
  | magneticBlochReduction
  | KuboCurvature
  | integerQuantization
  | weakPotential
  | tightBinding
  | deformationStability
  | scopeAndIrrationalFlux
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | generalizedMagneticBlochConstruction
  | bulkLinearResponseReduction
  | boundaryPhaseTopologicalQuantization
  | HarperDiophantineCalculation
  | strongPotentialDifferenceEquation
  | qualifiedGapPreservingDeformation
  | responseAndFluxLimitQualification
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. J. Thouless, M. Kohmoto, M. P. Nightingale, and M. den Nijs, Quantized Hall Conductance in a Two-Dimensional Periodic Potential, Physical Review Letters 49 (1982), 405-408"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal p. " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .magneticBlochSetup .magneticBlochSetup .setupPremise
      [journalPage "405-406"
        "select a noninteracting two-dimensional electron gas in a uniform perpendicular field and periodic potential with rational flux per cell"],
    paperClaim .magneticBlochCalculation .magneticBlochCalculation .intermediate
      [journalPage "406, eqs. (1)-(3)"
        "derive generalized Bloch conditions, the momentum-space Hamiltonian family, and velocity derivatives"
        .reconstructedStep],
    paperClaim .magneticBlochResult .magneticBlochResult .mainConclusion
      [journalPage "406"
        "obtain the magnetic Brillouin-zone family used by the bulk calculation"],

    paperClaim .KuboCurvatureSetup .KuboCurvatureSetup .setupPremise
      [journalPage "406"
        "select nonoverlapping occupied subbands with the Fermi energy in a gap and a weak-field linear-response regime"],
    paperClaim .KuboCurvatureCalculation .KuboCurvatureCalculation .intermediate
      [journalPage "406, eqs. (4)-(5)"
        "rewrite the bulk Kubo formula using Hamiltonian derivatives and occupied-state derivatives"
        .reconstructedStep],
    paperClaim .KuboCurvatureResult .KuboCurvatureResult .mainConclusion
      [journalPage "406"
        "express the occupied-subband Hall response as a momentum-space curvature integral"],

    paperClaim .integerQuantizationSetup .integerQuantizationSetup .setupPremise
      [journalPage "406"
        "use local analyticity and boundary return up to phase on the magnetic momentum cell"],
    paperClaim .integerQuantizationCalculation
      .integerQuantizationCalculation .intermediate
      [journalPage "406"
        "apply Stokes's theorem and calculate the phase winding around the unit cell"
        .reconstructedStep],
    paperClaim .integerQuantizedHallResult
      .integerQuantizedHallResult .mainConclusion
      [journalPage "405-406"
        "the Hall conductance is an integer multiple of the conductance unit when the Fermi energy lies in a gap"],

    paperClaim .weakPotentialSetup .weakPotentialSetup .setupPremise
      [journalPage "406-407"
        "enter the weak periodic-potential regime and expand within a Landau level"],
    paperClaim .weakPotentialCalculation .weakPotentialCalculation .intermediate
      [journalPage "407, eqs. (7)-(11)"
        "derive Harper's equation, retain r = s_r q + t_r p with 2|s_r| < p, and retain sigma_xy = (e^2/h)(t_v + N - 1)"
        .reconstructedStep],
    paperClaim .weakPotentialResult .weakPotentialResult .mainConclusion
      [journalPage "407"
        "obtain explicit weak-potential Hall currents with the retained Diophantine and conductance formulas"],

    paperClaim .tightBindingSetup .tightBindingSetup .setupPremise
      [journalPage "407-408"
        "enter the strong-potential tight-binding regime"],
    paperClaim .tightBindingCalculation .tightBindingCalculation .intermediate
      [journalPage "407-408"
        "derive the magnetic difference equation and the interchange of the two rational-flux roles"
        .reconstructedStep],
    paperClaim .tightBindingResult .tightBindingResult .mainConclusion
      [journalPage "408"
        "obtain the corresponding explicit tight-binding subband Hall values"],

    paperClaim .deformationStabilitySetup .deformationStabilitySetup
      .setupPremise
      [journalPage "407"
        "connect the tractable anisotropic Harper problem to the isotropic problem by varying the potential ratio"],
    paperClaim .conditionalDeformationCalculation
      .conditionalDeformationCalculation .intermediate
      [journalPage "407"
        "state that a subband quantum number cannot change unless a gap closes"
        .reconstructedStep],
    paperClaim .gapNonclosureExpectation .gapNonclosureExpectation
      .evidence
      [journalPage "407"
        "the authors believe no gap closes during the variation and explicitly say they have no proof"],
    paperClaim .deformationAssessment .deformationAssessment .mainConclusion
      [journalPage "407"
        "retain topological stability conditionally while preserving the unresolved gap-nonclosure obligation"],

    paperClaim .scopeCalculation .scopeCalculation .intermediate
      [journalPage "405, 408"
        "record strong-field tunneling, restricted disorder scope, gap persistence, and rational approximation to irrational flux"
        .reconstructedStep],
    paperClaim .scopeAndIrrationalFluxResult
      .scopeAndIrrationalFluxResult .mainConclusion
      [journalPage "406, 408"
        "extend a persistent-gap value by a rational-flux limit while keeping the linear-response limitations explicit"],
    paperClaim .completeScopedResult .completeScopedResult .mainConclusion
      [journalPage "405-408"
        "collect the bulk quantization, explicit limiting calculations, conditional deformation, and scope qualifications"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMagneticBlochSetup, premises := [],
      conclusion := .magneticBlochSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateMagneticBlochFamily, premises := [],
      conclusion := .magneticBlochCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMagneticBlochResult,
      premises := [.magneticBlochSetup, .magneticBlochCalculation],
      conclusion := .magneticBlochResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateKuboCurvatureSetup, premises := [],
      conclusion := .KuboCurvatureSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateKuboCurvature, premises := [],
      conclusion := .KuboCurvatureCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveKuboCurvatureResult,
      premises := [.magneticBlochResult, .KuboCurvatureSetup,
        .KuboCurvatureCalculation],
      conclusion := .KuboCurvatureResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateIntegerQuantizationSetup, premises := [],
      conclusion := .integerQuantizationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateIntegerQuantization, premises := [],
      conclusion := .integerQuantizationCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveIntegerQuantizedHallResult,
      premises :=
        [.KuboCurvatureResult, .integerQuantizationSetup,
          .integerQuantizationCalculation],
      conclusion := .integerQuantizedHallResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateWeakPotentialSetup, premises := [],
      conclusion := .weakPotentialSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateWeakPotentialValues, premises := [],
      conclusion := .weakPotentialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveWeakPotentialResult,
      premises := [.integerQuantizedHallResult, .weakPotentialSetup,
        .weakPotentialCalculation],
      conclusion := .weakPotentialResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateTightBindingSetup, premises := [],
      conclusion := .tightBindingSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateTightBindingValues, premises := [],
      conclusion := .tightBindingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTightBindingResult,
      premises := [.integerQuantizedHallResult, .tightBindingSetup,
        .tightBindingCalculation],
      conclusion := .tightBindingResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateDeformationStabilitySetup, premises := [],
      conclusion := .deformationStabilitySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateConditionalDeformationStability, premises := [],
      conclusion := .conditionalDeformationCalculation,
      inference := .deformation, justification := .deformationArgument },
    { id := .recordGapNonclosureExpectation, premises := [],
      conclusion := .gapNonclosureExpectation,
      inference := .evidentialSupport,
      justification := .authorExpectation },
    { id := .deriveDeformationAssessment,
      premises :=
        [.integerQuantizedHallResult, .deformationStabilitySetup,
          .conditionalDeformationCalculation, .gapNonclosureExpectation],
      conclusion := .deformationAssessment,
      inference := .logicalComposition, justification := .openObligation },

    { id := .calculateScopeAndIrrationalLimit, premises := [],
      conclusion := .scopeCalculation, inference := .transport,
      justification := .controlledApproximation },
    { id := .deriveScopeAndIrrationalFluxResult,
      premises := [.integerQuantizedHallResult, .scopeCalculation],
      conclusion := .scopeAndIrrationalFluxResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .assembleCompleteScopedResult,
      premises :=
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult],
      conclusion := .completeScopedResult,
      inference := .logicalComposition, justification := .paperDerivation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateMagneticBlochSetup =>
      [journalPage "405-406" "state the periodic magnetic-electron setup"]
  | .calculateMagneticBlochFamily =>
      [journalPage "406" "derive equations (1)-(3)" .reconstructedStep]
  | .deriveMagneticBlochResult =>
      [journalPage "406" "obtain the magnetic momentum family"]
  | .stateKuboCurvatureSetup =>
      [journalPage "406" "select isolated occupied subbands and a gap"]
  | .calculateKuboCurvature =>
      [journalPage "406" "derive equations (4)-(5)" .reconstructedStep]
  | .deriveKuboCurvatureResult =>
      [journalPage "406" "identify the curvature-integral response"]
  | .stateIntegerQuantizationSetup =>
      [journalPage "406" "state the phase-patching setup"]
  | .calculateIntegerQuantization =>
      [journalPage "406" "calculate the integer boundary winding"
        .reconstructedStep]
  | .deriveIntegerQuantizedHallResult =>
      [journalPage "405-406" "derive integer Hall quantization"]
  | .stateWeakPotentialSetup =>
      [journalPage "406-407" "enter the weak-potential limit"]
  | .calculateWeakPotentialValues =>
      [journalPage "407"
        "derive Harper data and retain equations (9) and (11)"
        .reconstructedStep]
  | .deriveWeakPotentialResult =>
      [journalPage "407"
        "obtain weak-potential subband currents with equations (9) and (11)"]
  | .stateTightBindingSetup =>
      [journalPage "407-408" "enter the tight-binding limit"]
  | .calculateTightBindingValues =>
      [journalPage "407-408" "calculate the strong-potential values"
        .reconstructedStep]
  | .deriveTightBindingResult =>
      [journalPage "408" "obtain tight-binding subband currents"]
  | .stateDeformationStabilitySetup =>
      [journalPage "407" "vary the Harper anisotropy"]
  | .calculateConditionalDeformationStability =>
      [journalPage "407" "state invariance while gaps stay open"
        .reconstructedStep]
  | .recordGapNonclosureExpectation =>
      [journalPage "407" "record belief and explicit absence of proof"]
  | .deriveDeformationAssessment =>
      [journalPage "407" "retain the conditional stability assessment"]
  | .calculateScopeAndIrrationalLimit =>
      [journalPage "406, 408" "analyze field strength and flux limits"
        .reconstructedStep]
  | .deriveScopeAndIrrationalFluxResult =>
      [journalPage "406, 408" "state the qualified limiting conclusion"]
  | .assembleCompleteScopedResult =>
      [journalPage "405-408" "collect the scoped paper result"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def magneticBlochRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magneticBlochReduction,
    kind := .generalizedMagneticBlochConstruction,
    dependsOn := [],
    steps :=
      [.stateMagneticBlochSetup, .calculateMagneticBlochFamily,
        .deriveMagneticBlochResult],
    outputs := [.magneticBlochResult] }

def KuboCurvatureRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .KuboCurvature, kind := .bulkLinearResponseReduction,
    dependsOn := [.magneticBlochReduction],
    steps :=
      [.stateKuboCurvatureSetup, .calculateKuboCurvature,
        .deriveKuboCurvatureResult],
    outputs := [.KuboCurvatureResult] }

def integerQuantizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .integerQuantization,
    kind := .boundaryPhaseTopologicalQuantization,
    dependsOn := [.KuboCurvature],
    steps :=
      [.stateIntegerQuantizationSetup, .calculateIntegerQuantization,
        .deriveIntegerQuantizedHallResult],
    outputs := [.integerQuantizedHallResult] }

def weakPotentialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .weakPotential, kind := .HarperDiophantineCalculation,
    dependsOn := [.integerQuantization],
    steps :=
      [.stateWeakPotentialSetup, .calculateWeakPotentialValues,
        .deriveWeakPotentialResult],
    outputs := [.weakPotentialResult] }

def tightBindingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .tightBinding, kind := .strongPotentialDifferenceEquation,
    dependsOn := [.integerQuantization],
    steps :=
      [.stateTightBindingSetup, .calculateTightBindingValues,
        .deriveTightBindingResult],
    outputs := [.tightBindingResult] }

def deformationStabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .deformationStability,
    kind := .qualifiedGapPreservingDeformation,
    dependsOn := [.integerQuantization],
    steps :=
      [.stateDeformationStabilitySetup,
        .calculateConditionalDeformationStability,
        .recordGapNonclosureExpectation, .deriveDeformationAssessment],
    outputs := [.deformationAssessment] }

def scopeAndIrrationalFluxRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAndIrrationalFlux,
    kind := .responseAndFluxLimitQualification,
    dependsOn := [.integerQuantization],
    steps :=
      [.calculateScopeAndIrrationalLimit,
        .deriveScopeAndIrrationalFluxResult],
    outputs := [.scopeAndIrrationalFluxResult] }

def completeScopedResultRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn :=
      [.weakPotential, .tightBinding, .deformationStability,
        .scopeAndIrrationalFlux],
    steps := [.assembleCompleteScopedResult],
    outputs := [.completeScopedResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [magneticBlochRoute, KuboCurvatureRoute, integerQuantizationRoute,
    weakPotentialRoute, tightBindingRoute, deformationStabilityRoute,
    scopeAndIrrationalFluxRoute, completeScopedResultRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "TKNN quantized Hall-conductance argument (1982)"
    sources :=
      [originalPaper "complete original article, journal pp. 405-408"
        "primary source" .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .completeScopedResult }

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
    magneticBlochRoute.dependsOn = [] /\
      KuboCurvatureRoute.dependsOn = [.magneticBlochReduction] /\
      integerQuantizationRoute.dependsOn = [.KuboCurvature] /\
      weakPotentialRoute.dependsOn = [.integerQuantization] /\
      tightBindingRoute.dependsOn = [.integerQuantization] /\
      deformationStabilityRoute.dependsOn = [.integerQuantization] /\
      scopeAndIrrationalFluxRoute.dependsOn = [.integerQuantization] /\
      completeScopedResultRoute.dependsOn =
        [.weakPotential, .tightBinding, .deformationStability,
          .scopeAndIrrationalFlux] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds magneticBlochRoute = [] /\
      routedArgument.routeDependencyIds KuboCurvatureRoute =
        [.magneticBlochReduction] /\
      routedArgument.routeDependencyIds integerQuantizationRoute =
        [.KuboCurvature, .magneticBlochReduction] /\
      routedArgument.routeDependencyIds weakPotentialRoute =
        [.integerQuantization, .KuboCurvature,
          .magneticBlochReduction] /\
      routedArgument.routeDependencyIds tightBindingRoute =
        [.integerQuantization, .KuboCurvature,
          .magneticBlochReduction] /\
      routedArgument.routeDependencyIds deformationStabilityRoute =
        [.integerQuantization, .KuboCurvature,
          .magneticBlochReduction] /\
      routedArgument.routeDependencyIds scopeAndIrrationalFluxRoute =
        [.integerQuantization, .KuboCurvature,
          .magneticBlochReduction] /\
      routedArgument.routeDependencyIds completeScopedResultRoute =
        [.weakPotential, .tightBinding, .deformationStability,
          .scopeAndIrrationalFlux, .integerQuantization,
          .KuboCurvature, .magneticBlochReduction] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    magneticBlochRoute.outputs = [.magneticBlochResult] /\
      KuboCurvatureRoute.outputs = [.KuboCurvatureResult] /\
      integerQuantizationRoute.outputs = [.integerQuantizedHallResult] /\
      weakPotentialRoute.outputs = [.weakPotentialResult] /\
      tightBindingRoute.outputs = [.tightBindingResult] /\
      deformationStabilityRoute.outputs = [.deformationAssessment] /\
      scopeAndIrrationalFluxRoute.outputs =
        [.scopeAndIrrationalFluxResult] /\
      completeScopedResultRoute.outputs = [.completeScopedResult] := by
  native_decide

theorem local_setups_and_epistemic_inputs_are_independent_hypotheses :
    argument.stepRule? .stateMagneticBlochSetup =
        some ([], .magneticBlochSetup) /\
      argument.stepRule? .stateKuboCurvatureSetup =
        some ([], .KuboCurvatureSetup) /\
      argument.stepRule? .stateIntegerQuantizationSetup =
        some ([], .integerQuantizationSetup) /\
      argument.stepRule? .stateWeakPotentialSetup =
        some ([], .weakPotentialSetup) /\
      argument.stepRule? .stateTightBindingSetup =
        some ([], .tightBindingSetup) /\
      argument.stepRule? .stateDeformationStabilitySetup =
        some ([], .deformationStabilitySetup) /\
      argument.stepRule? .recordGapNonclosureExpectation =
        some ([], .gapNonclosureExpectation) := by
  native_decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateMagneticBlochFamily =
        some ([], .magneticBlochCalculation) /\
      argument.stepRule? .calculateKuboCurvature =
        some ([], .KuboCurvatureCalculation) /\
      argument.stepRule? .calculateIntegerQuantization =
        some ([], .integerQuantizationCalculation) /\
      argument.stepRule? .calculateWeakPotentialValues =
        some ([], .weakPotentialCalculation) /\
      argument.stepRule? .calculateTightBindingValues =
        some ([], .tightBindingCalculation) /\
      argument.stepRule? .calculateConditionalDeformationStability =
        some ([], .conditionalDeformationCalculation) /\
      argument.stepRule? .calculateScopeAndIrrationalLimit =
        some ([], .scopeCalculation) := by
  native_decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveMagneticBlochResult =
        some ([.magneticBlochSetup, .magneticBlochCalculation],
          .magneticBlochResult) /\
      argument.stepRule? .deriveKuboCurvatureResult =
        some ([.magneticBlochResult, .KuboCurvatureSetup,
          .KuboCurvatureCalculation], .KuboCurvatureResult) /\
      argument.stepRule? .deriveIntegerQuantizedHallResult =
        some ([.KuboCurvatureResult, .integerQuantizationSetup,
          .integerQuantizationCalculation], .integerQuantizedHallResult) /\
      argument.stepRule? .deriveWeakPotentialResult =
        some ([.integerQuantizedHallResult, .weakPotentialSetup,
          .weakPotentialCalculation], .weakPotentialResult) /\
      argument.stepRule? .deriveTightBindingResult =
        some ([.integerQuantizedHallResult, .tightBindingSetup,
          .tightBindingCalculation], .tightBindingResult) /\
      argument.stepRule? .deriveDeformationAssessment =
        some ([.integerQuantizedHallResult, .deformationStabilitySetup,
          .conditionalDeformationCalculation, .gapNonclosureExpectation],
          .deformationAssessment) /\
      argument.stepRule? .deriveScopeAndIrrationalFluxResult =
        some ([.integerQuantizedHallResult, .scopeCalculation],
          .scopeAndIrrationalFluxResult) /\
      argument.stepRule? .assembleCompleteScopedResult =
        some ([.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult], .completeScopedResult) := by
  native_decide

theorem deformation_result_retains_expectational_and_open_status :
    routedArgument.routeOutputDependsOnJustification
        .deformationStability .authorExpectation = true /\
      routedArgument.routeOutputDependsOnJustification
        .deformationStability .openObligation = true := by
  decide

theorem scope_result_retains_controlled_and_interpretive_status :
    routedArgument.routeOutputDependsOnJustification
        .scopeAndIrrationalFlux .controlledApproximation = true /\
      routedArgument.routeOutputDependsOnJustification
        .scopeAndIrrationalFlux .interpretiveInference = true := by
  decide

theorem integer_result_depends_on_magnetic_and_Kubo_routes :
    argument.ClaimReliesOnStep
        .integerQuantizedHallResult .deriveMagneticBlochResult /\
      argument.ClaimReliesOnStep
        .integerQuantizedHallResult .deriveKuboCurvatureResult := by
  decide

theorem complete_result_retains_unresolved_gap_scope :
    routedArgument.routeOutputDependsOnJustification
        .completeScopedResult .openObligation = true := by
  decide

theorem complete_result_depends_on_every_scoped_branch :
    argument.ClaimReliesOnStep
        .completeScopedResult .deriveMagneticBlochResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveKuboCurvatureResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveIntegerQuantizedHallResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveWeakPotentialResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveTightBindingResult /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveDeformationAssessment /\
      argument.ClaimReliesOnStep
        .completeScopedResult .deriveScopeAndIrrationalFluxResult := by
  decide

end PhysicsLogic.Papers.TKNN1982
