import PhysicsLogic.Logic.Route

/-!
# Feynman 1954 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local proposition-valued formalization. Calculation atoms classify the
paper's imported derivations; established atoms are interpreted by direct
physical outputs rather than implication-valued proof contracts.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FeynmanTwoFluid1954

open PhysicsLogic.Logic

inductive Atom where
  | excitedStateAnsatz
  | feynmanVariationalCalculation
  | establishedVariationalSpectrum
  | spectrumInterpretationCalculation
  | establishedPhononRotonInterpretation
  | multipleExcitationCalculation
  | establishedDiluteExcitationPicture
  | thermodynamicCalculation
  | establishedLowTemperatureThermodynamics
  | thermodynamicFormulaPackage
  | movingFluidCalculation
  | establishedTwoFluidDescription
  | movingFluidFormulaPackage
  | currentConservationDiagnosis
  | establishedNeedForBackflow
  | impurityTrialSetup
  | impurityCalculation
  | establishedImpurityMassEstimate
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | ansatz
  | variationalCalculation
  | variationalSpectrum
  | spectrumInterpretation
  | phononRotonResult
  | multipleCalculation
  | dilutePicture
  | thermodynamicCalculation
  | thermodynamicResult
  | thermodynamicFormula
  | movingFluidCalculation
  | twoFluidResult
  | movingFluidFormula
  | currentDiagnosis
  | backflowResult
  | impuritySetup
  | impurityCalculation
  | impurityResult
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateExcitedStateAnsatz
  | calculateVariationalSpectrum
  | deriveVariationalSpectrum
  | calculateSpectrumInterpretation
  | derivePhononRotonInterpretation
  | calculateMultipleExcitations
  | deriveDiluteExcitationPicture
  | calculateThermodynamics
  | deriveLowTemperatureThermodynamics
  | retainThermodynamicFormulaPackage
  | calculateMovingFluid
  | deriveTwoFluidDescription
  | retainMovingFluidFormulaPackage
  | diagnoseCurrentConservation
  | deriveNeedForBackflow
  | stateImpurityTrial
  | calculateImpurityMass
  | deriveImpurityMass
  | retainQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | variationalSpectrum
  | phononRotonInterpretation
  | multipleExcitations
  | lowTemperatureThermodynamics
  | twoFluidDescription
  | currentConservationAndBackflow
  | impurityEffectiveMass
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | densityModeVariationalUpperBound
  | phononRotonStructureFactorInterpretation
  | diluteInteractingBosonExcitations
  | controlledLowTemperatureThermodynamics
  | movingBackgroundAndTwoVelocityHydrodynamics
  | continuityFailureAndReturnFlowObligation
  | impurityBackflowMassEstimate
  | limitationsAndNontransferScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. P. Feynman, Atomic Theory of the Two-Fluid Model of Liquid Helium, Physical Review 94 (1954) 262-277"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .ansatz .excitedStateAnsatz .setupPremise
      [originalPaper "pp. 262-265"
        "argue from ring, cage, correlated-motion, Bose-symmetry, and momentum considerations for a density-mode factor multiplying the ground state"],
    paperClaim .variationalCalculation .feynmanVariationalCalculation
      .intermediate
      [originalPaper "pp. 265-266, Eqs. (6)-(19)"
        "evaluate the positive structure-factor norm weight and kinetic numerator, retain equation (18)'s hbar-squared k-squared over two-m-S(k) quotient, select a plane wave, and obtain the fixed-momentum upper bound"],
    paperClaim .variationalSpectrum .establishedVariationalSpectrum
      .mainConclusion
      [originalPaper "p. 266"
        "state that equation (18)'s calculated value is an upper limit, not an exact excitation value, for every selected momentum"
        .reconstructedStep],

    paperClaim .spectrumInterpretation .spectrumInterpretationCalculation
      .intermediate
      [originalPaper "pp. 266-268"
        "combine the long-wavelength sound limit and finite-wave-number structure-factor maximum with the variational curve"],
    paperClaim .phononRotonResult .establishedPhononRotonInterpretation
      .mainConclusion
      [originalPaper "pp. 266-268 and Fig. 3"
        "identify exact small-k phonons, expect the trial state to be accurate near the structure-factor maximum, retain a qualified roton-region minimum, and diagnose the factor-of-two gap discrepancy"],

    paperClaim .multipleCalculation .multipleExcitationCalculation
      .intermediate
      [originalPaper "pp. 267-268, Eq. (24)"
        "construct separated packets, obtain additive energies to volume corrections, and discuss exchange and number-changing couplings"],
    paperClaim .dilutePicture .establishedDiluteExcitationPicture
      .mainConclusion
      [originalPaper "p. 268"
        "treat dilute excitations as interacting bosons while excluding the high-momentum single-mode curve"
        .reconstructedStep],

    paperClaim .thermodynamicCalculation .thermodynamicCalculation
      .intermediate
      [originalPaper "pp. 268-269, Eqs. (25)-(28)"
        "retain equation (25)'s k T V log-integral and equation (26)'s Bose occupation, then use the dilute independent-boson approximation for phonon and roton thermodynamics and a rough validity criterion"],
    paperClaim .thermodynamicResult .establishedLowTemperatureThermodynamics
      .mainConclusion
      [originalPaper "pp. 268-269"
        "retain the low-temperature thermodynamics without extending the approximation through the lambda transition"
        .reconstructedStep],
    paperClaim .thermodynamicFormula .thermodynamicFormulaPackage
      .intermediate
      [originalPaper "pp. 268-269, Eqs. (25)-(26)"
        "retain the selected equation-(25) free-energy log-integral and equation-(26) Bose occupation formula package"],

    paperClaim .movingFluidCalculation .movingFluidCalculation .intermediate
      [originalPaper "pp. 269-272, Eqs. (29)-(43)"
        "derive phase-gradient flow, local irrotationality with nonzero permanent ring circulation in a multiply connected region, and retain equations (39)-(43): moving-excitation energy, constrained and position-indexed local equilibrium distributions, normal-density integral, and two-velocity current split"],
    paperClaim .twoFluidResult .establishedTwoFluidDescription
      .mainConclusion
      [originalPaper "pp. 271-272"
        "obtain the two-velocity description, retain locally irrotational but nonzero permanent ring circulation, call the microscopic current split artificial, and omit irreversible terms"],
    paperClaim .movingFluidFormula .movingFluidFormulaPackage
      .intermediate
      [originalPaper "pp. 269-272, Eqs. (39)-(43)"
        "retain the selected moving-energy, constrained and local distribution, literal occupation-squared normal-density integral in equation (42), and current-split formula package; formula retention does not certify its identification with the differentiated Bose current"],

    paperClaim .currentDiagnosis .currentConservationDiagnosis .intermediate
      [originalPaper "pp. 272-274, Eqs. (44)-(48)"
        "show that the localized roton packet violates current conservation and introduce variational return flow"],
    paperClaim .backflowResult .establishedNeedForBackflow .mainConclusion
      [originalPaper "pp. 273-274"
        "infer that the trial state can be improved and leave the quantum self-energy calculation open"],

    paperClaim .impuritySetup .impurityTrialSetup .setupPremise
      [originalPaper "pp. 276-277, Appendix"
        "construct a helium-three impurity trial state with surrounding backflow"],
    paperClaim .impurityCalculation .impurityCalculation .intermediate
      [originalPaper "pp. 276-277, Appendix"
        "perform the variational effective-mass estimate"],
    paperClaim .impurityResult .establishedImpurityMassEstimate
      .mainConclusion
      [originalPaper "pp. 276-277 and Appendix"
        "estimate an effective mass of about six atomic mass units and report its disagreement with the experimental eight-to-nine-mass estimate"],

    paperClaim .scope .qualifiedScope .intermediate
      [originalPaper "pp. 274-276"
        "retain speculative roton interactions, incomplete lambda-point and vortexful-flow accounts, and the nontransferable superconductivity analogy"
        .reconstructedStep],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 262-277"
        "assemble the variational, spectral, thermodynamic, two-fluid, backflow, impurity, and qualified-scope routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateExcitedStateAnsatz, premises := [],
      conclusion := .ansatz, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateVariationalSpectrum, premises := [],
      conclusion := .variationalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveVariationalSpectrum,
      premises := [.ansatz, .variationalCalculation],
      conclusion := .variationalSpectrum, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateSpectrumInterpretation,
      premises := [],
      conclusion := .spectrumInterpretation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePhononRotonInterpretation,
      premises := [.variationalSpectrum, .spectrumInterpretation],
      conclusion := .phononRotonResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .calculateMultipleExcitations,
      premises := [],
      conclusion := .multipleCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveDiluteExcitationPicture,
      premises := [.phononRotonResult, .multipleCalculation],
      conclusion := .dilutePicture, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateThermodynamics, premises := [],
      conclusion := .thermodynamicCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveLowTemperatureThermodynamics,
      premises := [.dilutePicture, .thermodynamicCalculation],
      conclusion := .thermodynamicResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .retainThermodynamicFormulaPackage,
      premises := [.thermodynamicResult],
      conclusion := .thermodynamicFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateMovingFluid, premises := [],
      conclusion := .movingFluidCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTwoFluidDescription,
      premises := [.thermodynamicResult, .movingFluidCalculation],
      conclusion := .twoFluidResult, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainMovingFluidFormulaPackage,
      premises := [.twoFluidResult],
      conclusion := .movingFluidFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .diagnoseCurrentConservation, premises := [],
      conclusion := .currentDiagnosis, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNeedForBackflow,
      premises := [.twoFluidResult, .currentDiagnosis],
      conclusion := .backflowResult, inference := .logicalComposition,
      justification := .openObligation },

    { id := .stateImpurityTrial, premises := [],
      conclusion := .impuritySetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateImpurityMass, premises := [],
      conclusion := .impurityCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveImpurityMass,
      premises := [.impuritySetup, .impurityCalculation],
      conclusion := .impurityResult, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .retainQualifiedScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.variationalSpectrum, .phononRotonResult,
        .dilutePicture, .thermodynamicResult, .twoFluidResult,
        .backflowResult, .impurityResult, .scope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateExcitedStateAnsatz =>
      [originalPaper "pp. 262-265" "construct the paper's density-mode ansatz"]
  | .calculateVariationalSpectrum =>
      [originalPaper "pp. 265-266, Eqs. (10)-(18)"
        "calculate the positive norm denominator, kinetic numerator, and equation (18)'s explicit structure-factor energy quotient"]
  | .deriveVariationalSpectrum =>
      [originalPaper "p. 266" "apply the fixed-momentum upper-bound inference without promoting it to equality"
        .reconstructedStep]
  | .calculateSpectrumInterpretation =>
      [originalPaper "pp. 266-268" "analyze the phonon and finite-momentum regimes"]
  | .derivePhononRotonInterpretation =>
      [originalPaper "pp. 266-268"
        "retain the expected accuracy near the structure-factor maximum, interpret the minimum as a qualified roton, and diagnose the gap error"]
  | .calculateMultipleExcitations =>
      [originalPaper "pp. 267-268" "construct and compare separated excitation packets"]
  | .deriveDiluteExcitationPicture =>
      [originalPaper "p. 268" "retain the dilute interacting-boson scope"]
  | .calculateThermodynamics =>
      [originalPaper "pp. 268-269, Eqs. (25)-(28)"
        "retain the equation-(25) free-energy integral and equation-(26) Bose occupation while calculating dilute phonon-roton thermodynamics"]
  | .deriveLowTemperatureThermodynamics =>
      [originalPaper "p. 269" "state the approximation's low-temperature validity"]
  | .retainThermodynamicFormulaPackage =>
      [originalPaper "pp. 268-269, Eqs. (25)-(26)"
        "retain the selected thermodynamic source formula package"]
  | .calculateMovingFluid =>
      [originalPaper "pp. 269-272, Eqs. (39)-(43)"
        "retain the moving-energy, position-indexed distribution, normal-density, and two-velocity current formulas"]
  | .deriveTwoFluidDescription =>
      [originalPaper "pp. 271-272" "interpret the macroscopic two-velocity form"]
  | .retainMovingFluidFormulaPackage =>
      [originalPaper "pp. 269-272, Eqs. (39)-(43)"
        "retain the selected moving-fluid source formula package"]
  | .diagnoseCurrentConservation =>
      [originalPaper "pp. 272-274" "diagnose the packet-current inconsistency and vary return flow"]
  | .deriveNeedForBackflow =>
      [originalPaper "p. 274" "retain the unresolved improved-roton calculation"]
  | .stateImpurityTrial =>
      [originalPaper "pp. 276-277" "state the impurity backflow trial state"]
  | .calculateImpurityMass =>
      [originalPaper "pp. 276-277" "calculate the impurity effective mass"]
  | .deriveImpurityMass =>
      [originalPaper "pp. 276-277"
        "report the approximate six-mass result and its disagreement with experiment"]
  | .retainQualifiedScope =>
      [originalPaper "pp. 274-276" "retain transition, vortex, interaction, and analogy limitations"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 262-277" "assemble the complete qualified argument"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def variationalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .variationalSpectrum, kind := .densityModeVariationalUpperBound,
    dependsOn := [],
    steps := [.stateExcitedStateAnsatz, .calculateVariationalSpectrum,
      .deriveVariationalSpectrum],
    outputs := [.variationalSpectrum] }

def spectrumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phononRotonInterpretation,
    kind := .phononRotonStructureFactorInterpretation,
    dependsOn := [.variationalSpectrum],
    steps := [.calculateSpectrumInterpretation,
      .derivePhononRotonInterpretation],
    outputs := [.phononRotonResult] }

def multipleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .multipleExcitations, kind := .diluteInteractingBosonExcitations,
    dependsOn := [.phononRotonInterpretation],
    steps := [.calculateMultipleExcitations,
      .deriveDiluteExcitationPicture],
    outputs := [.dilutePicture] }

def thermodynamicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowTemperatureThermodynamics,
    kind := .controlledLowTemperatureThermodynamics,
    dependsOn := [.multipleExcitations],
    steps := [.calculateThermodynamics,
      .deriveLowTemperatureThermodynamics,
      .retainThermodynamicFormulaPackage],
    outputs := [.thermodynamicFormula, .thermodynamicResult] }

def twoFluidRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twoFluidDescription,
    kind := .movingBackgroundAndTwoVelocityHydrodynamics,
    dependsOn := [.lowTemperatureThermodynamics],
    steps := [.calculateMovingFluid, .deriveTwoFluidDescription,
      .retainMovingFluidFormulaPackage],
    outputs := [.movingFluidFormula, .twoFluidResult] }

def backflowRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .currentConservationAndBackflow,
    kind := .continuityFailureAndReturnFlowObligation,
    dependsOn := [.twoFluidDescription],
    steps := [.diagnoseCurrentConservation, .deriveNeedForBackflow],
    outputs := [.backflowResult] }

def impurityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .impurityEffectiveMass, kind := .impurityBackflowMassEstimate,
    dependsOn := [],
    steps := [.stateImpurityTrial, .calculateImpurityMass,
      .deriveImpurityMass],
    outputs := [.impurityResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .limitationsAndNontransferScope,
    dependsOn := [],
    steps := [.retainQualifiedScope], outputs := [.scope] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.variationalSpectrum, .phononRotonInterpretation,
      .multipleExcitations, .lowTemperatureThermodynamics,
      .twoFluidDescription, .currentConservationAndBackflow,
      .impurityEffectiveMass, .qualifiedScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [variationalRoute, spectrumRoute, multipleRoute, thermodynamicRoute,
    twoFluidRoute, backflowRoute, impurityRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Feynman atomic theory of the two-fluid model (1954)"
    sources := [originalPaper "pp. 262-277" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem thermodynamic_and_two_fluid_routes_expose_printed_formula_packages :
    thermodynamicRoute.steps =
        [.calculateThermodynamics, .deriveLowTemperatureThermodynamics,
          .retainThermodynamicFormulaPackage] ∧
      thermodynamicRoute.outputs =
        [.thermodynamicFormula, .thermodynamicResult] ∧
      argument.stepRule? .retainThermodynamicFormulaPackage =
        some ([.thermodynamicResult], .thermodynamicFormula) ∧
      twoFluidRoute.steps =
        [.calculateMovingFluid, .deriveTwoFluidDescription,
          .retainMovingFluidFormulaPackage] ∧
      twoFluidRoute.outputs =
        [.movingFluidFormula, .twoFluidResult] ∧
      argument.stepRule? .retainMovingFluidFormulaPackage =
        some ([.twoFluidResult], .movingFluidFormula) := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    variationalRoute.dependsOn = [] ∧
      spectrumRoute.dependsOn = [.variationalSpectrum] ∧
      multipleRoute.dependsOn = [.phononRotonInterpretation] ∧
      thermodynamicRoute.dependsOn = [.multipleExcitations] ∧
      twoFluidRoute.dependsOn = [.lowTemperatureThermodynamics] ∧
      backflowRoute.dependsOn = [.twoFluidDescription] ∧
      impurityRoute.dependsOn = [] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.variationalSpectrum, .phononRotonInterpretation,
          .multipleExcitations, .lowTemperatureThermodynamics,
          .twoFluidDescription, .currentConservationAndBackflow,
          .impurityEffectiveMass, .qualifiedScope] := by
  native_decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateExcitedStateAnsatz =
        some ([], .ansatz) ∧
      argument.stepRule? .calculateVariationalSpectrum =
        some ([], .variationalCalculation) ∧
      argument.stepRule? .calculateSpectrumInterpretation =
        some ([], .spectrumInterpretation) ∧
      argument.stepRule? .calculateMultipleExcitations =
        some ([], .multipleCalculation) ∧
      argument.stepRule? .calculateThermodynamics =
        some ([], .thermodynamicCalculation) ∧
      argument.stepRule? .calculateMovingFluid =
        some ([], .movingFluidCalculation) ∧
      argument.stepRule? .diagnoseCurrentConservation =
        some ([], .currentDiagnosis) ∧
      argument.stepRule? .stateImpurityTrial =
        some ([], .impuritySetup) ∧
      argument.stepRule? .calculateImpurityMass =
        some ([], .impurityCalculation) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([], .scope) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveVariationalSpectrum =
        some ([.ansatz, .variationalCalculation],
          .variationalSpectrum) ∧
      argument.stepRule? .derivePhononRotonInterpretation =
        some ([.variationalSpectrum, .spectrumInterpretation],
          .phononRotonResult) ∧
      argument.stepRule? .deriveDiluteExcitationPicture =
        some ([.phononRotonResult, .multipleCalculation],
          .dilutePicture) ∧
      argument.stepRule? .deriveLowTemperatureThermodynamics =
        some ([.dilutePicture, .thermodynamicCalculation],
          .thermodynamicResult) ∧
      argument.stepRule? .deriveTwoFluidDescription =
        some ([.thermodynamicResult, .movingFluidCalculation],
          .twoFluidResult) ∧
      argument.stepRule? .deriveNeedForBackflow =
        some ([.twoFluidResult, .currentDiagnosis],
          .backflowResult) ∧
      argument.stepRule? .deriveImpurityMass =
        some ([.impuritySetup, .impurityCalculation],
          .impurityResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.variationalSpectrum, .phononRotonResult,
          .dilutePicture, .thermodynamicResult, .twoFluidResult,
          .backflowResult, .impurityResult, .scope],
          .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .phononRotonResult .deriveVariationalSpectrum ∧
      argument.ClaimReliesOnStep
        .dilutePicture .derivePhononRotonInterpretation ∧
      argument.ClaimReliesOnStep
        .thermodynamicResult .deriveDiluteExcitationPicture ∧
      argument.ClaimReliesOnStep
        .thermodynamicFormula .deriveLowTemperatureThermodynamics ∧
      argument.ClaimReliesOnStep
        .twoFluidResult .deriveLowTemperatureThermodynamics ∧
      argument.ClaimReliesOnStep
        .movingFluidFormula .deriveTwoFluidDescription ∧
      argument.ClaimReliesOnStep
        .backflowResult .deriveTwoFluidDescription ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveImpurityMass ∧
      argument.ClaimReliesOnStep
        .completeResult .retainQualifiedScope := by
  native_decide

theorem variational_result_retains_physical_ansatz :
    argument.ClaimReliesOnJustification
      .variationalSpectrum .physicalPrinciple := by
  decide

theorem thermodynamics_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .thermodynamicResult .controlledApproximation := by
  decide

theorem two_fluid_result_retains_interpretive_step :
    argument.ClaimReliesOnJustification
      .twoFluidResult .interpretiveInference := by
  decide

theorem complete_result_retains_open_obligations :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.FeynmanTwoFluid1954
