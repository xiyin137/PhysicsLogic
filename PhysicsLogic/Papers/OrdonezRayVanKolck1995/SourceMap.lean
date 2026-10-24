import PhysicsLogic.Logic.Route

/-!
# Ordonez-Ray-van Kolck 1995 Source Map

This auxiliary module records provenance and paper order for the formal
semantics. It does not replace the proposition-valued paper formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OrdonezRayVanKolck1995

open PhysicsLogic.Logic

inductive Atom where
  | lowEnergySetup
  | powerCountingCalculation
  | chiralIndexSourceFormula
  | soundCompletePowerCounting
  | irreducibleReducibleSetup
  | organizationCalculation
  | potentialIterationDistinction
  | momentumPotentialCalculation
  | leadingAndFirstOrderSourceFormula
  | leadingPotential
  | firstOrderZero
  | secondAndThirdOrderPotential
  | higherOrdersOmitted
  | regularizationCalculation
  | regulatedPotential
  | contactAbsorption
  | coordinatePotential
  | derivativeStructure
  | schrodingerCalculation
  | radialEquations
  | auxiliaryTransformation
  | scatteringValue
  | boundStateValue
  | fitCalculation
  | lowEnergyAgreement
  | higherEnergyQualitativeAgreement
  | cutoffStability
  | scopeAssessment
  | partialCutoffCompensation
  | shortRangeNotReliable
  | higherOrdersRequired
deriving DecidableEq, Repr

inductive ClaimId where
  | lowEnergySetup
  | countingCalculation
  | chiralIndexSourceFormula
  | countingResult
  | diagramSetup
  | organizationCalculation
  | organizationResult
  | momentumCalculation
  | leadingAndFirstOrderSourceFormula
  | leadingPotential
  | firstOrderZero
  | higherPotential
  | omittedOrders
  | regularizationCalculation
  | regulatedPotential
  | contactAbsorption
  | coordinatePotential
  | derivativeStructure
  | schrodingerCalculation
  | radialEquations
  | auxiliaryTransformation
  | scatteringValue
  | boundStateValue
  | fitCalculation
  | lowEnergyAgreement
  | higherEnergyAgreement
  | cutoffStability
  | scopeAssessment
  | partialCutoffCompensation
  | shortRangeLimitation
  | higherOrderRequirement
deriving DecidableEq, Repr

inductive StepId where
  | stateLowEnergySetup
  | supplyCountingCalculation
  | retainChiralIndexSourceFormula
  | deriveCountingResult
  | stateDiagramSetup
  | supplyOrganizationCalculation
  | deriveOrganizationResult
  | supplyMomentumCalculation
  | retainLeadingAndFirstOrderSourceFormula
  | deriveLeadingPotential
  | deriveFirstOrderZero
  | deriveHigherPotential
  | retainOmittedOrders
  | supplyRegularizationCalculation
  | deriveRegulatedPotential
  | deriveContactAbsorption
  | deriveCoordinatePotential
  | deriveDerivativeStructure
  | supplySchrodingerCalculation
  | deriveRadialEquations
  | deriveAuxiliaryTransformation
  | deriveScatteringValue
  | deriveBoundStateValue
  | supplyFitCalculation
  | deriveLowEnergyAgreement
  | deriveHigherEnergyAgreement
  | deriveCutoffStability
  | stateScopeAssessment
  | retainPartialCutoffCompensation
  | retainShortRangeLimitation
  | retainHigherOrderRequirement
deriving DecidableEq, Repr

inductive RouteId where
  | lowEnergyPowerCounting
  | irreduciblePotentialOrganization
  | momentumSpacePotential
  | regularizedCoordinatePotential
  | schrodingerIteration
  | empiricalFit
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | finiteOrderChiralCounting
  | potentialDynamicsSeparation
  | diagrammaticPotentialCalculation
  | cutoffAndFourierConstruction
  | nonperturbativeDynamicalSolution
  | scopedEmpiricalSupport
  | explicitLimitations
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "C. Ordonez, L. Ray, and U. van Kolck, The Two-Nucleon Potential from Chiral Lagrangians, hep-ph/9511380v3 (1995)"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("preprint p. " ++ toString number ++ ": " ++ description)
    relation

def pages
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("preprint " ++ locator ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .lowEnergySetup .lowEnergySetup .setupPremise
      [pages "pp. 2-4" "select soft pions, nucleons, and the Delta while integrating out heavier modes"],
    paperClaim .countingCalculation .powerCountingCalculation .intermediate
      [pages "pp. 4-6 and pp. 9-11, eqs. (1)-(3) and (14)-(17)"
        "derive the chiral index and retain a leading one-pion-exchange versus second-order derivative-contact comparison"
        .reconstructedStep],
    paperClaim .chiralIndexSourceFormula .chiralIndexSourceFormula
      .intermediate
      [pages "pp. 4-5 and p. 9, eqs. (1)-(3) and (14)"
        "retain nu equals 4 minus A plus 2L minus 2C plus the vertex-index sum, Delta_i equals d_i plus f_i over two minus two, Delta_i nonnegative, and the A equals two, C equals one specialization"
        .directStatement],
    paperClaim .countingResult .soundCompletePowerCounting .mainConclusion
      [pages "pp. 4-6 and pp. 9-11" "naturalness and chiral symmetry organize a nonempty strict-order comparison through the calculated order"],
    paperClaim .diagramSetup .irreducibleReducibleSetup .setupPremise
      [pages "pp. 4-6" "distinguish two-nucleon reducible and irreducible intermediate states"],
    paperClaim .organizationCalculation .organizationCalculation .intermediate
      [page 6 "define the potential as irreducible diagrams and restore reducible diagrams through iteration"
        .reconstructedStep],
    paperClaim .organizationResult .potentialIterationDistinction .mainConclusion
      [page 6 "construct the potential perturbatively but obtain the full amplitude by solving the dynamical equation"],
    paperClaim .momentumCalculation .momentumPotentialCalculation .intermediate
      [pages "pp. 9-14, eqs. (14)-(25)"
        "evaluate the momentum-space potential through nu equals 3"
        .reconstructedStep],
    paperClaim .leadingAndFirstOrderSourceFormula
      .leadingAndFirstOrderSourceFormula .intermediate
      [page 10
        "retain equations (15)-(16) as the selected static one-pion-exchange/contact matrix element and the parity-forbidden zero first correction"
        .directStatement],
    paperClaim .leadingPotential .leadingPotential .mainConclusion
      [page 10 "equation (15) gives static one-pion exchange plus leading contacts"],
    paperClaim .firstOrderZero .firstOrderZero .mainConclusion
      [page 10 "equation (16) vanishes by parity"],
    paperClaim .higherPotential .secondAndThirdOrderPotential .mainConclusion
      [pages "pp. 10-13, eqs. (17)-(25)"
        "tree, loop, recoil, Delta, and nonlinear chiral terms supply the second- and third-order potential"],
    paperClaim .omittedOrders .higherOrdersOmitted .mainConclusion
      [page 13 "two-loop graphs and new fourth-order vertices are not included"],
    paperClaim .regularizationCalculation .regularizationCalculation .intermediate
      [pages "pp. 13-15" "regularize divergent potential and iteration loops and Fourier transform"
        .reconstructedStep],
    paperClaim .regulatedPotential .regulatedPotential .mainConclusion
      [pages "pp. 13-14" "use a Gaussian cutoff below the hard scale for both loop and iteration momenta"],
    paperClaim .contactAbsorption .contactAbsorption .mainConclusion
      [page 13 "contact terms absorb regulator dependence through the computed order"],
    paperClaim .coordinatePotential .coordinatePotential .mainConclusion
      [pages "pp. 14-15, eqs. (27)-(30)"
        "obtain the regulated coordinate-space operator"],
    paperClaim .derivativeStructure .derivativeStructure .mainConclusion
      [page 15 "the coordinate potential contains first- and second-derivative terms"],
    paperClaim .schrodingerCalculation .schrodingerCalculation .intermediate
      [pages "pp. 15-16, eqs. (31)-(34)"
        "solve the radial Schrodinger equations with an auxiliary transformation"
        .reconstructedStep],
    paperClaim .radialEquations .radialEquations .mainConclusion
      [page 15 "project singlet and coupled triplet channels to radial equations"],
    paperClaim .auxiliaryTransformation .auxiliaryTransformation .mainConclusion
      [page 16 "remove first derivatives and obtain a standard second-order equation"],
    paperClaim .scatteringValue .scatteringValue .mainConclusion
      [page 16 "asymptotic scattering boundary conditions select the S-matrix"],
    paperClaim .boundStateValue .boundStateValue .mainConclusion
      [page 16 "negative-energy boundary conditions select deuteron properties"],
    paperClaim .fitCalculation .fitCalculation .intermediate
      [pages "pp. 17-19" "fit phase shifts through 100 MeV and deuteron data"
        .reconstructedStep],
    paperClaim .lowEnergyAgreement .lowEnergyAgreement .evidence
      [pages "pp. 17-18" "most fitted phase shifts agree quantitatively through 100 MeV"],
    paperClaim .higherEnergyAgreement .higherEnergyQualitativeAgreement .evidence
      [page 18 "predictions from 100 to 300 MeV are mostly only qualitative"],
    paperClaim .cutoffStability .cutoffStability .evidence
      [page 19 "cutoffs from 2.5 to 5 inverse femtometers give qualitatively similar descriptions"],
    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [pages "pp. 18-20" "state the intended low-energy and qualitative scope"],
    paperClaim .partialCutoffCompensation .partialCutoffCompensation .mainConclusion
      [page 14 "cutoff variation is compensated only to some extent by refitting"],
    paperClaim .shortRangeLimitation .shortRangeNotReliable .mainConclusion
      [page 18 "short-range high-momentum wave-function components are not claimed realistic"],
    paperClaim .higherOrderRequirement .higherOrdersRequired .mainConclusion
      [page 20 "higher energies or improved accuracy require higher chiral orders"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateLowEnergySetup, premises := [],
      conclusion := .lowEnergySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCountingCalculation, premises := [],
      conclusion := .countingCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainChiralIndexSourceFormula,
      premises := [.countingCalculation],
      conclusion := .chiralIndexSourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCountingResult,
      premises := [.lowEnergySetup, .countingCalculation],
      conclusion := .countingResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateDiagramSetup, premises := [],
      conclusion := .diagramSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyOrganizationCalculation,
      premises := [],
      conclusion := .organizationCalculation, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveOrganizationResult,
      premises := [.countingResult, .diagramSetup, .organizationCalculation],
      conclusion := .organizationResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyMomentumCalculation,
      premises := [],
      conclusion := .momentumCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainLeadingAndFirstOrderSourceFormula,
      premises := [.momentumCalculation],
      conclusion := .leadingAndFirstOrderSourceFormula,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveLeadingPotential,
      premises := [.countingResult, .organizationResult, .momentumCalculation],
      conclusion := .leadingPotential, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFirstOrderZero,
      premises := [.countingResult, .momentumCalculation],
      conclusion := .firstOrderZero, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveHigherPotential,
      premises := [.countingResult, .organizationResult, .momentumCalculation],
      conclusion := .higherPotential, inference := .computation,
      justification := .paperDerivation },
    { id := .retainOmittedOrders,
      premises := [.countingResult, .momentumCalculation],
      conclusion := .omittedOrders, inference := .logicalComposition,
      justification := .openObligation },
    { id := .supplyRegularizationCalculation,
      premises := [],
      conclusion := .regularizationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveRegulatedPotential,
      premises := [.regularizationCalculation],
      conclusion := .regulatedPotential, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveContactAbsorption,
      premises := [.regularizationCalculation],
      conclusion := .contactAbsorption, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCoordinatePotential,
      premises := [.higherPotential, .regularizationCalculation],
      conclusion := .coordinatePotential, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDerivativeStructure,
      premises := [.coordinatePotential, .regularizationCalculation],
      conclusion := .derivativeStructure, inference := .computation,
      justification := .paperDerivation },
    { id := .supplySchrodingerCalculation,
      premises := [],
      conclusion := .schrodingerCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveRadialEquations,
      premises := [.coordinatePotential, .schrodingerCalculation],
      conclusion := .radialEquations, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveAuxiliaryTransformation,
      premises := [.derivativeStructure, .radialEquations,
        .schrodingerCalculation],
      conclusion := .auxiliaryTransformation, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveScatteringValue,
      premises := [.organizationResult, .auxiliaryTransformation,
        .schrodingerCalculation],
      conclusion := .scatteringValue, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBoundStateValue,
      premises := [.organizationResult, .auxiliaryTransformation,
        .schrodingerCalculation],
      conclusion := .boundStateValue, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyFitCalculation,
      premises := [],
      conclusion := .fitCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveLowEnergyAgreement,
      premises := [.scatteringValue, .boundStateValue, .fitCalculation],
      conclusion := .lowEnergyAgreement, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .deriveHigherEnergyAgreement,
      premises := [.fitCalculation],
      conclusion := .higherEnergyAgreement, inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .deriveCutoffStability,
      premises := [.fitCalculation],
      conclusion := .cutoffStability, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .stateScopeAssessment,
      premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .interpretiveInference },
    { id := .retainPartialCutoffCompensation,
      premises := [.cutoffStability, .scopeAssessment],
      conclusion := .partialCutoffCompensation,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .retainShortRangeLimitation,
      premises := [.scopeAssessment],
      conclusion := .shortRangeLimitation,
      inference := .obstruction, justification := .openObligation },
    { id := .retainHigherOrderRequirement,
      premises := [.omittedOrders, .scopeAssessment],
      conclusion := .higherOrderRequirement,
      inference := .logicalComposition, justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateLowEnergySetup =>
      [pages "pp. 2-4" "select the low-energy degrees of freedom"]
  | .supplyCountingCalculation =>
      [pages "pp. 4-6, eqs. (1)-(3)" "derive the counting formula"
        .reconstructedStep]
  | .retainChiralIndexSourceFormula =>
      [pages "pp. 4-5 and p. 9, eqs. (1)-(3) and (14)"
        "retain the literal chiral-index formulas before using the abstract counting result"
        .directStatement]
  | .deriveCountingResult =>
      [pages "pp. 4-6" "establish the finite-order chiral organization"
        .reconstructedStep]
  | .stateDiagramSetup =>
      [pages "pp. 4-6" "classify intermediate states"]
  | .supplyOrganizationCalculation =>
      [page 6 "define irreducible potential and reducible iteration"
        .reconstructedStep]
  | .deriveOrganizationResult =>
      [page 6 "separate perturbative potential from full dynamics"
        .reconstructedStep]
  | .supplyMomentumCalculation =>
      [pages "pp. 9-14, eqs. (14)-(25)"
        "evaluate the declared diagrams" .reconstructedStep]
  | .retainLeadingAndFirstOrderSourceFormula =>
      [page 10
        "retain the literal equations (15)-(16) potential formulas before using the named order outputs"
        .directStatement]
  | .deriveLeadingPotential =>
      [page 10 "read equation (15)"]
  | .deriveFirstOrderZero =>
      [page 10 "apply parity to equation (16)"]
  | .deriveHigherPotential =>
      [pages "pp. 10-13" "collect second- and third-order terms"
        .reconstructedStep]
  | .retainOmittedOrders =>
      [page 13 "retain nu at least four as uncalculated"]
  | .supplyRegularizationCalculation =>
      [pages "pp. 13-15" "introduce the Gaussian cutoff and transform"
        .reconstructedStep]
  | .deriveRegulatedPotential =>
      [page 14 "regulate potential and iteration momenta"]
  | .deriveContactAbsorption =>
      [page 13 "use contact operators as counterterms"]
  | .deriveCoordinatePotential =>
      [pages "pp. 14-15, eqs. (27)-(30)" "obtain the coordinate operator"
        .reconstructedStep]
  | .deriveDerivativeStructure =>
      [page 15 "identify first- and second-derivative pieces"]
  | .supplySchrodingerCalculation =>
      [pages "pp. 15-16, eqs. (31)-(34)"
        "perform the numerical reduction" .reconstructedStep]
  | .deriveRadialEquations =>
      [page 15 "project to partial-wave radial equations"]
  | .deriveAuxiliaryTransformation =>
      [page 16 "remove first derivatives with K"]
  | .deriveScatteringValue =>
      [page 16 "use scattering asymptotics"]
  | .deriveBoundStateValue =>
      [page 16 "use negative-energy bound-state asymptotics"]
  | .supplyFitCalculation =>
      [pages "pp. 17-19" "perform the phase-shift and deuteron fit"
        .reconstructedStep]
  | .deriveLowEnergyAgreement =>
      [pages "pp. 17-18" "assess the fitted low-energy channels"]
  | .deriveHigherEnergyAgreement =>
      [page 18 "assess the unfitted higher-energy predictions"]
  | .deriveCutoffStability =>
      [page 19 "compare the three cutoff choices"]
  | .stateScopeAssessment =>
      [pages "pp. 18-20" "state the low-energy scope"]
  | .retainPartialCutoffCompensation =>
      [page 14 "preserve the qualified cutoff statement"]
  | .retainShortRangeLimitation =>
      [page 18 "preserve the explicit short-range warning"]
  | .retainHigherOrderRequirement =>
      [page 20 "preserve the higher-order obligation"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def countingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowEnergyPowerCounting, kind := .finiteOrderChiralCounting,
    dependsOn := [],
    steps := [.stateLowEnergySetup, .supplyCountingCalculation,
      .retainChiralIndexSourceFormula, .deriveCountingResult],
    outputs := [.lowEnergySetup, .chiralIndexSourceFormula, .countingResult] }

def organizationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .irreduciblePotentialOrganization,
    kind := .potentialDynamicsSeparation,
    dependsOn := [.lowEnergyPowerCounting],
    steps := [.stateDiagramSetup, .supplyOrganizationCalculation,
      .deriveOrganizationResult],
    outputs := [.organizationResult] }

def momentumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .momentumSpacePotential,
    kind := .diagrammaticPotentialCalculation,
    dependsOn := [.lowEnergyPowerCounting, .irreduciblePotentialOrganization],
    steps := [.supplyMomentumCalculation,
      .retainLeadingAndFirstOrderSourceFormula, .deriveLeadingPotential,
      .deriveFirstOrderZero, .deriveHigherPotential, .retainOmittedOrders],
    outputs := [.leadingAndFirstOrderSourceFormula, .leadingPotential,
      .firstOrderZero, .higherPotential, .omittedOrders] }

def regularizationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regularizedCoordinatePotential,
    kind := .cutoffAndFourierConstruction,
    dependsOn := [.momentumSpacePotential],
    steps := [.supplyRegularizationCalculation, .deriveRegulatedPotential,
      .deriveContactAbsorption, .deriveCoordinatePotential,
      .deriveDerivativeStructure],
    outputs := [.regularizationCalculation, .regulatedPotential, .contactAbsorption,
      .coordinatePotential, .derivativeStructure] }

def schrodingerRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .schrodingerIteration,
    kind := .nonperturbativeDynamicalSolution,
    dependsOn := [.irreduciblePotentialOrganization,
      .regularizedCoordinatePotential],
    steps := [.supplySchrodingerCalculation, .deriveRadialEquations,
      .deriveAuxiliaryTransformation, .deriveScatteringValue,
      .deriveBoundStateValue],
    outputs := [.radialEquations, .auxiliaryTransformation,
      .scatteringValue, .boundStateValue] }

def fitRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .empiricalFit, kind := .scopedEmpiricalSupport,
    dependsOn := [.schrodingerIteration],
    steps := [.supplyFitCalculation, .deriveLowEnergyAgreement,
      .deriveHigherEnergyAgreement, .deriveCutoffStability],
    outputs := [.fitCalculation, .lowEnergyAgreement, .higherEnergyAgreement,
      .cutoffStability] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .explicitLimitations,
    dependsOn := [.momentumSpacePotential, .empiricalFit],
    steps := [.stateScopeAssessment, .retainPartialCutoffCompensation,
      .retainShortRangeLimitation, .retainHigherOrderRequirement],
    outputs := [.partialCutoffCompensation, .shortRangeLimitation,
      .higherOrderRequirement] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [countingRoute, organizationRoute, momentumRoute, regularizationRoute,
    schrodingerRoute, fitRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Ordonez-Ray-van Kolck chiral two-nucleon potential (1995)"
    sources :=
      [originalPaper "complete original preprint, pp. 1-38"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .higherOrderRequirement }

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
    countingRoute.dependsOn = [] ∧
      organizationRoute.dependsOn = [.lowEnergyPowerCounting] ∧
      momentumRoute.dependsOn =
        [.lowEnergyPowerCounting, .irreduciblePotentialOrganization] ∧
      regularizationRoute.dependsOn = [.momentumSpacePotential] ∧
      schrodingerRoute.dependsOn =
        [.irreduciblePotentialOrganization,
          .regularizedCoordinatePotential] ∧
      fitRoute.dependsOn = [.schrodingerIteration] ∧
      scopeRoute.dependsOn =
        [.momentumSpacePotential, .empiricalFit] := by
  native_decide

theorem local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateLowEnergySetup =
        some ([], .lowEnergySetup) ∧
      argument.stepRule? .stateDiagramSetup =
        some ([], .diagramSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

-- These source-supplied calculations are direct proposition-valued inputs.
-- Result steps combine them with the selected local or inherited facts.
theorem calculation_inputs_are_independent_hypotheses :
    argument.stepRule? .supplyCountingCalculation =
        some ([], .countingCalculation) ∧
      argument.stepRule? .supplyOrganizationCalculation =
        some ([], .organizationCalculation) ∧
      argument.stepRule? .supplyMomentumCalculation =
        some ([], .momentumCalculation) ∧
      argument.stepRule? .supplyRegularizationCalculation =
        some ([], .regularizationCalculation) ∧
      argument.stepRule? .supplySchrodingerCalculation =
        some ([], .schrodingerCalculation) ∧
      argument.stepRule? .supplyFitCalculation =
        some ([], .fitCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_calculations :
    argument.stepRule? .retainChiralIndexSourceFormula =
        some ([.countingCalculation], .chiralIndexSourceFormula) ∧
      argument.stepRule? .deriveCountingResult =
        some ([.lowEnergySetup, .countingCalculation],
          .countingResult) ∧
      argument.stepRule? .deriveOrganizationResult =
        some ([.countingResult, .diagramSetup,
          .organizationCalculation], .organizationResult) ∧
      argument.stepRule? .deriveLeadingPotential =
        some ([.countingResult, .organizationResult,
          .momentumCalculation], .leadingPotential) ∧
      argument.stepRule? .deriveFirstOrderZero =
        some ([.countingResult, .momentumCalculation],
          .firstOrderZero) ∧
      argument.stepRule? .deriveHigherPotential =
        some ([.countingResult, .organizationResult,
          .momentumCalculation], .higherPotential) ∧
      argument.stepRule? .retainOmittedOrders =
        some ([.countingResult, .momentumCalculation],
          .omittedOrders) ∧
      argument.stepRule? .deriveRegulatedPotential =
        some ([.regularizationCalculation], .regulatedPotential) ∧
      argument.stepRule? .deriveContactAbsorption =
        some ([.regularizationCalculation], .contactAbsorption) ∧
      argument.stepRule? .deriveCoordinatePotential =
        some ([.higherPotential, .regularizationCalculation],
          .coordinatePotential) ∧
      argument.stepRule? .deriveDerivativeStructure =
        some ([.coordinatePotential, .regularizationCalculation],
          .derivativeStructure) := by
  native_decide

theorem counting_route_exposes_chiral_index_source_formula :
    countingRoute.outputs.contains .chiralIndexSourceFormula = true ∧
      argument.stepRule? .retainChiralIndexSourceFormula =
        some ([.countingCalculation], .chiralIndexSourceFormula) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_calculations :
    argument.stepRule? .deriveRadialEquations =
        some ([.coordinatePotential, .schrodingerCalculation],
          .radialEquations) ∧
      argument.stepRule? .deriveAuxiliaryTransformation =
        some ([.derivativeStructure, .radialEquations,
          .schrodingerCalculation], .auxiliaryTransformation) ∧
      argument.stepRule? .deriveScatteringValue =
        some ([.organizationResult, .auxiliaryTransformation,
          .schrodingerCalculation], .scatteringValue) ∧
      argument.stepRule? .deriveBoundStateValue =
        some ([.organizationResult, .auxiliaryTransformation,
          .schrodingerCalculation], .boundStateValue) ∧
      argument.stepRule? .deriveLowEnergyAgreement =
        some ([.scatteringValue, .boundStateValue, .fitCalculation],
          .lowEnergyAgreement) ∧
      argument.stepRule? .deriveHigherEnergyAgreement =
        some ([.fitCalculation], .higherEnergyAgreement) ∧
      argument.stepRule? .deriveCutoffStability =
        some ([.fitCalculation], .cutoffStability) ∧
      argument.stepRule? .retainPartialCutoffCompensation =
        some ([.cutoffStability, .scopeAssessment],
          .partialCutoffCompensation) ∧
      argument.stepRule? .retainShortRangeLimitation =
        some ([.scopeAssessment], .shortRangeLimitation) ∧
      argument.stepRule? .retainHigherOrderRequirement =
        some ([.omittedOrders, .scopeAssessment],
          .higherOrderRequirement) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveOrganizationResult =
        some ([.countingResult, .diagramSetup,
          .organizationCalculation], .organizationResult) ∧
      argument.stepRule? .deriveLeadingPotential =
        some ([.countingResult, .organizationResult,
          .momentumCalculation], .leadingPotential) ∧
      argument.stepRule? .deriveCoordinatePotential =
        some ([.higherPotential, .regularizationCalculation],
          .coordinatePotential) ∧
      argument.stepRule? .deriveRadialEquations =
        some ([.coordinatePotential, .schrodingerCalculation],
          .radialEquations) ∧
      argument.stepRule? .deriveLowEnergyAgreement =
        some ([.scatteringValue, .boundStateValue, .fitCalculation],
          .lowEnergyAgreement) ∧
      argument.stepRule? .retainHigherOrderRequirement =
        some ([.omittedOrders, .scopeAssessment],
          .higherOrderRequirement) := by
  native_decide

theorem momentum_potential_retains_deferred_diagram_calculation :
    argument.ClaimReliesOnJustification
      .higherPotential .deferredCalculation := by
  decide

theorem cutoff_stability_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .cutoffStability .controlledApproximation := by
  decide

theorem scope_retains_open_short_range_and_higher_order_obligations :
    argument.ClaimReliesOnJustification
        .shortRangeLimitation .openObligation ∧
      argument.ClaimReliesOnJustification
        .higherOrderRequirement .openObligation := by
  decide

end PhysicsLogic.Papers.OrdonezRayVanKolck1995
