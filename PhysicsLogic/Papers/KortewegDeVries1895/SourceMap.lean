import PhysicsLogic.Logic.Route

/-!
# Korteweg-de Vries 1895 Source Map

Auxiliary provenance, epistemic classification, and paper order for the
primary proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KortewegDeVries1895

open PhysicsLogic.Logic

inductive Atom where
  | physicalFluidSetup
  | approximationSeriesSetup
  | physicalLongWaveSetup
  | deformationEquationCalculation
  | deformationEquationFormula
  | establishedDeformationEquation
  | stationarySolitaryWaveCalculation
  | positiveSolitaryProfileFormula
  | negativeCapillarySolitaryProfileFormula
  | capillaryCriticalDepthOrdering
  | establishedStationarySolitaryWaves
  | cnoidalFamilyCalculation
  | establishedCnoidalFamily
  | stationaryKinematicsCalculation
  | establishedStationaryKinematics
  | nonstationaryDeformationCalculation
  | establishedNonstationaryDeformation
  | higherOrderStationaryCalculation
  | higherOrderEpistemicScope
  | qualifiedHigherOrderStationaryResult
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | physicalFluid
  | approximationSeries
  | longWaveSetup
  | equationCalculation
  | equationFormula
  | equationResult
  | stationaryCalculation
  | stationaryFormula
  | negativeStationaryFormula
  | criticalDepthFormula
  | stationaryResult
  | cnoidalCalculation
  | cnoidalResult
  | kinematicsCalculation
  | kinematicsResult
  | deformationCalculation
  | deformationResult
  | higherOrderCalculation
  | convergenceScope
  | higherOrderResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | statePhysicalFluid
  | adoptApproximationSeries
  | assembleLongWaveSetup
  | supplyDeformationEquationCalculation
  | retainDeformationEquationFormula
  | deriveDeformationEquation
  | supplyStationarySolitaryWaveCalculation
  | retainPositiveSolitaryProfileFormula
  | retainNegativeCapillarySolitaryProfileFormula
  | retainCapillaryCriticalDepthOrdering
  | deriveStationarySolitaryWaves
  | supplyCnoidalFamilyCalculation
  | deriveCnoidalFamily
  | supplyStationaryKinematicsCalculation
  | deriveStationaryKinematics
  | supplyNonstationaryDeformationCalculation
  | deriveNonstationaryDeformation
  | supplyHigherOrderStationaryCalculation
  | retainConvergenceScope
  | deriveQualifiedHigherOrderResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | longWaveSetup
  | deformationEquation
  | stationarySolitaryWaves
  | cnoidalFamily
  | stationaryKinematics
  | nonstationaryDeformation
  | higherOrderStationarity
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | frictionlessLongWaveApproximation
  | successiveApproximationReduction
  | localizedStationaryBranches
  | periodicStationaryFamily
  | stationaryFluidMotion
  | profileDeformationAnalysis
  | qualifiedHigherOrderSupport
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. J. Korteweg and G. de Vries, On the Change of Form of Long Waves advancing in a Rectangular Canal, and on a New Type of Long Stationary Waves, Philosophical Magazine 39 (1895) 422-443"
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
    paperClaim .physicalFluid .physicalFluidSetup .setupPremise
      [journalPage "422-426"
        "select a frictionless incompressible irrotational liquid in a rectangular canal and a separated one-direction long-wave system"],
    paperClaim .approximationSeries .approximationSeriesSetup
      .setupPremise
      [journalPage "425-429"
        "assume small elevation, slow horizontal variation, rapidly decreasing velocity-potential series, boundary conditions, and retained capillarity"],
    paperClaim .longWaveSetup .physicalLongWaveSetup .intermediate
      [journalPage "422-429"
        "assemble the physical and successive-approximation long-wave setup with small elevation and depth-wavelength scale separation; the setup does not itself set the deformation residual to zero"
        .reconstructedStep],

    paperClaim .equationCalculation .deformationEquationCalculation
      .intermediate
      [journalPage "425-429, eqs. (1)-(13)"
        "use incompressibility, irrotationality, surface conditions, and two approximation orders to derive the one-direction deformation equation"],
    paperClaim .equationFormula .deformationEquationFormula .intermediate
      [journalPage "428, eqs. (12)-(13)"
        "retain the printed eta deformation law and sigma capillarity coefficient"
        .reconstructedStep],
    paperClaim .equationResult .establishedDeformationEquation
      .mainConclusion
      [journalPage "428-429, eq. (12)"
        "retain the nonlinear dispersive equation governing deformation of arbitrary one-direction long waves"],

    paperClaim .stationaryCalculation
      .stationarySolitaryWaveCalculation .intermediate
      [journalPage "429-430, eqs. (12)-(17)"
        "impose stationarity, integrate the reduced equation twice, use the undisturbed background to remove the integration constants, and obtain positive h sech-squared and negative -h sech-squared localized profiles with nonzero height relative to the background and explicit amplitude-width and propagation-speed relations"],
    paperClaim .stationaryFormula .positiveSolitaryProfileFormula
      .intermediate
      [journalPage "429, eq. (17)"
        "retain the printed positive h sech-squared profile and its inverse-width factor"
        .reconstructedStep],
    paperClaim .negativeStationaryFormula
      .negativeCapillarySolitaryProfileFormula .intermediate
      [journalPage "430, negative solitary-wave formula"
        "retain the printed negative -h sech-squared profile, negative sigma, positive amplitude magnitude, and its inverse-width factor"
        .reconstructedStep],
    paperClaim .criticalDepthFormula .capillaryCriticalDepthOrdering
      .intermediate
      [journalPage "430, capillary depth threshold"
        "derive the common critical depth sqrt(3 T/(rho g)), with the depression depth strictly below and the elevation depth strictly above; recover the quoted approximately 0.47 cm water threshold"
        .reconstructedStep],
    paperClaim .stationaryResult
      .establishedStationarySolitaryWaves .mainConclusion
      [journalPage "428-432"
        "establish localized shape-preserving positive and negative solitary-wave branches whose nonzero height distinguishes them from the undisturbed background, with amplitude-width-speed relations; localized stationarity does not impose periodic cnoidal closure"],

    paperClaim .cnoidalCalculation .cnoidalFamilyCalculation
      .intermediate
      [journalPage "430-432, eqs. (18)-(20)"
        "drop the undisturbed-at-infinity condition and integrate the periodic stationary branch"],
    paperClaim .cnoidalResult .establishedCnoidalFamily
      .mainConclusion
      [journalPage "424 and 430-432"
        "obtain the cnoidal family, its solitary infinite-wavelength limit, sinusoidal limit, and Stokes long-wave limit"],

    paperClaim .kinematicsCalculation
      .stationaryKinematicsCalculation .intermediate
      [journalPage "431-434, eqs. (21)-(30)"
        "select the zero-horizontal-momentum propagation velocity and calculate fluid velocities and particle paths"],
    paperClaim .kinematicsResult
      .establishedStationaryKinematics .mainConclusion
      [journalPage "431-434"
        "establish propagation, velocity-field, and particle-path results while retaining higher-order ambiguity in velocity definitions"],

    paperClaim .deformationCalculation
      .nonstationaryDeformationCalculation .intermediate
      [journalPage "434-438, eqs. (31)-(36)"
        "apply the deformation equation separately to solitary, cnoidal, sinusoidal, and more complicated profiles"],
    paperClaim .deformationResult
      .establishedNonstationaryDeformation .mainConclusion
      [journalPage "434-438"
        "recover the stationary width and distinguish profiles that steepen or flatten at the front; one zero-residual stationary profile does not make an arbitrary profile stationary"],

    paperClaim .higherOrderCalculation
      .higherOrderStationaryCalculation .intermediate
      [journalPage "438-443, eqs. (37)-(73)"
        "construct higher-order fluid motion and a surface series satisfying the stationary equations to retained orders"],
    paperClaim .convergenceScope .higherOrderEpistemicScope
      .setupPremise
      [journalPage "423 and 438-443"
        "retain the authors' rapidly-convergent-series claim without promoting a finite-order stationary residual to a vanishing higher-order remainder or modern analytic convergence theorem"
        .reconstructedStep],
    paperClaim .higherOrderResult
      .qualifiedHigherOrderStationaryResult .mainConclusion
      [journalPage "423 and 438-443"
        "use the higher-order construction as qualified support for absolutely stationary waves"],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble the long-wave reduction, stationary branches, cnoidal family, kinematics, deformation analysis, and qualified higher-order support"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePhysicalFluid, premises := [],
      conclusion := .physicalFluid, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .adoptApproximationSeries, premises := [],
      conclusion := .approximationSeries, inference := .approximation,
      justification := .controlledApproximation },
    { id := .assembleLongWaveSetup,
      premises := [.physicalFluid, .approximationSeries],
      conclusion := .longWaveSetup, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .supplyDeformationEquationCalculation,
      premises := [],
      conclusion := .equationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainDeformationEquationFormula,
      premises := [.longWaveSetup, .equationCalculation],
      conclusion := .equationFormula, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveDeformationEquation,
      premises := [.longWaveSetup, .equationCalculation],
      conclusion := .equationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyStationarySolitaryWaveCalculation,
      premises := [],
      conclusion := .stationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPositiveSolitaryProfileFormula,
      premises := [.equationResult, .stationaryCalculation],
      conclusion := .stationaryFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .retainNegativeCapillarySolitaryProfileFormula,
      premises := [.equationResult, .stationaryCalculation],
      conclusion := .negativeStationaryFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .retainCapillaryCriticalDepthOrdering,
      premises := [.equationResult, .stationaryCalculation],
      conclusion := .criticalDepthFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveStationarySolitaryWaves,
      premises := [.equationResult, .stationaryCalculation],
      conclusion := .stationaryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyCnoidalFamilyCalculation,
      premises := [],
      conclusion := .cnoidalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCnoidalFamily,
      premises := [.stationaryResult, .cnoidalCalculation],
      conclusion := .cnoidalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyStationaryKinematicsCalculation,
      premises := [],
      conclusion := .kinematicsCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStationaryKinematics,
      premises := [.cnoidalResult, .kinematicsCalculation],
      conclusion := .kinematicsResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyNonstationaryDeformationCalculation,
      premises := [],
      conclusion := .deformationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNonstationaryDeformation,
      premises := [.equationResult, .deformationCalculation],
      conclusion := .deformationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyHigherOrderStationaryCalculation,
      premises := [],
      conclusion := .higherOrderCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .retainConvergenceScope, premises := [],
      conclusion := .convergenceScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveQualifiedHigherOrderResult,
      premises := [.stationaryResult, .higherOrderCalculation,
        .convergenceScope],
      conclusion := .higherOrderResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleCompleteResult,
      premises := [.equationResult, .stationaryResult,
        .cnoidalResult, .kinematicsResult, .deformationResult,
        .higherOrderResult],
      conclusion := .completeResult,
      inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .statePhysicalFluid =>
      [journalPage "422-426" "state the canal-fluid and wave assumptions"]
  | .adoptApproximationSeries =>
      [journalPage "425-429" "adopt the long-wave successive expansions"]
  | .assembleLongWaveSetup =>
      [journalPage "422-429" "assemble the long-wave setup"
        .reconstructedStep]
  | .supplyDeformationEquationCalculation =>
      [journalPage "425-429, eqs. (1)-(13)"
        "perform the successive-approximation reduction"]
  | .retainDeformationEquationFormula =>
      [journalPage "428, eqs. (12)-(13)"
        "retain the printed deformation and sigma formulas"
        .reconstructedStep]
  | .deriveDeformationEquation =>
      [journalPage "428-429, eq. (12)"
        "retain the one-direction deformation equation"]
  | .supplyStationarySolitaryWaveCalculation =>
      [journalPage "429-430, eqs. (12)-(17)"
        "reduce the deformation equation in the moving frame, integrate the localized branches, and identify their nonzero background contrast, amplitude, width, and propagation-speed relations"]
  | .retainPositiveSolitaryProfileFormula =>
      [journalPage "429, eq. (17)"
        "retain the printed positive solitary profile"
        .reconstructedStep]
  | .retainNegativeCapillarySolitaryProfileFormula =>
      [journalPage "430, negative solitary-wave formula"
        "retain the printed negative -h sech-squared capillary-depression profile"
        .reconstructedStep]
  | .retainCapillaryCriticalDepthOrdering =>
      [journalPage "430, critical capillary depth and water example"
        "derive sqrt(3 T/(rho g)) and the mutually exclusive elevation/depression depth regimes"
        .reconstructedStep]
  | .deriveStationarySolitaryWaves =>
      [journalPage "428-432"
        "classify positive and negative solitary waves"]
  | .supplyCnoidalFamilyCalculation =>
      [journalPage "430-432, eqs. (18)-(20)"
        "integrate the periodic stationary branch"]
  | .deriveCnoidalFamily =>
      [journalPage "424 and 430-432"
        "identify the cnoidal family and limits"]
  | .supplyStationaryKinematicsCalculation =>
      [journalPage "431-434, eqs. (21)-(30)"
        "calculate propagation and particle motion"]
  | .deriveStationaryKinematics =>
      [journalPage "431-434"
        "retain the stationary kinematics and velocity-definition scope"]
  | .supplyNonstationaryDeformationCalculation =>
      [journalPage "434-438, eqs. (31)-(36)"
        "calculate deformation of selected profiles"]
  | .deriveNonstationaryDeformation =>
      [journalPage "434-438"
        "classify profile steepening and flattening"]
  | .supplyHigherOrderStationaryCalculation =>
      [journalPage "438-443, eqs. (37)-(73)"
        "construct higher-order motion and surface series"]
  | .retainConvergenceScope =>
      [journalPage "423 and 438-443"
        "retain the finite-order and convergence qualification"
        .reconstructedStep]
  | .deriveQualifiedHigherOrderResult =>
      [journalPage "423 and 438-443"
        "support absolute stationarity at the paper's stated scope"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble all independent routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def setupRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .longWaveSetup, kind := .frictionlessLongWaveApproximation,
    dependsOn := [],
    steps := [.statePhysicalFluid, .adoptApproximationSeries,
      .assembleLongWaveSetup],
    outputs := [.physicalFluid, .approximationSeries, .longWaveSetup] }

def equationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .deformationEquation, kind := .successiveApproximationReduction,
    dependsOn := [.longWaveSetup],
    steps := [.supplyDeformationEquationCalculation,
      .retainDeformationEquationFormula, .deriveDeformationEquation],
    outputs := [.equationCalculation, .equationFormula, .equationResult] }

def stationaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationarySolitaryWaves, kind := .localizedStationaryBranches,
    dependsOn := [.deformationEquation],
    steps := [.supplyStationarySolitaryWaveCalculation,
      .retainPositiveSolitaryProfileFormula,
      .retainNegativeCapillarySolitaryProfileFormula,
      .retainCapillaryCriticalDepthOrdering,
      .deriveStationarySolitaryWaves],
    outputs := [.stationaryCalculation, .stationaryFormula,
      .negativeStationaryFormula, .criticalDepthFormula,
      .stationaryResult] }

def cnoidalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cnoidalFamily, kind := .periodicStationaryFamily,
    dependsOn := [.stationarySolitaryWaves],
    steps := [.supplyCnoidalFamilyCalculation, .deriveCnoidalFamily],
    outputs := [.cnoidalCalculation, .cnoidalResult] }

def kinematicsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationaryKinematics, kind := .stationaryFluidMotion,
    dependsOn := [.cnoidalFamily],
    steps := [.supplyStationaryKinematicsCalculation,
      .deriveStationaryKinematics],
    outputs := [.kinematicsCalculation, .kinematicsResult] }

def deformationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonstationaryDeformation, kind := .profileDeformationAnalysis,
    dependsOn := [.deformationEquation],
    steps := [.supplyNonstationaryDeformationCalculation,
      .deriveNonstationaryDeformation],
    outputs := [.deformationCalculation, .deformationResult] }

def higherOrderRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherOrderStationarity, kind := .qualifiedHigherOrderSupport,
    dependsOn := [.stationarySolitaryWaves],
    steps := [.supplyHigherOrderStationaryCalculation,
      .retainConvergenceScope, .deriveQualifiedHigherOrderResult],
    outputs := [.higherOrderCalculation, .convergenceScope,
      .higherOrderResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.deformationEquation, .stationarySolitaryWaves,
      .cnoidalFamily, .stationaryKinematics,
      .nonstationaryDeformation, .higherOrderStationarity],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [setupRoute, equationRoute, stationaryRoute, cnoidalRoute,
    kinematicsRoute, deformationRoute, higherOrderRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Korteweg-de Vries long and stationary waves (1895)"
    sources :=
      [originalPaper "complete original article"
        "original Philosophical Magazine article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    setupRoute.dependsOn = [] ∧
      equationRoute.dependsOn = [.longWaveSetup] ∧
      stationaryRoute.dependsOn = [.deformationEquation] ∧
      cnoidalRoute.dependsOn = [.stationarySolitaryWaves] ∧
      kinematicsRoute.dependsOn = [.cnoidalFamily] ∧
      deformationRoute.dependsOn = [.deformationEquation] ∧
      higherOrderRoute.dependsOn = [.stationarySolitaryWaves] ∧
      completeRoute.dependsOn =
        [.deformationEquation, .stationarySolitaryWaves,
          .cnoidalFamily, .stationaryKinematics,
          .nonstationaryDeformation, .higherOrderStationarity] := by
  native_decide

theorem local_setup_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .statePhysicalFluid =
        some ([], .physicalFluid) ∧
      argument.stepRule? .adoptApproximationSeries =
        some ([], .approximationSeries) ∧
      argument.stepRule? .retainConvergenceScope =
        some ([], .convergenceScope) := by
  native_decide

-- These implication-shaped calculations are source-supplied contracts; the
-- route result steps apply them to certified predecessor outputs.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyDeformationEquationCalculation =
        some ([], .equationCalculation) ∧
      argument.stepRule? .supplyStationarySolitaryWaveCalculation =
        some ([], .stationaryCalculation) ∧
      argument.stepRule? .supplyCnoidalFamilyCalculation =
        some ([], .cnoidalCalculation) ∧
      argument.stepRule? .supplyStationaryKinematicsCalculation =
        some ([], .kinematicsCalculation) ∧
      argument.stepRule? .supplyNonstationaryDeformationCalculation =
        some ([], .deformationCalculation) ∧
      argument.stepRule? .supplyHigherOrderStationaryCalculation =
        some ([], .higherOrderCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .assembleLongWaveSetup =
        some ([.physicalFluid, .approximationSeries],
          .longWaveSetup) ∧
      argument.stepRule? .deriveDeformationEquation =
        some ([.longWaveSetup, .equationCalculation],
          .equationResult) ∧
      argument.stepRule? .retainDeformationEquationFormula =
        some ([.longWaveSetup, .equationCalculation],
          .equationFormula) ∧
      argument.stepRule? .deriveStationarySolitaryWaves =
        some ([.equationResult, .stationaryCalculation],
          .stationaryResult) ∧
      argument.stepRule? .retainPositiveSolitaryProfileFormula =
        some ([.equationResult, .stationaryCalculation],
          .stationaryFormula) ∧
      argument.stepRule? .deriveCnoidalFamily =
        some ([.stationaryResult, .cnoidalCalculation],
          .cnoidalResult) := by
  native_decide

theorem formula_routes_expose_equations_twelve_thirteen_and_seventeen :
    argument.stepRule? .retainDeformationEquationFormula =
        some ([.longWaveSetup, .equationCalculation],
          .equationFormula) ∧
      equationRoute.outputs.contains .equationFormula = true ∧
        argument.stepRule? .retainPositiveSolitaryProfileFormula =
          some ([.equationResult, .stationaryCalculation],
            .stationaryFormula) ∧
          stationaryRoute.outputs.contains .stationaryFormula = true := by
  decide

/-- Journal p. 430 independently exposes both the negative wave and threshold. -/
theorem stationary_route_exposes_negative_profile_and_capillary_depth :
    argument.stepRule? .retainNegativeCapillarySolitaryProfileFormula =
        some ([.equationResult, .stationaryCalculation],
          .negativeStationaryFormula) /\
      stationaryRoute.outputs.contains .negativeStationaryFormula = true /\
        argument.stepRule? .retainCapillaryCriticalDepthOrdering =
          some ([.equationResult, .stationaryCalculation],
            .criticalDepthFormula) /\
          stationaryRoute.outputs.contains .criticalDepthFormula = true := by
  decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveStationaryKinematics =
        some ([.cnoidalResult, .kinematicsCalculation],
          .kinematicsResult) ∧
      argument.stepRule? .deriveNonstationaryDeformation =
        some ([.equationResult, .deformationCalculation],
          .deformationResult) ∧
      argument.stepRule? .deriveQualifiedHigherOrderResult =
        some ([.stationaryResult, .higherOrderCalculation,
          .convergenceScope], .higherOrderResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.equationResult, .stationaryResult,
          .cnoidalResult, .kinematicsResult, .deformationResult,
          .higherOrderResult], .completeResult) := by
  native_decide

theorem early_dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .equationResult .assembleLongWaveSetup ∧
      argument.ClaimReliesOnStep
        .stationaryResult .deriveDeformationEquation ∧
      argument.ClaimReliesOnStep
        .cnoidalResult .deriveStationarySolitaryWaves ∧
      argument.ClaimReliesOnStep
        .kinematicsResult .deriveCnoidalFamily := by
  native_decide

theorem late_dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .deformationResult .deriveDeformationEquation ∧
      argument.ClaimReliesOnStep
        .higherOrderResult .deriveStationarySolitaryWaves ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDeformationEquation ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveStationarySolitaryWaves ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveCnoidalFamily ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveStationaryKinematics ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveNonstationaryDeformation ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveQualifiedHigherOrderResult := by
  native_decide

theorem equation_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .equationResult .controlledApproximation := by decide

theorem higher_order_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .higherOrderResult .controlledApproximation := by decide

theorem higher_order_result_retains_open_convergence_scope :
    argument.ClaimReliesOnJustification
      .higherOrderResult .openObligation := by decide

theorem complete_result_retains_open_convergence_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by decide

end PhysicsLogic.Papers.KortewegDeVries1895
