import PhysicsLogic.Logic.Route

/-!
# Girvin-MacDonald-Platzman 1986 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local proposition-valued formalization. Calculation atoms remain
explicit route inputs; established atoms denote direct physical outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986

open PhysicsLogic.Logic

inductive Atom where
  | fractionalHallSetup
  | unprojectedSMADiagnosis
  | establishedUnprojectedSMADiagnosis
  | projectedSingleModeConstruction
  | printedEquationFourThirteenProjectedDensityAlgebra
  | establishedProjectedSingleModeConstruction
  | projectedEnergyCalculation
  | printedEquationFourNineteenProjectedEnergyRatio
  | establishedProjectedVariationalBound
  | longWavelengthGapCalculation
  | establishedQualifiedGapCondition
  | structureFactorNumericalCalculation
  | establishedMagnetoRotonDispersion
  | backflowAndInterpretationCalculation
  | establishedAccuracyAndCrystalInterpretation
  | largeWaveVectorCalculation
  | establishedLargeWaveVectorScope
  | finiteThicknessAndDisorderCalculation
  | establishedExperimentalScope
  | linearResponseCalculation
  | establishedResponsePredictions
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | setup
  | unprojectedDiagnosis
  | unprojectedResult
  | projectedConstruction
  | projectedAlgebraFormula
  | projectedConstructionResult
  | projectedEnergy
  | projectedEnergyRatioFormula
  | variationalBound
  | gapCalculation
  | gapCondition
  | numericalCalculation
  | dispersion
  | accuracyCalculation
  | accuracyInterpretation
  | largeWaveVectorCalculation
  | largeWaveVectorScope
  | experimentalCalculation
  | experimentalScope
  | responseCalculation
  | responsePredictions
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateFractionalHallSetup
  | diagnoseUnprojectedSMA
  | deriveUnprojectedSMADiagnosis
  | constructProjectedSingleMode
  | retainProjectedDensityAlgebraFormula
  | deriveProjectedSingleModeConstruction
  | calculateProjectedEnergy
  | retainProjectedEnergyRatioFormula
  | deriveVariationalBound
  | calculateLongWavelengthGapCondition
  | deriveQualifiedGapCondition
  | calculateStructureFactorDispersion
  | deriveMagnetoRotonDispersion
  | calculateContinuityAndCrystalInterpretation
  | deriveAccuracyAndCrystalInterpretation
  | calculateLargeWaveVectorLimit
  | deriveLargeWaveVectorScope
  | calculateFiniteThicknessAndDisorder
  | deriveExperimentalScope
  | calculateLinearResponse
  | deriveResponsePredictions
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | projectedVariationalBound
  | longWavelengthGapCondition
  | magnetoRotonDispersion
  | accuracyAndCrystalInterpretation
  | largeWaveVectorScope
  | finiteThicknessAndDisorder
  | linearResponse
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | lowestLandauLevelDensityModeBound
  | necessaryAndSMASufficientGapCondition
  | controlledStructureFactorNumerics
  | automaticContinuityAndCrystalPrecursor
  | exactFirstMomentAndAssumedExcitonCrossover
  | finiteThicknessCorrectionAndOpenDisorder
  | smabasedStaticResponse
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "S. M. Girvin, A. H. MacDonald, and P. M. Platzman, Magneto-roton theory of collective excitations in the fractional quantum Hall effect, Physical Review B 33 (1986) 2481-2494"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .setup .fractionalHallSetup .setupPremise
      [originalPaper "pp. 2481-2483, Secs. I-III"
        "select the fractionally filled lowest-Landau-level many-body liquid and its low-energy collective sector"],
    paperClaim .unprojectedDiagnosis .unprojectedSMADiagnosis .intermediate
      [originalPaper "pp. 2482-2484, Secs. II-III"
        "review the ordinary density-wave state and show that it targets the cyclotron sector rather than the desired intra-level modes"],
    paperClaim .unprojectedResult .establishedUnprojectedSMADiagnosis
      .intermediate
      [originalPaper "pp. 2482-2484, Secs. II-III"
        "retain the direct diagnosis that the ordinary density state leaves the low-energy intra-level sector"
        .reconstructedStep],
    paperClaim .projectedConstruction .projectedSingleModeConstruction
      .intermediate
      [originalPaper "pp. 2484-2485, Sec. IV, Eqs. (4.1)-(4.14)"
        "project the density and Hamiltonian into the lowest Landau level and derive the noncommuting closed projected-density algebra",
       originalPaper "p. 2485, Eq. (4.18)"
        "subtract the explicit cyclotron contribution from the ordinary static structure factor before retaining the positive intra-level response"],
    paperClaim .projectedAlgebraFormula
      .printedEquationFourThirteenProjectedDensityAlgebra .intermediate
      [originalPaper "p. 2485, Eq. (4.13)"
        "the projected density commutator equals the generally nonzero exponential complex-momentum coefficient times the projected density at summed momentum"],
    paperClaim .projectedConstructionResult
      .establishedProjectedSingleModeConstruction .intermediate
      [originalPaper "pp. 2484-2485, Sec. IV, Eqs. (3.5), (4.1)-(4.14)"
        "retain the projected, admissible density-mode trial state and its lowest-Landau-level algebra"
        .reconstructedStep],
    paperClaim .projectedEnergy .projectedEnergyCalculation .intermediate
      [originalPaper "pp. 2482-2483, Eqs. (2.14)-(2.16)"
        "represent the static structure factor and oscillator strength as the zeroth and first moments of the nonnegative density-response spectral measure",
       originalPaper "pp. 2484-2486, Eqs. (4.11)-(4.19)"
        "calculate the positive projected norm weight, double-commutator oscillator-strength numerator, density-response first-moment quotient, and momentum-sector variational comparison"],
    paperClaim .projectedEnergyRatioFormula
      .printedEquationFourNineteenProjectedEnergyRatio .intermediate
      [originalPaper "p. 2485, Eqs. (3.6) and (4.19)"
        "the selected projected single-mode energy equals projected oscillator strength divided by projected static structure factor"],
    paperClaim .variationalBound .establishedProjectedVariationalBound
      .mainConclusion
      [originalPaper "pp. 2482 and 2485"
        "retain the rigorous fixed-momentum upper bound independently of single-mode exactness"
        .reconstructedStep],

    paperClaim .gapCalculation .longWavelengthGapCalculation .intermediate
      [originalPaper "pp. 2485-2487, Eqs. (4.20)-(4.29)"
        "derive quartic long-wavelength oscillator-strength and structure-factor behavior while observing that a finite density first moment does not prove absence of lower invisible excitations"],
    paperClaim .gapCondition .establishedQualifiedGapCondition
      .mainConclusion
      [originalPaper "pp. 2485-2487"
        "state a finite SMA gap condition without claiming a general proof of an exact gap"
        .reconstructedStep],

    paperClaim .numericalCalculation .structureFactorNumericalCalculation
      .intermediate
      [originalPaper "pp. 2487-2489, Secs. V-VI"
        "use Laughlin, plasma-sum-rule, Monte Carlo, and modified-HNC structure factors to evaluate the projected dispersion"],
    paperClaim .dispersion .establishedMagnetoRotonDispersion .mainConclusion
      [originalPaper "pp. 2488-2489, Figs. 3-4"
        "obtain a finite single-mode direct gap and deep magneto-roton minimum, compare with finite-system diagonalization, and report approximately 98% rather than exact oscillator-strength saturation"],

    paperClaim .accuracyCalculation .backflowAndInterpretationCalculation
      .intermediate
      [originalPaper "pp. 2489-2490, Sec. VII"
        "derive automatic lowest-Landau-level current continuity and interpret the roton minimum as a crystallization precursor with stated qualifications"],
    paperClaim .accuracyInterpretation
      .establishedAccuracyAndCrystalInterpretation .mainConclusion
      [originalPaper "pp. 2488-2490"
        "retain the numerical accuracy regime and qualified crystal-precursor interpretation"
        .reconstructedStep],

    paperClaim .largeWaveVectorCalculation .largeWaveVectorCalculation
      .intermediate
      [originalPaper "pp. 2490-2491, Sec. VIII"
        "separate failure of the SMA variational bound from exactness of the first moment and assume a crossover to a quasiparticle exciton"],
    paperClaim .largeWaveVectorScope .establishedLargeWaveVectorScope
      .mainConclusion
      [originalPaper "pp. 2490-2491"
        "state the large-wave-vector first-moment result and approximate crossover scope"
        .reconstructedStep],

    paperClaim .experimentalCalculation
      .finiteThicknessAndDisorderCalculation .intermediate
      [originalPaper "pp. 2491-2492, Secs. IX-X"
        "calculate finite-thickness softening and discuss unresolved disorder discrepancies and a possible Wigner-glass preemption"],
    paperClaim .experimentalScope .establishedExperimentalScope
      .mainConclusion
      [originalPaper "pp. 2491-2492"
        "retain the finite-thickness correction while leaving the disorder account incomplete"
        .reconstructedStep],

    paperClaim .responseCalculation .linearResponseCalculation .intermediate
      [originalPaper "pp. 2492-2493, Sec. XI"
        "calculate the SMA static susceptibility, impurity-induced charge oscillation, and relaxation energy while deferring ac conductivity"],
    paperClaim .responsePredictions .establishedResponsePredictions
      .mainConclusion
      [originalPaper "pp. 2492-2493"
        "state the qualified static-response predictions"
        .reconstructedStep],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 2481-2494"
        "assemble the projected bound, gap, dispersion, interpretation, large-wave-vector, experimental, and response routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFractionalHallSetup, premises := [],
      conclusion := .setup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .diagnoseUnprojectedSMA, premises := [],
      conclusion := .unprojectedDiagnosis, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUnprojectedSMADiagnosis,
      premises := [.setup, .unprojectedDiagnosis],
      conclusion := .unprojectedResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .constructProjectedSingleMode,
      premises := [],
      conclusion := .projectedConstruction, inference := .computation,
      justification := .paperDerivation },
    { id := .retainProjectedDensityAlgebraFormula,
      premises := [.unprojectedResult, .projectedConstruction],
      conclusion := .projectedAlgebraFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveProjectedSingleModeConstruction,
      premises := [.unprojectedResult, .projectedConstruction,
        .projectedAlgebraFormula],
      conclusion := .projectedConstructionResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .calculateProjectedEnergy,
      premises := [],
      conclusion := .projectedEnergy, inference := .computation,
      justification := .paperDerivation },
    { id := .retainProjectedEnergyRatioFormula,
      premises := [.projectedConstructionResult, .projectedEnergy],
      conclusion := .projectedEnergyRatioFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveVariationalBound,
      premises := [.projectedConstructionResult, .projectedEnergy,
        .projectedEnergyRatioFormula],
      conclusion := .variationalBound, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateLongWavelengthGapCondition,
      premises := [],
      conclusion := .gapCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveQualifiedGapCondition,
      premises := [.variationalBound, .gapCalculation],
      conclusion := .gapCondition, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .calculateStructureFactorDispersion,
      premises := [],
      conclusion := .numericalCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveMagnetoRotonDispersion,
      premises := [.gapCondition, .numericalCalculation],
      conclusion := .dispersion, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateContinuityAndCrystalInterpretation,
      premises := [],
      conclusion := .accuracyCalculation, inference := .computation,
      justification := .interpretiveInference },
    { id := .deriveAccuracyAndCrystalInterpretation,
      premises := [.dispersion, .accuracyCalculation],
      conclusion := .accuracyInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .calculateLargeWaveVectorLimit,
      premises := [],
      conclusion := .largeWaveVectorCalculation,
      inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveLargeWaveVectorScope,
      premises := [.accuracyInterpretation, .largeWaveVectorCalculation],
      conclusion := .largeWaveVectorScope,
      inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .calculateFiniteThicknessAndDisorder,
      premises := [],
      conclusion := .experimentalCalculation, inference := .computation,
      justification := .openObligation },
    { id := .deriveExperimentalScope,
      premises := [.largeWaveVectorScope, .experimentalCalculation],
      conclusion := .experimentalScope, inference := .logicalComposition,
      justification := .openObligation },

    { id := .calculateLinearResponse, premises := [],
      conclusion := .responseCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveResponsePredictions,
      premises := [.dispersion, .responseCalculation],
      conclusion := .responsePredictions, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .assembleCompleteResult,
      premises := [.variationalBound, .gapCondition, .dispersion,
        .accuracyInterpretation, .largeWaveVectorScope,
        .experimentalScope, .responsePredictions],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateFractionalHallSetup =>
      [originalPaper "pp. 2481-2483" "state the collective fractional-Hall problem"]
  | .diagnoseUnprojectedSMA =>
      [originalPaper "pp. 2482-2484" "show why the unprojected state misses the low-energy intra-level sector"]
  | .deriveUnprojectedSMADiagnosis =>
      [originalPaper "pp. 2482-2484"
        "retain the direct unprojected-state diagnosis" .reconstructedStep]
  | .constructProjectedSingleMode =>
      [originalPaper "pp. 2484-2485" "construct the noncommuting projected density mode and algebra",
       originalPaper "p. 2485, Eq. (4.18)"
        "subtract the Gaussian cyclotron contribution from the ordinary structure factor"]
  | .retainProjectedDensityAlgebraFormula =>
      [originalPaper "p. 2485, Eq. (4.13)"
        "retain the printed projected-density commutator"]
  | .deriveProjectedSingleModeConstruction =>
      [originalPaper "pp. 2484-2485"
        "retain the direct projected trial-state and algebra outputs"
        .reconstructedStep]
  | .calculateProjectedEnergy =>
      [originalPaper "pp. 2482-2483, Eqs. (2.14)-(2.16)"
        "retain the nonnegative density-response measure and its zeroth and first spectral moments",
       originalPaper "pp. 2484-2486, Eqs. (4.11)-(4.19)"
        "calculate the positive projected norm denominator, oscillator-strength numerator, and density first-moment energy quotient"]
  | .retainProjectedEnergyRatioFormula =>
      [originalPaper "p. 2485, Eqs. (3.6) and (4.19)"
        "retain the printed projected-energy quotient"]
  | .deriveVariationalBound =>
      [originalPaper "pp. 2482, 2485" "apply the momentum-sector variational principle"
        .reconstructedStep]
  | .calculateLongWavelengthGapCondition =>
      [originalPaper "pp. 2485-2487"
        "derive quartic visible-response conditions without excluding density-dark lower excitations"]
  | .deriveQualifiedGapCondition =>
      [originalPaper "pp. 2485-2487" "separate necessity, SMA sufficiency, and absence of a general gap proof"]
  | .calculateStructureFactorDispersion =>
      [originalPaper "pp. 2487-2489" "evaluate structure factors and projected oscillator strength"]
  | .deriveMagnetoRotonDispersion =>
      [originalPaper "pp. 2488-2489"
        "derive and compare the magneto-roton dispersion while retaining approximately 98% rather than exact single-mode saturation"]
  | .calculateContinuityAndCrystalInterpretation =>
      [originalPaper "pp. 2489-2490" "derive automatic continuity and formulate the crystal-precursor picture"]
  | .deriveAccuracyAndCrystalInterpretation =>
      [originalPaper "pp. 2488-2490" "retain numerical and interpretive qualifications"]
  | .calculateLargeWaveVectorLimit =>
      [originalPaper "pp. 2490-2491" "calculate the exact first moment and estimate exciton crossover"]
  | .deriveLargeWaveVectorScope =>
      [originalPaper "pp. 2490-2491" "separate exact and assumed large-wave-vector outputs"]
  | .calculateFiniteThicknessAndDisorder =>
      [originalPaper "pp. 2491-2492" "calculate thickness effects and discuss disorder alternatives"]
  | .deriveExperimentalScope =>
      [originalPaper "pp. 2491-2492" "retain the unresolved disorder scope"]
  | .calculateLinearResponse =>
      [originalPaper "pp. 2492-2493" "calculate static susceptibility and impurity response"]
  | .deriveResponsePredictions =>
      [originalPaper "pp. 2492-2493" "state static predictions and deferred ac conductivity"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 2481-2494" "assemble the complete qualified argument"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def variationalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .projectedVariationalBound,
    kind := .lowestLandauLevelDensityModeBound,
    dependsOn := [],
    steps := [.stateFractionalHallSetup, .diagnoseUnprojectedSMA,
      .deriveUnprojectedSMADiagnosis, .constructProjectedSingleMode,
      .retainProjectedDensityAlgebraFormula,
      .deriveProjectedSingleModeConstruction, .calculateProjectedEnergy,
      .retainProjectedEnergyRatioFormula, .deriveVariationalBound],
    outputs := [.variationalBound] }

def gapRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .longWavelengthGapCondition,
    kind := .necessaryAndSMASufficientGapCondition,
    dependsOn := [.projectedVariationalBound],
    steps := [.calculateLongWavelengthGapCondition,
      .deriveQualifiedGapCondition],
    outputs := [.gapCondition] }

def dispersionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magnetoRotonDispersion,
    kind := .controlledStructureFactorNumerics,
    dependsOn := [.longWavelengthGapCondition],
    steps := [.calculateStructureFactorDispersion,
      .deriveMagnetoRotonDispersion],
    outputs := [.dispersion] }

def accuracyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .accuracyAndCrystalInterpretation,
    kind := .automaticContinuityAndCrystalPrecursor,
    dependsOn := [.magnetoRotonDispersion],
    steps := [.calculateContinuityAndCrystalInterpretation,
      .deriveAccuracyAndCrystalInterpretation],
    outputs := [.accuracyInterpretation] }

def largeWaveVectorRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .largeWaveVectorScope,
    kind := .exactFirstMomentAndAssumedExcitonCrossover,
    dependsOn := [.accuracyAndCrystalInterpretation],
    steps := [.calculateLargeWaveVectorLimit, .deriveLargeWaveVectorScope],
    outputs := [.largeWaveVectorScope] }

def experimentalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteThicknessAndDisorder,
    kind := .finiteThicknessCorrectionAndOpenDisorder,
    dependsOn := [.largeWaveVectorScope],
    steps := [.calculateFiniteThicknessAndDisorder,
      .deriveExperimentalScope],
    outputs := [.experimentalScope] }

def responseRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearResponse, kind := .smabasedStaticResponse,
    dependsOn := [.magnetoRotonDispersion],
    steps := [.calculateLinearResponse, .deriveResponsePredictions],
    outputs := [.responsePredictions] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.projectedVariationalBound,
      .longWavelengthGapCondition, .magnetoRotonDispersion,
      .accuracyAndCrystalInterpretation, .largeWaveVectorScope,
      .finiteThicknessAndDisorder, .linearResponse],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [variationalRoute, gapRoute, dispersionRoute, accuracyRoute,
    largeWaveVectorRoute, experimentalRoute, responseRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "GMP magneto-roton theory (1986)"
    sources := [originalPaper "pp. 2481-2494" "complete original article"]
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

theorem routes_have_exact_predecessor_graph :
    variationalRoute.dependsOn = [] ∧
      gapRoute.dependsOn = [.projectedVariationalBound] ∧
      dispersionRoute.dependsOn = [.longWavelengthGapCondition] ∧
      accuracyRoute.dependsOn = [.magnetoRotonDispersion] ∧
      largeWaveVectorRoute.dependsOn =
        [.accuracyAndCrystalInterpretation] ∧
      experimentalRoute.dependsOn = [.largeWaveVectorScope] ∧
      responseRoute.dependsOn = [.magnetoRotonDispersion] ∧
      completeRoute.dependsOn =
        [.projectedVariationalBound, .longWavelengthGapCondition,
          .magnetoRotonDispersion, .accuracyAndCrystalInterpretation,
          .largeWaveVectorScope, .finiteThicknessAndDisorder,
          .linearResponse] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds variationalRoute = [] ∧
      routedArgument.routeDependencyIds gapRoute =
        [.projectedVariationalBound] ∧
      routedArgument.routeDependencyIds dispersionRoute =
        [.longWavelengthGapCondition, .projectedVariationalBound] ∧
      routedArgument.routeDependencyIds accuracyRoute =
        [.magnetoRotonDispersion, .longWavelengthGapCondition,
          .projectedVariationalBound] ∧
      routedArgument.routeDependencyIds largeWaveVectorRoute =
        [.accuracyAndCrystalInterpretation, .magnetoRotonDispersion,
          .longWavelengthGapCondition, .projectedVariationalBound] ∧
      routedArgument.routeDependencyIds experimentalRoute =
        [.largeWaveVectorScope, .accuracyAndCrystalInterpretation,
          .magnetoRotonDispersion, .longWavelengthGapCondition,
          .projectedVariationalBound] ∧
      routedArgument.routeDependencyIds responseRoute =
        [.magnetoRotonDispersion, .longWavelengthGapCondition,
          .projectedVariationalBound] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.projectedVariationalBound, .longWavelengthGapCondition,
          .magnetoRotonDispersion, .accuracyAndCrystalInterpretation,
          .largeWaveVectorScope, .finiteThicknessAndDisorder,
          .linearResponse] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    variationalRoute.outputs = [.variationalBound] ∧
      gapRoute.outputs = [.gapCondition] ∧
      dispersionRoute.outputs = [.dispersion] ∧
      accuracyRoute.outputs = [.accuracyInterpretation] ∧
      largeWaveVectorRoute.outputs = [.largeWaveVectorScope] ∧
      experimentalRoute.outputs = [.experimentalScope] ∧
      responseRoute.outputs = [.responsePredictions] ∧
      completeRoute.outputs = [.completeResult] := by
  native_decide

-- The paper supplies implication-valued calculations as source contracts.
-- Result steps apply those contracts to exact prior outputs; certificates only
-- establish route availability and do not manufacture physical conclusions.
theorem early_source_inputs_and_contracts_are_premise_free :
    argument.stepRule? .stateFractionalHallSetup =
        some ([], .setup) ∧
      argument.stepRule? .diagnoseUnprojectedSMA =
        some ([], .unprojectedDiagnosis) ∧
      argument.stepRule? .constructProjectedSingleMode =
        some ([], .projectedConstruction) ∧
      argument.stepRule? .calculateProjectedEnergy =
        some ([], .projectedEnergy) ∧
      argument.stepRule? .calculateLongWavelengthGapCondition =
        some ([], .gapCalculation) := by
  native_decide

theorem late_source_contracts_are_premise_free :
    argument.stepRule? .calculateStructureFactorDispersion =
        some ([], .numericalCalculation) ∧
      argument.stepRule? .calculateContinuityAndCrystalInterpretation =
        some ([], .accuracyCalculation) ∧
      argument.stepRule? .calculateLargeWaveVectorLimit =
        some ([], .largeWaveVectorCalculation) ∧
      argument.stepRule? .calculateFiniteThicknessAndDisorder =
        some ([], .experimentalCalculation) ∧
      argument.stepRule? .calculateLinearResponse =
        some ([], .responseCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveUnprojectedSMADiagnosis =
        some ([.setup, .unprojectedDiagnosis], .unprojectedResult) ∧
      argument.stepRule? .deriveProjectedSingleModeConstruction =
        some ([.unprojectedResult, .projectedConstruction,
          .projectedAlgebraFormula], .projectedConstructionResult) ∧
      argument.stepRule? .deriveVariationalBound =
        some ([.projectedConstructionResult, .projectedEnergy,
          .projectedEnergyRatioFormula], .variationalBound) ∧
      argument.stepRule? .deriveQualifiedGapCondition =
        some ([.variationalBound, .gapCalculation], .gapCondition) ∧
      argument.stepRule? .deriveMagnetoRotonDispersion =
        some ([.gapCondition, .numericalCalculation], .dispersion) ∧
      argument.stepRule? .deriveAccuracyAndCrystalInterpretation =
        some ([.dispersion, .accuracyCalculation],
          .accuracyInterpretation) ∧
      argument.stepRule? .deriveLargeWaveVectorScope =
        some ([.accuracyInterpretation, .largeWaveVectorCalculation],
          .largeWaveVectorScope) ∧
      argument.stepRule? .deriveExperimentalScope =
        some ([.largeWaveVectorScope, .experimentalCalculation],
          .experimentalScope) ∧
      argument.stepRule? .deriveResponsePredictions =
        some ([.dispersion, .responseCalculation],
          .responsePredictions) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions], .completeResult) := by
  native_decide

theorem printed_projected_formula_steps_apply_exact_calculation_inputs :
    argument.stepRule? .retainProjectedDensityAlgebraFormula =
        some ([.unprojectedResult, .projectedConstruction],
          .projectedAlgebraFormula) ∧
      argument.stepRule? .retainProjectedEnergyRatioFormula =
        some ([.projectedConstructionResult, .projectedEnergy],
          .projectedEnergyRatioFormula) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveQualifiedGapCondition =
        some ([.variationalBound, .gapCalculation], .gapCondition) ∧
      argument.stepRule? .deriveMagnetoRotonDispersion =
        some ([.gapCondition, .numericalCalculation], .dispersion) ∧
      argument.stepRule? .deriveAccuracyAndCrystalInterpretation =
        some ([.dispersion, .accuracyCalculation],
          .accuracyInterpretation) ∧
      argument.stepRule? .deriveLargeWaveVectorScope =
        some ([.accuracyInterpretation, .largeWaveVectorCalculation],
          .largeWaveVectorScope) ∧
      argument.stepRule? .deriveExperimentalScope =
        some ([.largeWaveVectorScope, .experimentalCalculation],
          .experimentalScope) ∧
      argument.stepRule? .deriveResponsePredictions =
        some ([.dispersion, .responseCalculation],
          .responsePredictions) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions], .completeResult) := by
  native_decide

theorem variational_bound_retains_paper_derivation :
    argument.ClaimReliesOnJustification
      .variationalBound .paperDerivation := by
  decide

theorem gap_condition_retains_interpretive_qualification :
    argument.ClaimReliesOnJustification
      .gapCondition .interpretiveInference := by
  decide

theorem dispersion_retains_controlled_approximations :
    argument.ClaimReliesOnJustification
      .dispersion .controlledApproximation := by
  decide

theorem experimental_scope_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .experimentalScope .openObligation := by
  decide

end PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986
