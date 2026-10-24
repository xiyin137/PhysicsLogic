import PhysicsLogic.Logic.Route

/-!
# Mori 1965 Source Map

Auxiliary provenance and dependency order for the proposition-valued semantics
in `PhysicsLogic.Papers.Mori1965`. This graph records where each premise,
calculation contract, result, qualification, and open comparison occurs in the
original paper. It does not replace those physical propositions.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PhysicsLogic.Papers.Mori1965

open PhysicsLogic.Logic

inductive Atom where
  | projectionSetup
  | projectionGeometryCalculation
  | projectionGeometryResult
  | orthogonalDynamicsCalculation
  | orthogonalDynamicsResult
  | exactEquationCalculation
  | projectionResult
  | correlationSetup
  | correlationCalculation
  | correlationResult
  | exactMemoryFormulaPackage
  | plateauSetup
  | ordinaryCorrelationCalculation
  | ordinaryCorrelationResult
  | projectedPlateauCalculation
  | plateauResult
  | localSetup
  | localCalculation
  | localResult
  | scalarProductSetup
  | scalarProductCalculation
  | scalarProductResult
  | pathInterpretation
  | canonicalScalarProductResult
  | timeReversalSetup
  | timeReversalCalculation
  | timeReversalResult
  | goodVariableSetup
  | goodVariableCalculation
  | goodVariableResult
  | hydrodynamicSetup
  | hydrodynamicReduction
  | examplesSetup
  | examplesCalculation
  | examplesResult
  | thermalSetup
  | densityHistoryCalculation
  | densityHistoryResult
  | conjugateFluxCalculation
  | conjugateFluxResult
  | afterEffectCalculation
  | afterEffectResult
  | causalityCalculation
  | thermalResult
  | agedSetup
  | agedCalculation
  | agedResult
  | regressionSetup
  | regressionCalculation
  | regressionResult
  | nonequilibriumSetup
  | nonequilibriumCalculation
  | nonequilibriumResult
  | responseComparisonSetup
  | responseDifferenceCalculation
  | responseDifferenceResult
  | normalLimitSetup
  | normalLimitCalculation
  | responseComparisonResult
  | transportSetup
  | fluxExpressionCalculation
  | fluxExpressionResult
  | coefficientLimitCalculation
  | coefficientLimitResult
  | transportIdentificationCalculation
  | transportIdentificationResult
  | diluteGasCalculation
  | transportResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | projectionSetup
  | projectionGeometryCalculation
  | projectionGeometryResult
  | orthogonalDynamicsCalculation
  | orthogonalDynamicsResult
  | exactEquationCalculation
  | projectionResult
  | correlationSetup
  | correlationCalculation
  | correlationResult
  | exactMemoryFormula
  | plateauSetup
  | ordinaryCorrelationCalculation
  | ordinaryCorrelationResult
  | projectedPlateauCalculation
  | plateauResult
  | localSetup
  | localCalculation
  | localResult
  | scalarProductSetup
  | scalarProductCalculation
  | scalarProductResult
  | pathInterpretation
  | canonicalScalarProductResult
  | timeReversalSetup
  | timeReversalCalculation
  | timeReversalResult
  | goodVariableSetup
  | goodVariableCalculation
  | goodVariableResult
  | hydrodynamicSetup
  | hydrodynamicReduction
  | examplesSetup
  | examplesCalculation
  | examplesResult
  | thermalSetup
  | densityHistoryCalculation
  | densityHistoryResult
  | conjugateFluxCalculation
  | conjugateFluxResult
  | afterEffectCalculation
  | afterEffectResult
  | causalityCalculation
  | thermalResult
  | agedSetup
  | agedCalculation
  | agedResult
  | regressionSetup
  | regressionCalculation
  | regressionResult
  | nonequilibriumSetup
  | nonequilibriumCalculation
  | nonequilibriumResult
  | responseComparisonSetup
  | responseDifferenceCalculation
  | responseDifferenceResult
  | normalLimitSetup
  | normalLimitCalculation
  | responseComparisonResult
  | transportSetup
  | fluxExpressionCalculation
  | fluxExpressionResult
  | coefficientLimitCalculation
  | coefficientLimitResult
  | transportIdentificationCalculation
  | transportIdentificationResult
  | diluteGasCalculation
  | transportResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateProjectionSetup
  | supplyProjectionGeometryCalculation
  | deriveProjectionGeometryResult
  | supplyOrthogonalDynamicsCalculation
  | deriveOrthogonalDynamicsResult
  | supplyExactEquationCalculation
  | deriveProjectionResult
  | stateCorrelationSetup
  | supplyCorrelationCalculation
  | deriveCorrelationResult
  | retainExactMemoryFormulaPackage
  | statePlateauSetup
  | supplyOrdinaryCorrelationCalculation
  | deriveOrdinaryCorrelationResult
  | supplyProjectedPlateauCalculation
  | derivePlateauResult
  | stateLocalSetup
  | supplyLocalCalculation
  | deriveLocalResult
  | stateScalarProductSetup
  | supplyScalarProductCalculation
  | deriveScalarProductResult
  | supplyPathInterpretation
  | deriveCanonicalScalarProductResult
  | stateTimeReversalSetup
  | supplyTimeReversalCalculation
  | deriveTimeReversalResult
  | stateGoodVariableSetup
  | supplyGoodVariableCalculation
  | deriveGoodVariableResult
  | stateHydrodynamicSetup
  | deriveHydrodynamicReduction
  | stateExamplesSetup
  | supplyExamplesCalculation
  | deriveExamplesResult
  | stateThermalSetup
  | supplyDensityHistoryCalculation
  | deriveDensityHistoryResult
  | supplyConjugateFluxCalculation
  | deriveConjugateFluxResult
  | supplyAfterEffectCalculation
  | deriveAfterEffectResult
  | supplyCausalityCalculation
  | deriveThermalResult
  | stateAgedSetup
  | supplyAgedCalculation
  | deriveAgedResult
  | stateRegressionSetup
  | supplyRegressionCalculation
  | deriveRegressionResult
  | stateNonequilibriumSetup
  | supplyNonequilibriumCalculation
  | deriveNonequilibriumResult
  | stateResponseComparisonSetup
  | supplyResponseDifferenceCalculation
  | deriveResponseDifferenceResult
  | stateNormalLimitSetup
  | supplyNormalLimitCalculation
  | deriveResponseComparisonResult
  | stateTransportSetup
  | supplyFluxExpressionCalculation
  | deriveFluxExpressionResult
  | supplyCoefficientLimitCalculation
  | deriveCoefficientLimitResult
  | supplyTransportIdentificationCalculation
  | deriveTransportIdentificationResult
  | supplyDiluteGasCalculation
  | deriveTransportResult
  | stateScopeSetup
  | supplyScopeAssessment
  | deriveScopeResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | projectionReduction
  | forceCorrelation
  | plateauResolution
  | shortMemoryApproximation
  | canonicalScalarProduct
  | timeReversalConsequences
  | goodCollectiveVariables
  | hydrodynamicSlowModes
  | collectiveExamples
  | thermalAfterEffect
  | agedFluctuationLaw
  | regressionTransport
  | nonequilibriumTransport
  | mechanicalResponseComparison
  | transportCoefficientChain
  | scopeQualification
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | orthogonalProjectionIdentity
  | fluctuationDissipationRelation
  | complementPropagatorPlateauResolution
  | separatedTimeScaleApproximation
  | canonicalMostProbablePath
  | parityFieldReversalReciprocity
  | deterministicCollectiveVariableCriterion
  | conservedSlowModeReduction
  | spinOscillatorFluidApplications
  | projectedThermalAfterEffect
  | exactAgedFluctuationEquation
  | regressionPostulateTransportLimit
  | localEquilibriumContraction
  | projectedVersusMechanicalResponse
  | orderedLimitTransportCoefficients
  | exactApproximateAndOpenScope
  | completePaperSynthesis
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "H. Mori, Transport, Collective Motion, and Brownian Motion, Progress of Theoretical Physics 33 (1965) 423-455"
    locator := "journal pp. " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (pages description : String)
    (relation : SourceRelation := .directStatement) : Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [originalPaper pages description relation] }

def claims : List (Claim ClaimId Atom) :=
  [paperClaim .projectionSetup .projectionSetup .setupPremise "427-429"
      "closed-system, invariant-subtracted variable, Hilbert-space, scalar-product, and projection setup, including the two-sided covariance inverse required by (2.13) and (2.17)",
   paperClaim .projectionGeometryCalculation .projectionGeometryCalculation
      .intermediate "427-429" "projection-geometry calculation contract"
      .reconstructedStep,
   paperClaim .projectionGeometryResult .projectionGeometryResult .intermediate
      "427-429" "linear projection and orthogonal-force result",
   paperClaim .orthogonalDynamicsCalculation .orthogonalDynamicsCalculation
      .intermediate "429-430" "complement-propagator calculation contract"
      .reconstructedStep,
   paperClaim .orthogonalDynamicsResult .orthogonalDynamicsResult .intermediate
      "429-430" "orthogonal force evolves inside the complementary subspace",
   paperClaim .exactEquationCalculation .exactEquationCalculation .intermediate
      "429-431"
      "exact projected-equation calculation contract retaining equations (3.3), (3.10), and (3.11)"
      .reconstructedStep,
   paperClaim .projectionResult .projectionResult .mainConclusion "431"
      "exact generalized Langevin equation with componentwise derivative, causal memory convolution, and orthogonal residual force",

   paperClaim .correlationSetup .correlationSetup .setupPremise "430-431"
      "certified complementary dynamics in the force-correlation regime",
   paperClaim .correlationCalculation .correlationCalculation .intermediate
      "431"
      "force-memory correlation calculation contract retaining equations (3.8) and (3.12)"
      .reconstructedStep,
   paperClaim .correlationResult .correlationResult .mainConclusion "431"
      "orthogonal-force correlation equals the damping matrix componentwise",
   paperClaim .exactMemoryFormula .exactMemoryFormulaPackage .intermediate
      "430-431"
      "retain equations (3.3), (3.8), and (3.10)-(3.12) as a separate exact-memory formula package"
      .normalizedStatement,

   paperClaim .plateauSetup .plateauSetup .setupPremise "431-432"
      "compare ordinary and complement-propagated force correlations",
   paperClaim .ordinaryCorrelationCalculation .ordinaryCorrelationCalculation
      .intermediate "431-432" "ordinary-force correlation calculation contract"
      .reconstructedStep,
   paperClaim .ordinaryCorrelationResult .ordinaryCorrelationResult
      .intermediate "431-432" "ordinary-force correlation carries the slow cancellation tail",
   paperClaim .projectedPlateauCalculation .projectedPlateauCalculation
      .intermediate "431-433" "projected-kernel plateau calculation contract"
      .reconstructedStep,
   paperClaim .plateauResult .plateauResult .mainConclusion "432-433"
      "complement evolution excludes the secular tail and avoids the ambiguous plateau prescription",

   paperClaim .localSetup .localSetup .setupPremise "431-433"
      "finite kernel decay and slow-relaxation time-scale separation",
   paperClaim .localCalculation .localCalculation .intermediate "431-433"
      "constant-Laplace or delta-memory calculation contract"
      .reconstructedStep,
   paperClaim .localResult .localResult .mainConclusion "431-433"
      "qualified local Langevin approximation",

   paperClaim .scalarProductSetup .scalarProductSetup .setupPremise "433-434"
      "canonical and constrained-equilibrium ensemble setup",
   paperClaim .scalarProductCalculation .scalarProductCalculation .intermediate
      "433-434" "linearized constrained-ensemble calculation contract"
      .reconstructedStep,
   paperClaim .scalarProductResult .scalarProductResult .intermediate "433-434"
      "zero mean orthogonal force selects the canonical scalar product",
   paperClaim .pathInterpretation .pathInterpretation .intermediate "434, 437"
      "most-probable-path interpretation with proposed but unproved typicality"
      .normalizedStatement,
   paperClaim .canonicalScalarProductResult .canonicalScalarProductResult
      .mainConclusion "433-437" "canonical scalar product and scoped most-probable linear path",

   paperClaim .timeReversalSetup .timeReversalSetup .setupPremise "434-435"
      "definite parities and microscopic field-reversal symmetry",
   paperClaim .timeReversalCalculation .timeReversalCalculation .intermediate
      "434-437" "projection, correlation, reciprocity, and dispersion calculation contract"
      .reconstructedStep,
   paperClaim .timeReversalResult .timeReversalResult .mainConclusion "434-437"
      "field-reversed reciprocity, dispersion relations, wave-vector orthogonality, and zero-field parity structure",

   paperClaim .goodVariableSetup .goodVariableSetup .setupPremise "437-438"
      "nonzero small-wave-vector conserved variables and separated relaxation scales",
   paperClaim .goodVariableCalculation .goodVariableCalculation .intermediate
      "437-438" "semigroup/time-scale and variable-classification calculation contract"
      .reconstructedStep,
   paperClaim .goodVariableResult .goodVariableResult .mainConclusion "437-438, 441"
      "good collective-variable criterion, three source classes, and bad-set diagnostics",
   paperClaim .hydrodynamicSetup .hydrodynamicSetup .setupPremise "438, 448-451"
      "certified good conserved long-wavelength variables",
   paperClaim .hydrodynamicReduction .hydrodynamicReduction .mainConclusion
      "438, 448-451" "retained conserved slow mode in the qualified local hydrodynamic equation",
   paperClaim .examplesSetup .examplesSetup .setupPremise "438-441"
      "good-variable and reversal results for the selected applications",
   paperClaim .examplesCalculation .examplesCalculation .intermediate "438-441"
      "spin-wave, oscillator, and fluid application calculations"
      .reconstructedStep,
   paperClaim .examplesResult .examplesResult .mainConclusion "438-441"
      "source-scoped applications and failures of incomplete variable sets",

   paperClaim .thermalSetup .thermalSetup .setupPremise "441-443"
      "local-equilibrium state parameters built from conserved variables",
   paperClaim .densityHistoryCalculation .densityHistoryCalculation .intermediate
      "442-443" "projected nonequilibrium-density calculation contract"
      .reconstructedStep,
   paperClaim .densityHistoryResult .densityHistoryResult .intermediate "442-443"
      "exact complementary density history retaining initial-deviation memory",
   paperClaim .conjugateFluxCalculation .conjugateFluxCalculation .intermediate
      "443-445" "projected conjugate-flux calculation contract"
      .reconstructedStep,
   paperClaim .conjugateFluxResult .conjugateFluxResult .intermediate "443-445"
      "thermodynamic forces pair with flux components orthogonal to the relevant variables",
   paperClaim .afterEffectCalculation .afterEffectCalculation .intermediate
      "444-445" "exact generalized flux-force and fluctuation calculation contract"
      .reconstructedStep,
   paperClaim .afterEffectResult .afterEffectResult .intermediate "444-445"
      "exact memory equation, retained initial term, thermal after-effect kernel, and coefficient transform",
   paperClaim .causalityCalculation .causalityCalculation .intermediate "444-445"
      "past-support calculation for the convolution kernel"
      .reconstructedStep,
   paperClaim .thermalResult .thermalResult .mainConclusion "441-445"
      "nonvacuous retarded thermal after-effect relation with projected flux",

   paperClaim .agedSetup .agedSetup .setupPremise "445-446"
      "finite thermal-kernel correlation time and aged-system limit",
   paperClaim .agedCalculation .agedCalculation .intermediate "445-446"
      "aged-fluctuation equation calculation contract" .reconstructedStep,
   paperClaim .agedResult .agedResult .mainConclusion "445-446"
      "exact aged flux equation with the fluctuation term retained",
   paperClaim .regressionSetup .regressionSetup .setupPremise "446"
      "Onsager regression postulate, fluctuation neglect, and low-frequency approximation",
   paperClaim .regressionCalculation .regressionCalculation .intermediate "446"
      "regression-route transport calculation contract" .reconstructedStep,
   paperClaim .regressionResult .regressionResult .mainConclusion "446"
      "phenomenological transport law through the postulated regression route",
   paperClaim .nonequilibriumSetup .nonequilibriumSetup .setupPremise "446"
      "local-equilibrium initial condition, relevant contraction, and typicality assumption",
   paperClaim .nonequilibriumCalculation .nonequilibriumCalculation .intermediate
      "446" "nonequilibrium average-law calculation contract" .reconstructedStep,
   paperClaim .nonequilibriumResult .nonequilibriumResult .mainConclusion "446"
      "average final-stage transport law through the contraction route",

   paperClaim .responseComparisonSetup .responseComparisonSetup .setupPremise
      "446-447" "certified thermal after-effect relation",
   paperClaim .responseDifferenceCalculation .responseDifferenceCalculation
      .intermediate "446-447" "projected/full-propagator comparison calculation contract"
      .reconstructedStep,
   paperClaim .responseDifferenceResult .responseDifferenceResult .intermediate
      "446-447" "thermal and mechanical responses differ in flux and propagation",
   paperClaim .normalLimitSetup .normalLimitSetup .setupPremise "447"
      "normal-system assumptions and ordered thermodynamic then long-wavelength limit",
   paperClaim .normalLimitCalculation .normalLimitCalculation .intermediate
      "447" "ordered thermodynamic then long-wavelength limit calculation contract"
      .reconstructedStep,
   paperClaim .responseComparisonResult .responseComparisonResult
      .mainConclusion "447" "conditional normal-system limit agreement with named exceptions and no finite-wave-vector identity",

   paperClaim .transportSetup .transportSetup .setupPremise "447-449"
      "isotropic short-range fluid, zero external field, and conserved slow variables",
   paperClaim .fluxExpressionCalculation .fluxExpressionCalculation .intermediate
      "447-449" "explicit projected-flux calculation contract" .reconstructedStep,
   paperClaim .fluxExpressionResult .fluxExpressionResult .intermediate "449"
      "explicit conjugate fluxes",
   paperClaim .coefficientLimitCalculation .coefficientLimitCalculation
      .intermediate "449" "ordered epsilon, wave-vector, and volume limit calculation contract"
      .reconstructedStep,
   paperClaim .coefficientLimitResult .coefficientLimitResult .intermediate
      "449" "transport coefficient from the ordered correlation limit",
   paperClaim .transportIdentificationCalculation
      .transportIdentificationCalculation .intermediate "449-450"
      "conductivity, diffusion, viscosity, and hydrodynamic identification contract"
      .reconstructedStep,
   paperClaim .transportIdentificationResult .transportIdentificationResult
      .intermediate "449-450" "identified linear transport coefficients with nonlinear and shear qualifications",
   paperClaim .diluteGasCalculation .diluteGasCalculation .intermediate
      "450-451" "molecular and dilute-gas reduction calculation contract"
      .reconstructedStep,
   paperClaim .transportResult .transportResult .mainConclusion "449-452"
      "projected-flux coefficient chain, collision-invariant orthogonality, and Boltzmann/Enskog-Chapman limit",

   paperClaim .scopeSetup .scopeSetup .setupPremise "451-453"
      "all exact, approximate, transport, and comparison outputs",
   paperClaim .scopeAssessment .scopeAssessment .intermediate "451-453"
      "scope and Mori-Zwanzig comparison assessment" .reconstructedStep,
   paperClaim .scopeResult .scopeResult .mainConclusion "451-453"
      "exact/approximate distinction and unresolved relation to Zwanzig's exact master equation",
   paperClaim .completeResult .completeResult .mainConclusion "423-455"
      "complete projection, memory, collective, response, and transport logic"]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [{ id := .stateProjectionSetup, premises := [], conclusion := .projectionSetup,
     inference := .introduce, justification := .physicalPrinciple },
   { id := .supplyProjectionGeometryCalculation, premises := [],
     conclusion := .projectionGeometryCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveProjectionGeometryResult,
     premises := [.projectionSetup, .projectionGeometryCalculation],
     conclusion := .projectionGeometryResult, inference := .computation,
     justification := .paperDerivation },
   { id := .supplyOrthogonalDynamicsCalculation, premises := [],
     conclusion := .orthogonalDynamicsCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveOrthogonalDynamicsResult,
     premises := [.projectionSetup, .projectionGeometryResult,
       .orthogonalDynamicsCalculation], conclusion := .orthogonalDynamicsResult,
     inference := .computation, justification := .paperDerivation },
   { id := .supplyExactEquationCalculation, premises := [],
     conclusion := .exactEquationCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveProjectionResult,
     premises := [.projectionSetup, .projectionGeometryResult,
       .orthogonalDynamicsResult, .exactEquationCalculation],
     conclusion := .projectionResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateCorrelationSetup, premises := [.projectionResult],
     conclusion := .correlationSetup, inference := .introduce,
     justification := .logicalRule },
   { id := .supplyCorrelationCalculation, premises := [],
     conclusion := .correlationCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveCorrelationResult,
     premises := [.correlationSetup, .correlationCalculation],
     conclusion := .correlationResult, inference := .logicalComposition,
     justification := .paperDerivation },
   { id := .retainExactMemoryFormulaPackage,
     premises := [.correlationResult],
     conclusion := .exactMemoryFormula, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .statePlateauSetup, premises := [.correlationResult],
     conclusion := .plateauSetup, inference := .introduce,
     justification := .logicalRule },
   { id := .supplyOrdinaryCorrelationCalculation, premises := [],
     conclusion := .ordinaryCorrelationCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveOrdinaryCorrelationResult,
     premises := [.plateauSetup, .ordinaryCorrelationCalculation],
     conclusion := .ordinaryCorrelationResult, inference := .computation,
     justification := .paperDerivation },
   { id := .supplyProjectedPlateauCalculation, premises := [],
     conclusion := .projectedPlateauCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .derivePlateauResult,
     premises := [.plateauSetup, .ordinaryCorrelationResult,
       .projectedPlateauCalculation],
     conclusion := .plateauResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateLocalSetup, premises := [.correlationResult],
     conclusion := .localSetup, inference := .introduce,
     justification := .controlledApproximation },
   { id := .supplyLocalCalculation, premises := [],
     conclusion := .localCalculation, inference := .approximation,
     justification := .controlledApproximation },
   { id := .deriveLocalResult,
     premises := [.localSetup, .localCalculation], conclusion := .localResult,
     inference := .logicalComposition,
     justification := .controlledApproximation },

   { id := .stateScalarProductSetup, premises := [.projectionResult],
     conclusion := .scalarProductSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyScalarProductCalculation, premises := [],
     conclusion := .scalarProductCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveScalarProductResult,
     premises := [.scalarProductSetup, .scalarProductCalculation],
     conclusion := .scalarProductResult, inference := .computation,
     justification := .paperDerivation },
   { id := .supplyPathInterpretation, premises := [],
     conclusion := .pathInterpretation, inference := .introduce,
     justification := .interpretiveInference },
   { id := .deriveCanonicalScalarProductResult,
     premises := [.scalarProductSetup, .scalarProductResult,
       .pathInterpretation],
     conclusion := .canonicalScalarProductResult,
     inference := .logicalComposition,
     justification := .interpretiveInference },

   { id := .stateTimeReversalSetup,
     premises := [.canonicalScalarProductResult, .correlationResult],
     conclusion := .timeReversalSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyTimeReversalCalculation, premises := [],
     conclusion := .timeReversalCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveTimeReversalResult,
     premises := [.timeReversalSetup, .timeReversalCalculation],
     conclusion := .timeReversalResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateGoodVariableSetup, premises := [.localResult],
     conclusion := .goodVariableSetup, inference := .introduce,
     justification := .controlledApproximation },
   { id := .supplyGoodVariableCalculation, premises := [],
     conclusion := .goodVariableCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveGoodVariableResult,
     premises := [.goodVariableSetup, .goodVariableCalculation],
     conclusion := .goodVariableResult, inference := .logicalComposition,
     justification := .controlledApproximation },
   { id := .stateHydrodynamicSetup, premises := [.goodVariableResult],
     conclusion := .hydrodynamicSetup, inference := .introduce,
     justification := .controlledApproximation },
   { id := .deriveHydrodynamicReduction, premises := [.hydrodynamicSetup],
     conclusion := .hydrodynamicReduction, inference := .reduction,
     justification := .controlledApproximation },
   { id := .stateExamplesSetup,
     premises := [.goodVariableResult, .timeReversalResult],
     conclusion := .examplesSetup, inference := .introduce,
     justification := .logicalRule },
   { id := .supplyExamplesCalculation, premises := [],
     conclusion := .examplesCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveExamplesResult,
     premises := [.examplesSetup, .examplesCalculation],
     conclusion := .examplesResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateThermalSetup,
     premises := [.canonicalScalarProductResult, .correlationResult],
     conclusion := .thermalSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyDensityHistoryCalculation, premises := [],
     conclusion := .densityHistoryCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveDensityHistoryResult,
     premises := [.thermalSetup, .densityHistoryCalculation],
     conclusion := .densityHistoryResult, inference := .computation,
     justification := .paperDerivation },
   { id := .supplyConjugateFluxCalculation, premises := [],
     conclusion := .conjugateFluxCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveConjugateFluxResult,
     premises := [.thermalSetup, .densityHistoryResult,
       .conjugateFluxCalculation], conclusion := .conjugateFluxResult,
     inference := .computation, justification := .paperDerivation },
   { id := .supplyAfterEffectCalculation, premises := [],
     conclusion := .afterEffectCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveAfterEffectResult,
     premises := [.thermalSetup, .densityHistoryResult, .conjugateFluxResult,
       .afterEffectCalculation], conclusion := .afterEffectResult,
     inference := .computation, justification := .paperDerivation },
   { id := .supplyCausalityCalculation, premises := [],
     conclusion := .causalityCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveThermalResult,
     premises := [.thermalSetup, .densityHistoryResult,
       .conjugateFluxResult, .afterEffectResult, .causalityCalculation],
     conclusion := .thermalResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateAgedSetup, premises := [.thermalResult],
     conclusion := .agedSetup, inference := .introduce,
     justification := .controlledApproximation },
   { id := .supplyAgedCalculation, premises := [],
     conclusion := .agedCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveAgedResult,
     premises := [.agedSetup, .agedCalculation], conclusion := .agedResult,
     inference := .logicalComposition, justification := .paperDerivation },
   { id := .stateRegressionSetup, premises := [.agedResult],
     conclusion := .regressionSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyRegressionCalculation, premises := [],
     conclusion := .regressionCalculation, inference := .approximation,
     justification := .controlledApproximation },
   { id := .deriveRegressionResult,
     premises := [.regressionSetup, .regressionCalculation],
     conclusion := .regressionResult, inference := .logicalComposition,
     justification := .controlledApproximation },
   { id := .stateNonequilibriumSetup,
     premises := [.thermalResult, .goodVariableResult],
     conclusion := .nonequilibriumSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyNonequilibriumCalculation, premises := [],
     conclusion := .nonequilibriumCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveNonequilibriumResult,
     premises := [.nonequilibriumSetup, .nonequilibriumCalculation],
     conclusion := .nonequilibriumResult, inference := .logicalComposition,
     justification := .interpretiveInference },

   { id := .stateResponseComparisonSetup, premises := [.thermalResult],
     conclusion := .responseComparisonSetup, inference := .introduce,
     justification := .logicalRule },
   { id := .supplyResponseDifferenceCalculation, premises := [],
     conclusion := .responseDifferenceCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveResponseDifferenceResult,
     premises := [.responseComparisonSetup, .responseDifferenceCalculation],
     conclusion := .responseDifferenceResult, inference := .computation,
     justification := .paperDerivation },
   { id := .stateNormalLimitSetup, premises := [],
     conclusion := .normalLimitSetup, inference := .introduce,
     justification := .controlledApproximation },
   { id := .supplyNormalLimitCalculation, premises := [],
     conclusion := .normalLimitCalculation, inference := .approximation,
     justification := .controlledApproximation },
   { id := .deriveResponseComparisonResult,
     premises := [.responseComparisonSetup, .responseDifferenceResult,
       .normalLimitSetup, .normalLimitCalculation],
     conclusion := .responseComparisonResult,
     inference := .logicalComposition,
     justification := .controlledApproximation },

   { id := .stateTransportSetup,
     premises := [.thermalResult, .goodVariableResult],
     conclusion := .transportSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyFluxExpressionCalculation, premises := [],
     conclusion := .fluxExpressionCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveFluxExpressionResult,
     premises := [.transportSetup, .fluxExpressionCalculation],
     conclusion := .fluxExpressionResult, inference := .computation,
     justification := .paperDerivation },
   { id := .supplyCoefficientLimitCalculation, premises := [],
     conclusion := .coefficientLimitCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveCoefficientLimitResult,
     premises := [.transportSetup, .fluxExpressionResult,
       .coefficientLimitCalculation], conclusion := .coefficientLimitResult,
     inference := .computation, justification := .paperDerivation },
   { id := .supplyTransportIdentificationCalculation, premises := [],
     conclusion := .transportIdentificationCalculation,
     inference := .computation, justification := .paperDerivation },
   { id := .deriveTransportIdentificationResult,
     premises := [.coefficientLimitResult,
       .transportIdentificationCalculation],
     conclusion := .transportIdentificationResult, inference := .computation,
     justification := .paperDerivation },
   { id := .supplyDiluteGasCalculation, premises := [],
     conclusion := .diluteGasCalculation, inference := .reduction,
     justification := .paperDerivation },
   { id := .deriveTransportResult,
     premises := [.transportSetup, .fluxExpressionResult,
       .coefficientLimitResult, .transportIdentificationResult,
       .diluteGasCalculation],
     conclusion := .transportResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateScopeSetup,
     premises := [.projectionResult, .canonicalScalarProductResult,
       .correlationResult, .plateauResult, .localResult, .timeReversalResult,
       .goodVariableResult, .hydrodynamicReduction, .examplesResult,
       .thermalResult, .agedResult, .regressionResult, .nonequilibriumResult,
       .responseComparisonResult, .transportResult],
     conclusion := .scopeSetup, inference := .introduce,
     justification := .logicalRule },
   { id := .supplyScopeAssessment, premises := [],
     conclusion := .scopeAssessment, inference := .introduce,
     justification := .openObligation },
   { id := .deriveScopeResult,
     premises := [.scopeSetup, .scopeAssessment], conclusion := .scopeResult,
     inference := .logicalComposition, justification := .openObligation },
   { id := .assembleCompleteResult,
     premises := [.projectionResult, .canonicalScalarProductResult,
       .correlationResult, .plateauResult, .localResult, .timeReversalResult,
       .goodVariableResult, .hydrodynamicReduction, .examplesResult,
       .thermalResult, .agedResult, .regressionResult, .nonequilibriumResult,
       .responseComparisonResult, .transportResult, .scopeResult],
     conclusion := .completeResult, inference := .logicalComposition,
     justification := .logicalRule }]

def stepSources : StepId -> List SourceRef
  | .stateProjectionSetup | .supplyProjectionGeometryCalculation
  | .deriveProjectionGeometryResult =>
      [originalPaper "427-429" "projection geometry, equations (2.7)-(2.20)"]
  | .supplyOrthogonalDynamicsCalculation | .deriveOrthogonalDynamicsResult
  | .supplyExactEquationCalculation | .deriveProjectionResult =>
      [originalPaper "429-431" "complement evolution and equations (3.1)-(3.11)"]
  | .stateCorrelationSetup | .supplyCorrelationCalculation
  | .deriveCorrelationResult =>
      [originalPaper "431" "equation (3.12)"]
  | .retainExactMemoryFormulaPackage =>
      [originalPaper "430-431"
        "retain equations (3.3), (3.8), and (3.10)-(3.12)"]
  | .statePlateauSetup | .supplyOrdinaryCorrelationCalculation
  | .deriveOrdinaryCorrelationResult | .supplyProjectedPlateauCalculation
  | .derivePlateauResult =>
      [originalPaper "431-433" "equations (3.13)-(3.20) and plateau discussion"]
  | .stateLocalSetup | .supplyLocalCalculation | .deriveLocalResult =>
      [originalPaper "431-433" "finite-memory and slow-relaxation approximation"]
  | .stateScalarProductSetup | .supplyScalarProductCalculation
  | .deriveScalarProductResult | .supplyPathInterpretation
  | .deriveCanonicalScalarProductResult =>
      [originalPaper "433-437" "canonical scalar product and most-probable path"]
  | .stateTimeReversalSetup | .supplyTimeReversalCalculation
  | .deriveTimeReversalResult =>
      [originalPaper "434-437" "time reversal, reciprocity, and dispersion"]
  | .stateGoodVariableSetup | .supplyGoodVariableCalculation
  | .deriveGoodVariableResult | .stateHydrodynamicSetup
  | .deriveHydrodynamicReduction =>
      [originalPaper "437-438; 448-451" "good collective variables and hydrodynamic retention"]
  | .stateExamplesSetup | .supplyExamplesCalculation | .deriveExamplesResult =>
      [originalPaper "438-441" "spin, oscillator, sound, and plasma examples"]
  | .stateThermalSetup | .supplyDensityHistoryCalculation
  | .deriveDensityHistoryResult | .supplyConjugateFluxCalculation
  | .deriveConjugateFluxResult | .supplyAfterEffectCalculation
  | .deriveAfterEffectResult | .supplyCausalityCalculation
  | .deriveThermalResult =>
      [originalPaper "441-445" "local equilibrium and exact thermal after-effect equation"]
  | .stateAgedSetup | .supplyAgedCalculation | .deriveAgedResult =>
      [originalPaper "445-446" "exact aged-system fluctuation equation"]
  | .stateRegressionSetup | .supplyRegressionCalculation
  | .deriveRegressionResult =>
      [originalPaper "446" "Onsager-regression route to the transport law"]
  | .stateNonequilibriumSetup | .supplyNonequilibriumCalculation
  | .deriveNonequilibriumResult =>
      [originalPaper "446" "local-equilibrium contraction route to average transport"]
  | .stateResponseComparisonSetup | .supplyResponseDifferenceCalculation
  | .deriveResponseDifferenceResult | .stateNormalLimitSetup
  | .supplyNormalLimitCalculation
  | .deriveResponseComparisonResult =>
      [originalPaper "446-447" "thermal versus mechanical response and ordered limit"]
  | .stateTransportSetup | .supplyFluxExpressionCalculation
  | .deriveFluxExpressionResult | .supplyCoefficientLimitCalculation
  | .deriveCoefficientLimitResult | .supplyTransportIdentificationCalculation
  | .deriveTransportIdentificationResult | .supplyDiluteGasCalculation
  | .deriveTransportResult =>
      [originalPaper "447-451" "projected fluxes and transport coefficients"]
  | .stateScopeSetup | .supplyScopeAssessment | .deriveScopeResult =>
      [originalPaper "451-453" "summary, qualifications, and open Zwanzig comparison"]
  | .assembleCompleteResult =>
      [originalPaper "423-455" "complete paper synthesis"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Transport, Collective Motion, and Brownian Motion (1965)"
    sources := [originalPaper "423-455" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def projectionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .projectionReduction, kind := .orthogonalProjectionIdentity,
    dependsOn := [],
    steps := [.stateProjectionSetup, .supplyProjectionGeometryCalculation,
      .deriveProjectionGeometryResult, .supplyOrthogonalDynamicsCalculation,
      .deriveOrthogonalDynamicsResult, .supplyExactEquationCalculation,
      .deriveProjectionResult], outputs := [.projectionResult] }

def correlationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .forceCorrelation, kind := .fluctuationDissipationRelation,
    dependsOn := [.projectionReduction],
    steps := [.stateCorrelationSetup, .supplyCorrelationCalculation,
      .deriveCorrelationResult, .retainExactMemoryFormulaPackage],
    outputs := [.exactMemoryFormula, .correlationResult] }

def plateauRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .plateauResolution,
    kind := .complementPropagatorPlateauResolution,
    dependsOn := [.forceCorrelation],
    steps := [.statePlateauSetup, .supplyOrdinaryCorrelationCalculation,
      .deriveOrdinaryCorrelationResult, .supplyProjectedPlateauCalculation,
      .derivePlateauResult], outputs := [.plateauResult] }

def localRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .shortMemoryApproximation,
    kind := .separatedTimeScaleApproximation,
    dependsOn := [.forceCorrelation],
    steps := [.stateLocalSetup, .supplyLocalCalculation, .deriveLocalResult],
    outputs := [.localResult] }

def scalarProductRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalScalarProduct, kind := .canonicalMostProbablePath,
    dependsOn := [.projectionReduction],
    steps := [.stateScalarProductSetup, .supplyScalarProductCalculation,
      .deriveScalarProductResult, .supplyPathInterpretation,
      .deriveCanonicalScalarProductResult],
    outputs := [.canonicalScalarProductResult] }

def timeReversalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .timeReversalConsequences, kind := .parityFieldReversalReciprocity,
    dependsOn := [.canonicalScalarProduct, .forceCorrelation],
    steps := [.stateTimeReversalSetup, .supplyTimeReversalCalculation,
      .deriveTimeReversalResult], outputs := [.timeReversalResult] }

def goodVariableRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .goodCollectiveVariables,
    kind := .deterministicCollectiveVariableCriterion,
    dependsOn := [.shortMemoryApproximation],
    steps := [.stateGoodVariableSetup, .supplyGoodVariableCalculation,
      .deriveGoodVariableResult], outputs := [.goodVariableResult] }

def hydrodynamicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hydrodynamicSlowModes, kind := .conservedSlowModeReduction,
    dependsOn := [.goodCollectiveVariables],
    steps := [.stateHydrodynamicSetup, .deriveHydrodynamicReduction],
    outputs := [.hydrodynamicReduction] }

def examplesRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .collectiveExamples, kind := .spinOscillatorFluidApplications,
    dependsOn := [.goodCollectiveVariables, .timeReversalConsequences],
    steps := [.stateExamplesSetup, .supplyExamplesCalculation,
      .deriveExamplesResult], outputs := [.examplesResult] }

def thermalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermalAfterEffect, kind := .projectedThermalAfterEffect,
    dependsOn := [.canonicalScalarProduct, .forceCorrelation],
    steps := [.stateThermalSetup, .supplyDensityHistoryCalculation,
      .deriveDensityHistoryResult, .supplyConjugateFluxCalculation,
      .deriveConjugateFluxResult, .supplyAfterEffectCalculation,
      .deriveAfterEffectResult, .supplyCausalityCalculation,
      .deriveThermalResult], outputs := [.thermalResult] }

def agedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .agedFluctuationLaw, kind := .exactAgedFluctuationEquation,
    dependsOn := [.thermalAfterEffect],
    steps := [.stateAgedSetup, .supplyAgedCalculation, .deriveAgedResult],
    outputs := [.agedResult] }

def regressionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regressionTransport, kind := .regressionPostulateTransportLimit,
    dependsOn := [.agedFluctuationLaw],
    steps := [.stateRegressionSetup, .supplyRegressionCalculation,
      .deriveRegressionResult], outputs := [.regressionResult] }

def nonequilibriumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonequilibriumTransport, kind := .localEquilibriumContraction,
    dependsOn := [.thermalAfterEffect, .goodCollectiveVariables],
    steps := [.stateNonequilibriumSetup,
      .supplyNonequilibriumCalculation, .deriveNonequilibriumResult],
    outputs := [.nonequilibriumResult] }

def responseComparisonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .mechanicalResponseComparison,
    kind := .projectedVersusMechanicalResponse,
    dependsOn := [.thermalAfterEffect],
    steps := [.stateResponseComparisonSetup,
      .supplyResponseDifferenceCalculation, .deriveResponseDifferenceResult,
      .stateNormalLimitSetup, .supplyNormalLimitCalculation,
      .deriveResponseComparisonResult],
    outputs := [.responseComparisonResult] }

def transportRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transportCoefficientChain,
    kind := .orderedLimitTransportCoefficients,
    dependsOn := [.thermalAfterEffect, .goodCollectiveVariables],
    steps := [.stateTransportSetup, .supplyFluxExpressionCalculation,
      .deriveFluxExpressionResult, .supplyCoefficientLimitCalculation,
      .deriveCoefficientLimitResult,
      .supplyTransportIdentificationCalculation,
      .deriveTransportIdentificationResult, .supplyDiluteGasCalculation,
      .deriveTransportResult], outputs := [.transportResult] }

def substantiveRouteIds : List RouteId :=
  [.projectionReduction, .canonicalScalarProduct, .forceCorrelation,
    .plateauResolution, .shortMemoryApproximation, .timeReversalConsequences,
    .goodCollectiveVariables, .hydrodynamicSlowModes, .collectiveExamples,
    .thermalAfterEffect, .agedFluctuationLaw, .regressionTransport,
    .nonequilibriumTransport, .mechanicalResponseComparison,
    .transportCoefficientChain]

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeQualification, kind := .exactApproximateAndOpenScope,
    dependsOn := substantiveRouteIds,
    steps := [.stateScopeSetup, .supplyScopeAssessment, .deriveScopeResult],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperSynthesis,
    dependsOn := substantiveRouteIds ++ [.scopeQualification],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [projectionRoute, correlationRoute, plateauRoute, localRoute,
    scalarProductRoute, timeReversalRoute, goodVariableRoute,
    hydrodynamicRoute, examplesRoute, thermalRoute, agedRoute,
    regressionRoute, nonequilibriumRoute, responseComparisonRoute,
    transportRoute, scopeRoute, completeRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by native_decide
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by native_decide

theorem force_correlation_route_exposes_core_exact_memory_formula_package :
    correlationRoute.steps =
        [.stateCorrelationSetup, .supplyCorrelationCalculation,
          .deriveCorrelationResult, .retainExactMemoryFormulaPackage] /\
      correlationRoute.outputs =
        [.exactMemoryFormula, .correlationResult] /\
      argument.stepRule? .retainExactMemoryFormulaPackage =
        some ([.correlationResult], .exactMemoryFormula) := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    projectionRoute.dependsOn = [] ∧
      correlationRoute.dependsOn = [.projectionReduction] ∧
        plateauRoute.dependsOn = [.forceCorrelation] ∧
          localRoute.dependsOn = [.forceCorrelation] ∧
            scalarProductRoute.dependsOn = [.projectionReduction] ∧
              timeReversalRoute.dependsOn =
                [.canonicalScalarProduct, .forceCorrelation] ∧
                goodVariableRoute.dependsOn = [.shortMemoryApproximation] ∧
                  hydrodynamicRoute.dependsOn = [.goodCollectiveVariables] ∧
                    examplesRoute.dependsOn =
                      [.goodCollectiveVariables,
                        .timeReversalConsequences] ∧
                      thermalRoute.dependsOn =
                        [.canonicalScalarProduct, .forceCorrelation] ∧
                        agedRoute.dependsOn = [.thermalAfterEffect] ∧
                          regressionRoute.dependsOn =
                            [.agedFluctuationLaw] ∧
                            nonequilibriumRoute.dependsOn =
                              [.thermalAfterEffect,
                                .goodCollectiveVariables] ∧
                              responseComparisonRoute.dependsOn =
                                [.thermalAfterEffect] ∧
                                transportRoute.dependsOn =
                                  [.thermalAfterEffect,
                                    .goodCollectiveVariables] := by
  native_decide

def calculationContractSteps : List (StepId × ClaimId) :=
  [(.supplyProjectionGeometryCalculation, .projectionGeometryCalculation),
   (.supplyOrthogonalDynamicsCalculation, .orthogonalDynamicsCalculation),
   (.supplyExactEquationCalculation, .exactEquationCalculation),
   (.supplyCorrelationCalculation, .correlationCalculation),
   (.supplyOrdinaryCorrelationCalculation, .ordinaryCorrelationCalculation),
   (.supplyProjectedPlateauCalculation, .projectedPlateauCalculation),
   (.supplyLocalCalculation, .localCalculation),
   (.supplyScalarProductCalculation, .scalarProductCalculation),
   (.supplyPathInterpretation, .pathInterpretation),
   (.supplyTimeReversalCalculation, .timeReversalCalculation),
   (.supplyGoodVariableCalculation, .goodVariableCalculation),
   (.supplyExamplesCalculation, .examplesCalculation),
   (.supplyDensityHistoryCalculation, .densityHistoryCalculation),
   (.supplyConjugateFluxCalculation, .conjugateFluxCalculation),
   (.supplyAfterEffectCalculation, .afterEffectCalculation),
   (.supplyCausalityCalculation, .causalityCalculation),
   (.supplyAgedCalculation, .agedCalculation),
   (.supplyRegressionCalculation, .regressionCalculation),
   (.supplyNonequilibriumCalculation, .nonequilibriumCalculation),
   (.supplyResponseDifferenceCalculation, .responseDifferenceCalculation),
   (.supplyNormalLimitCalculation, .normalLimitCalculation),
   (.supplyFluxExpressionCalculation, .fluxExpressionCalculation),
   (.supplyCoefficientLimitCalculation, .coefficientLimitCalculation),
   (.supplyTransportIdentificationCalculation,
      .transportIdentificationCalculation),
   (.supplyDiluteGasCalculation, .diluteGasCalculation),
   (.supplyScopeAssessment, .scopeAssessment)]

def isIndependentCalculationContract : StepId × ClaimId -> Bool
  | (stepId, claimId) =>
      match argument.stepRule? stepId with
      | some ([], conclusion) => decide (conclusion = claimId)
      | _ => false

theorem calculation_contracts_are_independent_hypotheses :
    calculationContractSteps.all isIndependentCalculationContract = true := by
  native_decide

theorem normal_limit_setup_is_an_independent_hypothesis :
    argument.stepRule? .stateNormalLimitSetup =
      some ([], .normalLimitSetup) := by
  native_decide

theorem local_and_plateau_routes_are_siblings_after_force_correlation :
    localRoute.dependsOn = [.forceCorrelation] ∧
      plateauRoute.dependsOn = [.forceCorrelation] ∧
        .plateauResolution ∉ localRoute.dependsOn := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .correlationSetup .deriveProjectionResult ∧
      argument.ClaimReliesOnStep .plateauSetup .deriveCorrelationResult ∧
        argument.ClaimReliesOnStep .localSetup .deriveCorrelationResult ∧
          argument.ClaimReliesOnStep
            .scalarProductSetup .deriveProjectionResult ∧
            argument.ClaimReliesOnStep
              .timeReversalSetup .deriveCanonicalScalarProductResult ∧
              argument.ClaimReliesOnStep
                .timeReversalSetup .deriveCorrelationResult ∧
                argument.ClaimReliesOnStep
                  .goodVariableSetup .deriveLocalResult ∧
                  argument.ClaimReliesOnStep
                    .hydrodynamicSetup .deriveGoodVariableResult ∧
                    argument.ClaimReliesOnStep
                      .examplesSetup .deriveTimeReversalResult ∧
                      argument.ClaimReliesOnStep
                        .thermalSetup .deriveCanonicalScalarProductResult ∧
                        argument.ClaimReliesOnStep
                          .thermalSetup .deriveCorrelationResult ∧
                          argument.ClaimReliesOnStep
                            .agedSetup .deriveThermalResult ∧
                            argument.ClaimReliesOnStep
                              .regressionSetup .deriveAgedResult ∧
                              argument.ClaimReliesOnStep
                                .nonequilibriumSetup .deriveThermalResult ∧
                                argument.ClaimReliesOnStep
                                  .nonequilibriumSetup
                                    .deriveGoodVariableResult ∧
                                  argument.ClaimReliesOnStep
                                    .responseComparisonSetup
                                      .deriveThermalResult ∧
                                    argument.ClaimReliesOnStep
                                      .transportSetup .deriveThermalResult ∧
                                      argument.ClaimReliesOnStep
                                        .transportSetup
                                          .deriveGoodVariableResult := by
  native_decide

theorem thermal_calculation_results_consume_selected_inputs :
    argument.stepRule? .deriveDensityHistoryResult =
        some ([.thermalSetup, .densityHistoryCalculation],
          .densityHistoryResult) ∧
      argument.stepRule? .deriveConjugateFluxResult =
        some ([.thermalSetup, .densityHistoryResult,
          .conjugateFluxCalculation], .conjugateFluxResult) ∧
      argument.stepRule? .deriveAfterEffectResult =
        some ([.thermalSetup, .densityHistoryResult, .conjugateFluxResult,
          .afterEffectCalculation], .afterEffectResult) ∧
      argument.stepRule? .deriveThermalResult =
        some ([.thermalSetup, .densityHistoryResult,
          .conjugateFluxResult, .afterEffectResult,
          .causalityCalculation], .thermalResult) := by
  native_decide

theorem intermediate_result_steps_do_not_replay_upstream_calculations :
    argument.stepRule? .deriveProjectionResult =
        some ([.projectionSetup, .projectionGeometryResult,
          .orthogonalDynamicsResult, .exactEquationCalculation],
          .projectionResult) ∧
      argument.stepRule? .retainExactMemoryFormulaPackage =
        some ([.correlationResult], .exactMemoryFormula) ∧
      argument.stepRule? .derivePlateauResult =
        some ([.plateauSetup, .ordinaryCorrelationResult,
          .projectedPlateauCalculation], .plateauResult) ∧
      argument.stepRule? .deriveCanonicalScalarProductResult =
        some ([.scalarProductSetup, .scalarProductResult,
          .pathInterpretation], .canonicalScalarProductResult) ∧
      argument.stepRule? .deriveThermalResult =
        some ([.thermalSetup, .densityHistoryResult,
          .conjugateFluxResult, .afterEffectResult,
          .causalityCalculation], .thermalResult) ∧
      argument.stepRule? .deriveResponseComparisonResult =
        some ([.responseComparisonSetup, .responseDifferenceResult,
          .normalLimitSetup, .normalLimitCalculation],
          .responseComparisonResult) ∧
      argument.stepRule? .deriveTransportResult =
        some ([.transportSetup, .fluxExpressionResult,
          .coefficientLimitResult, .transportIdentificationResult,
          .diluteGasCalculation], .transportResult) := by
  native_decide

theorem local_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .localResult .controlledApproximation := by decide

theorem regression_result_retains_postulate_and_controlled_approximation :
    argument.ClaimReliesOnJustification .regressionResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .regressionResult .controlledApproximation := by
  decide

theorem nonequilibrium_result_retains_physical_and_interpretive_inputs :
    argument.ClaimReliesOnJustification
        .nonequilibriumResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .nonequilibriumResult .interpretiveInference := by
  decide

theorem response_comparison_retains_ordered_limit_approximation :
    argument.ClaimReliesOnJustification
      .responseComparisonResult .controlledApproximation := by decide

theorem scope_result_retains_open_comparison :
    argument.ClaimReliesOnJustification .scopeResult .openObligation := by
  decide

theorem complete_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .completeResult .controlledApproximation := by decide

theorem hydrodynamic_reduction_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .hydrodynamicReduction .controlledApproximation := by decide

theorem complete_result_relies_on_every_substantive_route :
    argument.ClaimReliesOnStep .completeResult .deriveProjectionResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveCanonicalScalarProductResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveCorrelationResult ∧
      argument.ClaimReliesOnStep .completeResult .derivePlateauResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveLocalResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveTimeReversalResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveGoodVariableResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveHydrodynamicReduction ∧
      argument.ClaimReliesOnStep .completeResult .deriveExamplesResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveThermalResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveAgedResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveRegressionResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveNonequilibriumResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveResponseComparisonResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveTransportResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveScopeResult := by
  native_decide

end PhysicsLogic.Papers.Mori1965
