import PhysicsLogic.Logic.Route

/-!
# Einstein 1905 Brownian-Motion Source Map

This auxiliary module records the order, provenance, and epistemic status of
Einstein's original argument. The physical semantics are defined in
`PhysicsLogic.Papers.EinsteinBrownian1905`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinBrownian1905

open PhysicsLogic.Logic

inductive Atom where
  | diluteSuspensionSetup
  | osmoticPressureCalculation
  | idealOsmoticPressureResult
  | dynamicEquilibriumSetup
  | driftDiffusionCalculation
  | einsteinCoefficientResult
  | equationOneThermodynamicBalance
  | equationTwoDriftDiffusionBalance
  | nontrivialEquilibriumDensityGradient
  | equationEightDiffusionCoefficient
  | mesoscopicStepSetup
  | transitionExpansionCalculation
  | diffusionEquationResult
  | pointSourceSetup
  | pointSourceSolutionCalculation
  | gaussianSpreadResult
  | diffusiveRootTimeScaling
  | distinctDisplacementSelection
  | predictiveFrequencyInterpretation
  | positiveGaussianDensityCalculation
  | predictiveDisplacementBranching
  | sectionFiveMolecularCountFormula
  | molecularCountCalculation
  | molecularCountResult
  | scopeAssessment
  | qualifiedExperimentalConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | diluteSetup
  | osmoticCalculation
  | osmoticResult
  | equilibriumSetup
  | coefficientCalculation
  | coefficientResult
  | equationOneFormula
  | equationTwoFormula
  | equilibriumGradient
  | equationEightFormula
  | stepSetup
  | transitionCalculation
  | diffusionResult
  | pointSetup
  | pointCalculation
  | spreadResult
  | rootTimeScaling
  | displacementSelection
  | frequencyInterpretation
  | positiveDensityCalculation
  | predictiveBranching
  | molecularCountFormula
  | countCalculation
  | countResult
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateDiluteSetup
  | supplyOsmoticCalculation
  | deriveOsmoticPressure
  | stateEquilibriumSetup
  | supplyCoefficientCalculation
  | deriveCoefficientRelation
  | deriveEquationOneFormula
  | deriveEquationTwoFormula
  | retainNontrivialEquilibriumGradient
  | deriveEquationEightFormula
  | stateMesoscopicSteps
  | supplyTransitionExpansion
  | deriveDiffusionEquation
  | statePointSource
  | supplyPointSourceSolution
  | deriveGaussianSpread
  | deriveRootTimeScaling
  | selectDistinctDisplacements
  | interpretFrequencyLawPredictively
  | supplyPositiveGaussianDensity
  | derivePredictiveDisplacementBranching
  | deriveMolecularCountFormula
  | supplyCountCalculation
  | deriveMolecularCount
  | stateScopeAssessment
  | retainQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | osmoticPressure
  | diffusionCoefficient
  | transitionLaw
  | gaussianSpread
  | predictiveProbability
  | molecularCount
  | experimentalScope
deriving DecidableEq, Repr

inductive RouteKind where
  | molecularStatisticalOsmosis
  | thermodynamicHydrodynamicBalance
  | symmetricMesoscopicTransition
  | pointSourceDiffusionSolution
  | gaussianFrequencyPrediction
  | coefficientEliminationExperiment
  | conditionalEmpiricalAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "A. Einstein, Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen, Annalen der Physik 322, 549-560 (1905)"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .diluteSetup .diluteSuspensionSetup .setupPremise
      [originalPaper "pp. 549-551, §1"
        "dilute, visible suspended particles, a semipermeable wall, and the classical prediction of no wall force"],
    paperClaim .osmoticCalculation .osmoticPressureCalculation
      .intermediate
      [originalPaper "pp. 551-553, §2"
        "molecular-statistical phase-integral calculation for independent suspended particles"
        .reconstructedStep],
    paperClaim .osmoticResult .idealOsmoticPressureResult
      .mainConclusion
      [originalPaper "p. 553, end of §2"
        "in contrast with the classical no-wall-force prediction, the molecular description gives the ideal dilute-solution osmotic-pressure law"],

    paperClaim .equilibriumSetup .dynamicEquilibriumSetup .setupPremise
      [originalPaper "pp. 553-555, §3"
        "a position-dependent force and stationary concentration profile balance drift against diffusion"],
    paperClaim .coefficientCalculation .driftDiffusionCalculation
      .intermediate
      [originalPaper "pp. 553-555, §3"
        "combine osmotic force, Stokes mobility, and cancellation of drift and diffusive flux"
        .reconstructedStep],
    paperClaim .coefficientResult .einsteinCoefficientResult
      .mainConclusion
      [originalPaper
        "p. 555, unnumbered coefficient display following equations (1)-(2)"
        "the selected diffusion coefficient satisfies the Einstein relation"],
    paperClaim .equationOneFormula .equationOneThermodynamicBalance
      .intermediate
      [originalPaper "p. 554, equation (1)"
        "the force-density term and osmotic density-gradient term balance pointwise"],
    paperClaim .equationTwoFormula .equationTwoDriftDiffusionBalance
      .intermediate
      [originalPaper "p. 555, equation (2)"
        "Stokes drift flux and opposing diffusive flux cancel pointwise"],
    paperClaim .equilibriumGradient .nontrivialEquilibriumDensityGradient
      .setupPremise
      [originalPaper
        "pp. 554-555, stationary concentration profile in equations (1)-(2)"
        "the selected stationary concentration profile has a nonzero gradient at some position, permitting the common gradient to be cancelled"
        .reconstructedStep],
    paperClaim .equationEightFormula .equationEightDiffusionCoefficient
      .mainConclusion
      [originalPaper
        "p. 555, unnumbered coefficient display following equations (1)-(2)"
        "D = (R T / N) times 1 / (6 pi k P) for the selected coefficient"],

    paperClaim .stepSetup .mesoscopicStepSetup .setupPremise
      [originalPaper "pp. 556-557, §4"
        "choose a mesoscopic interval short relative to the observation but long enough for independent movements, with a normalized symmetric small-step law",
       originalPaper "p. 556, selected interval and displacement frequency"
        "bind the time roles to clock values and mesh observations, and interpret independent stationary increments on the same normalized particle history law; the numerical separation ratio and decorrelation floor are formal parameters, not values supplied by the paper"
        .reconstructedStep],
    paperClaim .transitionCalculation .transitionExpansionCalculation
      .intermediate
      [originalPaper "pp. 556-557, §4"
        "expand the displacement convolution and neglect terms above second order; identify each density with its own model's expected population measure without assuming the two densities are equal"
        .reconstructedStep],
    paperClaim .diffusionResult .diffusionEquationResult
      .mainConclusion
      [originalPaper
        "pp. 557-558, transition convolution, second-moment display, and diffusion equation (1)"
        "the normalized symmetric step density, transition convolution, second-moment definition of D, and number-density diffusion equation are retained at value level; actual history convolution, finite-step residuals, and the retained continuum equation refer to explicitly linked population models, with actual derivatives and positive-time domains",
       originalPaper "pp. 556-558, independent symmetric steps and second-moment definition of D"
        "the actual mesh process has exact diffusive second moments as a checked corollary of the source assumptions, without an exact Gaussian finite-step law; this is not an additional author-supplied calculation or a continuum-limit theorem"
        .reconstructedStep],

    paperClaim .pointSetup .pointSourceSetup .setupPremise
      [originalPaper "p. 558, individual coordinate origins and displacement-count reinterpretation"
        "subtract each particle's own initial position; the initial relative law is Dirac at zero, without physical co-location; retain independent particle motions, the explicit homogeneous-diffusion transfer, and the counted finite population",
       originalPaper "p. 558, common and individual coordinate descriptions"
        "compare the finite-step and retained models using the same selected particles and aligned initial laboratory positions, while keeping their later probability laws distinct"
        .reconstructedStep],
    paperClaim .pointCalculation .pointSourceSolutionCalculation
      .intermediate
      [originalPaper "pp. 558-559, relative point-source condition, Gaussian display, and moments"
        "solve the relative point-source diffusion problem and identify the one-particle displacement laws with the frequency density; the PDE solution and law-density identification remain supplied"
        .reconstructedStep],
    paperClaim .spreadResult .gaussianSpreadResult .mainConclusion
      [originalPaper
        "pp. 558-559, Gaussian frequency and root-mean-square displays"
        "the Gaussian frequency defines a normalized probability measure with actual second moment 2Dt and RMS sqrt(2Dt); its relative-displacement count density is the selected finite particle count times that frequency, on the positive-time domain; bin integrals give expected counts rather than exact realized histograms",
       originalPaper "pp. 557-558, retained-order reduction and Gaussian solution"
        "retain the paired population models; numerical density-error and bin-error bounds give conditional transfer results, but the paper supplies no such numerical bounds and does not establish exact finite-step Gaussian dynamics"
        .reconstructedStep],
    paperClaim .rootTimeScaling .diffusiveRootTimeScaling .mainConclusion
      [originalPaper "p. 559, root-mean-square displacement and following sentence"
        "the rms displacement is proportional to the square root of elapsed time, while mean-square displacement is proportional to elapsed time"],

    paperClaim .displacementSelection .distinctDisplacementSelection
      .setupPremise
      [originalPaper "p. 558, displacement intervals and Gaussian frequency display"
        "select two disjoint nonempty displacement intervals at a strictly positive observation time"
        .reconstructedStep],
    paperClaim .frequencyInterpretation .predictiveFrequencyInterpretation
      .setupPremise
      [originalPaper
        "pp. 556 and 558, displacement-frequency definition and Gaussian frequency display"
        "interpret the displacement frequency law as the statistical prediction for displacement outcomes"
        .reconstructedStep],
    paperClaim .positiveDensityCalculation
      .positiveGaussianDensityCalculation .intermediate
      [originalPaper "p. 558, displacement intervals and Gaussian frequency display"
        "the actual Gaussian probability of each nonempty displacement interval is positive; this follows from the solved law and interval geometry"
        .reconstructedStep],
    paperClaim .predictiveBranching .predictiveDisplacementBranching
      .mainConclusion
      [originalPaper "p. 558, Gaussian frequency display"
        "two disjoint relative-displacement events have actual probabilities strictly between zero and one and distinct coordinate realizations, without asserting ontic completeness"
        .reconstructedStep],

    paperClaim .molecularCountFormula .sectionFiveMolecularCountFormula
      .mainConclusion
      [originalPaper "pp. 559-560, section 5 diffusion-coefficient elimination and inverse-moment displays"
        "eliminating D yields the displacement law and determines the molecular count from the ensemble rms; finite measurements require separate calibration and sampling accuracy"],
    paperClaim .countCalculation .molecularCountCalculation
      .intermediate
      [originalPaper "pp. 559-560, §5"
        "evaluate the numerical displacement estimate and formulate a possible test after the coefficient has been eliminated; experimental recovery is not supplied as a calculation endpoint"
        .reconstructedStep],
    paperClaim .countResult .molecularCountResult .mainConclusion
      [originalPaper "pp. 559-560, §5 elimination displays and proposed observation"
        "the proposed microscopic displacement method retains actual finite-sample moments and a conditional molecular-count interval under explicit calibration and sampling accuracy; no completed measurement or finite-sample exactness is asserted"
        .reconstructedStep,
       originalPaper "pp. 556-560, independent-step moments and proposed microscopic observation"
        "the predecessor-derived exact mesh moment also supports the prospective inverse inference on actual finite-step readouts, separately from the retained Gaussian model and without adding a Gaussian finite-step law"
        .reconstructedStep],

    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [originalPaper "p. 549, introduction"
        "the predicted motion may be identical with Brownian motion, but the available information is insufficient for that identification"],
    paperClaim .qualifiedConclusion .qualifiedExperimentalConclusion
      .mainConclusion
      [originalPaper "pp. 549-550 and 560"
        "confirmation would test molecular theory and microscopic thermodynamic exactness, while failure would count against the theory without agreement proving a unique mechanism"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateDiluteSetup, premises := [],
      conclusion := .diluteSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyOsmoticCalculation, premises := [],
      conclusion := .osmoticCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveOsmoticPressure,
      premises := [.diluteSetup, .osmoticCalculation],
      conclusion := .osmoticResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEquilibriumSetup, premises := [.osmoticResult],
      conclusion := .equilibriumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCoefficientCalculation,
      premises := [],
      conclusion := .coefficientCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveCoefficientRelation,
      premises := [.equilibriumSetup, .coefficientCalculation],
      conclusion := .coefficientResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveEquationOneFormula,
      premises := [.equilibriumSetup, .coefficientCalculation],
      conclusion := .equationOneFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveEquationTwoFormula,
      premises := [.equilibriumSetup, .coefficientCalculation],
      conclusion := .equationTwoFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainNontrivialEquilibriumGradient,
      premises := [.equilibriumSetup, .coefficientCalculation],
      conclusion := .equilibriumGradient,
      inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .deriveEquationEightFormula,
      premises := [.equationOneFormula, .equationTwoFormula,
        .equilibriumGradient],
      conclusion := .equationEightFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMesoscopicSteps, premises := [],
      conclusion := .stepSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyTransitionExpansion, premises := [],
      conclusion := .transitionCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveDiffusionEquation,
      premises := [.stepSetup, .transitionCalculation],
      conclusion := .diffusionResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePointSource, premises := [.diffusionResult],
      conclusion := .pointSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPointSourceSolution, premises := [],
      conclusion := .pointCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveGaussianSpread,
      premises := [.pointSetup, .pointCalculation],
      conclusion := .spreadResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveRootTimeScaling,
      premises := [.spreadResult],
      conclusion := .rootTimeScaling,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .selectDistinctDisplacements, premises := [],
      conclusion := .displacementSelection, inference := .introduce,
      justification := .importedResult },
    { id := .interpretFrequencyLawPredictively,
      premises := [],
      conclusion := .frequencyInterpretation,
      inference := .introduce,
      justification := .interpretiveInference },
    { id := .supplyPositiveGaussianDensity,
      premises := [.spreadResult, .displacementSelection],
      conclusion := .positiveDensityCalculation,
      inference := .computation,
      justification := .importedResult },
    { id := .derivePredictiveDisplacementBranching,
      premises := [.spreadResult, .displacementSelection,
        .frequencyInterpretation,
        .positiveDensityCalculation],
      conclusion := .predictiveBranching,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .deriveMolecularCountFormula,
      premises := [.equationEightFormula, .spreadResult],
      conclusion := .molecularCountFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCountCalculation,
      premises := [],
      conclusion := .countCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveMolecularCount,
      premises := [.coefficientResult, .equationEightFormula,
        .spreadResult, .molecularCountFormula, .countCalculation],
      conclusion := .countResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedConclusion,
      premises := [.countResult, .predictiveBranching,
        .scopeAssessment],
      conclusion := .qualifiedConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateDiluteSetup =>
      [originalPaper "pp. 549-551"
        "state the suspension, membrane, and classical no-wall-force contrast"]
  | .supplyOsmoticCalculation =>
      [originalPaper "pp. 551-553" "supply the molecular-statistical calculation"
        .reconstructedStep]
  | .deriveOsmoticPressure =>
      [originalPaper "p. 553"
        "contrast the molecular osmotic pressure with the classical prediction"]
  | .stateEquilibriumSetup =>
      [originalPaper "p. 553" "state the stationary force-balance setup"]
  | .supplyCoefficientCalculation =>
      [originalPaper "pp. 553-555" "combine Stokes drift and diffusion flux"
        .reconstructedStep]
  | .deriveCoefficientRelation =>
      [originalPaper "p. 555" "retain the selected Einstein relation"]
  | .deriveEquationOneFormula =>
      [originalPaper "p. 554, equation (1)"
        "retain the pointwise thermodynamic balance"]
  | .deriveEquationTwoFormula =>
      [originalPaper "p. 555, equation (2)"
        "retain the pointwise drift-diffusion balance"]
  | .retainNontrivialEquilibriumGradient =>
      [originalPaper
        "pp. 554-555, stationary concentration profile in equations (1)-(2)"
        "retain the nonzero concentration gradient required to cancel the common equilibrium profile"
        .reconstructedStep]
  | .deriveEquationEightFormula =>
      [originalPaper
        "p. 555, unnumbered coefficient display following equations (1)-(2)"
        "derive the displayed diffusion coefficient from both balance equations and the nonzero concentration gradient"]
  | .stateMesoscopicSteps =>
      [originalPaper "p. 556" "state independence, symmetry, and the mesoscopic interval",
       originalPaper "p. 556, interval selection and displacement frequency"
        "use actual typed clock readings and stationary independent increments of the selected particle histories; interval ordering alone does not establish independence"
        .reconstructedStep]
  | .supplyTransitionExpansion =>
      [originalPaper "pp. 556-557" "truncate the transition-law expansion"
        .reconstructedStep]
  | .deriveDiffusionEquation =>
      [originalPaper "pp. 557-558"
        "derive actual history convolution from independent stationary increments, and retain the density convolution, second-moment coefficient, and reduced diffusion equation (1); reconstruct the exact finite-step remainder identity without assuming its cancellation or a numerical density-error bound"
        .reconstructedStep]
  | .statePointSource =>
      [originalPaper "p. 558" "recenter each particle at its own initial position and transfer the homogeneous independent-particle diffusion description"]
  | .supplyPointSourceSolution =>
      [originalPaper "pp. 558-559" "solve the relative-coordinate equation and identify the particle displacement laws"
        .reconstructedStep]
  | .deriveGaussianSpread =>
      [originalPaper "pp. 558-559" "obtain the Gaussian and square-root spread"]
  | .deriveRootTimeScaling =>
      [originalPaper "p. 559, root-mean-square displacement and following sentence"
        "derive square-root elapsed-time scaling from the printed displacement formula"]
  | .selectDistinctDisplacements =>
      [originalPaper "p. 558, displacement intervals and Gaussian frequency display"
        "select positive elapsed time and disjoint nonempty displacement intervals"
        .reconstructedStep]
  | .interpretFrequencyLawPredictively =>
      [originalPaper
        "pp. 556 and 558, displacement-frequency definition and Gaussian frequency display"
        "use the displacement frequency law as the statistical prediction"
        .reconstructedStep]
  | .supplyPositiveGaussianDensity =>
      [originalPaper "p. 558, Gaussian frequency display"
        "derive positive interval probabilities from the actual normalized Gaussian law and interval selection"
        .reconstructedStep]
  | .derivePredictiveDisplacementBranching =>
      [originalPaper "p. 558, Gaussian frequency display"
        "identify actual relative-coordinate events with Gaussian interval probabilities and interpret them predictively"
        .reconstructedStep]
  | .deriveMolecularCountFormula =>
      [originalPaper "pp. 559-560, section 5 elimination displays"
        "derive the displacement and ensemble molecular-count formulas from the coefficient and Gaussian spread"]
  | .supplyCountCalculation =>
      [originalPaper "pp. 559-560" "evaluate the displacement estimate and formulate its observation"
        .reconstructedStep]
  | .deriveMolecularCount =>
      [originalPaper "pp. 559-560" "derive the proposed finite-observation inference method, keeping calibration and sampling accuracy explicit"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper "p. 549" "retain the unresolved Brownian-motion identification"]
  | .retainQualifiedConclusion =>
      [originalPaper "pp. 549-550 and 560"
        "state the conditional evidential consequences"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def osmoticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .osmoticPressure, kind := .molecularStatisticalOsmosis,
    dependsOn := [],
    steps := [.stateDiluteSetup, .supplyOsmoticCalculation,
      .deriveOsmoticPressure],
    outputs := [.osmoticResult] }

def coefficientRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .diffusionCoefficient,
    kind := .thermodynamicHydrodynamicBalance,
    dependsOn := [.osmoticPressure],
    steps := [.stateEquilibriumSetup, .supplyCoefficientCalculation,
      .deriveCoefficientRelation, .deriveEquationOneFormula,
      .deriveEquationTwoFormula, .retainNontrivialEquilibriumGradient,
      .deriveEquationEightFormula],
    outputs := [.coefficientResult, .equationOneFormula,
      .equationTwoFormula, .equilibriumGradient, .equationEightFormula] }

def transitionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transitionLaw, kind := .symmetricMesoscopicTransition,
    dependsOn := [],
    steps := [.stateMesoscopicSteps, .supplyTransitionExpansion,
      .deriveDiffusionEquation],
    outputs := [.diffusionResult] }

def spreadRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gaussianSpread, kind := .pointSourceDiffusionSolution,
    dependsOn := [.transitionLaw],
    steps := [.statePointSource, .supplyPointSourceSolution,
      .deriveGaussianSpread, .deriveRootTimeScaling],
    outputs := [.spreadResult, .rootTimeScaling] }

def predictiveProbabilityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .predictiveProbability, kind := .gaussianFrequencyPrediction,
    dependsOn := [.gaussianSpread],
    steps := [.selectDistinctDisplacements,
      .interpretFrequencyLawPredictively,
      .supplyPositiveGaussianDensity,
      .derivePredictiveDisplacementBranching],
    outputs := [.predictiveBranching] }

def countRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .molecularCount, kind := .coefficientEliminationExperiment,
    dependsOn := [.diffusionCoefficient, .gaussianSpread],
    steps := [.deriveMolecularCountFormula,
      .supplyCountCalculation, .deriveMolecularCount],
    outputs := [.molecularCountFormula, .countResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .experimentalScope, kind := .conditionalEmpiricalAssessment,
    dependsOn := [.molecularCount, .predictiveProbability],
    steps := [.stateScopeAssessment, .retainQualifiedConclusion],
    outputs := [.qualifiedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [osmoticRoute, coefficientRoute, transitionRoute, spreadRoute,
    predictiveProbabilityRoute, countRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Einstein Brownian motion and molecular count (1905)"
    sources :=
      [originalPaper "pp. 549-560" "complete original journal article"]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedConclusion }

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
    osmoticRoute.dependsOn = [] ∧
      coefficientRoute.dependsOn = [.osmoticPressure] ∧
      transitionRoute.dependsOn = [] ∧
      spreadRoute.dependsOn = [.transitionLaw] ∧
      predictiveProbabilityRoute.dependsOn = [.gaussianSpread] ∧
      countRoute.dependsOn =
        [.diffusionCoefficient, .gaussianSpread] ∧
      scopeRoute.dependsOn =
        [.molecularCount, .predictiveProbability] := by
  native_decide

theorem independent_setup_steps_are_premise_free :
    argument.stepRule? .stateDiluteSetup =
        some ([], .diluteSetup) ∧
      argument.stepRule? .stateMesoscopicSteps =
        some ([], .stepSetup) ∧
      argument.stepRule? .selectDistinctDisplacements =
        some ([], .displacementSelection) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem dependent_setup_steps_consume_predecessor_semantics :
    argument.stepRule? .stateEquilibriumSetup =
        some ([.osmoticResult], .equilibriumSetup) ∧
      argument.stepRule? .statePointSource =
        some ([.diffusionResult], .pointSetup) := by
  native_decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyOsmoticCalculation =
        some ([], .osmoticCalculation) ∧
      argument.stepRule? .supplyCoefficientCalculation =
        some ([], .coefficientCalculation) ∧
      argument.stepRule? .supplyTransitionExpansion =
        some ([], .transitionCalculation) ∧
      argument.stepRule? .supplyPointSourceSolution =
        some ([], .pointCalculation) ∧
      argument.stepRule? .supplyCountCalculation =
        some ([], .countCalculation) := by
  decide

theorem positive_interval_probabilities_consume_the_gaussian_law_and_selection :
    argument.stepRule? .supplyPositiveGaussianDensity =
      some ([.spreadResult, .displacementSelection], .positiveDensityCalculation) := by
  decide

theorem predictive_frequency_interpretation_is_independent_hypothesis :
    argument.stepRule? .interpretFrequencyLawPredictively =
      some ([], .frequencyInterpretation) := by
  decide

set_option maxRecDepth 2000 in
theorem derived_outputs_consume_selected_inputs_and_contracts :
    argument.stepRule? .deriveOsmoticPressure =
        some ([.diluteSetup, .osmoticCalculation], .osmoticResult) ∧
      argument.stepRule? .deriveCoefficientRelation =
        some ([.equilibriumSetup, .coefficientCalculation],
          .coefficientResult) ∧
      argument.stepRule? .deriveEquationOneFormula =
        some ([.equilibriumSetup, .coefficientCalculation],
          .equationOneFormula) ∧
      argument.stepRule? .deriveEquationTwoFormula =
        some ([.equilibriumSetup, .coefficientCalculation],
          .equationTwoFormula) ∧
      argument.stepRule? .retainNontrivialEquilibriumGradient =
        some ([.equilibriumSetup, .coefficientCalculation],
          .equilibriumGradient) ∧
      argument.stepRule? .deriveEquationEightFormula =
        some ([.equationOneFormula, .equationTwoFormula,
          .equilibriumGradient],
          .equationEightFormula) ∧
      argument.stepRule? .deriveDiffusionEquation =
        some ([.stepSetup, .transitionCalculation], .diffusionResult) ∧
      argument.stepRule? .deriveGaussianSpread =
        some ([.pointSetup, .pointCalculation], .spreadResult) ∧
      argument.stepRule? .deriveRootTimeScaling =
        some ([.spreadResult], .rootTimeScaling) ∧
      argument.stepRule? .derivePredictiveDisplacementBranching =
        some ([.spreadResult, .displacementSelection,
          .frequencyInterpretation, .positiveDensityCalculation],
          .predictiveBranching) ∧
      argument.stepRule? .deriveMolecularCountFormula =
        some ([.equationEightFormula, .spreadResult],
          .molecularCountFormula) ∧
      argument.stepRule? .deriveMolecularCount =
        some ([.coefficientResult, .equationEightFormula,
          .spreadResult, .molecularCountFormula, .countCalculation],
          .countResult) ∧
      argument.stepRule? .retainQualifiedConclusion =
        some ([.countResult, .predictiveBranching, .scopeAssessment],
          .qualifiedConclusion) := by
  exact
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .equilibriumSetup .deriveOsmoticPressure ∧
      argument.ClaimReliesOnStep
        .pointSetup .deriveDiffusionEquation ∧
      argument.ClaimReliesOnStep
        .rootTimeScaling .deriveGaussianSpread ∧
      argument.ClaimReliesOnStep
        .predictiveBranching .deriveGaussianSpread ∧
      argument.ClaimReliesOnStep
        .countResult .deriveCoefficientRelation ∧
      argument.ClaimReliesOnStep
        .countResult .deriveEquationEightFormula ∧
      argument.ClaimReliesOnStep
        .countResult .deriveGaussianSpread ∧
      argument.ClaimReliesOnStep
        .countResult .deriveMolecularCountFormula ∧
      argument.ClaimReliesOnStep
        .qualifiedConclusion .deriveMolecularCount ∧
      argument.ClaimReliesOnStep
        .qualifiedConclusion .derivePredictiveDisplacementBranching := by
  decide

theorem transition_route_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .diffusionResult .controlledApproximation := by
  decide

theorem point_solution_retains_deferred_calculation :
    argument.ClaimReliesOnJustification
      .spreadResult .deferredCalculation := by
  decide

theorem predictive_branching_retains_density_calculation :
    argument.ClaimReliesOnJustification
      .predictiveBranching .deferredCalculation := by
  decide

theorem predictive_branching_retains_distinct_outcome_selection :
    argument.ClaimReliesOnJustification
      .predictiveBranching .importedResult := by
  decide

theorem predictive_branching_retains_frequency_interpretation :
    argument.ClaimReliesOnJustification
      .predictiveBranching .interpretiveInference := by
  decide

theorem brownian_identification_retains_open_status :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .openObligation := by
  decide

theorem final_conclusion_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .interpretiveInference := by
  decide

end PhysicsLogic.Papers.EinsteinBrownian1905
