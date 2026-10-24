import PhysicsLogic.Logic.Route

/-!
# Press and Schechter 1974 Source Map

Auxiliary provenance for the cold-gas model, spherical collapse, analytic mass
spectrum, self-similarity, numerical experiments, observational comparison,
the note-added-in-proof correction, and qualified final assessment. Formal semantics are in
`PhysicsLogic.Papers.PressSchechter1974`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PressSchechter1974

open PhysicsLogic.Logic

inductive Atom where
  | coldGasScope
  | effectiveParticleIdentification
  | coldGasModel
  | sphericalCollapseSetup
  | sphericalCollapseCalculation
  | virializationBridge
  | boundCondensation
  | sharedCollapseCriterion
  | maximumVarianceCountingSetup
  | gaussianTailCalculation
  | underdenseAccretionCorrection
  | analyticMassSpectrumCalculation
  | analyticMassSpectrum
  | analyticMassSpectrumFormulaPackage
  | sharedThresholdedAbundance
  | momentReproductionCalculation
  | selfSimilarityBridge
  | scalingCalculation
  | selfSimilarSpectrum
  | numericalExperimentSetup
  | numericalExperimentCalculation
  | numericalScope
  | tentativeNumericalConclusion
  | noteAddedInProofCorrectionCalculation
  | noteAddedInProofCorrection
  | observationalComparisonSetup
  | observationalComparisonCalculation
  | seedMassCalculation
  | clusterOnlyAlternativeCalculation
  | clusterSizeSpacingInput
  | decelerationEstimateCalculation
  | observationalConclusion
  | qualifiedScope
  | qualifiedPaperConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | gasScope
  | particleRule
  | gasModel
  | collapseSetup
  | collapseCalculation
  | virializationBridge
  | boundObject
  | sharedCriterion
  | countingSetup
  | gaussianCalculation
  | accretionCorrection
  | spectrumCalculation
  | analyticSpectrum
  | analyticFormula
  | sharedAbundance
  | momentCalculation
  | similarityBridge
  | scaling
  | selfSimilar
  | simulationSetup
  | simulationCalculation
  | simulationScope
  | numericalConclusion
  | proofCorrectionCalculation
  | proofCorrection
  | observationSetup
  | observationCalculation
  | seedCalculation
  | clusterAlternative
  | clusterComparison
  | decelerationCalculation
  | observationConclusion
  | scope
  | finalConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateGasScope
  | supplyParticleIdentification
  | deriveGasModel
  | stateCollapseSetup
  | supplyCollapseCalculation
  | supplyVirializationBridge
  | deriveBoundObject
  | realizeSharedCriterion
  | stateCountingSetup
  | supplyGaussianCalculation
  | supplyAccretionCorrection
  | supplySpectrumCalculation
  | deriveAnalyticSpectrum
  | retainAnalyticSpectrumFormulaPackage
  | realizeSharedAbundance
  | supplyMomentCalculation
  | supplySimilarityBridge
  | supplyScaling
  | deriveSelfSimilarity
  | stateSimulationSetup
  | supplySimulationCalculation
  | stateSimulationScope
  | deriveNumericalConclusion
  | supplyProofCorrection
  | deriveProofCorrection
  | stateObservationSetup
  | supplyObservationCalculation
  | supplySeedCalculation
  | supplyClusterAlternative
  | stateClusterComparison
  | supplyDecelerationCalculation
  | deriveObservationConclusion
  | stateScope
  | assembleFinalConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | coldGasModel
  | sphericalCollapse
  | analyticMassSpectrum
  | selfSimilarScaling
  | numericalExperiments
  | noteAddedInProofCorrection
  | observationalAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | idealizedCosmologicalGas
  | positiveOverdensityRecollapse
  | gaussianCountingWithAccretionCorrection
  | reproducingSpectrum
  | tentativeNBodyEvidence
  | proofStageAnalyticCorrection
  | qualifiedPhenomenologicalComparison
  | prospectusConclusion
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "William H. Press and Paul Schechter, Formation of Galaxies and Clusters of Galaxies by Self-Similar Gravitational Condensation, Astrophysical Journal 187 (1974) 425-438"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .gasScope .coldGasScope .setupPremise
      [originalPaper 426
        "take an initially grainy, cold, self-gravitating point-mass gas in a post-recombination Friedmann cosmology with no imposed long-wavelength perturbation spectrum",
       originalPaper 427
        "require interparticle scale below the homogeneity scale below the horizon and use effectively Newtonian pressureless dynamics"],
    paperClaim .particleRule .effectiveParticleIdentification .intermediate
      [originalPaper 426
        "identify a sufficiently bound aggregate as one particle of larger mass"],
    paperClaim .gasModel .coldGasModel .mainConclusion
      [originalPaper 426
        "formulate sequential condensation in which bound smaller-scale aggregates become the particles for larger-scale evolution"
        .reconstructedStep],

    paperClaim .collapseSetup .sphericalCollapseSetup .setupPremise
      [originalPaper 429
        "consider an initially comoving spherical overdensity in the parabolic Friedmann model"],
    paperClaim .collapseCalculation .sphericalCollapseCalculation
      .intermediate
      [originalPaper 429
        "use the energy argument and the Appendix spherical calculation to relate positive overdensity to finite maximum expansion and recollapse"
        .reconstructedStep],
    paperClaim .virializationBridge .virializationBridge .intermediate
      [originalPaper 429
        "supply finite maximum expansion, violent relaxation, virialization, gas membership, and sufficient binding after recollapse"
        .reconstructedStep],
    paperClaim .boundObject .boundCondensation .mainConclusion
      [originalPaper 429
        "after recollapse, violent relaxation, and virialization, treat the lump as a self-bound point mass"],
    paperClaim .sharedCriterion .sharedCollapseCriterion .mainConclusion
      [originalPaper 429
        "realize the general perturbation-collapse criterion through the paper's positive-overdensity calculation"
        .reconstructedStep],

    paperClaim .countingSetup .maximumVarianceCountingSetup .setupPremise
      [originalPaper 428
        "in the maximum-variance case take independently random particle positions and an approximately Gaussian large-volume density contrast"],
    paperClaim .gaussianCalculation .gaussianTailCalculation .intermediate
      [originalPaper 428
        "retain equations (7)-(10): variance per volume, the second mass moment of the initial spectrum, the Gaussian density, and the density-contrast width; then use equation (11) to integrate above the collapse threshold and obtain the raw already-self-bound fraction"
        .reconstructedStep],
    paperClaim .accretionCorrection .underdenseAccretionCorrection
      .intermediate
      [originalPaper 429
        "supply the separate spherical estimate mapping the raw fraction to an accretion-completed fraction by the explicit factor-two value equality, without changing the spectrum; retain order-unity boundary uncertainty"],
    paperClaim .spectrumCalculation .analyticMassSpectrumCalculation
      .intermediate
      [originalPaper 429
        "retain equation (12) for the differentiated tail, use the factor-two completed fraction to convert mass density to number density, and retain equation (13) with its M^(-3/2) prefactor and exponential cutoff"
        .reconstructedStep],
    paperClaim .analyticSpectrum .analyticMassSpectrum .mainConclusion
      [originalPaper 429
        "obtain a normalized mass spectrum that retains equations (7)-(13), the separate factor-two accounting equality, power-law low-mass behavior, and an exponential high-mass cutoff"],
    paperClaim .analyticFormula .analyticMassSpectrumFormulaPackage
      .intermediate
      [originalPaper 428
        "retain equations (7)-(11) for variance, Gaussian density, width, and collapsed tail",
       originalPaper 429
        "retain the separate factor-two accounting equality and equations (12)-(13) for the differentiated tail and normalized mass spectrum"],
    paperClaim .sharedAbundance .sharedThresholdedAbundance
      .mainConclusion
      [originalPaper 429
        "realize the repeated route from separately licensed raw Gaussian counting and missing-half accounting to normalized differential abundance"
        .reconstructedStep],

    paperClaim .momentCalculation .momentReproductionCalculation
      .intermediate
      [originalPaper 429
        "retain equations (14a)-(14b) for the new density and variance moments, then show at equal expansion scales that the spectrum reproduces its own parameters"
        .reconstructedStep],
    paperClaim .similarityBridge .selfSimilarityBridge .intermediate
      [originalPaper 429
        "interpret reproduction of the moments and disappearance of the arbitrary initial scale as self-similarity"],
    paperClaim .scaling .scalingCalculation .intermediate
      [originalPaper 430
        "derive cutoff-mass growth, synchronic and diachronic size relations, and preservation of the Newtonian hierarchy"
        .reconstructedStep],
    paperClaim .selfSimilar .selfSimilarSpectrum .mainConclusion
      [originalPaper 429
        "the analytic candidate spectrum is self-similar and independent of the chosen initial scale within the stated approximation"],

    paperClaim .simulationSetup .numericalExperimentSetup .setupPremise
      [originalPaper 431
        "run two 1000-body expanding-sphere experiments with random and cell-ordered initial positions, pairwise gravity, and the overdensity-ten condensation finder"],
    paperClaim .simulationCalculation .numericalExperimentCalculation
      .evidence
      [originalPaper 432
        "measure evolving cumulative mass spectra and characteristic masses in both experiments"],
    paperClaim .simulationScope .numericalScope .intermediate
      [originalPaper 431
        "record the spherical finder's asphericity limitation and the possibility of numerical systematic error",
       originalPaper 433
        "state that the bootstrap interpretation requires careful further investigation"],
    paperClaim .numericalConclusion .tentativeNumericalConclusion
      .mainConclusion
      [originalPaper 432
        "Experiment A appears consistent with the linear maximum-variance scaling",
       originalPaper 433
        "Experiment B appears to bootstrap toward faster growth than its linear prediction"
        .directStatement],

    paperClaim .proofCorrectionCalculation
      .noteAddedInProofCorrectionCalculation .intermediate
      [originalPaper 438
        "import Peebles's correction to the ordered-case energy argument and linear growth law"
        .directStatement],
    paperClaim .proofCorrection .noteAddedInProofCorrection
      .mainConclusion
      [originalPaper 438
        "retract equations (23)-(27) for alpha = 1/3, replace the linear M-R exponent 3/2 by 6/7, retain exponent 2 for alpha = 1/2, and keep the numerical bootstrap interpretation independent of the analytic error"
        .directStatement],

    paperClaim .observationSetup .observationalComparisonSetup .setupPremise
      [originalPaper 433
        "make the explicitly dangerous assumption that different object classes are diachronic while objects within a class are synchronic",
       originalPaper 434
        "use radii, velocity dispersions, and a mass-to-light conversion for comparison"],
    paperClaim .observationCalculation
      .observationalComparisonCalculation .evidence
      [originalPaper 434
        "compare galaxies, clusters, globular clusters, and the Coma luminosity function with the selected scalings"],
    paperClaim .seedCalculation .seedMassCalculation .intermediate
      [originalPaper 435
        "infer the limited post-recombination mass growth, the uncomfortably large seed masses, their isothermal character, and the unexplained seed origin"
        .reconstructedStep],
    paperClaim .clusterAlternative .clusterOnlyAlternativeCalculation
      .intermediate
      [originalPaper 435
        "if galaxies form by another process, use them as seeds so that the cluster prediction no longer depends on the galaxy-formation mechanism"],
    paperClaim .clusterComparison .clusterSizeSpacingInput .setupPremise
      [originalPaper 436
        "compare the largest fully condensed cluster scale with cluster separation"],
    paperClaim .decelerationCalculation .decelerationEstimateCalculation
      .intermediate
      [originalPaper 436
        "derive only a broad deceleration range and emphasize its sensitivity to cluster definitions and sizes"
        .reconstructedStep],
    paperClaim .observationConclusion .observationalConclusion
      .mainConclusion
      [originalPaper 434
        "count the galaxy and cluster scaling and luminosity cutoff as successes while retaining the globular-cluster failure",
       originalPaper 435
        "retain the seed problem and cluster-only alternative",
       originalPaper 436
        "retain only a broad deceleration estimate"],

    paperClaim .scope .qualifiedScope .intermediate
      [originalPaper 426
        "state that neither the analytic nor numerical treatment is fully satisfactory",
       originalPaper 435
        "leave distinct condensation scales, gas dynamics, radiative cooling, and seed formation outside the model",
       originalPaper 436
        "describe the paper as a prospectus for future work"],
    paperClaim .finalConclusion .qualifiedPaperConclusion .mainConclusion
      [originalPaper 436
        "retain the conditional analytic, numerical, and phenomenological results together with their shortcomings and prospectus status"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateGasScope, premises := [], conclusion := .gasScope,
      inference := .introduce, justification := .controlledApproximation },
    { id := .supplyParticleIdentification, premises := [],
      conclusion := .particleRule, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveGasModel, premises := [.gasScope, .particleRule],
      conclusion := .gasModel, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCollapseSetup, premises := [],
      conclusion := .collapseSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyCollapseCalculation, premises := [],
      conclusion := .collapseCalculation, inference := .computation,
      justification := .importedResult },
    { id := .supplyVirializationBridge, premises := [],
      conclusion := .virializationBridge, inference := .transport,
      justification := .physicalPrinciple },
    { id := .deriveBoundObject,
      premises := [.collapseSetup, .collapseCalculation, .particleRule,
        .virializationBridge],
      conclusion := .boundObject, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedCriterion,
      premises := [.collapseSetup, .collapseCalculation],
      conclusion := .sharedCriterion, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCountingSetup, premises := [],
      conclusion := .countingSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyGaussianCalculation, premises := [],
      conclusion := .gaussianCalculation, inference := .computation,
      justification := .importedResult },
    { id := .supplyAccretionCorrection,
      premises := [],
      conclusion := .accretionCorrection, inference := .computation,
      justification := .controlledApproximation },
    { id := .supplySpectrumCalculation,
      premises := [],
      conclusion := .spectrumCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveAnalyticSpectrum,
      premises := [.countingSetup, .gaussianCalculation,
        .accretionCorrection, .spectrumCalculation],
      conclusion := .analyticSpectrum, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainAnalyticSpectrumFormulaPackage,
      premises := [.analyticSpectrum],
      conclusion := .analyticFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeSharedAbundance,
      premises := [.countingSetup, .gaussianCalculation,
        .accretionCorrection, .spectrumCalculation],
      conclusion := .sharedAbundance, inference := .transport,
      justification := .logicalRule },

    { id := .supplyMomentCalculation, premises := [],
      conclusion := .momentCalculation, inference := .computation,
      justification := .importedResult },
    { id := .supplySimilarityBridge, premises := [],
      conclusion := .similarityBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .supplyScaling, premises := [],
      conclusion := .scaling, inference := .computation,
      justification := .importedResult },
    { id := .deriveSelfSimilarity,
      premises := [.analyticSpectrum, .momentCalculation,
        .similarityBridge, .scaling],
      conclusion := .selfSimilar, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSimulationSetup, premises := [],
      conclusion := .simulationSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplySimulationCalculation,
      premises := [],
      conclusion := .simulationCalculation,
      inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .stateSimulationScope, premises := [],
      conclusion := .simulationScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveNumericalConclusion,
      premises := [.simulationSetup, .simulationCalculation,
        .simulationScope],
      conclusion := .numericalConclusion,
      inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .supplyProofCorrection,
      premises := [],
      conclusion := .proofCorrectionCalculation,
      inference := .computation,
      justification := .importedResult },
    { id := .deriveProofCorrection,
      premises := [.selfSimilar, .numericalConclusion,
        .proofCorrectionCalculation],
      conclusion := .proofCorrection,
      inference := .logicalComposition,
      justification := .importedResult },

    { id := .stateObservationSetup,
      premises := [],
      conclusion := .observationSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyObservationCalculation,
      premises := [],
      conclusion := .observationCalculation,
      inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .supplySeedCalculation, premises := [],
      conclusion := .seedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyClusterAlternative, premises := [],
      conclusion := .clusterAlternative, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateClusterComparison, premises := [],
      conclusion := .clusterComparison, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyDecelerationCalculation,
      premises := [],
      conclusion := .decelerationCalculation,
      inference := .computation, justification := .importedResult },
    { id := .deriveObservationConclusion,
      premises := [.proofCorrection, .selfSimilar, .observationSetup,
        .observationCalculation,
        .seedCalculation, .clusterAlternative, .clusterComparison,
        .decelerationCalculation],
      conclusion := .observationConclusion,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScope,
      premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleFinalConclusion,
      premises := [.gasModel, .boundObject, .analyticSpectrum,
        .selfSimilar, .numericalConclusion, .proofCorrection,
        .observationConclusion, .scope],
      conclusion := .finalConclusion,
      inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateGasScope =>
      [originalPaper 426 "state the cold point-mass Friedmann model"
        .reconstructedStep]
  | .supplyParticleIdentification =>
      [originalPaper 426 "state the bound-aggregate identification"]
  | .deriveGasModel =>
      [originalPaper 426 "assemble the sequential-condensation model"
        .reconstructedStep]
  | .stateCollapseSetup =>
      [originalPaper 429 "state the spherical overdensity setup"
        .reconstructedStep]
  | .supplyCollapseCalculation =>
      [originalPaper 437 "use the Appendix spherical calculation"
        .reconstructedStep]
  | .supplyVirializationBridge =>
      [originalPaper 429
        "supply relaxation, virialization, and sufficient binding"
        .reconstructedStep]
  | .deriveBoundObject =>
      [originalPaper 429 "derive the self-bound effective particle"
        .reconstructedStep]
  | .realizeSharedCriterion =>
      [originalPaper 429 "realize the shared collapse-criterion route"
        .reconstructedStep]
  | .stateCountingSetup =>
      [originalPaper 428 "state maximum-variance Gaussian counting"
        .reconstructedStep]
  | .supplyGaussianCalculation =>
      [originalPaper 429 "integrate the Gaussian tail"
        .reconstructedStep]
  | .supplyAccretionCorrection =>
      [originalPaper 429 "apply the missing-half correction"
        .reconstructedStep]
  | .supplySpectrumCalculation =>
      [originalPaper 429 "derive equation (13)"
        .reconstructedStep]
  | .deriveAnalyticSpectrum =>
      [originalPaper 429 "assemble the analytic spectrum"
        .reconstructedStep]
  | .retainAnalyticSpectrumFormulaPackage =>
      [originalPaper 428 "retain equations (7)-(11)",
       originalPaper 429
        "retain the factor-two equality and equations (12)-(13)"]
  | .realizeSharedAbundance =>
      [originalPaper 429
        "separate raw tail counting, missing-half accounting, and normalized spectrum"
        .reconstructedStep]
  | .supplyMomentCalculation =>
      [originalPaper 429 "calculate the reproduced moments"
        .reconstructedStep]
  | .supplySimilarityBridge =>
      [originalPaper 429 "interpret moment reproduction"
        .reconstructedStep]
  | .supplyScaling =>
      [originalPaper 430 "derive equations (24)-(27)"
        .reconstructedStep]
  | .deriveSelfSimilarity =>
      [originalPaper 430 "assemble analytic self-similarity"
        .reconstructedStep]
  | .stateSimulationSetup =>
      [originalPaper 431 "state the two 1000-body experiments"
        .reconstructedStep]
  | .supplySimulationCalculation =>
      [originalPaper 432 "measure the simulated spectra and scales"
        .reconstructedStep]
  | .stateSimulationScope =>
      [originalPaper 431 "retain finder and numerical limitations",
       originalPaper 433 "require further investigation"]
  | .deriveNumericalConclusion =>
      [originalPaper 433 "state the tentative bootstrap conclusion"
        .reconstructedStep]
  | .supplyProofCorrection =>
      [originalPaper 438
        "import the corrected ordered-case linear growth analysis"]
  | .deriveProofCorrection =>
      [originalPaper 438
        "retain the retraction, corrected exponent, unchanged maximum-variance case, and independent numerical bootstrap interpretation"]
  | .stateObservationSetup =>
      [originalPaper 433 "state the dangerous epoch-class assumptions"
        .reconstructedStep]
  | .supplyObservationCalculation =>
      [originalPaper 434 "perform the selected data comparisons"
        .reconstructedStep]
  | .supplySeedCalculation =>
      [originalPaper 435 "derive the seed requirement"
        .reconstructedStep]
  | .supplyClusterAlternative =>
      [originalPaper 435 "separate cluster formation from galaxy formation"
        .reconstructedStep]
  | .stateClusterComparison =>
      [originalPaper 436 "supply cluster size and separation"]
  | .supplyDecelerationCalculation =>
      [originalPaper 436 "derive the broad q0 range"
        .reconstructedStep]
  | .deriveObservationConclusion =>
      [originalPaper 434 "assemble the qualified comparison",
       originalPaper 435 "retain the seed problem",
       originalPaper 436 "retain the broad q0 estimate"]
  | .stateScope =>
      [originalPaper 426 "retain analytic and numerical incompleteness",
       originalPaper 435 "retain omitted astrophysics",
       originalPaper 436 "retain prospectus status"]
  | .assembleFinalConclusion =>
      [originalPaper 436 "assemble the qualified paper conclusion"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def coldGasRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coldGasModel, kind := .idealizedCosmologicalGas,
    dependsOn := [],
    steps := [.stateGasScope, .supplyParticleIdentification,
      .deriveGasModel],
    outputs := [.particleRule, .gasModel] }

def collapseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sphericalCollapse, kind := .positiveOverdensityRecollapse,
    dependsOn := [.coldGasModel],
    steps := [.stateCollapseSetup, .supplyCollapseCalculation,
      .supplyVirializationBridge, .deriveBoundObject,
      .realizeSharedCriterion],
    outputs := [.collapseSetup, .collapseCalculation,
      .boundObject, .sharedCriterion] }

def analyticRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .analyticMassSpectrum,
    kind := .gaussianCountingWithAccretionCorrection,
    dependsOn := [],
    steps := [.stateCountingSetup, .supplyGaussianCalculation,
      .supplyAccretionCorrection, .supplySpectrumCalculation,
      .deriveAnalyticSpectrum, .retainAnalyticSpectrumFormulaPackage,
      .realizeSharedAbundance],
    outputs := [.analyticFormula, .analyticSpectrum, .sharedAbundance] }

def selfSimilarityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .selfSimilarScaling, kind := .reproducingSpectrum,
    dependsOn := [.analyticMassSpectrum],
    steps := [.supplyMomentCalculation, .supplySimilarityBridge,
      .supplyScaling, .deriveSelfSimilarity],
    outputs := [.selfSimilar] }

def numericalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .numericalExperiments, kind := .tentativeNBodyEvidence,
    dependsOn := [],
    steps := [.stateSimulationSetup, .supplySimulationCalculation,
      .stateSimulationScope, .deriveNumericalConclusion],
    outputs := [.numericalConclusion] }

def proofCorrectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .noteAddedInProofCorrection,
    kind := .proofStageAnalyticCorrection,
    dependsOn := [.selfSimilarScaling, .numericalExperiments],
    steps := [.supplyProofCorrection, .deriveProofCorrection],
    outputs := [.proofCorrection] }

def observationalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .observationalAssessment,
    kind := .qualifiedPhenomenologicalComparison,
    dependsOn := [.noteAddedInProofCorrection],
    steps := [.stateObservationSetup, .supplyObservationCalculation,
      .supplySeedCalculation, .supplyClusterAlternative,
      .stateClusterComparison, .supplyDecelerationCalculation,
      .deriveObservationConclusion],
    outputs := [.observationConclusion] }

def conclusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedConclusion, kind := .prospectusConclusion,
    dependsOn := [.coldGasModel, .sphericalCollapse,
      .analyticMassSpectrum, .selfSimilarScaling,
      .numericalExperiments, .noteAddedInProofCorrection,
      .observationalAssessment],
    steps := [.stateScope, .assembleFinalConclusion],
    outputs := [.scope, .finalConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [coldGasRoute, collapseRoute, analyticRoute, selfSimilarityRoute,
    numericalRoute, proofCorrectionRoute, observationalRoute,
    conclusionRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Press and Schechter's self-similar gravitational condensation (1974)"
    sources :=
      [originalPaper 425 "complete original journal article, pp. 425-438"]
    claims := claims
    steps := steps
    mainConclusion := .finalConclusion }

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
    coldGasRoute.dependsOn = [] ∧
      collapseRoute.dependsOn = [.coldGasModel] ∧
      analyticRoute.dependsOn = [] ∧
      selfSimilarityRoute.dependsOn = [.analyticMassSpectrum] ∧
      numericalRoute.dependsOn = [] ∧
      proofCorrectionRoute.dependsOn =
        [.selfSimilarScaling, .numericalExperiments] ∧
      observationalRoute.dependsOn =
        [.noteAddedInProofCorrection] ∧
      conclusionRoute.dependsOn =
        [.coldGasModel, .sphericalCollapse,
          .analyticMassSpectrum, .selfSimilarScaling,
          .numericalExperiments, .noteAddedInProofCorrection,
          .observationalAssessment] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds coldGasRoute = [] ∧
      routedArgument.routeDependencyIds collapseRoute =
        [.coldGasModel] ∧
      routedArgument.routeDependencyIds analyticRoute = [] ∧
      routedArgument.routeDependencyIds selfSimilarityRoute =
        [.analyticMassSpectrum] ∧
      routedArgument.routeDependencyIds numericalRoute = [] ∧
      routedArgument.routeDependencyIds proofCorrectionRoute =
        [.selfSimilarScaling, .numericalExperiments,
          .analyticMassSpectrum] ∧
      routedArgument.routeDependencyIds observationalRoute =
        [.noteAddedInProofCorrection, .selfSimilarScaling,
          .numericalExperiments, .analyticMassSpectrum] ∧
      routedArgument.routeDependencyIds conclusionRoute =
        [.coldGasModel, .sphericalCollapse, .analyticMassSpectrum,
          .selfSimilarScaling, .numericalExperiments,
          .noteAddedInProofCorrection, .observationalAssessment] := by
  decide

theorem local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateGasScope =
        some ([], .gasScope) ∧
      argument.stepRule? .stateCollapseSetup =
        some ([], .collapseSetup) ∧
      argument.stepRule? .stateCountingSetup =
        some ([], .countingSetup) ∧
      argument.stepRule? .stateSimulationSetup =
        some ([], .simulationSetup) ∧
      argument.stepRule? .stateSimulationScope =
        some ([], .simulationScope) ∧
      argument.stepRule? .stateObservationSetup =
        some ([], .observationSetup) ∧
      argument.stepRule? .stateClusterComparison =
        some ([], .clusterComparison) ∧
      argument.stepRule? .stateScope =
        some ([], .scope) := by
  native_decide

-- These implication-shaped propositions are source-supplied contracts.
-- Result steps apply them to selected inputs and predecessor outputs.
theorem early_calculation_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyParticleIdentification =
        some ([], .particleRule) ∧
      argument.stepRule? .supplyCollapseCalculation =
        some ([], .collapseCalculation) ∧
      argument.stepRule? .supplyVirializationBridge =
        some ([], .virializationBridge) ∧
      argument.stepRule? .supplyGaussianCalculation =
        some ([], .gaussianCalculation) ∧
      argument.stepRule? .supplyAccretionCorrection =
        some ([], .accretionCorrection) ∧
      argument.stepRule? .supplySpectrumCalculation =
        some ([], .spectrumCalculation) ∧
      argument.stepRule? .supplyMomentCalculation =
        some ([], .momentCalculation) ∧
      argument.stepRule? .supplySimilarityBridge =
        some ([], .similarityBridge) := by
  native_decide

theorem late_calculation_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyScaling =
        some ([], .scaling) ∧
      argument.stepRule? .supplySimulationCalculation =
        some ([], .simulationCalculation) ∧
      argument.stepRule? .supplyProofCorrection =
        some ([], .proofCorrectionCalculation) ∧
      argument.stepRule? .supplyObservationCalculation =
        some ([], .observationCalculation) ∧
      argument.stepRule? .supplySeedCalculation =
        some ([], .seedCalculation) ∧
      argument.stepRule? .supplyClusterAlternative =
        some ([], .clusterAlternative) ∧
      argument.stepRule? .supplyDecelerationCalculation =
        some ([], .decelerationCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveGasModel =
        some ([.gasScope, .particleRule], .gasModel) ∧
      argument.stepRule? .deriveBoundObject =
        some ([.collapseSetup, .collapseCalculation, .particleRule,
          .virializationBridge], .boundObject) ∧
      argument.stepRule? .realizeSharedCriterion =
        some ([.collapseSetup, .collapseCalculation],
          .sharedCriterion) ∧
      argument.stepRule? .deriveAnalyticSpectrum =
        some ([.countingSetup, .gaussianCalculation,
          .accretionCorrection, .spectrumCalculation],
          .analyticSpectrum) ∧
      argument.stepRule? .retainAnalyticSpectrumFormulaPackage =
        some ([.analyticSpectrum], .analyticFormula) ∧
      argument.stepRule? .realizeSharedAbundance =
        some ([.countingSetup, .gaussianCalculation,
          .accretionCorrection, .spectrumCalculation],
          .sharedAbundance) := by
  native_decide

theorem analytic_route_exposes_source_formula_package :
    analyticRoute.steps =
        [.stateCountingSetup, .supplyGaussianCalculation,
          .supplyAccretionCorrection, .supplySpectrumCalculation,
          .deriveAnalyticSpectrum, .retainAnalyticSpectrumFormulaPackage,
          .realizeSharedAbundance] ∧
      analyticRoute.outputs =
        [.analyticFormula, .analyticSpectrum, .sharedAbundance] ∧
      argument.stepRule? .retainAnalyticSpectrumFormulaPackage =
        some ([.analyticSpectrum], .analyticFormula) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSelfSimilarity =
        some ([.analyticSpectrum, .momentCalculation,
          .similarityBridge, .scaling], .selfSimilar) ∧
      argument.stepRule? .deriveNumericalConclusion =
        some ([.simulationSetup, .simulationCalculation,
          .simulationScope], .numericalConclusion) ∧
      argument.stepRule? .deriveProofCorrection =
        some ([.selfSimilar, .numericalConclusion,
          .proofCorrectionCalculation], .proofCorrection) ∧
      argument.stepRule? .deriveObservationConclusion =
        some ([.proofCorrection, .selfSimilar, .observationSetup,
          .observationCalculation, .seedCalculation,
          .clusterAlternative, .clusterComparison,
          .decelerationCalculation], .observationConclusion) ∧
      argument.stepRule? .assembleFinalConclusion =
        some ([.gasModel, .boundObject, .analyticSpectrum,
          .selfSimilar, .numericalConclusion, .proofCorrection,
          .observationConclusion, .scope], .finalConclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .boundObject .supplyParticleIdentification ∧
      argument.ClaimReliesOnStep
        .selfSimilar .deriveAnalyticSpectrum ∧
      argument.ClaimReliesOnStep
        .proofCorrection .deriveSelfSimilarity ∧
      argument.ClaimReliesOnStep
        .proofCorrection .deriveNumericalConclusion ∧
      argument.ClaimReliesOnStep
        .observationConclusion .deriveProofCorrection ∧
      argument.ClaimReliesOnStep
        .observationConclusion .deriveSelfSimilarity ∧
      argument.ClaimReliesOnStep
        .finalConclusion .deriveGasModel ∧
      argument.ClaimReliesOnStep
        .finalConclusion .deriveBoundObject ∧
      argument.ClaimReliesOnStep
        .finalConclusion .deriveAnalyticSpectrum ∧
      argument.ClaimReliesOnStep
        .finalConclusion .deriveSelfSimilarity ∧
      argument.ClaimReliesOnStep
        .finalConclusion .deriveNumericalConclusion ∧
      argument.ClaimReliesOnStep
        .finalConclusion .deriveProofCorrection ∧
      argument.ClaimReliesOnStep
        .finalConclusion .deriveObservationConclusion := by
  native_decide

theorem analytic_spectrum_retains_imported_calculations :
    argument.ClaimReliesOnJustification
      .analyticSpectrum .importedResult := by
  decide

theorem accretion_correction_is_separate_from_gaussian_tail :
    argument.stepRule? .supplyAccretionCorrection =
      some ([], .accretionCorrection) := by
  native_decide

theorem numerical_conclusion_retains_author_qualification :
    argument.ClaimReliesOnJustification
      .numericalConclusion .authorExpectation := by
  decide

theorem proof_correction_retains_imported_status :
    argument.ClaimReliesOnJustification
      .proofCorrection .importedResult := by
  decide

theorem observational_assessment_consumes_proof_correction :
    argument.ClaimReliesOnStep
      .observationConclusion .deriveProofCorrection := by
  decide

theorem observation_conclusion_retains_controlled_comparison :
    argument.ClaimReliesOnJustification
      .observationConclusion .controlledApproximation := by
  decide

theorem final_conclusion_retains_open_scope :
    argument.ClaimReliesOnJustification
      .finalConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.PressSchechter1974
