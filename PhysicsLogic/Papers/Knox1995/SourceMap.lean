import PhysicsLogic.Logic.Route

/-!
# Knox 1995 Source Map

This auxiliary module records provenance, paper order, and epistemic status
for Knox's original arXiv v1 manuscript. Physical semantics and checked
deductions remain in `PhysicsLogic.Papers.Knox1995`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Knox1995

open PhysicsLogic.Logic

inductive Atom where
  | inflationaryObservableSetup
  | inflationarySpectrumCalculation
  | powerLawObservableDescription
  | ensembleQuadrupoleDistinction

  | singleSkyEstimatorSetup
  | estimatorVarianceCalculation
  | unbiasedChiSquareEstimator
  | positiveNoiseFreeSamplingVariance
  | estimatorVarianceFormulaPackage
  | cosmicVarianceConclusion
  | noExactEnsembleRecovery

  | angularResolutionSetup
  | angularResolutionCalculation
  | noWorseAtEveryMultipole
  | strictlyBetterAtHighMultipoles
  | largerBeamSynthesis
  | foregroundQualification

  | likelihoodForecastSetup
  | likelihoodRecoveryCalculation
  | scopedParameterPrecision
  | pivotAmplitudeDecorrelation

  | consistencyTestSetup
  | consistencyTestCalculation
  | lowestOrderConsistencyRelation
  | limitedTensorLeverArm
  | zeroTiltNotDistinguished
  | significantDeviationNeeded

  | cosmologicalCorrectionSetup
  | cosmologicalCorrectionCalculation
  | scalarTensorResponseDifference
  | numericalCorrectionFactors
  | correctedConsistencyRelation

  | cosmicConfusionSetup
  | cosmicConfusionCalculation
  | nuisanceDominatesTiltPrecision
  | nuisanceDominatesRatioPrecision
  | conditionalSatelliteCapability
  | higherMultipolesMayLiftDegeneracy
deriving DecidableEq, Repr

inductive ClaimId where
  | observableSetup
  | spectrumCalculation
  | powerLawDescription
  | ensembleDistinction

  | skySetup
  | varianceCalculation
  | estimatorDistribution
  | residualVariance
  | estimatorFormula
  | cosmicVariance
  | noExactRecovery

  | resolutionSetup
  | resolutionCalculation
  | allMultipolePrecision
  | highMultipolePrecision
  | beamSynthesis
  | foregroundScope

  | likelihoodSetup
  | likelihoodCalculation
  | statisticalPrecision
  | pivotDecorrelation

  | consistencySetup
  | consistencyCalculation
  | lowestOrderRelation
  | limitedLeverArm
  | noZeroTiltDistinction
  | falsificationRequirement

  | correctionSetup
  | correctionCalculation
  | responseDifference
  | correctionFactors
  | correctedRelation

  | confusionSetup
  | confusionCalculation
  | tiltConfusion
  | ratioConfusion
  | conditionalCapability
  | degeneracyOutlook
deriving DecidableEq, Repr

inductive StepId where
  | stateObservableSetup
  | stateSpectrumCalculation
  | derivePowerLawDescription
  | deriveEnsembleDistinction

  | stateSkySetup
  | stateVarianceCalculation
  | deriveEstimatorDistribution
  | deriveResidualVariance
  | retainEstimatorFormulaPackage
  | identifyCosmicVariance
  | excludeExactRecovery

  | stateResolutionSetup
  | stateResolutionCalculation
  | deriveAllMultipolePrecision
  | deriveHighMultipolePrecision
  | deriveBeamSynthesis
  | retainForegroundScope

  | stateLikelihoodSetup
  | stateLikelihoodCalculation
  | deriveStatisticalPrecision
  | derivePivotDecorrelation

  | stateConsistencySetup
  | stateConsistencyCalculation
  | retainLowestOrderRelation
  | deriveLimitedLeverArm
  | deriveNoZeroTiltDistinction
  | deriveFalsificationRequirement

  | stateCorrectionSetup
  | stateCorrectionCalculation
  | deriveResponseDifference
  | deriveCorrectionFactors
  | deriveCorrectedRelation

  | stateConfusionSetup
  | stateConfusionCalculation
  | deriveTiltConfusion
  | deriveRatioConfusion
  | deriveConditionalCapability
  | retainDegeneracyOutlook
deriving DecidableEq, Repr

inductive RouteId where
  | spectraAndObservables
  | cosmicVariance
  | experimentDesign
  | likelihoodRecovery
  | consistencyTest
  | cosmologicalCorrection
  | confusionAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | inflationaryParameterization
  | singleRealizationEstimator
  | fixedWeightInstrumentComparison
  | conditionalLikelihoodForecast
  | limitedConsistencyTest
  | numericalCosmologicalCorrection
  | nuisanceParameterQualification
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "L. Knox, Determination of Inflationary Observables by Cosmic Microwave Background Anisotropy Experiments (1995), original astro-ph/9504054v1"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("author manuscript p. " ++ toString number ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .observableSetup .inflationaryObservableSetup .setupPremise
      [page 2
        "inflationary scalar and tensor primordial spectra and fixed cosmological parameters",
       page 4 "benchmark cosmological model and forecast assumptions"],
    paperClaim .spectrumCalculation .inflationarySpectrumCalculation
      .intermediate
      [page 2
        "power-law parameterization of scalar and tensor spectra, equation (1)"
        .reconstructedStep],
    paperClaim .powerLawDescription .powerLawObservableDescription
      .mainConclusion
      [page 2 "four inflationary observables and near scale invariance"],
    paperClaim .ensembleDistinction .ensembleQuadrupoleDistinction
      .mainConclusion
      [page 3
        "scalar and tensor quadrupoles are ensemble expectation values, not the actual measured sky quadrupole"],

    paperClaim .skySetup .singleSkyEstimatorSetup .setupPremise
      [page 3 "one sky is a single realization of the ensemble",
       page 5 "spherical harmonics and ensemble angular-power spectrum",
       page 6
        "Gaussian underlying perturbations make the angular-power spectrum sufficient for the statistical predictions",
       page 6
        "the quadrupole has 2l+1=5 independent isotropic harmonic modes as a special case of general l>=2; equation (3) retains the temperature-variance contribution (2l+1) C_l W_l/(4 pi); equal two-point power without Gaussianity does not fix fourth moments"
        .reconstructedStep,
       page 7
        "full-sky pixelized map, Gaussian beam, and noise-free limiting case"],
    paperClaim .varianceCalculation .estimatorVarianceCalculation
      .intermediate
      [page 8
        "typed estimator distribution, equations (4)-(5), and explicit noise-free variance package"
        .reconstructedStep,
       page 25
        "appendix derivation of the estimator distribution and variance begins with equations (23)-(27)",
       page 26
        "appendix derivation completes the estimator variance through equation (33)",
       page 26
        "equation (31) retains V=(2l+1)(C_l_est+w^-1 exp(l^2 sigma_b^2))/(C_l+w^-1 exp(l^2 sigma_b^2)), with n=2l+1=5 at the quadrupole"
        .reconstructedStep],
    paperClaim .estimatorDistribution .unbiasedChiSquareEstimator
      .intermediate
      [page 8 "unbiased estimator with chi-square sampling distribution"],
    paperClaim .residualVariance .positiveNoiseFreeSamplingVariance
      .mainConclusion
      [page 8
        "nonzero sampling variance remains when detector noise vanishes, equation (4)"],
    paperClaim .estimatorFormula .estimatorVarianceFormulaPackage
      .intermediate
      [page 8
        "retain the selected equation-(4)/(5) estimator-variance, relative-uncertainty, and noise-free-limit formula package"],
    paperClaim .cosmicVariance .cosmicVarianceConclusion .mainConclusion
      [page 8 "full-sky sampling variance is cosmic variance"],
    paperClaim .noExactRecovery .noExactEnsembleRecovery .mainConclusion
      [page 3
        "each multipole coefficient set is one Gaussian realization rather than the ensemble value"
        .reconstructedStep],

    paperClaim .resolutionSetup .angularResolutionSetup .setupPremise
      [page 7
        "compare Gaussian beams at fixed observing weight and full-sky coverage",
       page 7
        "sigma_pix^2=s^2/t_pix and w=(sigma_pix^2 Omega_pix)^-1; equal detector weight does not imply equal pixel noise"
        .directStatement],
    paperClaim .resolutionCalculation .angularResolutionCalculation
      .intermediate
      [page 7
        "beam-deconvolved variance comparison at fixed weight, equation (5)"
        .reconstructedStep,
       page 8
        "at l=2,C_l=w=1 the zero-width beam variance is 8/5 and the unit-width variance is (2/5)(1+exp(4))^2"
        .reconstructedStep],
    paperClaim .allMultipolePrecision .noWorseAtEveryMultipole
      .mainConclusion
      [page 7
        "reducing beam width decreases uncertainty for every multipole"],
    paperClaim .highMultipolePrecision .strictlyBetterAtHighMultipoles
      .mainConclusion
      [page 7 "high-multipole improvement can be dramatic"],
    paperClaim .beamSynthesis .largerBeamSynthesis .evidence
      [page 9
        "a broader beam can be synthesized from finer-resolution data"],
    paperClaim .foregroundScope .foregroundQualification .intermediate
      [page 8
        "multifrequency foreground separation degrades effective noise",
       page 9
        "realistic frequency and spatial foreground correlations are outside the calculation",
       page 10
        "foreground removal can increase scalar pixel variance and generate nonzero cross-pixel covariance even when the simplified model sets that covariance to zero"
        .directStatement],

    paperClaim .likelihoodSetup .likelihoodForecastSetup .setupPremise
      [page 10
        "full-sky likelihood analysis with benchmark cosmology held fixed"],
    paperClaim .likelihoodCalculation .likelihoodRecoveryCalculation
      .intermediate
      [page 10
        "likelihood, simulated annealing, grid check, and Monte Carlo recovery, equation (6)"
        .reconstructedStep,
       page 26
        "equations (31)-(32) retain n=2l+1 real Gaussian degrees of freedom, the affine estimator variable, support C_l_est >= -w^-1 exp(l^2 sigma_b^2), and the density's explicit Jacobian normalization; the quadrupole is the special n=5 case"
        .reconstructedStep],
    paperClaim .statisticalPrecision .scopedParameterPrecision
      .mainConclusion
      [page 12
        "20 arcminute forecast for scalar tilt, tensor ratio, and pivot amplitude",
       page 17 "Table 1 and analytic precision estimates, equations (7)-(12)"],
    paperClaim .pivotDecorrelation .pivotAmplitudeDecorrelation .evidence
      [page 13
        "pivot amplitude chosen to be nearly uncorrelated with scalar tilt"],

    paperClaim .consistencySetup .consistencyTestSetup .setupPremise
      [page 17
        "lowest-order inflationary relation r = -7 n_T and r = 1 test case, equation (13)"],
    paperClaim .consistencyCalculation .consistencyTestCalculation
      .intermediate
      [page 18
        "tensor-tilt likelihood and uncertainty calculation, equation (14)"
        .reconstructedStep],
    paperClaim .lowestOrderRelation .lowestOrderConsistencyRelation
      .mainConclusion
      [page 17 "lowest-order relation r = -7 n_T, equation (13)"],
    paperClaim .limitedLeverArm .limitedTensorLeverArm .intermediate
      [page 18 "small angular-scale lever arm for tensor anisotropy"],
    paperClaim .noZeroTiltDistinction .zeroTiltNotDistinguished
      .mainConclusion
      [page 18
        "for r not much larger than one, n_T = -r/7 need not be distinguishable from zero"],
    paperClaim .falsificationRequirement .significantDeviationNeeded
      .interpretation
      [page 19
        "a significant nonzero tensor tilt is needed for a useful consistency test",
       page 20 "next-order relation, equation (15)"],

    paperClaim .correctionSetup .cosmologicalCorrectionSetup .setupPremise
      [page 20
        "nonzero cosmological constant and late integrated Sachs-Wolfe contribution"],
    paperClaim .correctionCalculation .cosmologicalCorrectionCalculation
      .intermediate
      [page 21
        "Boltzmann-code calculation of scalar and tensor correction factors"
        .reconstructedStep,
       page 21
        "f_S=(Q_S(Omega_Lambda)/Q_S(0))^2 and f_T=(Q_T(Omega_Lambda)/Q_T(0))^2 remain separate before equation (16) uses f_T/f_S"
        .directStatement],
    paperClaim .responseDifference .scalarTensorResponseDifference
      .mainConclusion
      [page 20
        "cosmological constant changes low-l scalar anisotropy much more than tensor anisotropy"],
    paperClaim .correctionFactors .numericalCorrectionFactors .evidence
      [page 21 "numerically computed correction factors shown in Figure 8"],
    paperClaim .correctedRelation .correctedConsistencyRelation
      .mainConclusion
      [page 21
        "corrected relation r = -7 [f_T(Omega_Lambda)/f_S(Omega_Lambda)] n_T, equation (16)"],

    paperClaim .confusionSetup .cosmicConfusionSetup .setupPremise
      [page 21
        "forecast had assumed zero uncertainty in nuisance cosmological parameters"],
    paperClaim .confusionCalculation .cosmicConfusionCalculation
      .intermediate
      [page 22
        "parameter shifts and degeneracy estimates, equations (17)-(22)"
        .reconstructedStep,
       page 22
        "equations (17)-(18) retain delta n_S=(1/4) delta(Omega_b h^2)/(Omega_b h^2) and delta r=(13/10) delta(Omega_b h^2)/(Omega_b h^2)"
        .reconstructedStep],
    paperClaim .tiltConfusion .nuisanceDominatesTiltPrecision
      .mainConclusion
      [page 22
        "then-current cosmological uncertainty can dominate the scalar-tilt forecast"],
    paperClaim .ratioConfusion .nuisanceDominatesRatioPrecision
      .mainConclusion
      [page 22
        "nuisance uncertainty also limits tensor-ratio determination"],
    paperClaim .conditionalCapability .conditionalSatelliteCapability
      .mainConclusion
      [page 24
        "satellite precision claims are conditional on foreground and cosmological-parameter control"],
    paperClaim .degeneracyOutlook .higherMultipolesMayLiftDegeneracy
      .intermediate
      [page 24
        "preliminary expectation that higher multipoles may lift parameter degeneracies"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateObservableSetup, premises := [],
      conclusion := .observableSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateSpectrumCalculation, premises := [],
      conclusion := .spectrumCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePowerLawDescription,
      premises := [.observableSetup, .spectrumCalculation],
      conclusion := .powerLawDescription, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEnsembleDistinction,
      premises := [.observableSetup, .spectrumCalculation],
      conclusion := .ensembleDistinction,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSkySetup, premises := [],
      conclusion := .skySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateVarianceCalculation, premises := [],
      conclusion := .varianceCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveEstimatorDistribution,
      premises := [.skySetup, .varianceCalculation],
      conclusion := .estimatorDistribution, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveResidualVariance,
      premises := [.skySetup, .varianceCalculation],
      conclusion := .residualVariance, inference := .computation,
      justification := .paperDerivation },
    { id := .retainEstimatorFormulaPackage,
      premises := [.skySetup, .varianceCalculation],
      conclusion := .estimatorFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .identifyCosmicVariance,
      premises := [.skySetup, .varianceCalculation],
      conclusion := .cosmicVariance, inference := .logicalComposition,
      justification := .definition },
    { id := .excludeExactRecovery,
      premises := [.skySetup, .varianceCalculation],
      conclusion := .noExactRecovery, inference := .obstruction,
      justification := .logicalRule },

    { id := .stateResolutionSetup, premises := [],
      conclusion := .resolutionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateResolutionCalculation, premises := [],
      conclusion := .resolutionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveAllMultipolePrecision,
      premises := [.resolutionSetup, .resolutionCalculation],
      conclusion := .allMultipolePrecision, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHighMultipolePrecision,
      premises := [.resolutionSetup, .resolutionCalculation],
      conclusion := .highMultipolePrecision, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveBeamSynthesis,
      premises := [.resolutionSetup, .resolutionCalculation],
      conclusion := .beamSynthesis, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .retainForegroundScope,
      premises := [.resolutionSetup, .resolutionCalculation],
      conclusion := .foregroundScope, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateLikelihoodSetup, premises := [],
      conclusion := .likelihoodSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateLikelihoodCalculation, premises := [],
      conclusion := .likelihoodCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveStatisticalPrecision,
      premises := [.likelihoodSetup, .likelihoodCalculation],
      conclusion := .statisticalPrecision, inference := .computation,
      justification := .controlledApproximation },
    { id := .derivePivotDecorrelation,
      premises := [.likelihoodSetup, .likelihoodCalculation],
      conclusion := .pivotDecorrelation, inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .stateConsistencySetup, premises := [],
      conclusion := .consistencySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateConsistencyCalculation, premises := [],
      conclusion := .consistencyCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainLowestOrderRelation, premises := [.consistencySetup],
      conclusion := .lowestOrderRelation, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveLimitedLeverArm,
      premises := [.consistencySetup, .consistencyCalculation],
      conclusion := .limitedLeverArm, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNoZeroTiltDistinction,
      premises := [.consistencySetup, .consistencyCalculation],
      conclusion := .noZeroTiltDistinction, inference := .obstruction,
      justification := .controlledApproximation },
    { id := .deriveFalsificationRequirement,
      premises := [.consistencySetup, .consistencyCalculation],
      conclusion := .falsificationRequirement,
      inference := .interpretation,
      justification := .interpretiveInference },

    { id := .stateCorrectionSetup, premises := [],
      conclusion := .correctionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCorrectionCalculation, premises := [],
      conclusion := .correctionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveResponseDifference,
      premises := [.correctionSetup],
      conclusion := .responseDifference, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveCorrectionFactors,
      premises := [.correctionSetup, .correctionCalculation],
      conclusion := .correctionFactors, inference := .evidentialSupport,
      justification := .deferredCalculation },
    { id := .deriveCorrectedRelation,
      premises := [.correctionSetup, .correctionCalculation],
      conclusion := .correctedRelation, inference := .computation,
      justification := .paperDerivation },

    { id := .stateConfusionSetup, premises := [],
      conclusion := .confusionSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateConfusionCalculation, premises := [],
      conclusion := .confusionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveTiltConfusion,
      premises := [.confusionSetup, .confusionCalculation],
      conclusion := .tiltConfusion, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveRatioConfusion,
      premises := [.confusionSetup, .confusionCalculation],
      conclusion := .ratioConfusion, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveConditionalCapability,
      premises := [.statisticalPrecision, .confusionSetup,
        .confusionCalculation],
      conclusion := .conditionalCapability,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainDegeneracyOutlook,
      premises := [.confusionSetup, .confusionCalculation],
      conclusion := .degeneracyOutlook,
      inference := .logicalComposition,
      justification := .authorExpectation }
  ]

def stepSources : StepId → List SourceRef
  | .stateObservableSetup =>
      [page 2 "state the inflationary spectrum setup" .reconstructedStep]
  | .stateSpectrumCalculation =>
      [page 2 "supply equation (1) and parameter definitions"
        .reconstructedStep]
  | .derivePowerLawDescription =>
      [page 2 "extract the four observables" .reconstructedStep]
  | .deriveEnsembleDistinction =>
      [page 3 "separate ensemble quadrupoles from one sky"
        .reconstructedStep]
  | .stateSkySetup =>
      [page 3 "state the one-sky realization premise" .reconstructedStep,
       page 5 "state the spherical-harmonic ensemble observable"
        .reconstructedStep,
       page 7 "state the full-sky Gaussian-beam estimator setup"
        .reconstructedStep]
  | .stateVarianceCalculation =>
      [page 8
        "supply typed equations (4)-(5) and the explicit noise-free limit"
        .reconstructedStep,
       page 26 "supply appendix equation (33)" .reconstructedStep]
  | .deriveEstimatorDistribution =>
      [page 8 "derive unbiased chi-square sampling" .reconstructedStep]
  | .deriveResidualVariance =>
      [page 8 "take the detector-noise-free limit" .reconstructedStep]
  | .retainEstimatorFormulaPackage =>
      [page 8
        "retain the selected equation-(4)/(5) estimator formula package"
        .reconstructedStep]
  | .identifyCosmicVariance =>
      [page 8 "name full-sky sampling variance cosmic variance"
        .reconstructedStep]
  | .excludeExactRecovery =>
      [page 3 "apply distinct-realization reasoning" .reconstructedStep]
  | .stateResolutionSetup =>
      [page 7 "fix total detector weight and compare beams"
        .reconstructedStep]
  | .stateResolutionCalculation =>
      [page 7 "evaluate the beam-dependent variance" .reconstructedStep]
  | .deriveAllMultipolePrecision =>
      [page 7 "derive nonworse precision at every l" .reconstructedStep]
  | .deriveHighMultipolePrecision =>
      [page 7 "derive strict high-l gain" .reconstructedStep]
  | .deriveBeamSynthesis =>
      [page 9 "use beam synthesis argument" .reconstructedStep]
  | .retainForegroundScope =>
      [page 8 "retain simplified foreground qualification"
        .reconstructedStep]
  | .stateLikelihoodSetup =>
      [page 10 "state fixed-cosmology likelihood forecast"
        .reconstructedStep]
  | .stateLikelihoodCalculation =>
      [page 10 "supply likelihood and simulation calculation"
        .reconstructedStep]
  | .deriveStatisticalPrecision =>
      [page 12 "derive reported uncertainties" .reconstructedStep]
  | .derivePivotDecorrelation =>
      [page 13 "derive pivot decorrelation" .reconstructedStep]
  | .stateConsistencySetup =>
      [page 17 "state r = -7 n_T and test point" .reconstructedStep]
  | .stateConsistencyCalculation =>
      [page 18 "supply tensor-tilt uncertainty calculation"
        .reconstructedStep]
  | .retainLowestOrderRelation =>
      [page 17 "retain equation (13)" .reconstructedStep]
  | .deriveLimitedLeverArm =>
      [page 18 "identify limited tensor leverage" .reconstructedStep]
  | .deriveNoZeroTiltDistinction =>
      [page 18 "compare predicted tilt with zero" .reconstructedStep]
  | .deriveFalsificationRequirement =>
      [page 19 "interpret the likelihood as a test requirement"
        .reconstructedStep]
  | .stateCorrectionSetup =>
      [page 20 "state nonzero cosmological-constant effects"
        .reconstructedStep]
  | .stateCorrectionCalculation =>
      [page 21 "supply Boltzmann-code correction factors"
        .reconstructedStep]
  | .deriveResponseDifference =>
      [page 20 "separate scalar and tensor low-l response"
        .reconstructedStep]
  | .deriveCorrectionFactors =>
      [page 21 "derive Figure 8 factors" .reconstructedStep]
  | .deriveCorrectedRelation =>
      [page 21 "derive equation (16) with its minus sign"
        .reconstructedStep]
  | .stateConfusionSetup =>
      [page 21 "relax zero nuisance-parameter uncertainty"
        .reconstructedStep]
  | .stateConfusionCalculation =>
      [page 22 "supply equations (17)-(22)" .reconstructedStep]
  | .deriveTiltConfusion =>
      [page 22 "compare nuisance shifts with Delta n_S"
        .reconstructedStep]
  | .deriveRatioConfusion =>
      [page 22 "compare nuisance shifts with Delta r"
        .reconstructedStep]
  | .deriveConditionalCapability =>
      [page 24 "qualify the satellite forecast" .reconstructedStep]
  | .retainDegeneracyOutlook =>
      [page 24 "retain preliminary higher-l expectation"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def spectraAndObservablesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spectraAndObservables
    kind := .inflationaryParameterization
    dependsOn := []
    steps :=
      [.stateObservableSetup, .stateSpectrumCalculation,
        .derivePowerLawDescription, .deriveEnsembleDistinction]
    outputs := [.powerLawDescription, .ensembleDistinction] }

def cosmicVarianceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cosmicVariance
    kind := .singleRealizationEstimator
    dependsOn := []
    steps :=
      [.stateSkySetup, .stateVarianceCalculation,
        .deriveEstimatorDistribution, .deriveResidualVariance,
        .retainEstimatorFormulaPackage, .identifyCosmicVariance,
        .excludeExactRecovery]
    outputs :=
      [.estimatorDistribution, .residualVariance, .estimatorFormula,
        .cosmicVariance, .noExactRecovery] }

def experimentDesignRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .experimentDesign
    kind := .fixedWeightInstrumentComparison
    dependsOn := []
    steps :=
      [.stateResolutionSetup, .stateResolutionCalculation,
        .deriveAllMultipolePrecision, .deriveHighMultipolePrecision,
        .deriveBeamSynthesis, .retainForegroundScope]
    outputs :=
      [.allMultipolePrecision, .highMultipolePrecision,
        .beamSynthesis, .foregroundScope] }

def likelihoodRecoveryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .likelihoodRecovery
    kind := .conditionalLikelihoodForecast
    dependsOn := []
    steps :=
      [.stateLikelihoodSetup, .stateLikelihoodCalculation,
        .deriveStatisticalPrecision, .derivePivotDecorrelation]
    outputs := [.statisticalPrecision, .pivotDecorrelation] }

def consistencyTestRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .consistencyTest
    kind := .limitedConsistencyTest
    dependsOn := []
    steps :=
      [.stateConsistencySetup, .stateConsistencyCalculation,
        .retainLowestOrderRelation, .deriveLimitedLeverArm,
        .deriveNoZeroTiltDistinction, .deriveFalsificationRequirement]
    outputs :=
      [.lowestOrderRelation, .limitedLeverArm,
        .noZeroTiltDistinction, .falsificationRequirement] }

def cosmologicalCorrectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .cosmologicalCorrection
    kind := .numericalCosmologicalCorrection
    dependsOn := []
    steps :=
      [.stateCorrectionSetup, .stateCorrectionCalculation,
        .deriveResponseDifference, .deriveCorrectionFactors,
        .deriveCorrectedRelation]
    outputs :=
      [.responseDifference, .correctionFactors, .correctedRelation] }

def confusionAndScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .confusionAndScope
    kind := .nuisanceParameterQualification
    dependsOn := [.likelihoodRecovery]
    steps :=
      [.stateConfusionSetup, .stateConfusionCalculation,
        .deriveTiltConfusion, .deriveRatioConfusion,
        .deriveConditionalCapability, .retainDegeneracyOutlook]
    outputs :=
      [.tiltConfusion, .ratioConfusion,
        .conditionalCapability, .degeneracyOutlook] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [spectraAndObservablesRoute, cosmicVarianceRoute, experimentDesignRoute,
    likelihoodRecoveryRoute, consistencyTestRoute,
    cosmologicalCorrectionRoute, confusionAndScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Knox's 1995 CMB inflationary-observable forecast"
    sources :=
      [originalPaper "complete original astro-ph/9504054v1 manuscript"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .conditionalCapability }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem cosmic_variance_route_exposes_estimator_formula_package :
    cosmicVarianceRoute.steps =
        [.stateSkySetup, .stateVarianceCalculation,
          .deriveEstimatorDistribution, .deriveResidualVariance,
          .retainEstimatorFormulaPackage, .identifyCosmicVariance,
          .excludeExactRecovery] ∧
      cosmicVarianceRoute.outputs =
        [.estimatorDistribution, .residualVariance, .estimatorFormula,
          .cosmicVariance, .noExactRecovery] ∧
      argument.stepRule? .retainEstimatorFormulaPackage =
        some ([.skySetup, .varianceCalculation], .estimatorFormula) := by
  decide

theorem routes_have_exact_predecessor_graph :
    spectraAndObservablesRoute.dependsOn = [] ∧
      cosmicVarianceRoute.dependsOn = [] ∧
      experimentDesignRoute.dependsOn = [] ∧
      likelihoodRecoveryRoute.dependsOn = [] ∧
      consistencyTestRoute.dependsOn = [] ∧
      cosmologicalCorrectionRoute.dependsOn = [] ∧
      confusionAndScopeRoute.dependsOn = [.likelihoodRecovery] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds spectraAndObservablesRoute = [] ∧
      routedArgument.routeDependencyIds cosmicVarianceRoute = [] ∧
      routedArgument.routeDependencyIds experimentDesignRoute = [] ∧
      routedArgument.routeDependencyIds likelihoodRecoveryRoute = [] ∧
      routedArgument.routeDependencyIds consistencyTestRoute = [] ∧
      routedArgument.routeDependencyIds cosmologicalCorrectionRoute = [] ∧
      routedArgument.routeDependencyIds confusionAndScopeRoute =
        [.likelihoodRecovery] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    spectraAndObservablesRoute.outputs =
        [.powerLawDescription, .ensembleDistinction] ∧
      cosmicVarianceRoute.outputs =
        [.estimatorDistribution, .residualVariance, .estimatorFormula,
          .cosmicVariance, .noExactRecovery] ∧
      experimentDesignRoute.outputs =
        [.allMultipolePrecision, .highMultipolePrecision,
          .beamSynthesis, .foregroundScope] ∧
      likelihoodRecoveryRoute.outputs =
        [.statisticalPrecision, .pivotDecorrelation] ∧
      consistencyTestRoute.outputs =
        [.lowestOrderRelation, .limitedLeverArm,
          .noZeroTiltDistinction, .falsificationRequirement] ∧
      cosmologicalCorrectionRoute.outputs =
        [.responseDifference, .correctionFactors, .correctedRelation] ∧
      confusionAndScopeRoute.outputs =
        [.tiltConfusion, .ratioConfusion,
          .conditionalCapability, .degeneracyOutlook] := by
  native_decide

-- Setups and implication-valued calculations are paper-local source inputs.
-- Paper order is recorded by route order, while only the final confusion
-- route has a semantic predecessor: scoped likelihood precision.
theorem early_source_inputs_and_contracts_are_premise_free :
    argument.stepRule? .stateObservableSetup =
        some ([], .observableSetup) ∧
      argument.stepRule? .stateSpectrumCalculation =
        some ([], .spectrumCalculation) ∧
      argument.stepRule? .stateSkySetup =
        some ([], .skySetup) ∧
      argument.stepRule? .stateVarianceCalculation =
        some ([], .varianceCalculation) ∧
      argument.stepRule? .stateResolutionSetup =
        some ([], .resolutionSetup) ∧
      argument.stepRule? .stateResolutionCalculation =
        some ([], .resolutionCalculation) ∧
      argument.stepRule? .stateLikelihoodSetup =
        some ([], .likelihoodSetup) ∧
      argument.stepRule? .stateLikelihoodCalculation =
        some ([], .likelihoodCalculation) := by
  native_decide

theorem late_source_inputs_and_contracts_are_premise_free :
    argument.stepRule? .stateConsistencySetup =
        some ([], .consistencySetup) ∧
      argument.stepRule? .stateConsistencyCalculation =
        some ([], .consistencyCalculation) ∧
      argument.stepRule? .stateCorrectionSetup =
        some ([], .correctionSetup) ∧
      argument.stepRule? .stateCorrectionCalculation =
        some ([], .correctionCalculation) ∧
      argument.stepRule? .stateConfusionSetup =
        some ([], .confusionSetup) ∧
      argument.stepRule? .stateConfusionCalculation =
        some ([], .confusionCalculation) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .derivePowerLawDescription =
        some ([.observableSetup, .spectrumCalculation],
          .powerLawDescription) ∧
      argument.stepRule? .deriveEnsembleDistinction =
        some ([.observableSetup, .spectrumCalculation],
          .ensembleDistinction) ∧
      argument.stepRule? .deriveEstimatorDistribution =
        some ([.skySetup, .varianceCalculation],
          .estimatorDistribution) ∧
      argument.stepRule? .deriveResidualVariance =
        some ([.skySetup, .varianceCalculation], .residualVariance) ∧
      argument.stepRule? .retainEstimatorFormulaPackage =
        some ([.skySetup, .varianceCalculation], .estimatorFormula) ∧
      argument.stepRule? .identifyCosmicVariance =
        some ([.skySetup, .varianceCalculation], .cosmicVariance) ∧
      argument.stepRule? .excludeExactRecovery =
        some ([.skySetup, .varianceCalculation], .noExactRecovery) := by
  native_decide

theorem forecast_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveAllMultipolePrecision =
        some ([.resolutionSetup, .resolutionCalculation],
          .allMultipolePrecision) ∧
      argument.stepRule? .deriveHighMultipolePrecision =
        some ([.resolutionSetup, .resolutionCalculation],
          .highMultipolePrecision) ∧
      argument.stepRule? .deriveBeamSynthesis =
        some ([.resolutionSetup, .resolutionCalculation],
          .beamSynthesis) ∧
      argument.stepRule? .retainForegroundScope =
        some ([.resolutionSetup, .resolutionCalculation],
          .foregroundScope) ∧
      argument.stepRule? .deriveStatisticalPrecision =
        some ([.likelihoodSetup, .likelihoodCalculation],
          .statisticalPrecision) ∧
      argument.stepRule? .derivePivotDecorrelation =
        some ([.likelihoodSetup, .likelihoodCalculation],
          .pivotDecorrelation) := by
  native_decide

theorem consistency_and_correction_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainLowestOrderRelation =
        some ([.consistencySetup], .lowestOrderRelation) ∧
      argument.stepRule? .deriveLimitedLeverArm =
        some ([.consistencySetup, .consistencyCalculation],
          .limitedLeverArm) ∧
      argument.stepRule? .deriveNoZeroTiltDistinction =
        some ([.consistencySetup, .consistencyCalculation],
          .noZeroTiltDistinction) ∧
      argument.stepRule? .deriveFalsificationRequirement =
        some ([.consistencySetup, .consistencyCalculation],
          .falsificationRequirement) ∧
      argument.stepRule? .deriveResponseDifference =
        some ([.correctionSetup], .responseDifference) ∧
      argument.stepRule? .deriveCorrectionFactors =
        some ([.correctionSetup, .correctionCalculation],
          .correctionFactors) ∧
      argument.stepRule? .deriveCorrectedRelation =
        some ([.correctionSetup, .correctionCalculation],
          .correctedRelation) := by
  native_decide

theorem confusion_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveTiltConfusion =
        some ([.confusionSetup, .confusionCalculation],
          .tiltConfusion) ∧
      argument.stepRule? .deriveRatioConfusion =
        some ([.confusionSetup, .confusionCalculation],
          .ratioConfusion) ∧
      argument.stepRule? .deriveConditionalCapability =
        some ([.statisticalPrecision, .confusionSetup,
          .confusionCalculation], .conditionalCapability) ∧
      argument.stepRule? .retainDegeneracyOutlook =
        some ([.confusionSetup, .confusionCalculation],
          .degeneracyOutlook) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    confusionAndScopeRoute.dependsOn = [.likelihoodRecovery] ∧
      argument.stepRule? .deriveConditionalCapability =
        some ([.statisticalPrecision, .confusionSetup,
          .confusionCalculation], .conditionalCapability) := by
  native_decide

theorem noise_free_variance_depends_on_estimator_calculation :
    argument.ClaimReliesOnStep
        .residualVariance .stateVarianceCalculation ∧
      argument.ClaimReliesOnStep
        .estimatorFormula .stateVarianceCalculation ∧
      argument.ClaimReliesOnStep
        .noExactRecovery .stateVarianceCalculation := by
  decide

theorem forecast_precision_retains_fixed_cosmology_scope :
    argument.ClaimReliesOnJustification
        .statisticalPrecision .controlledApproximation := by
  decide

theorem corrected_relation_retains_numerical_calculation :
    argument.ClaimReliesOnJustification
        .correctedRelation .deferredCalculation := by
  decide

theorem final_capability_retains_confusion_and_expectation :
    argument.ClaimReliesOnJustification
        .conditionalCapability .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .degeneracyOutlook .authorExpectation := by
  decide

end PhysicsLogic.Papers.Knox1995
