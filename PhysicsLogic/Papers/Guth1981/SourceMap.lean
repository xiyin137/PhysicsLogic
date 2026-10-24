import PhysicsLogic.Logic.Route

/-!
# Guth 1981 Source Map

This auxiliary module records provenance and paper order for Guth's original
inflation paper. The physical semantics remain in
`PhysicsLogic.Papers.Guth1981`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Guth1981

open PhysicsLogic.Logic

inductive Atom where
  | standardModelSetup
  | standardProblemsCalculation
  | standardFlatnessSourceFormula
  | standardHorizonSourceFormula
  | disconnectedPrecursors
  | flatnessFineTuning
  | standardProblemTargetIdentification
  | horizonAndFlatnessProblems

  | entropyIncreaseSetup
  | entropyResolutionCalculation
  | entropyResolvesBothProblems
  | horizonMovedNotRemoved

  | falseVacuumSetup
  | falseVacuumMechanismCalculation
  | falseVacuumExpansionSourceFormula
  | negativePressureAndExponentialExpansion
  | reheatingAndEntropyProduction
  | actualNucleationSetup
  | actualPoissonBirthProcess
  | actualNucleationIntegration
  | actualNucleationSourceFormula
  | retainedNucleationSetup
  | retainedNucleationProcess
  | retainedNucleationCalculation
  | retainedNucleationSourceFormula
  | tunnelingNucleationFormula
  | tunnelingExpansionFormula
  | inflationaryMechanismResolvesProblems
  | hugeExpansionPlausibility

  | localPatchSetup
  | localSmoothingInputs
  | localPatchCalculation
  | localPatchBecomesObservedRegion
  | globalHomogeneityNotRequired

  | conservedQuantitySetup
  | conservedQuantityDilutionCalculation
  | conservedQuantityDiluted
  | baryonRecoverySetup
  | baryonRecoveryCalculation
  | baryonQualification

  | monopoleSetup
  | monopoleHorizonSourceFormula
  | strongTransitionMonopoleRevisionSourceFormula
  | monopoleProductionCalculation
  | monopoleSuppressionAndPressureForInflation
  | nucleationRateModelUncertainty

  | gracefulExitSetup
  | integratedNucleationApproximation
  | selectedSpatialAveraging
  | nearlyCompleteConvertedVolume
  | percolationRegimeExpectation
  | percolationCalculation
  | largeConvertedFractionWithoutPercolation
  | noPercolationAndFiniteClusters
  | clusterThermalizationCalculation
  | gracefulExitCalculation
  | noPercolationAndInsufficientThermalization
  | grossInhomogeneityAndNoSmoothExit
  | originalScenarioNonviable

  | modificationSetup
  | modificationAssessment
  | modificationEstablishmentRequirements
  | conditionalUniformBubbleExit
  | requiredTriggerUnestablished
  | omittedParticleProduction
  | viableModificationOpen
deriving DecidableEq, Repr

inductive ClaimId where
  | standardSetup
  | standardCalculation
  | flatnessFormula
  | standardFormula
  | causalDisconnection
  | fineTuning
  | problemIdentification
  | standardProblems

  | entropySetup
  | entropyCalculation
  | entropyResolution
  | displacedHorizon

  | vacuumSetup
  | vacuumCalculation
  | vacuumSourceFormula
  | acceleratedExpansion
  | reheatingEntropy
  | nucleationSetup
  | poissonBirthProcess
  | nucleationIntegration
  | nucleationSourceFormula
  | retainedNucleationSetup
  | retainedNucleationProcess
  | retainedNucleationCalculation
  | retainedNucleationFormula
  | tunnelingNucleationCalculation
  | tunnelingExpansionFormula
  | mechanismResolution
  | expansionPlausibility

  | patchSetup
  | smoothingInputs
  | patchCalculation
  | enlargedPatch
  | noGlobalHomogeneity

  | chargeSetup
  | dilutionCalculation
  | dilutedCharge
  | baryonSetup
  | baryonCalculation
  | baryonQualification

  | monopoleSetup
  | monopoleHorizonFormula
  | strongTransitionMonopoleRevisionFormula
  | monopoleCalculation
  | monopoleConclusion
  | rateUncertainty

  | exitSetup
  | integratedNucleationApproximation
  | selectedSpatialAveraging
  | nearlyCompleteConvertedVolume
  | percolationExpectation
  | percolationCalculation
  | volumeConnectivityDistinction
  | percolationOutcome
  | clusterCalculation
  | exitCalculation
  | clusterFailure
  | inhomogeneousExit
  | nonviableOriginalScenario

  | modificationSetup
  | modificationCalculation
  | modificationRequirements
  | conditionalRepair
  | triggerOpen
  | particleProductionOpen
  | modificationOpen
deriving DecidableEq, Repr

inductive StepId where
  | stateStandardSetup
  | stateStandardCalculation
  | retainStandardFlatnessFormula
  | retainStandardHorizonFormula
  | deriveCausalDisconnection
  | assessFineTuning
  | stateProblemIdentification
  | identifyStandardProblems

  | stateEntropySetup
  | stateEntropyCalculation
  | deriveEntropyResolution
  | retainDisplacedHorizon

  | stateVacuumSetup
  | stateVacuumCalculation
  | retainVacuumSourceFormula
  | deriveAcceleratedExpansion
  | deriveReheatingEntropy
  | stateNucleationSetup
  | statePoissonBirthProcess
  | stateNucleationIntegration
  | deriveNucleationSourceFormula
  | stateRetainedNucleationSetup
  | stateRetainedNucleationProcess
  | stateRetainedNucleationCalculation
  | deriveRetainedNucleationFormula
  | stateTunnelingNucleationCalculation
  | deriveTunnelingExpansionFormula
  | realizeProblemResolution
  | assessExpansionPlausibility

  | statePatchSetup
  | stateSmoothingInputs
  | statePatchCalculation
  | deriveEnlargedPatch
  | rejectGlobalHomogeneityRequirement

  | stateChargeSetup
  | stateDilutionCalculation
  | deriveDilutedCharge
  | stateBaryonSetup
  | stateBaryonCalculation
  | deriveBaryonQualification

  | stateMonopoleSetup
  | retainMonopoleHorizonFormula
  | retainStrongTransitionMonopoleRevisionFormula
  | stateMonopoleCalculation
  | deriveMonopoleConclusion
  | retainRateUncertainty

  | stateExitSetup
  | stateIntegratedNucleationApproximation
  | stateSelectedSpatialAveraging
  | deriveNearlyCompleteConvertedVolume
  | statePercolationExpectation
  | statePercolationCalculation
  | deriveVolumeConnectivityDistinction
  | derivePercolationOutcome
  | stateClusterCalculation
  | stateExitCalculation
  | deriveClusterFailure
  | deriveInhomogeneousExit
  | assessOriginalNonviability

  | stateModificationSetup
  | stateModificationCalculation
  | stateModificationRequirements
  | deriveConditionalRepair
  | retainTriggerObligation
  | retainParticleProductionOmission
  | retainModificationObligation
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. H. Guth, The Inflationary Universe: A Possible Solution to the Horizon and Flatness Problems (1981)"
    locator := locator
    relation := relation }

def preprintPage
    (page : Nat) (locator : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("original SLAC-PUB-2576 preprint p. " ++ toString page ++ ", " ++
      locator)
    relation

def atomClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [ atomClaim .standardSetup .standardModelSetup .setupPremise
      [preprintPage 2
        "sub-Planck initial conditions and homogeneous thermal initial state"
        .directStatement,
       preprintPage 5
        "adiabatic radiation-dominated Robertson-Walker model"
        .directStatement],
    atomClaim .standardCalculation .standardProblemsCalculation .intermediate
      [preprintPage 5 "standard-model equations and assumptions"
        .directStatement,
       preprintPage 8 "flatness and horizon calculations"
        .directStatement],
    atomClaim .flatnessFormula .standardFlatnessSourceFormula .intermediate
      [preprintPage 6
        "temperature Friedmann equation, equation (2.10)"
        .directStatement,
       preprintPage 7
        "curvature, entropy, and density bounds, equations (2.11)-(2.16)"
        .directStatement],
    atomClaim .standardFormula .standardHorizonSourceFormula .intermediate
      [preprintPage 8
        "radiation-era horizon formulas, equations (2.17)-(2.20)"
        .directStatement],
    atomClaim .causalDisconnection .disconnectedPrecursors .intermediate
      [preprintPage 3
        "observed region descends from roughly 10^83 disconnected regions"
        .directStatement],
    atomClaim .fineTuning .flatnessFineTuning .intermediate
      [preprintPage 4 "one-part-in-10^55 initial Hubble tuning"
        .directStatement,
       preprintPage 25
        "small conserved curvature parameter and plausibility qualification"
        .directStatement],
    atomClaim .problemIdentification
      .standardProblemTargetIdentification .setupPremise
      [preprintPage 4
        "names causal thermal uniformity as the horizon problem and initial Hubble tuning as the flatness problem"
        .directStatement],
    atomClaim .standardProblems .horizonAndFlatnessProblems .mainConclusion
      [preprintPage 4 "standard-model horizon and flatness puzzles"
        .directStatement],

    atomClaim .entropySetup .entropyIncreaseSetup .setupPremise
      [preprintPage 9 "replace adiabaticity by entropy multiplication Z^3"
        .directStatement],
    atomClaim .entropyCalculation .entropyResolutionCalculation .intermediate
      [preprintPage 9 "thresholds Z > 3x10^27 and Z > 5x10^27"
        .directStatement],
    atomClaim .entropyResolution .entropyResolvesBothProblems .mainConclusion
      [preprintPage 10
        "28 orders of supercooling remove horizon and flatness problems"
        .directStatement],
    atomClaim .displacedHorizon .horizonMovedNotRemoved .intermediate
      [preprintPage 9 "horizon remains but is moved beyond observed distances"
        .directStatement],

    atomClaim .vacuumSetup .falseVacuumSetup .setupPremise
      [preprintPage 10
        "first-order transition, low nucleation, supercooling, false vacuum"
        .directStatement,
       preprintPage 12 "positive false-vacuum energy after empirical choice"
        .directStatement],
    atomClaim .vacuumCalculation .falseVacuumMechanismCalculation .intermediate
      [preprintPage 10
        "latent-heat reheating and value-level equation (3.4) Z = Tr/Ts"
        .directStatement,
       preprintPage 13 "false-vacuum expansion and retained source formulas"
        .directStatement],
    atomClaim .vacuumSourceFormula
      .falseVacuumExpansionSourceFormula .intermediate
      [preprintPage 11
        "good-approximation shifted false-vacuum density law, equation (3.5)"
        .directStatement,
       preprintPage 12
        "temperature Friedmann equation and halted branch, equations (3.8)-(3.10)"
        .directStatement,
       preprintPage 13
        "unchecked cooling, chi, scale-factor, and Hubble formulas, equations (3.11)-(3.13)"
        .directStatement],
    atomClaim .acceleratedExpansion
      .negativePressureAndExponentialExpansion .intermediate
      [preprintPage 13
        "Lorentz invariance gives T_mu_nu = rho_0 g_mu_nu, hence p = -rho_0 < 0, driving expansion"
        .directStatement],
    atomClaim .reheatingEntropy .reheatingAndEntropyProduction .intermediate
      [preprintPage 10
        "latent-heat reheating and value-level equation (3.4) Z = Tr/Ts"
        .directStatement],
    atomClaim .nucleationSetup .actualNucleationSetup .setupPremise
      [preprintPage 14
        "flat comoving coordinates, pointlike light-speed births, and exclusion inside the real converted phase"
        .directStatement],
    atomClaim .poissonBirthProcess .actualPoissonBirthProcess .setupPremise
      [preprintPage 14
        "real plus interior fictitious births form the uncorrelated Poisson idealization"
        .reconstructedStep],
    atomClaim .nucleationIntegration .actualNucleationIntegration .intermediate
      [preprintPage 14
        "integrate physical-volume rate times R(t1)^3 over the actual engulfing cone, equation (3.14)"
        .reconstructedStep],
    atomClaim .nucleationSourceFormula .actualNucleationSourceFormula .mainConclusion
      [preprintPage 14
        "unconverted-point probability is the zero-bubble event, equation (3.14)"
        .directStatement,
       preprintPage 15
        "coordinate bubble volume is four pi over three times the cubed conformal radius, equation (3.15)"
        .directStatement],
    atomClaim .retainedNucleationSetup .retainedNucleationSetup .setupPremise
      [preprintPage 15
        "late supercooling motivates approximately constant zero-temperature nucleation and exponential expansion"
        .directStatement,
       preprintPage 15
        "record limiting model correspondence without claiming a bound on integrated approximation error"
        .reconstructedStep],
    atomClaim .retainedNucleationProcess .retainedNucleationProcess .setupPremise
      [preprintPage 15
        "apply the Poisson counting idealization in the retained late regime"
        .reconstructedStep],
    atomClaim .retainedNucleationCalculation .retainedNucleationCalculation .intermediate
      [preprintPage 15
        "evaluate the constant-rate exponential-background integral in equations (3.16)-(3.18)"
        .reconstructedStep],
    atomClaim .retainedNucleationFormula .retainedNucleationSourceFormula .mainConclusion
      [preprintPage 15
        "the exponent correction approaches a constant; tau has chi cubed and the expansion exponent has chi to the fourth"
        .directStatement],
    atomClaim .tunnelingNucleationCalculation .tunnelingNucleationFormula .intermediate
      [preprintPage 15
        "invoke the Coleman-Callan form lambda0 = A rho0 exp(-B), equation (3.19)"
        .directStatement],
    atomClaim .tunnelingExpansionFormula .tunnelingExpansionFormula .mainConclusion
      [preprintPage 15
        "substitute the tunneling rate into the exponential expansion factor"
        .reconstructedStep,
       preprintPage 16
        "double-exponential sensitivity supports plausibility, not a parameter-independent large-expansion guarantee"
        .reconstructedStep],
    atomClaim .mechanismResolution
      .inflationaryMechanismResolvesProblems .mainConclusion
      [preprintPage 16 "large false-vacuum expansion realizes required Z"
        .directStatement],
    atomClaim .expansionPlausibility .hugeExpansionPlausibility .evidence
      [preprintPage 16
        "tunneling rate makes enormous expansion quite plausible"
        .directStatement],

    atomClaim .patchSetup .localPatchSetup .setupPremise
      [preprintPage 16 "replace globally Robertson-Walker initial state by chaos"
        .directStatement],
    atomClaim .smoothingInputs .localSmoothingInputs .setupPremise
      [preprintPage 16
        "local thermalization, imported anisotropy damping, expected inhomogeneity damping"
        .directStatement],
    atomClaim .patchCalculation .localPatchCalculation .intermediate
      [preprintPage 16 "local sub-horizon Robertson-Walker patch argument"
        .reconstructedStep],
    atomClaim .enlargedPatch .localPatchBecomesObservedRegion .mainConclusion
      [preprintPage 17
        "inflation expands local homogeneous patch beyond observed region"
        .directStatement],
    atomClaim .noGlobalHomogeneity .globalHomogeneityNotRequired .intermediate
      [preprintPage 16
        "global homogeneity cannot be assumed in a horizon solution"
        .directStatement],

    atomClaim .chargeSetup .conservedQuantitySetup .setupPremise
      [preprintPage 10 "strictly conserved density-to-entropy ratio"
        .directStatement],
    atomClaim .dilutionCalculation
      .conservedQuantityDilutionCalculation .intermediate
      [preprintPage 11 "Z^-3 dilution to below measurable abundance"
        .directStatement],
    atomClaim .dilutedCharge .conservedQuantityDiluted .mainConclusion
      [preprintPage 11
        "inflation leaves no measurable strictly conserved abundance"
        .directStatement],
    atomClaim .baryonSetup .baryonRecoverySetup .setupPremise
      [preprintPage 11
        "GUT baryon violation and baryogenesis after reheating"
        .directStatement],
    atomClaim .baryonCalculation .baryonRecoveryCalculation .intermediate
      [preprintPage 11 "post-reheating baryon-production argument"
        .reconstructedStep],
    atomClaim .baryonQualification .baryonQualification .mainConclusion
      [preprintPage 11
        "exact baryon conservation is fatal, GUT regeneration avoids objection"
        .directStatement],

    atomClaim .monopoleSetup .monopoleSetup .setupPremise
      [preprintPage 18
        "magnetic monopoles are stable knots in the Higgs expectation value"
        .directStatement,
       preprintPage 18
        "monopoles are absent in the symmetric phase and arise in transition"
        .directStatement,
       preprintPage 19
        "a family of disconnected bubbles carries a selected bubble-to-Higgs-orientation assignment whose values are uncorrelated before the bubbles collectively coalesce to fill space"
        .directStatement],
    atomClaim .monopoleHorizonFormula .monopoleHorizonSourceFormula
      .intermediate
      [preprintPage 19
        "equation (4.1) bounds bubble radius by the radiation-era causal horizon"
        .directStatement,
       preprintPage 19
        "equation (4.2) separately estimates monopole density up to an order-one Kibble factor"
        .directStatement,
       preprintPage 19
        "equation (4.3) imports Preskill's independent observational monopole-to-photon bound"
        .directStatement,
       preprintPage 19
        "equation (4.4) obtains the approximate coalescence-temperature bound and four-order supercooling estimate"
        .directStatement],
    atomClaim .strongTransitionMonopoleRevisionFormula
      .strongTransitionMonopoleRevisionSourceFormula .intermediate
      [preprintPage 20
        "equation (4.5) replaces the coarse horizon estimate with the Tye-Guth strong-transition temperature bound"
        .directStatement],
    atomClaim .monopoleCalculation .monopoleProductionCalculation .intermediate
      [preprintPage 19
        "the selected bubble-to-Higgs-orientation assignment cannot align uniformly under coalescence, so Kibble misalignment produces Higgs knots with count comparable to bubbles"
        .directStatement,
       preprintPage 19 "Kibble horizon bound and Preskill abundance bound"
        .directStatement,
       preprintPage 20 "Tye-Guth strong-transition calculation"
        .directStatement],
    atomClaim .monopoleConclusion
      .monopoleSuppressionAndPressureForInflation .mainConclusion
      [preprintPage 20
        "rapid nucleation overproduces monopoles, favoring inflation"
        .directStatement],
    atomClaim .rateUncertainty .nucleationRateModelUncertainty .intermediate
      [preprintPage 20
        "unknown SU(5) parameters prevent a definitive answer"
        .directStatement],

    atomClaim .exitSetup .gracefulExitSetup .setupPremise
      [preprintPage 21
        "slow nucleation, random bubbles, wall energy, huge size range"
        .directStatement],
    atomClaim .integratedNucleationApproximation
      .integratedNucleationApproximation .setupPremise
      [preprintPage 15
        "explicit integrated-error control needed to transfer the retained late approximation to the original background"
        .reconstructedStep],
    atomClaim .selectedSpatialAveraging .selectedSpatialAveraging .setupPremise
      [preprintPage 14
        "the probability of one point remaining unconverted is an ensemble quantity"
        .directStatement,
       preprintPage 21
        "explicit spatial averaging and typicality input for the selected realized universe, not inferred from an a.e. statement"
        .reconstructedStep],
    atomClaim .nearlyCompleteConvertedVolume .nearlyCompleteConvertedVolume .mainConclusion
      [preprintPage 21
        "arbitrarily large converted spatial fraction, with its probability-to-spatial obligations exposed"
        .reconstructedStep],
    atomClaim .percolationExpectation
      .percolationRegimeExpectation .intermediate
      [preprintPage 22
        "critical rate ratio is unknown but presumed subcritical for inflation"
        .directStatement],
    atomClaim .percolationCalculation
      .percolationCalculation .intermediate
      [preprintPage 22
        "subcritical bubble system has finite clusters instead of a connected infinite spatial region"
        .directStatement],
    atomClaim .volumeConnectivityDistinction
      .largeConvertedFractionWithoutPercolation .mainConclusion
      [preprintPage 21
        "an arbitrarily large fraction of space enters the new phase"
        .directStatement,
       preprintPage 22
        "large converted volume coexists with failure of percolation"
        .directStatement],
    atomClaim .percolationOutcome
      .noPercolationAndFiniteClusters .intermediate
      [preprintPage 22
        "new phase remains in finite separated clusters containing few largest bubbles"
        .directStatement],
    atomClaim .clusterCalculation
      .clusterThermalizationCalculation .intermediate
      [preprintPage 21
        "wall energy, size range, and finite clusters obstruct large-bubble collisions"
        .directStatement,
       preprintPage 22
        "finite clusters contain too few largest bubbles for the required collisions"
        .directStatement],
    atomClaim .exitCalculation .gracefulExitCalculation .intermediate
      [preprintPage 21
        "failed collisions support the gross-inhomogeneity assessment"
        .directStatement,
       preprintPage 22
        "the consequences are unattractive but not an impossibility proof"
        .directStatement],
    atomClaim .clusterFailure
      .noPercolationAndInsufficientThermalization .intermediate
      [preprintPage 22
        "finite clusters contain too few largest bubbles for thermalization"
        .directStatement],
    atomClaim .inhomogeneousExit
      .grossInhomogeneityAndNoSmoothExit .mainConclusion
      [preprintPage 21 "random bubbles yield gross inhomogeneities"
        .directStatement],
    atomClaim .nonviableOriginalScenario
      .originalScenarioNonviable .mainConclusion
      [preprintPage 22
        "not an impossibility proof, but viable only after modification"
        .directStatement],

    atomClaim .modificationSetup .modificationSetup .setupPremise
      [preprintPage 23 "sharply rising nucleation and uniform bubbles"
        .directStatement],
    atomClaim .modificationCalculation .modificationAssessment .intermediate
      [preprintPage 23 "conditional sharp-nucleation assessment"
        .reconstructedStep],
    atomClaim .modificationRequirements
      .modificationEstablishmentRequirements .setupPremise
      [preprintPage 23
        "full advantage requires the late trigger near 10^-28 T_c"
        .directStatement,
       preprintPage 24
        "omitted gravitational particle production may become important"
        .directStatement,
       preprintPage 24
        "a successful modification must avoid the undesirable features"
        .reconstructedStep],
    atomClaim .conditionalRepair .conditionalUniformBubbleExit .intermediate
      [preprintPage 23
        "uniform bubbles could fill space and remove inhomogeneity"
        .directStatement],
    atomClaim .triggerOpen .requiredTriggerUnestablished .intermediate
      [preprintPage 23
        "difficult to obtain the required 28 orders of supercooling"
        .directStatement],
    atomClaim .particleProductionOpen .omittedParticleProduction .intermediate
      [preprintPage 24
        "gravitational particle production omitted and may matter"
        .directStatement],
    atomClaim .modificationOpen .viableModificationOpen .mainConclusion
      [preprintPage 24 "modifications must avoid undesirable features"
        .directStatement] ]

def step
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind) (justification : JustificationStatus)
    (sources : List SourceRef) : ArgumentStep StepId ClaimId :=
  { id := id, premises := premises, conclusion := conclusion
    inference := inference, justification := justification
    sources := sources }

def steps : List (ArgumentStep StepId ClaimId) :=
  [ step .stateStandardSetup [] .standardSetup .introduce
      .physicalPrinciple
      [preprintPage 2 "declare the standard-model initial-value scope"
        .reconstructedStep],
    step .stateStandardCalculation [] .standardCalculation .computation
      .deferredCalculation
      [preprintPage 5 "invoke equations (2.1)-(2.20)"
        .reconstructedStep],
    step .retainStandardFlatnessFormula
      [.standardSetup, .standardCalculation] .flatnessFormula
      .computation .paperDerivation
      [preprintPage 7
        "retain equations (2.10)-(2.16) before the flatness diagnosis"
        .reconstructedStep],
    step .retainStandardHorizonFormula
      [.standardSetup, .standardCalculation] .standardFormula
      .computation .paperDerivation
      [preprintPage 8
        "retain equations (2.17)-(2.20) before the horizon diagnosis"
        .reconstructedStep],
    step .deriveCausalDisconnection
      [.standardSetup, .standardCalculation] .causalDisconnection
      .computation .paperDerivation
      [preprintPage 8 "evaluate the horizon-volume ratio"
        .reconstructedStep],
    step .assessFineTuning
      [.standardSetup, .standardCalculation] .fineTuning
      .logicalComposition .interpretiveInference
      [preprintPage 8 "interpret the small initial relation as fine tuning"
        .reconstructedStep],
    step .stateProblemIdentification [] .problemIdentification .introduce
      .interpretiveInference
      [preprintPage 4
        "identify the causal and initial-value diagnoses with the named targets"
        .reconstructedStep],
    step .identifyStandardProblems
      [.causalDisconnection, .fineTuning, .problemIdentification]
      .standardProblems
      .logicalComposition .paperDerivation
      [preprintPage 4 "identify the two standard-model puzzles"
        .reconstructedStep],

    step .stateEntropySetup [] .entropySetup .introduce
      .physicalPrinciple
      [preprintPage 9 "replace entropy conservation by a large increase"
        .reconstructedStep],
    step .stateEntropyCalculation [] .entropyCalculation .computation
      .deferredCalculation
      [preprintPage 9 "invoke equations (3.1)-(3.4)"
        .reconstructedStep],
    step .deriveEntropyResolution
      [.entropySetup, .entropyCalculation] .entropyResolution
      .computation .paperDerivation
      [preprintPage 10 "apply the two entropy thresholds"
        .reconstructedStep],
    step .retainDisplacedHorizon
      [.entropySetup, .entropyCalculation] .displacedHorizon
      .logicalComposition .paperDerivation
      [preprintPage 9 "retain the horizon beyond observed scales"
        .reconstructedStep],

    step .stateVacuumSetup [] .vacuumSetup .introduce
      .physicalPrinciple
      [preprintPage 10 "specify the first-order false-vacuum transition"
        .reconstructedStep],
    step .stateVacuumCalculation [] .vacuumCalculation .computation
      .deferredCalculation
      [preprintPage 10
        "retain equation (3.4) within the false-vacuum calculation"
        .reconstructedStep,
       preprintPage 13 "invoke the false-vacuum expansion calculation"
        .reconstructedStep],
    step .retainVacuumSourceFormula
      [.vacuumSetup, .vacuumCalculation] .vacuumSourceFormula
      .computation .paperDerivation
      [preprintPage 11
        "retain equation (3.5) as the density input"
        .reconstructedStep,
       preprintPage 12
        "retain equations (3.8)-(3.10) and their curvature split"
        .reconstructedStep,
       preprintPage 13
        "retain equations (3.11)-(3.13) in the unchecked branch"
        .reconstructedStep],
    step .deriveAcceleratedExpansion
      [.vacuumSetup, .vacuumCalculation] .acceleratedExpansion
      .computation .paperDerivation
      [preprintPage 13 "derive p = -rho_0 < 0 and exponential expansion"
        .reconstructedStep],
    step .deriveReheatingEntropy
      [.vacuumSetup, .vacuumCalculation] .reheatingEntropy
      .computation .paperDerivation
      [preprintPage 10
        "derive latent-heat reheating, value-level equation (3.4), and entropy growth"
        .reconstructedStep],
    step .stateNucleationSetup [] .nucleationSetup .introduce .physicalPrinciple
      [preprintPage 14 "retain the actual light-front model and real-birth exclusion rule"
        .reconstructedStep],
    step .statePoissonBirthProcess [] .poissonBirthProcess .introduce .physicalPrinciple
      [preprintPage 14 "state Poisson laws and independence for disjoint spacetime birth cells"
        .reconstructedStep],
    step .stateNucleationIntegration [] .nucleationIntegration .computation .deferredCalculation
      [preprintPage 14 "retain the finite actual cone-intensity integration"
        .reconstructedStep],
    step .deriveNucleationSourceFormula
      [.nucleationSetup, .poissonBirthProcess, .nucleationIntegration]
      .nucleationSourceFormula .computation .paperDerivation
      [preprintPage 14 "use light-front containment, local finiteness, and the zero count in the actual Poisson law"
        .reconstructedStep,
       preprintPage 15 "use the actual Euclidean spherical volume in comoving coordinates"
        .reconstructedStep],
    step .stateRetainedNucleationSetup [] .retainedNucleationSetup .introduce .controlledApproximation
      [preprintPage 15 "retain the late constant-rate model and its separate correspondence to the actual background"
        .reconstructedStep],
    step .stateRetainedNucleationProcess [] .retainedNucleationProcess .introduce .physicalPrinciple
      [preprintPage 15 "apply the same birth-cell idealization in the retained model"
        .reconstructedStep],
    step .stateRetainedNucleationCalculation [] .retainedNucleationCalculation .computation .deferredCalculation
      [preprintPage 15 "retain the explicit evaluation of the actual late-model intensity integral"
        .reconstructedStep],
    step .deriveRetainedNucleationFormula
      [.retainedNucleationSetup, .retainedNucleationProcess, .retainedNucleationCalculation]
      .retainedNucleationFormula .computation .paperDerivation
      [preprintPage 15 "derive a convergent exponent correction, positive time constant, and the scale-factor ratio"
        .reconstructedStep],
    step .stateTunnelingNucleationCalculation [] .tunnelingNucleationCalculation
      .computation .importedResult
      [preprintPage 15 "retain Guth's imported equation (3.19), not a proof of the Coleman-Callan calculation"
        .reconstructedStep],
    step .deriveTunnelingExpansionFormula [.tunnelingNucleationCalculation]
      .tunnelingExpansionFormula .computation .paperDerivation
      [preprintPage 15 "derive the double-exponential parameter dependence from equations (3.18)-(3.19)"
        .reconstructedStep],
    step .realizeProblemResolution
      [.entropyResolution, .acceleratedExpansion, .reheatingEntropy]
      .mechanismResolution .logicalComposition .paperDerivation
      [preprintPage 16 "identify false-vacuum inflation as the mechanism"
        .reconstructedStep],
    step .assessExpansionPlausibility
      [.vacuumSetup, .vacuumCalculation, .retainedNucleationFormula,
        .tunnelingExpansionFormula] .expansionPlausibility
      .evidentialSupport .authorExpectation
      [preprintPage 16 "assess enormous tunneling expansion as plausible"
        .reconstructedStep],

    step .statePatchSetup [] .patchSetup .introduce .physicalPrinciple
      [preprintPage 16 "allow chaotic global initial data"
        .reconstructedStep],
    step .stateSmoothingInputs [] .smoothingInputs .introduce .importedResult
      [preprintPage 16 "invoke local equilibration and damping literature"
        .reconstructedStep],
    step .statePatchCalculation [] .patchCalculation .computation
      .authorExpectation
      [preprintPage 16 "state the local-patch smoothing bridge"
        .reconstructedStep],
    step .deriveEnlargedPatch
      [.acceleratedExpansion, .patchSetup, .smoothingInputs, .patchCalculation]
      .enlargedPatch .logicalComposition .paperDerivation
      [preprintPage 17 "inflate the prepared patch beyond observed scale"
        .reconstructedStep],
    step .rejectGlobalHomogeneityRequirement
      [.acceleratedExpansion, .patchSetup, .smoothingInputs, .patchCalculation]
      .noGlobalHomogeneity .logicalComposition .paperDerivation
      [preprintPage 16 "replace global homogeneity by local preparation"
        .reconstructedStep],

    step .stateChargeSetup [] .chargeSetup .introduce .physicalPrinciple
      [preprintPage 10 "select a strictly conserved quantity"
        .reconstructedStep],
    step .stateDilutionCalculation [] .dilutionCalculation .computation
      .deferredCalculation
      [preprintPage 11 "invoke the Z^-3 dilution calculation"
        .reconstructedStep],
    step .deriveDilutedCharge
      [.reheatingEntropy, .chargeSetup, .dilutionCalculation]
      .dilutedCharge .computation .paperDerivation
      [preprintPage 11 "conclude loss of measurable conserved abundance"
        .reconstructedStep],
    step .stateBaryonSetup [] .baryonSetup .introduce .physicalPrinciple
      [preprintPage 11 "introduce GUT baryon violation and regeneration"
        .reconstructedStep],
    step .stateBaryonCalculation [] .baryonCalculation .computation
      .deferredCalculation
      [preprintPage 11 "invoke post-reheating baryogenesis"
        .reconstructedStep],
    step .deriveBaryonQualification
      [.dilutedCharge, .baryonSetup, .baryonCalculation]
      .baryonQualification .logicalComposition .paperDerivation
      [preprintPage 11 "separate exact-conservation failure from GUT recovery"
        .reconstructedStep],

    step .stateMonopoleSetup [] .monopoleSetup .introduce
      .physicalPrinciple
      [preprintPage 18
        "specify magnetic, topological, and high-temperature monopole data"
        .directStatement,
       preprintPage 19
        "select a nontrivial family of disconnected bubbles and retain its bubble-to-Higgs-orientation assignment with pairwise uncorrelated values"
        .directStatement],
    step .retainMonopoleHorizonFormula [.monopoleSetup]
      .monopoleHorizonFormula .computation .paperDerivation
      [preprintPage 19
        "retain separately equations (4.1)-(4.4), the order-one density estimate, Preskill's imported abundance bound, and four-order supercooling"
        .reconstructedStep],
    step .retainStrongTransitionMonopoleRevisionFormula [.monopoleSetup]
      .strongTransitionMonopoleRevisionFormula .computation .importedResult
      [preprintPage 20
        "retain equation (4.5) as a separate strong-transition revision rather than a derivation of equation (4.4)"
        .directStatement],
    step .stateMonopoleCalculation [] .monopoleCalculation .computation
      .importedResult
      [preprintPage 19
        "invoke Kibble coalescence of the selected orientation assignment, its failed uniform alignment and knot production, and Preskill abundance bounds"
        .directStatement,
       preprintPage 20 "invoke Tye-Guth strong-transition calculation"
        .directStatement],
    step .deriveMonopoleConclusion
      [.monopoleSetup, .monopoleHorizonFormula,
        .strongTransitionMonopoleRevisionFormula, .monopoleCalculation]
      .monopoleConclusion .logicalComposition .paperDerivation
      [preprintPage 20 "infer suppression and pressure toward inflation"
        .reconstructedStep],
    step .retainRateUncertainty
      [] .rateUncertainty
      .obstruction .openObligation
      [preprintPage 20 "retain unknown-parameter uncertainty"
        .reconstructedStep],

    step .stateExitSetup [] .exitSetup .introduce .physicalPrinciple
      [preprintPage 21 "specify slow random bubble formation"
        .reconstructedStep],
    step .stateIntegratedNucleationApproximation [] .integratedNucleationApproximation
      .introduce .controlledApproximation
      [preprintPage 15
        "state convergent integrated-intensity error separately from limiting rate and scale-factor correspondence"
        .reconstructedStep],
    step .stateSelectedSpatialAveraging [] .selectedSpatialAveraging
      .computation .deferredCalculation
      [preprintPage 21
        "expose the spatial averaging and selected-history typicality needed to interpret point survival as converted fraction"
        .reconstructedStep],
    step .deriveNearlyCompleteConvertedVolume
      [.nucleationSourceFormula, .retainedNucleationFormula,
        .integratedNucleationApproximation, .selectedSpatialAveraging]
      .nearlyCompleteConvertedVolume .logicalComposition .paperDerivation
      [preprintPage 15
        "controlled late survival tends to zero under its explicit integrated approximation"
        .reconstructedStep,
       preprintPage 21
        "derive arbitrarily large spatial conversion using separate averaging, without a connectivity premise"
        .reconstructedStep],
    step .statePercolationExpectation [] .percolationExpectation
      .introduce .authorExpectation
      [preprintPage 22
        "retain Guth's presumed placement below the unknown critical ratio"
        .directStatement],
    step .statePercolationCalculation [] .percolationCalculation
      .computation .importedResult
      [preprintPage 22 "invoke the percolation threshold result"
        .reconstructedStep],
    step .deriveVolumeConnectivityDistinction
      [.nearlyCompleteConvertedVolume, .exitSetup, .percolationExpectation, .percolationCalculation]
      .volumeConnectivityDistinction .obstruction .paperDerivation
      [preprintPage 21
        "retain arbitrarily large converted volume fraction"
        .reconstructedStep,
       preprintPage 22
        "separate converted spatial measure from an unbounded connected component of the same phase"
        .reconstructedStep],
    step .derivePercolationOutcome
      [.exitSetup, .percolationExpectation, .percolationCalculation]
      .percolationOutcome .obstruction .paperDerivation
      [preprintPage 22 "derive nonpercolating finite clusters"
        .reconstructedStep],
    step .stateClusterCalculation [] .clusterCalculation .computation
      .deferredCalculation
      [preprintPage 21
        "retain the large-bubble collision and thermalization calculation"
        .reconstructedStep,
       preprintPage 22
        "retain the finite-cluster input to failed large-bubble collisions"
        .reconstructedStep],
    step .stateExitCalculation [] .exitCalculation .obstruction
      .interpretiveInference
      [preprintPage 21
        "retain the assessment from failed collisions to gross inhomogeneity"
        .reconstructedStep,
       preprintPage 22
        "retain the qualified no-smooth-exit assessment"
        .reconstructedStep],
    step .deriveClusterFailure
      [.exitSetup, .percolationOutcome, .clusterCalculation]
      .clusterFailure .obstruction .paperDerivation
      [preprintPage 22 "derive finite clusters and failed thermalization"
        .reconstructedStep],
    step .deriveInhomogeneousExit
      [.exitSetup, .exitCalculation, .clusterFailure]
      .inhomogeneousExit .obstruction .paperDerivation
      [preprintPage 21 "derive gross inhomogeneity and no smooth exit"
        .reconstructedStep],
    step .assessOriginalNonviability
      [.exitSetup, .acceleratedExpansion, .inhomogeneousExit]
      .nonviableOriginalScenario .obstruction .interpretiveInference
      [preprintPage 22
        "assess consequences as unattractive rather than impossibility proof"
        .reconstructedStep],

    step .stateModificationSetup [] .modificationSetup .introduce
      .physicalPrinciple
      [preprintPage 23 "postulate sharply rising nucleation"
        .reconstructedStep],
    step .stateModificationCalculation [] .modificationCalculation
      .computation .deferredCalculation
      [preprintPage 23 "assess the uniform-bubble proposal"
        .reconstructedStep],
    step .stateModificationRequirements [] .modificationRequirements
      .introduce .interpretiveInference
      [preprintPage 23
        "retain the trigger required for the full inflationary advantage"
        .reconstructedStep,
       preprintPage 24
        "require assessment of omitted particle production when relevant"
        .reconstructedStep],
    step .deriveConditionalRepair
      [.nonviableOriginalScenario, .modificationSetup,
        .modificationCalculation]
      .conditionalRepair .logicalComposition .paperDerivation
      [preprintPage 23 "derive the conditional inhomogeneity repair"
        .reconstructedStep],
    step .retainTriggerObligation
      [.nonviableOriginalScenario, .modificationSetup,
        .modificationCalculation] .triggerOpen
      .obstruction .openObligation
      [preprintPage 23 "retain the missing 28-order trigger"
        .reconstructedStep],
    step .retainParticleProductionOmission
      [.nonviableOriginalScenario, .modificationSetup,
        .modificationCalculation] .particleProductionOpen
      .introduce .openObligation
      [preprintPage 24 "record omitted gravitational particle production"
        .reconstructedStep],
    step .retainModificationObligation
      [.modificationRequirements, .triggerOpen, .particleProductionOpen]
      .modificationOpen .obstruction .openObligation
      [preprintPage 24 "leave a viable modified model unresolved"
        .reconstructedStep] ]

inductive RouteId where
  | standardProblems
  | entropyResolution
  | falseVacuumMechanism
  | localPatch
  | conservedQuantities
  | monopoles
  | gracefulExit
  | modificationOutlook
deriving DecidableEq, Repr

inductive RouteKind where
  | standardModelDiagnosis
  | entropyCriterion
  | physicalInflationMechanism
  | localInitialConditionArgument
  | conservedChargeQualification
  | topologicalDefectConstraint
  | viabilityObstruction
  | unresolvedModification
deriving DecidableEq, Repr

def standardProblemsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .standardProblems
    kind := .standardModelDiagnosis
    dependsOn := []
    steps :=
      [.stateStandardSetup, .stateStandardCalculation,
        .retainStandardFlatnessFormula, .retainStandardHorizonFormula,
        .deriveCausalDisconnection,
        .assessFineTuning,
        .stateProblemIdentification, .identifyStandardProblems]
    outputs :=
      [.flatnessFormula, .standardFormula, .causalDisconnection, .fineTuning,
        .standardProblems] }

def entropyResolutionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .entropyResolution
    kind := .entropyCriterion
    dependsOn := []
    steps :=
      [.stateEntropySetup, .stateEntropyCalculation,
        .deriveEntropyResolution, .retainDisplacedHorizon]
    outputs := [.entropyResolution, .displacedHorizon] }

def falseVacuumMechanismRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .falseVacuumMechanism
    kind := .physicalInflationMechanism
    dependsOn := [.entropyResolution]
    steps :=
      [.stateVacuumSetup, .stateVacuumCalculation,
        .retainVacuumSourceFormula, .deriveAcceleratedExpansion,
        .deriveReheatingEntropy,
        .stateNucleationSetup, .statePoissonBirthProcess,
        .stateNucleationIntegration, .deriveNucleationSourceFormula,
        .stateRetainedNucleationSetup, .stateRetainedNucleationProcess,
        .stateRetainedNucleationCalculation, .deriveRetainedNucleationFormula,
        .stateTunnelingNucleationCalculation, .deriveTunnelingExpansionFormula,
        .realizeProblemResolution, .assessExpansionPlausibility]
    outputs :=
      [.vacuumSourceFormula, .acceleratedExpansion, .reheatingEntropy,
        .nucleationSourceFormula, .retainedNucleationFormula, .tunnelingExpansionFormula,
        .mechanismResolution, .expansionPlausibility] }

def localPatchRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .localPatch
    kind := .localInitialConditionArgument
    dependsOn := [.falseVacuumMechanism]
    steps :=
      [.statePatchSetup, .stateSmoothingInputs,
        .statePatchCalculation, .deriveEnlargedPatch,
        .rejectGlobalHomogeneityRequirement]
    outputs := [.enlargedPatch, .noGlobalHomogeneity] }

def conservedQuantitiesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conservedQuantities
    kind := .conservedChargeQualification
    dependsOn := [.falseVacuumMechanism]
    steps :=
      [.stateChargeSetup, .stateDilutionCalculation,
        .deriveDilutedCharge, .stateBaryonSetup,
        .stateBaryonCalculation, .deriveBaryonQualification]
    outputs := [.dilutedCharge, .baryonQualification] }

def monopolesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .monopoles
    kind := .topologicalDefectConstraint
    dependsOn := []
    steps :=
      [.stateMonopoleSetup, .retainMonopoleHorizonFormula,
        .retainStrongTransitionMonopoleRevisionFormula,
        .stateMonopoleCalculation,
        .deriveMonopoleConclusion, .retainRateUncertainty]
    outputs :=
      [.monopoleHorizonFormula, .strongTransitionMonopoleRevisionFormula,
        .monopoleConclusion, .rateUncertainty] }

def gracefulExitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gracefulExit
    kind := .viabilityObstruction
    dependsOn := [.falseVacuumMechanism]
    steps :=
      [.stateExitSetup, .stateIntegratedNucleationApproximation,
        .stateSelectedSpatialAveraging, .deriveNearlyCompleteConvertedVolume,
        .statePercolationExpectation,
        .statePercolationCalculation,
        .deriveVolumeConnectivityDistinction,
        .derivePercolationOutcome,
        .stateClusterCalculation, .stateExitCalculation,
        .deriveClusterFailure, .deriveInhomogeneousExit,
        .assessOriginalNonviability]
    outputs :=
      [.nearlyCompleteConvertedVolume, .volumeConnectivityDistinction, .clusterFailure, .inhomogeneousExit,
        .nonviableOriginalScenario] }

def modificationOutlookRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modificationOutlook
    kind := .unresolvedModification
    dependsOn := [.gracefulExit]
    steps :=
      [.stateModificationSetup, .stateModificationCalculation,
        .stateModificationRequirements,
        .deriveConditionalRepair, .retainTriggerObligation,
        .retainParticleProductionOmission,
        .retainModificationObligation]
    outputs :=
      [.conditionalRepair, .triggerOpen,
        .particleProductionOpen, .modificationOpen] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [standardProblemsRoute, entropyResolutionRoute,
    falseVacuumMechanismRoute, localPatchRoute,
    conservedQuantitiesRoute, monopolesRoute,
    gracefulExitRoute, modificationOutlookRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Guth's inflationary universe (1981)"
    sources :=
      [originalPaper "complete original SLAC-PUB-2576 preprint, pp. 1-32"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .nonviableOriginalScenario }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    standardProblemsRoute.dependsOn = [] ∧
      entropyResolutionRoute.dependsOn = [] ∧
      falseVacuumMechanismRoute.dependsOn = [.entropyResolution] ∧
      localPatchRoute.dependsOn = [.falseVacuumMechanism] ∧
      conservedQuantitiesRoute.dependsOn = [.falseVacuumMechanism] ∧
      monopolesRoute.dependsOn = [] ∧
      gracefulExitRoute.dependsOn = [.falseVacuumMechanism] ∧
      modificationOutlookRoute.dependsOn = [.gracefulExit] := by
  native_decide

theorem early_mechanism_and_patch_inputs_are_independent_hypotheses :
    argument.stepRule? .stateStandardSetup =
        some ([], .standardSetup) ∧
      argument.stepRule? .stateStandardCalculation =
        some ([], .standardCalculation) ∧
      argument.stepRule? .stateProblemIdentification =
        some ([], .problemIdentification) ∧
      argument.stepRule? .stateEntropySetup =
        some ([], .entropySetup) ∧
      argument.stepRule? .stateEntropyCalculation =
        some ([], .entropyCalculation) ∧
      argument.stepRule? .stateVacuumSetup =
        some ([], .vacuumSetup) ∧
      argument.stepRule? .stateVacuumCalculation =
        some ([], .vacuumCalculation) ∧
      argument.stepRule? .statePatchSetup =
        some ([], .patchSetup) ∧
      argument.stepRule? .stateSmoothingInputs =
        some ([], .smoothingInputs) ∧
      argument.stepRule? .statePatchCalculation =
        some ([], .patchCalculation) := by
  native_decide

theorem monopole_exit_and_modification_inputs_are_independent_hypotheses :
    argument.stepRule? .stateMonopoleSetup =
        some ([], .monopoleSetup) ∧
      argument.stepRule? .stateMonopoleCalculation =
        some ([], .monopoleCalculation) ∧
      argument.stepRule? .stateExitSetup =
        some ([], .exitSetup) ∧
      argument.stepRule? .statePercolationExpectation =
        some ([], .percolationExpectation) ∧
      argument.stepRule? .statePercolationCalculation =
        some ([], .percolationCalculation) ∧
      argument.stepRule? .stateClusterCalculation =
        some ([], .clusterCalculation) ∧
      argument.stepRule? .stateExitCalculation =
        some ([], .exitCalculation) ∧
      argument.stepRule? .stateModificationSetup =
        some ([], .modificationSetup) ∧
      argument.stepRule? .stateModificationCalculation =
        some ([], .modificationCalculation) ∧
      argument.stepRule? .stateModificationRequirements =
        some ([], .modificationRequirements) := by
  native_decide

theorem key_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .identifyStandardProblems =
        some ([.causalDisconnection, .fineTuning, .problemIdentification],
          .standardProblems) ∧
      argument.stepRule? .realizeProblemResolution =
        some ([.entropyResolution, .acceleratedExpansion,
          .reheatingEntropy], .mechanismResolution) ∧
      argument.stepRule? .deriveEnlargedPatch =
        some ([.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation], .enlargedPatch) ∧
      argument.stepRule? .deriveBaryonQualification =
        some ([.dilutedCharge, .baryonSetup, .baryonCalculation],
          .baryonQualification) ∧
      argument.stepRule? .deriveMonopoleConclusion =
        some ([.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation],
          .monopoleConclusion) ∧
      argument.stepRule? .assessOriginalNonviability =
        some ([.exitSetup, .acceleratedExpansion, .inhomogeneousExit],
          .nonviableOriginalScenario) ∧
      argument.stepRule? .deriveConditionalRepair =
        some ([.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation], .conditionalRepair) ∧
      argument.stepRule? .retainModificationObligation =
        some ([.modificationRequirements, .triggerOpen,
          .particleProductionOpen], .modificationOpen) := by
  native_decide

theorem monopole_and_graceful_exit_dependencies_match_primary_theorems :
    monopolesRoute.dependsOn = [] ∧
      argument.stepRule? .deriveMonopoleConclusion =
        some ([.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation],
          .monopoleConclusion) ∧
      ¬argument.ClaimReliesOnStep
        .monopoleConclusion .realizeProblemResolution ∧
      argument.stepRule? .assessOriginalNonviability =
        some ([.exitSetup, .acceleratedExpansion, .inhomogeneousExit],
          .nonviableOriginalScenario) ∧
      argument.ClaimReliesOnStep
        .nonviableOriginalScenario .deriveAcceleratedExpansion ∧
      ¬argument.ClaimReliesOnStep
        .nonviableOriginalScenario .realizeProblemResolution := by
  native_decide

theorem flatness_problem_retains_interpretive_naturalness_status :
    argument.ClaimReliesOnJustification
      .fineTuning .interpretiveInference := by
  decide

theorem standard_problem_diagnosis_uses_both_physical_facts_and_target_identification :
    argument.ClaimReliesOnStep
        .standardProblems .deriveCausalDisconnection ∧
      argument.ClaimReliesOnStep
        .standardProblems .assessFineTuning ∧
      argument.ClaimReliesOnStep
        .standardProblems .stateProblemIdentification := by
  decide

theorem inflationary_mechanism_retains_calculation_and_expectation :
    argument.ClaimReliesOnStep
        .vacuumSourceFormula .stateVacuumCalculation ∧
      argument.ClaimReliesOnJustification
        .mechanismResolution .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .expansionPlausibility .authorExpectation := by
  decide

theorem local_patch_route_retains_imported_and_expected_smoothing :
    argument.ClaimReliesOnJustification
        .enlargedPatch .importedResult ∧
      argument.ClaimReliesOnJustification
        .enlargedPatch .authorExpectation := by
  decide

theorem percolation_outcome_retains_expectation_and_imported_result :
    argument.ClaimReliesOnJustification
        .percolationOutcome .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .percolationOutcome .importedResult := by
  decide

theorem volume_connectivity_distinction_retains_expectation_and_imported_result :
    argument.ClaimReliesOnJustification
        .volumeConnectivityDistinction .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .volumeConnectivityDistinction .importedResult := by
  decide

theorem graceful_exit_conclusion_is_assessment_not_impossibility_proof :
    argument.ClaimReliesOnJustification
        .nonviableOriginalScenario .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .nonviableOriginalScenario .importedResult ∧
      argument.ClaimReliesOnJustification
        .nonviableOriginalScenario .interpretiveInference := by
  decide

theorem modification_outlook_retains_open_obligations :
    argument.ClaimReliesOnJustification
        .triggerOpen .openObligation ∧
      argument.ClaimReliesOnJustification
        .particleProductionOpen .openObligation ∧
      argument.ClaimReliesOnJustification
        .modificationOpen .openObligation := by
  decide

theorem modification_nonestablishment_uses_explicit_requirements_and_obligations :
    argument.ClaimReliesOnStep
        .modificationOpen .stateModificationRequirements ∧
      argument.ClaimReliesOnStep
        .modificationOpen .retainTriggerObligation ∧
      argument.ClaimReliesOnStep
        .modificationOpen .retainParticleProductionOmission := by
  decide

theorem charge_and_baryon_inputs_are_independent_hypotheses :
    argument.stepRule? .stateChargeSetup =
        some ([], .chargeSetup) ∧
      argument.stepRule? .stateDilutionCalculation =
        some ([], .dilutionCalculation) ∧
      argument.stepRule? .stateBaryonSetup =
        some ([], .baryonSetup) ∧
      argument.stepRule? .stateBaryonCalculation =
        some ([], .baryonCalculation) ∧
      argument.stepRule? .retainRateUncertainty =
        some ([], .rateUncertainty) := by
  native_decide

theorem standard_entropy_and_vacuum_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainStandardFlatnessFormula =
        some ([.standardSetup, .standardCalculation], .flatnessFormula) ∧
      argument.stepRule? .retainStandardHorizonFormula =
        some ([.standardSetup, .standardCalculation], .standardFormula) ∧
      argument.stepRule? .deriveCausalDisconnection =
        some ([.standardSetup, .standardCalculation],
          .causalDisconnection) ∧
      argument.stepRule? .assessFineTuning =
        some ([.standardSetup, .standardCalculation], .fineTuning) ∧
      argument.stepRule? .identifyStandardProblems =
        some ([.causalDisconnection, .fineTuning, .problemIdentification],
          .standardProblems) ∧
      argument.stepRule? .deriveEntropyResolution =
        some ([.entropySetup, .entropyCalculation], .entropyResolution) ∧
      argument.stepRule? .retainDisplacedHorizon =
        some ([.entropySetup, .entropyCalculation], .displacedHorizon) ∧
      argument.stepRule? .retainVacuumSourceFormula =
        some ([.vacuumSetup, .vacuumCalculation], .vacuumSourceFormula) ∧
      argument.stepRule? .deriveAcceleratedExpansion =
        some ([.vacuumSetup, .vacuumCalculation], .acceleratedExpansion) ∧
      argument.stepRule? .deriveReheatingEntropy =
        some ([.vacuumSetup, .vacuumCalculation], .reheatingEntropy) ∧
      argument.stepRule? .realizeProblemResolution =
        some ([.entropyResolution, .acceleratedExpansion,
          .reheatingEntropy], .mechanismResolution) ∧
      argument.stepRule? .assessExpansionPlausibility =
        some ([.vacuumSetup, .vacuumCalculation, .retainedNucleationFormula,
          .tunnelingExpansionFormula], .expansionPlausibility) := by
  native_decide

theorem standard_route_exposes_flatness_source_formula :
    standardProblemsRoute.outputs.contains .flatnessFormula = true ∧
      argument.stepRule? .retainStandardFlatnessFormula =
        some ([.standardSetup, .standardCalculation], .flatnessFormula) := by
  native_decide

theorem standard_route_exposes_horizon_source_formula :
    standardProblemsRoute.outputs.contains .standardFormula = true ∧
      argument.stepRule? .retainStandardHorizonFormula =
        some ([.standardSetup, .standardCalculation], .standardFormula) := by
  native_decide

theorem false_vacuum_route_exposes_source_formula :
    falseVacuumMechanismRoute.outputs.contains .vacuumSourceFormula = true ∧
      argument.stepRule? .retainVacuumSourceFormula =
        some ([.vacuumSetup, .vacuumCalculation], .vacuumSourceFormula) := by
  native_decide

theorem patch_and_charge_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveEnlargedPatch =
        some ([.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation], .enlargedPatch) ∧
      argument.stepRule? .rejectGlobalHomogeneityRequirement =
        some ([.acceleratedExpansion, .patchSetup, .smoothingInputs,
          .patchCalculation], .noGlobalHomogeneity) ∧
      argument.stepRule? .deriveDilutedCharge =
        some ([.reheatingEntropy, .chargeSetup, .dilutionCalculation],
          .dilutedCharge) ∧
      argument.stepRule? .deriveBaryonQualification =
        some ([.dilutedCharge, .baryonSetup, .baryonCalculation],
          .baryonQualification) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveMonopoleConclusion =
        some ([.monopoleSetup, .monopoleHorizonFormula,
          .strongTransitionMonopoleRevisionFormula, .monopoleCalculation],
          .monopoleConclusion) ∧
      argument.stepRule? .deriveVolumeConnectivityDistinction =
        some ([.nearlyCompleteConvertedVolume, .exitSetup, .percolationExpectation,
          .percolationCalculation], .volumeConnectivityDistinction) ∧
      argument.stepRule? .derivePercolationOutcome =
        some ([.exitSetup, .percolationExpectation,
          .percolationCalculation], .percolationOutcome) ∧
      argument.stepRule? .deriveClusterFailure =
        some ([.exitSetup, .percolationOutcome, .clusterCalculation],
          .clusterFailure) ∧
      argument.stepRule? .deriveInhomogeneousExit =
        some ([.exitSetup, .exitCalculation, .clusterFailure],
          .inhomogeneousExit) ∧
      argument.stepRule? .assessOriginalNonviability =
        some ([.exitSetup, .acceleratedExpansion, .inhomogeneousExit],
          .nonviableOriginalScenario) ∧
      argument.stepRule? .deriveConditionalRepair =
        some ([.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation], .conditionalRepair) ∧
      argument.stepRule? .retainTriggerObligation =
        some ([.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation],
          .triggerOpen) ∧
      argument.stepRule? .retainParticleProductionOmission =
        some ([.nonviableOriginalScenario, .modificationSetup,
          .modificationCalculation], .particleProductionOpen) ∧
      argument.stepRule? .retainModificationObligation =
        some ([.modificationRequirements, .triggerOpen,
          .particleProductionOpen], .modificationOpen) := by
  native_decide

theorem monopole_production_retains_imported_collective_kibble_result :
    argument.ClaimReliesOnJustification
      .monopoleConclusion .importedResult := by
  decide

theorem spatial_conversion_steps_preserve_independent_approximation_and_averaging :
    argument.stepRule? .stateIntegratedNucleationApproximation =
      some ([], .integratedNucleationApproximation) /\
    argument.stepRule? .stateSelectedSpatialAveraging =
      some ([], .selectedSpatialAveraging) /\
    argument.stepRule? .deriveNearlyCompleteConvertedVolume =
      some ([.nucleationSourceFormula, .retainedNucleationFormula,
        .integratedNucleationApproximation, .selectedSpatialAveraging], .nearlyCompleteConvertedVolume) := by
  decide +kernel

theorem nucleation_steps_preserve_the_separate_source_inputs :
    argument.stepRule? .deriveNucleationSourceFormula =
      some ([.nucleationSetup, .poissonBirthProcess, .nucleationIntegration], .nucleationSourceFormula) /\
    argument.stepRule? .deriveRetainedNucleationFormula =
      some ([.retainedNucleationSetup, .retainedNucleationProcess, .retainedNucleationCalculation],
        .retainedNucleationFormula) /\
    argument.stepRule? .deriveTunnelingExpansionFormula =
      some ([.tunnelingNucleationCalculation], .tunnelingExpansionFormula) /\
    argument.ClaimReliesOnJustification .retainedNucleationFormula .controlledApproximation /\
    argument.ClaimReliesOnJustification .tunnelingExpansionFormula .importedResult := by
  decide +kernel

end PhysicsLogic.Papers.Guth1981
