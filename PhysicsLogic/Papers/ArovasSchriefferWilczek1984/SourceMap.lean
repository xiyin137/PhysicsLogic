import PhysicsLogic.Logic.Route

/-!
# Arovas-Schrieffer-Wilczek 1984 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status. Proposition-valued physics lives in
`PhysicsLogic.Papers.ArovasSchriefferWilczek1984`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ArovasSchriefferWilczek1984

open PhysicsLogic.Logic

inductive Atom where
  | quantumHallStateSetup
  | quasiparticleStateCalculation
  | localizedQuasiparticleStates
  | adiabaticLocalInputs
  | adiabaticTransportSetup
  | adiabaticTheoremCalculation
  | traversalIndependentCyclePhase
  | densityPhaseCalculation
  | quasiholeAdmissibility
  | quasiholeChargeCalculation
  | quasiholeFractionalCharge
  | quasiparticleAdmissibility
  | quasiparticleChargeCalculation
  | quasiparticleOppositeCharge
  | twoQuasiholeConfiguration
  | twoQuasiholeStatisticsSetup
  | twoQuasiholePhaseCalculation
  | exchangePhase
  | statisticsClassificationBridge
  | nonintegralFillingInput
  | fractionalStatistics
  | thirdQuasiholeSetup
  | thirdQuasiholeAssessment
  | pathDependentExchangeScope
  | statisticalPotentialSetup
  | statisticalPotentialCalculation
  | conventionalStatisticsReformulation
  | physicalFluxLocalInputs
  | physicalFluxTubeSetup
  | physicalFluxTubeCalculation
  | arbitraryFluxCharge
  | variationalScopeAssessment
  | qualifiedPaperScope
deriving DecidableEq, Repr

inductive ClaimId where
  | stateSetup
  | stateCalculation
  | localizedStates
  | adiabaticLocalInputs
  | adiabaticSetup
  | adiabaticCalculation
  | adiabaticPhase
  | densityCalculation
  | quasiholeAdmissibility
  | quasiholeChargeCalculation
  | quasiholeCharge
  | quasiparticleAdmissibility
  | quasiparticleChargeCalculation
  | quasiparticleCharge
  | statisticsLocalInputs
  | statisticsSetup
  | statisticsCalculation
  | exchangePhase
  | classificationBridge
  | nonintegralFilling
  | fractionalStatistics
  | thirdParticleSetup
  | thirdParticleAssessment
  | pathDependentScope
  | potentialSetup
  | potentialCalculation
  | potentialReformulation
  | fluxLocalInputs
  | fluxSetup
  | fluxCalculation
  | fluxCharge
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateQuantumHallSetup
  | supplyQuasiparticleStates
  | deriveLocalizedStates
  | stateAdiabaticLocalInputs
  | deriveAdiabaticSetup
  | supplyAdiabaticCalculation
  | deriveAdiabaticPhase
  | supplyDensityCalculation
  | stateQuasiholeAdmissibility
  | supplyQuasiholeChargeCalculation
  | deriveQuasiholeCharge
  | stateQuasiparticleAdmissibility
  | supplyQuasiparticleChargeCalculation
  | deriveQuasiparticleCharge
  | stateStatisticsLocalInputs
  | deriveStatisticsSetup
  | supplyStatisticsCalculation
  | deriveExchangePhase
  | stateClassificationBridge
  | stateNonintegralFilling
  | deriveFractionalStatistics
  | stateThirdParticleSetup
  | stateThirdParticleAssessment
  | derivePathDependentScope
  | statePotentialSetup
  | supplyPotentialCalculation
  | derivePotentialReformulation
  | stateFluxLocalInputs
  | deriveFluxSetup
  | supplyFluxCalculation
  | deriveFluxCharge
  | stateScopeAssessment
  | retainQualifiedScope
deriving DecidableEq, Repr

inductive RouteId where
  | quasiparticleStates
  | adiabaticCycle
  | quasiholeCharge
  | quasiparticleCharge
  | fractionalStatistics
  | statisticalPotential
  | arbitraryFluxTube
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | stateConstruction
  | adiabaticPhase
  | chargeIdentification
  | oppositeChargeIdentification
  | exchangeStatistics
  | effectivePotentialReformulation
  | physicalFluxExtension
  | approximationQualification
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. Arovas, J. R. Schrieffer, and F. Wilczek, Fractional Statistics and the Quantum Hall Effect, Physical Review Letters 53, 722-723 (1984)"
    locator :=
      "Physical Review Letters p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .stateSetup .quantumHallStateSetup .setupPremise
      [originalPaper 722
        "strong-field two-dimensional electron gas at filling one over odd m, with the Laughlin ground state of equation (1)"],
    paperClaim .stateCalculation .quasiparticleStateCalculation .intermediate
      [originalPaper 722
        "equations (2)-(3) give localized quasihole and quasiparticle states"
        .reconstructedStep],
    paperClaim .localizedStates .localizedQuasiparticleStates .intermediate
      [originalPaper 722
        "the selected wavefunctions represent localized quasihole and quasiparticle excitations"],

    paperClaim .adiabaticLocalInputs .adiabaticLocalInputs .setupPremise
      [originalPaper 722
        "normalize the selected quasihole state and choose its slow closed transport loop"],
    paperClaim .adiabaticSetup .adiabaticTransportSetup .setupPremise
      [originalPaper 722
        "combine the represented quasihole state with its normalized slow closed transport data"],
    paperClaim .adiabaticCalculation .adiabaticTheoremCalculation .intermediate
      [originalPaper 722
        "equations (4)-(7) apply the adiabatic theorem and evaluate the additional phase derivative"
        .reconstructedStep],
    paperClaim .adiabaticPhase .traversalIndependentCyclePhase
      .mainConclusion
      [originalPaper 722
        "the state gains an additional phase independent of how slowly the path is traversed"],

    paperClaim .densityCalculation .densityPhaseCalculation .intermediate
      [originalPaper 722
        "equations (7)-(10) express the phase through the one-electron density and evaluate the large-loop contribution"
        .reconstructedStep],
    paperClaim .quasiholeAdmissibility .quasiholeAdmissibility
      .setupPremise
      [originalPaper 722
        "treat the selected localized quasihole as an admissible bulk excitation"],
    paperClaim .quasiholeChargeCalculation .quasiholeChargeCalculation
      .intermediate
      [originalPaper 722
        "compare the adiabatic phase with the electromagnetic loop phase of equation (4)"
        .reconstructedStep],
    paperClaim .quasiholeCharge .quasiholeFractionalCharge
      .mainConclusion
      [originalPaper 723
        "comparison gives quasihole charge magnitude nu times the electron charge"],

    paperClaim .quasiparticleAdmissibility .quasiparticleAdmissibility
      .setupPremise
      [originalPaper 723
        "treat the selected localized quasiparticle as an admissible bulk excitation"],
    paperClaim .quasiparticleChargeCalculation
      .quasiparticleChargeCalculation .intermediate
      [originalPaper 723
        "a similar analysis is asserted for the quasiparticle"],
    paperClaim .quasiparticleCharge .quasiparticleOppositeCharge
      .mainConclusion
      [originalPaper 723
        "the quasiparticle has the opposite charge to the quasihole"],

    paperClaim .statisticsLocalInputs .twoQuasiholeConfiguration
      .setupPremise
      [originalPaper 723
        "equation (11) introduces two well-separated quasiholes with the second well inside or outside the transport loop"],
    paperClaim .statisticsSetup .twoQuasiholeStatisticsSetup .setupPremise
      [originalPaper 723
        "combine the established one-quasihole adiabatic phase with the equation (11) two-quasihole configuration"],
    paperClaim .statisticsCalculation .twoQuasiholePhaseCalculation
      .intermediate
      [originalPaper 723
        "the inside-outside comparison changes the enclosed electron number by minus nu and yields equation (12)"
        .reconstructedStep],
    paperClaim .exchangePhase .exchangePhase .intermediate
      [originalPaper 723
        "the encircling phase is twice the phase for interchange"
        .reconstructedStep],
    paperClaim .classificationBridge .statisticsClassificationBridge
      .intermediate
      [originalPaper 723
        "unit filling recovers Fermi statistics while noninteger filling is identified as fractional statistics"],
    paperClaim .nonintegralFilling .nonintegralFillingInput
      .setupPremise
      [originalPaper 723
        "restrict the fractional-statistics conclusion to noninteger filling"],
    paperClaim .fractionalStatistics .fractionalStatistics
      .mainConclusion
      [originalPaper 723
        "quasiparticles at noninteger filling obey fractional statistics"],
    paperClaim .thirdParticleSetup .thirdQuasiholeSetup
      .setupPremise
      [originalPaper 723
        "place a third quasihole near the exchanging pair"],
    paperClaim .thirdParticleAssessment .thirdQuasiholeAssessment
      .intermediate
      [originalPaper 723
        "a nearby third quasiparticle makes the interchange phase depend on the path"],
    paperClaim .pathDependentScope .pathDependentExchangeScope
      .mainConclusion
      [originalPaper 723
        "the bare pair-permutation definition used for Bose and Fermi statistics is then insufficient"],

    paperClaim .potentialSetup .statisticalPotentialSetup .setupPremise
      [originalPaper 723
        "start from the established quasihole charge, exchange phase, and fractional-statistics classification"],
    paperClaim .potentialCalculation .statisticalPotentialCalculation
      .intermediate
      [originalPaper 723
        "retain equation (13)'s e*/(hbar c) circulation equality and equation (14)'s phi_0 z-hat cross (r-r_b) over 2 pi |r-r_b|^2 vector potential"
        .reconstructedStep],
    paperClaim .potentialReformulation
      .conventionalStatisticsReformulation .mainConclusion
      [originalPaper 723
        "fractional statistics can be replaced by conventional statistics with a more complicated effective Lagrangian"],

    paperClaim .fluxLocalInputs .physicalFluxLocalInputs .setupPremise
      [originalPaper 723
        "pierce the plane with a physical flux tube and retain a nonzero flux quantum"],
    paperClaim .fluxSetup .physicalFluxTubeSetup .setupPremise
      [originalPaper 723
        "combine the previously identified quasihole charge with the local physical flux-tube setup"],
    paperClaim .fluxCalculation .physicalFluxTubeCalculation .intermediate
      [originalPaper 723
        "extend the preceding phase argument to a physical inserted flux"],
    paperClaim .fluxCharge .arbitraryFluxCharge .mainConclusion
      [originalPaper 723
        "charge nu e times flux over the flux quantum accumulates around the tube without requiring a rational flux ratio"],

    paperClaim .scopeAssessment .variationalScopeAssessment .intermediate
      [originalPaper 723
        "footnote 10 notes that the trial wavefunction is variational rather than the actual adiabatic state, expects robustness, and offers an exact model-Hamiltonian reading"],
    paperClaim .scopeResult .qualifiedPaperScope .mainConclusion
      [originalPaper 723
        "retain the variational mismatch and robustness expectation rather than upgrading them to a general proof"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateQuantumHallSetup, premises := [],
      conclusion := .stateSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyQuasiparticleStates, premises := [],
      conclusion := .stateCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLocalizedStates,
      premises := [.stateSetup, .stateCalculation],
      conclusion := .localizedStates, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAdiabaticLocalInputs, premises := [],
      conclusion := .adiabaticLocalInputs, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveAdiabaticSetup,
      premises := [.localizedStates, .adiabaticLocalInputs],
      conclusion := .adiabaticSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyAdiabaticCalculation, premises := [],
      conclusion := .adiabaticCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveAdiabaticPhase,
      premises := [.adiabaticSetup, .adiabaticCalculation],
      conclusion := .adiabaticPhase, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyDensityCalculation, premises := [],
      conclusion := .densityCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .stateQuasiholeAdmissibility, premises := [],
      conclusion := .quasiholeAdmissibility, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyQuasiholeChargeCalculation,
      premises := [],
      conclusion := .quasiholeChargeCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .deriveQuasiholeCharge,
      premises :=
        [.quasiholeAdmissibility, .adiabaticPhase, .densityCalculation,
          .quasiholeChargeCalculation],
      conclusion := .quasiholeCharge,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateQuasiparticleAdmissibility, premises := [],
      conclusion := .quasiparticleAdmissibility, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyQuasiparticleChargeCalculation,
      premises := [],
      conclusion := .quasiparticleChargeCalculation,
      inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveQuasiparticleCharge,
      premises :=
        [.localizedStates, .quasiparticleAdmissibility,
          .quasiparticleChargeCalculation],
      conclusion := .quasiparticleCharge,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStatisticsLocalInputs, premises := [],
      conclusion := .statisticsLocalInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveStatisticsSetup,
      premises := [.adiabaticPhase, .statisticsLocalInputs],
      conclusion := .statisticsSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyStatisticsCalculation,
      premises := [],
      conclusion := .statisticsCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveExchangePhase,
      premises := [.statisticsSetup, .statisticsCalculation],
      conclusion := .exchangePhase, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateClassificationBridge, premises := [],
      conclusion := .classificationBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateNonintegralFilling, premises := [],
      conclusion := .nonintegralFilling, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveFractionalStatistics,
      premises :=
        [.exchangePhase, .classificationBridge, .nonintegralFilling],
      conclusion := .fractionalStatistics,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateThirdParticleSetup, premises := [],
      conclusion := .thirdParticleSetup,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateThirdParticleAssessment, premises := [],
      conclusion := .thirdParticleAssessment,
      inference := .introduce,
      justification := .authorExpectation },
    { id := .derivePathDependentScope,
      premises := [.thirdParticleSetup, .thirdParticleAssessment],
      conclusion := .pathDependentScope,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePotentialSetup,
      premises := [.quasiholeCharge, .exchangePhase, .fractionalStatistics],
      conclusion := .potentialSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPotentialCalculation, premises := [],
      conclusion := .potentialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePotentialReformulation,
      premises := [.potentialSetup, .potentialCalculation],
      conclusion := .potentialReformulation,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFluxLocalInputs, premises := [],
      conclusion := .fluxLocalInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveFluxSetup,
      premises := [.quasiholeCharge, .fluxLocalInputs],
      conclusion := .fluxSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyFluxCalculation, premises := [],
      conclusion := .fluxCalculation, inference := .computation,
      justification := .authorExpectation },
    { id := .deriveFluxCharge,
      premises := [.fluxSetup, .fluxCalculation],
      conclusion := .fluxCharge, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainQualifiedScope, premises := [.scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateQuantumHallSetup =>
      [originalPaper 722
        "select the strong-field Laughlin-state setup of equation (1)"]
  | .supplyQuasiparticleStates =>
      [originalPaper 722
        "construct the localized quasihole and quasiparticle trial states in equations (2)-(3)"
        .reconstructedStep]
  | .deriveLocalizedStates =>
      [originalPaper 722
        "identify the equation (2)-(3) states as localized excitations"
        .reconstructedStep]
  | .stateAdiabaticLocalInputs =>
      [originalPaper 722
        "normalize the quasihole state and choose its slow closed loop"]
  | .deriveAdiabaticSetup =>
      [originalPaper 722
        "combine the represented quasihole with the selected slow transport data"
        .reconstructedStep]
  | .supplyAdiabaticCalculation =>
      [originalPaper 722
        "apply the adiabatic theorem and evaluate equations (4)-(7)"
        .reconstructedStep]
  | .deriveAdiabaticPhase =>
      [originalPaper 722
        "deduce the traversal-rate-independent additional cycle phase"
        .reconstructedStep]
  | .supplyDensityCalculation =>
      [originalPaper 722
        "evaluate the large-loop density contribution in equations (7)-(10)"
        .reconstructedStep]
  | .stateQuasiholeAdmissibility =>
      [originalPaper 722
        "treat the selected quasihole as the admissible bulk excitation whose charge is identified"]
  | .supplyQuasiholeChargeCalculation =>
      [originalPaper 722
        "compare the density phase with the electromagnetic loop phase"
        .reconstructedStep]
  | .deriveQuasiholeCharge =>
      [originalPaper 723
        "identify the quasihole charge as nu times the electron charge"
        .reconstructedStep]
  | .stateQuasiparticleAdmissibility =>
      [originalPaper 723
        "treat the selected quasiparticle as the admissible bulk excitation whose opposite charge is identified"]
  | .supplyQuasiparticleChargeCalculation =>
      [originalPaper 723
        "invoke the asserted analogous quasiparticle calculation"]
  | .deriveQuasiparticleCharge =>
      [originalPaper 723
        "deduce the charge opposite to the quasihole charge"
        .reconstructedStep]
  | .stateStatisticsLocalInputs =>
      [originalPaper 723
        "introduce the separated two-quasihole configuration of equation (11)"]
  | .deriveStatisticsSetup =>
      [originalPaper 723
        "combine the earlier adiabatic phase with the equation (11) configuration"
        .reconstructedStep]
  | .supplyStatisticsCalculation =>
      [originalPaper 723
        "compare inside and outside loops and evaluate equation (12)"
        .reconstructedStep]
  | .deriveExchangePhase =>
      [originalPaper 723
        "obtain the interchange phase from half the encircling phase"
        .reconstructedStep]
  | .stateClassificationBridge =>
      [originalPaper 723
        "classify the noninteger interchange phase by comparison with Bose and Fermi statistics"]
  | .stateNonintegralFilling =>
      [originalPaper 723
        "select the noninteger-filling case for fractional statistics"]
  | .deriveFractionalStatistics =>
      [originalPaper 723
        "combine the exchange phase with the statistics classification"
        .reconstructedStep]
  | .stateThirdParticleSetup =>
      [originalPaper 723
        "place a third quasihole near the exchanging pair"]
  | .stateThirdParticleAssessment =>
      [originalPaper 723
        "assess the path dependence introduced by a nearby third quasiparticle"]
  | .derivePathDependentScope =>
      [originalPaper 723
        "deduce the limitation of a bare pair-permutation definition"
        .reconstructedStep]
  | .statePotentialSetup =>
      [originalPaper 723
        "start the effective-potential reformulation from charge and statistical phase"]
  | .supplyPotentialCalculation =>
      [originalPaper 723
        "retain the circulation equality and explicit inverse-separation vector potential in equations (13)-(14)"
        .reconstructedStep]
  | .derivePotentialReformulation =>
      [originalPaper 723
        "replace fractional statistics by conventional statistics and the effective interaction"
        .reconstructedStep]
  | .stateFluxLocalInputs =>
      [originalPaper 723
        "insert a physical flux tube of arbitrary strength"]
  | .deriveFluxSetup =>
      [originalPaper 723
        "combine the identified fractional quasihole charge with the inserted flux tube"
        .reconstructedStep]
  | .supplyFluxCalculation =>
      [originalPaper 723
        "extend the preceding loop-phase calculation to the inserted flux"]
  | .deriveFluxCharge =>
      [originalPaper 723
        "infer the accumulated charge without a rational-flux restriction"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper 723
        "footnote 10 records the variational mismatch, robustness expectation, and exact model-Hamiltonian option"]
  | .retainQualifiedScope =>
      [originalPaper 723
        "retain the footnote 10 qualifications rather than promote them to a general proof"
        .normalizedStatement]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Fractional Statistics and the Quantum Hall Effect"
    sources :=
      [originalPaper 722 "original article, pp. 722-723"]
    claims := claims
    steps := steps
    mainConclusion := .fractionalStatistics }

def quasiparticleStatesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiparticleStates
    kind := .stateConstruction
    dependsOn := []
    steps :=
      [.stateQuantumHallSetup, .supplyQuasiparticleStates,
        .deriveLocalizedStates]
    outputs := [.localizedStates] }

def adiabaticCycleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .adiabaticCycle
    kind := .adiabaticPhase
    dependsOn := [.quasiparticleStates]
    steps :=
      [.stateAdiabaticLocalInputs, .deriveAdiabaticSetup,
        .supplyAdiabaticCalculation,
        .deriveAdiabaticPhase]
    outputs := [.adiabaticPhase] }

def quasiholeChargeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiholeCharge
    kind := .chargeIdentification
    dependsOn := [.adiabaticCycle]
    steps :=
      [.supplyDensityCalculation, .stateQuasiholeAdmissibility,
        .supplyQuasiholeChargeCalculation,
        .deriveQuasiholeCharge]
    outputs := [.quasiholeCharge] }

def quasiparticleChargeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiparticleCharge
    kind := .oppositeChargeIdentification
    dependsOn := [.quasiparticleStates]
    steps :=
      [.stateQuasiparticleAdmissibility,
        .supplyQuasiparticleChargeCalculation,
        .deriveQuasiparticleCharge]
    outputs := [.quasiparticleCharge] }

def fractionalStatisticsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fractionalStatistics
    kind := .exchangeStatistics
    dependsOn := [.adiabaticCycle]
    steps :=
      [.stateStatisticsLocalInputs, .deriveStatisticsSetup,
        .supplyStatisticsCalculation,
        .deriveExchangePhase, .stateClassificationBridge,
        .stateNonintegralFilling, .deriveFractionalStatistics,
        .stateThirdParticleSetup,
        .stateThirdParticleAssessment, .derivePathDependentScope]
    outputs :=
      [.exchangePhase, .fractionalStatistics, .pathDependentScope] }

def statisticalPotentialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .statisticalPotential
    kind := .effectivePotentialReformulation
    dependsOn := [.fractionalStatistics, .quasiholeCharge]
    steps :=
      [.statePotentialSetup, .supplyPotentialCalculation,
        .derivePotentialReformulation]
    outputs := [.potentialReformulation] }

def arbitraryFluxTubeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .arbitraryFluxTube
    kind := .physicalFluxExtension
    dependsOn := [.quasiholeCharge]
    steps :=
      [.stateFluxLocalInputs, .deriveFluxSetup,
        .supplyFluxCalculation, .deriveFluxCharge]
    outputs := [.fluxCharge] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope
    kind := .approximationQualification
    dependsOn := []
    steps := [.stateScopeAssessment, .retainQualifiedScope]
    outputs := [.scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [
    quasiparticleStatesRoute,
    adiabaticCycleRoute,
    quasiholeChargeRoute,
    quasiparticleChargeRoute,
    fractionalStatisticsRoute,
    statisticalPotentialRoute,
    arbitraryFluxTubeRoute,
    scopeRoute
  ]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem source_map_is_well_formed :
    routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    quasiparticleStatesRoute.dependsOn = [] ∧
      adiabaticCycleRoute.dependsOn = [.quasiparticleStates] ∧
      quasiholeChargeRoute.dependsOn = [.adiabaticCycle] ∧
      quasiparticleChargeRoute.dependsOn = [.quasiparticleStates] ∧
      fractionalStatisticsRoute.dependsOn = [.adiabaticCycle] ∧
      statisticalPotentialRoute.dependsOn =
        [.fractionalStatistics, .quasiholeCharge] ∧
      arbitraryFluxTubeRoute.dependsOn = [.quasiholeCharge] ∧
      scopeRoute.dependsOn = [] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds quasiparticleStatesRoute = [] ∧
      routedArgument.routeDependencyIds adiabaticCycleRoute =
        [.quasiparticleStates] ∧
      routedArgument.routeDependencyIds quasiholeChargeRoute =
        [.adiabaticCycle, .quasiparticleStates] ∧
      routedArgument.routeDependencyIds quasiparticleChargeRoute =
        [.quasiparticleStates] ∧
      routedArgument.routeDependencyIds fractionalStatisticsRoute =
        [.adiabaticCycle, .quasiparticleStates] ∧
      routedArgument.routeDependencyIds statisticalPotentialRoute =
        [.fractionalStatistics, .quasiholeCharge, .adiabaticCycle,
          .quasiparticleStates] ∧
      routedArgument.routeDependencyIds arbitraryFluxTubeRoute =
        [.quasiholeCharge, .adiabaticCycle,
          .quasiparticleStates] ∧
      routedArgument.routeDependencyIds scopeRoute = [] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    quasiparticleStatesRoute.outputs = [.localizedStates] ∧
      adiabaticCycleRoute.outputs = [.adiabaticPhase] ∧
      quasiholeChargeRoute.outputs = [.quasiholeCharge] ∧
      quasiparticleChargeRoute.outputs = [.quasiparticleCharge] ∧
      fractionalStatisticsRoute.outputs =
        [.exchangePhase, .fractionalStatistics, .pathDependentScope] ∧
      statisticalPotentialRoute.outputs = [.potentialReformulation] ∧
      arbitraryFluxTubeRoute.outputs = [.fluxCharge] ∧
      scopeRoute.outputs = [.scopeResult] := by
  native_decide

theorem source_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateQuantumHallSetup =
        some ([], .stateSetup) ∧
      argument.stepRule? .stateAdiabaticLocalInputs =
        some ([], .adiabaticLocalInputs) ∧
      argument.stepRule? .stateQuasiholeAdmissibility =
        some ([], .quasiholeAdmissibility) ∧
      argument.stepRule? .stateQuasiparticleAdmissibility =
        some ([], .quasiparticleAdmissibility) ∧
      argument.stepRule? .stateStatisticsLocalInputs =
        some ([], .statisticsLocalInputs) ∧
      argument.stepRule? .stateNonintegralFilling =
        some ([], .nonintegralFilling) ∧
      argument.stepRule? .stateThirdParticleSetup =
        some ([], .thirdParticleSetup) ∧
      argument.stepRule? .stateFluxLocalInputs =
        some ([], .fluxLocalInputs) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

-- Implication-shaped calculations and interpretive assessments are supplied
-- independently; result steps apply them to selected setups.
theorem calculation_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyQuasiparticleStates =
        some ([], .stateCalculation) ∧
      argument.stepRule? .supplyAdiabaticCalculation =
        some ([], .adiabaticCalculation) ∧
      argument.stepRule? .supplyDensityCalculation =
        some ([], .densityCalculation) ∧
      argument.stepRule? .supplyQuasiholeChargeCalculation =
        some ([], .quasiholeChargeCalculation) ∧
      argument.stepRule? .supplyQuasiparticleChargeCalculation =
        some ([], .quasiparticleChargeCalculation) ∧
      argument.stepRule? .supplyStatisticsCalculation =
        some ([], .statisticsCalculation) ∧
      argument.stepRule? .stateClassificationBridge =
        some ([], .classificationBridge) ∧
      argument.stepRule? .stateThirdParticleAssessment =
        some ([], .thirdParticleAssessment) ∧
      argument.stepRule? .supplyPotentialCalculation =
        some ([], .potentialCalculation) ∧
      argument.stepRule? .supplyFluxCalculation =
        some ([], .fluxCalculation) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveLocalizedStates =
        some ([.stateSetup, .stateCalculation], .localizedStates) ∧
      argument.stepRule? .deriveAdiabaticSetup =
        some ([.localizedStates, .adiabaticLocalInputs],
          .adiabaticSetup) ∧
      argument.stepRule? .deriveAdiabaticPhase =
        some ([.adiabaticSetup, .adiabaticCalculation],
          .adiabaticPhase) ∧
      argument.stepRule? .deriveQuasiholeCharge =
        some ([.quasiholeAdmissibility, .adiabaticPhase,
          .densityCalculation,
          .quasiholeChargeCalculation], .quasiholeCharge) ∧
      argument.stepRule? .deriveQuasiparticleCharge =
        some ([.localizedStates, .quasiparticleAdmissibility,
          .quasiparticleChargeCalculation],
          .quasiparticleCharge) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveStatisticsSetup =
        some ([.adiabaticPhase, .statisticsLocalInputs],
          .statisticsSetup) ∧
      argument.stepRule? .deriveExchangePhase =
        some ([.statisticsSetup, .statisticsCalculation],
          .exchangePhase) ∧
      argument.stepRule? .deriveFractionalStatistics =
        some ([.exchangePhase, .classificationBridge,
          .nonintegralFilling],
          .fractionalStatistics) ∧
      argument.stepRule? .derivePathDependentScope =
        some ([.thirdParticleSetup, .thirdParticleAssessment],
          .pathDependentScope) ∧
      argument.stepRule? .statePotentialSetup =
        some ([.quasiholeCharge, .exchangePhase, .fractionalStatistics],
          .potentialSetup) ∧
      argument.stepRule? .derivePotentialReformulation =
        some ([.potentialSetup, .potentialCalculation],
          .potentialReformulation) ∧
      argument.stepRule? .deriveFluxSetup =
        some ([.quasiholeCharge, .fluxLocalInputs], .fluxSetup) ∧
      argument.stepRule? .deriveFluxCharge =
        some ([.fluxSetup, .fluxCalculation], .fluxCharge) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([.scopeAssessment], .scopeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .deriveAdiabaticSetup =
        some ([.localizedStates, .adiabaticLocalInputs],
          .adiabaticSetup) ∧
      argument.stepRule? .deriveQuasiholeCharge =
        some ([.quasiholeAdmissibility, .adiabaticPhase,
          .densityCalculation,
          .quasiholeChargeCalculation], .quasiholeCharge) ∧
      argument.stepRule? .deriveQuasiparticleCharge =
        some ([.localizedStates, .quasiparticleAdmissibility,
          .quasiparticleChargeCalculation],
          .quasiparticleCharge) ∧
      argument.stepRule? .deriveStatisticsSetup =
        some ([.adiabaticPhase, .statisticsLocalInputs],
          .statisticsSetup) ∧
      argument.stepRule? .statePotentialSetup =
        some ([.quasiholeCharge, .exchangePhase, .fractionalStatistics],
          .potentialSetup) ∧
      argument.stepRule? .deriveFluxSetup =
        some ([.quasiholeCharge, .fluxLocalInputs], .fluxSetup) := by
  native_decide

end PhysicsLogic.Papers.ArovasSchriefferWilczek1984
