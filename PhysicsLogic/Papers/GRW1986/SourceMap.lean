import PhysicsLogic.Logic.Route

/-!
# Ghirardi-Rimini-Weber 1986 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status.  The proposition-valued physics is in
`PhysicsLogic.Papers.GRW1986`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GRW1986

open PhysicsLogic.Logic

inductive Atom where
  | masterEquationSetup
  | localizationMasterFormulaPackage
  | masterEquationCalculation
  | pureInitialStatisticalState
  | tracePreservingMixtureDynamics
  | individualStochasticSetup
  | individualBranchingCalculation
  | individualStochasticEvolution
  | freeParticleSetup
  | freeParticleCalculation
  | coherenceSuppressionAndClassicalMeans
  | trajectorySetup
  | trajectoryCalculation
  | scopedTrajectoryDescription
  | constituentSetup
  | macroscopicBranchPairSetup
  | amplificationCalculation
  | amplifiedCenterOfMassDynamics
  | rigidBodySetup
  | rigidBodyCalculation
  | rigidBodyReduction
  | parameterLocalInputs
  | parameterSetup
  | parameterCalculation
  | microscopicMacroscopicSeparation
  | measurementLocalInputs
  | measurementSetup
  | measurementCalculation
  | pointerReduction
  | energySetup
  | energyCalculation
  | smallEnergyNonconservation
  | phaseSpaceLocalInputs
  | phaseSpaceSetup
  | phaseSpaceCalculation
  | stochasticClassicalMechanics
  | phaseSpaceExactnessBridge
  | effectiveClassicalRecovery
  | scopeAssessment
  | qualifiedScope
deriving DecidableEq, Repr

inductive ClaimId where
  | masterSetup
  | masterFormula
  | masterCalculation
  | pureInitialState
  | masterResult
  | stochasticSetup
  | stochasticCalculation
  | stochasticResult
  | freeSetup
  | freeCalculation
  | freeResult
  | trajectorySetup
  | trajectoryCalculation
  | trajectoryResult
  | constituentSetup
  | branchPairSetup
  | amplificationCalculation
  | amplificationResult
  | rigidSetup
  | rigidCalculation
  | rigidResult
  | parameterInputs
  | parameterSetup
  | parameterCalculation
  | parameterResult
  | measurementInputs
  | measurementSetup
  | measurementCalculation
  | measurementResult
  | energySetup
  | energyCalculation
  | energyResult
  | phaseSpaceInputs
  | phaseSpaceSetup
  | phaseSpaceCalculation
  | phaseSpaceResult
  | phaseSpaceExactnessBridge
  | effectiveClassicalResult
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateMasterSetup
  | retainLocalizationMasterFormulaPackage
  | supplyMasterCalculation
  | statePureInitialState
  | deriveMasterResult
  | stateStochasticSetup
  | supplyStochasticCalculation
  | deriveStochasticResult
  | stateFreeSetup
  | supplyFreeCalculation
  | deriveFreeResult
  | stateTrajectorySetup
  | supplyTrajectoryCalculation
  | deriveTrajectoryResult
  | stateConstituentSetup
  | stateMacroscopicBranchPairSetup
  | supplyAmplificationCalculation
  | deriveAmplificationResult
  | stateRigidSetup
  | supplyRigidCalculation
  | deriveRigidResult
  | stateParameterInputs
  | deriveParameterSetup
  | supplyParameterCalculation
  | deriveParameterResult
  | stateMeasurementInputs
  | deriveMeasurementSetup
  | supplyMeasurementCalculation
  | deriveMeasurementResult
  | stateEnergySetup
  | supplyEnergyCalculation
  | deriveEnergyResult
  | statePhaseSpaceInputs
  | derivePhaseSpaceSetup
  | supplyPhaseSpaceCalculation
  | derivePhaseSpaceResult
  | supplyPhaseSpaceExactnessBridge
  | deriveEffectiveClassicalResult
  | stateScopeAssessment
  | deriveScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | ensembleMasterEquation
  | individualStochasticProcess
  | freeMacroscopicBehavior
  | trajectoryDescription
  | constituentAmplification
  | rigidBodyReduction
  | parameterCalibration
  | measurementReduction
  | energyAssessment
  | phaseSpaceClassicalLimit
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | randomLocalizationMasterEquation
  | stochasticIndividualEvolution
  | exactFreeParticleSolution
  | selectiveTrajectoryConstruction
  | compositeRateAmplification
  | controlledRigidBodyApproximation
  | phenomenologicalParameterChoice
  | scopedMeasurementInterpretation
  | energyViolationEstimate
  | controlledPhaseSpaceApproximation
  | explicitLimitations
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "G. C. Ghirardi, A. Rimini, and T. Weber, Unified Dynamics for Microscopic and Macroscopic Systems, Physical Review D 34, 470-491 (1986)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal p. " ++ toString page) description relation

def pageRange
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal " ++ pages) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .masterSetup .masterEquationSetup .setupPremise
      [pageRange "pp. 472-474, eqs. (2.7)-(3.4)"
        "define the Gaussian localization integral, coordinate damping, random occurrence times, actual forward kernel derivative, normalized density representation, and physical endpoint states"],
    paperClaim .masterFormula .localizationMasterFormulaPackage .intermediate
      [journalPage 473
        "retain the printed Gaussian localization integral, coordinate damping identity, master equation, and coordinate non-Hamiltonian term"
        .reconstructedStep],
    paperClaim .masterCalculation .masterEquationCalculation .intermediate
      [pageRange "pp. 473-474, eqs. (3.2)-(3.6)"
        "supply semigroup mathematics, differentiate the actual trace-square integral, and retain Hamiltonian trace cyclicity; purity loss is derived from the Gaussian term"
        .reconstructedStep],
    paperClaim .pureInitialState .pureInitialStatisticalState .setupPremise
      [journalPage 473
        "select a normalized positive initial density with actual trace-square purity one"],
    paperClaim .masterResult .tracePreservingMixtureDynamics .mainConclusion
      [journalPage 473
        "the fixed forward statistical-state evolution preserves trace and makes the actual initially pure density mixed at positive elapsed time"],
    paperClaim .stochasticSetup .individualStochasticSetup .setupPremise
      [pageRange "pp. 471-473"
        "postulate spontaneous localization events occurring at random times"],
    paperClaim .stochasticCalculation .individualBranchingCalculation
      .intermediate
      [pageRange "pp. 472-473, eqs. (2.7)-(2.9)"
        "interpret localization outcomes through operation-valued probabilities"
        .reconstructedStep],
    paperClaim .stochasticResult .individualStochasticEvolution
      .mainConclusion
      [pageRange "pp. 471-473"
        "individual localization is stochastic even though the nonselective ensemble equation is fixed"],
    paperClaim .freeSetup .freeParticleSetup .setupPremise
      [pageRange "pp. 473-474, Sec. III"
        "specialize the modified equation to a free macroscopic particle in one dimension"],
    paperClaim .freeCalculation .freeParticleCalculation .intermediate
      [pageRange "pp. 474-477, Secs. III-IV"
        "solve the free equation and compare spreads, means, and off-diagonal damping with quantum and classical evolution"
        .reconstructedStep],
    paperClaim .freeResult .coherenceSuppressionAndClassicalMeans
      .mainConclusion
      [pageRange "pp. 476-477"
        "far-separated coherence is rapidly suppressed while macroscopic mean motion agrees with classical mechanics over the stated interval"],
    paperClaim .trajectorySetup .trajectorySetup .setupPremise
      [journalPage 477
        "select uniformly finite position tubes, forward selective evolution, trace regularity, and explicit resolution/expected-count margins"],
    paperClaim .trajectoryCalculation .trajectoryCalculation .intermediate
      [pageRange "p. 477, eqs. (5.1)-(5.5)"
        "supply trace/interchange and Gaussian-window calculations, history-law normalization, regularity, Poisson count marginal, projectivity, and selected-kernel representation; retain separate practical approximation and classical interpretation"
        .reconstructedStep,
       pageRange "p. 473, eqs. (2.7)-(2.9), (3.1); p. 477, eq. (5.1)"
        "reconstruct the ordered Poisson/Gaussian record measure with represented Hamiltonian conjugation; derive event probability from the actual selected-ensemble trace, not an assumed probability equality"
        .reconstructedStep],
    paperClaim .trajectoryResult .scopedTrajectoryDescription
      .mainConclusion
      [journalPage 477
        "the actual trace obeys the exponential survival bound and vanishes at long times; practical trajectory accuracy remains a separate qualified input"],
    paperClaim .constituentSetup .constituentSetup .setupPremise
      [pageRange "pp. 478-479, eqs. (6.1)-(6.2)"
        "postulate the same elementary localization process for every microscopic constituent"],
    paperClaim .branchPairSetup .macroscopicBranchPairSetup .setupPremise
      [pageRange "pp. 478-480 and p. 482"
        "select macroscopically distinct pointer branches whose differing constituents make one localization destroy their coherence"],
    paperClaim .amplificationCalculation .amplificationCalculation
      .intermediate
      [pageRange "pp. 478-479, eqs. (6.3)-(6.10)"
        "take the internal trace and sum constituent localization frequencies in the center-of-mass equation"
        .reconstructedStep],
    paperClaim .amplificationResult .amplifiedCenterOfMassDynamics
      .mainConclusion
      [pageRange "pp. 478-480"
        "the center-of-mass equation has the same localization form with the sum of constituent rates, amplifying pointer-branch decorrelation"],
    paperClaim .rigidSetup .rigidBodySetup .setupPremise
      [journalPage 479
        "assume internal coordinates sharply localized relative to the localization length"],
    paperClaim .rigidCalculation .rigidBodyCalculation .intermediate
      [pageRange "pp. 479-480, eqs. (6.11)-(6.15)"
        "factor and approximate the localization map for an almost rigid body"
        .reconstructedStep],
    paperClaim .rigidResult .rigidBodyReduction .mainConclusion
      [journalPage 480
        "internal and center-of-mass motion approximately decouple, leaving internal structure unaffected while localizing the center of mass"],
    paperClaim .parameterInputs .parameterLocalInputs .setupPremise
      [journalPage 480
        "retain the universal constituent postulate and choose one elementary localization rate and localization length"],
    paperClaim .parameterSetup .parameterSetup .intermediate
      [pageRange "pp. 480-482"
        "assemble the calibration basis from the free, trajectory, amplification, and rigid-body results"
        .reconstructedStep],
    paperClaim .parameterCalculation .parameterCalculation .intermediate
      [pageRange "pp. 480-482, Sec. VII"
        "estimate microscopic event rarity, macroscopic amplification, packet spreading, coherence lifetime, and trajectory accuracy"
        .reconstructedStep],
    paperClaim .parameterResult .microscopicMacroscopicSeparation
      .mainConclusion
      [pageRange "pp. 480-482"
        "the same constituent localization dynamics and one parameter choice leave microscopic quantum predictions practically unchanged while deriving rapid macroscopic suppression and time-scoped classical motion"],
    paperClaim .measurementInputs .measurementLocalInputs .setupPremise
      [pageRange "pp. 478-480 and p. 482"
        "select rapid apparatus triggering, macroscopically distinct pointer branches, and the rapid-triggering bridge"],
    paperClaim .measurementSetup .measurementSetup .intermediate
      [pageRange "pp. 478-480 and p. 482"
        "combine local pointer data with amplified decorrelation and calibrated rapid suppression"
        .reconstructedStep],
    paperClaim .measurementCalculation .measurementCalculation .intermediate
      [pageRange "pp. 478-480 and p. 482"
        "apply amplified constituent localization to the macroscopic parts of the apparatus"
        .reconstructedStep],
    paperClaim .measurementResult .pointerReduction .mainConclusion
      [journalPage 482
        "obtain wave-packet reduction and a definite final pointer position for the scoped rapid-triggering case"],
    paperClaim .energySetup .energySetup .setupPremise
      [journalPage 482
        "retain the non-Hamiltonian term in the free-particle master equation"],
    paperClaim .energyCalculation .energyCalculation .intermediate
      [pageRange "pp. 482-483, eqs. (7.1)-(7.2)"
        "calculate the secular energy increase and estimate microscopic and bulk heating rates"
        .reconstructedStep],
    paperClaim .energyResult .smallEnergyNonconservation .mainConclusion
      [pageRange "pp. 482-483"
        "energy is not exactly conserved, but the proposed parameters make the estimated increase extremely small"],
    paperClaim .phaseSpaceInputs .phaseSpaceLocalInputs .setupPremise
      [pageRange "pp. 483-484, Sec. VIII"
        "retain the calibrated free-particle setting and Gaussian packet ensemble"],
    paperClaim .phaseSpaceSetup .phaseSpaceSetup .intermediate
      [pageRange "pp. 483-484, Sec. VIII"
        "combine the free-particle outputs with the selected phase-space regime"
        .reconstructedStep],
    paperClaim .phaseSpaceCalculation .phaseSpaceCalculation .intermediate
      [pageRange "pp. 483-484, Sec. VIII, with the Appendix E check on pp. 488-489"
        "derive the approximate phase-space density and its Fokker-Planck diffusion equation"
        .reconstructedStep],
    paperClaim .phaseSpaceResult .stochasticClassicalMechanics
      .mainConclusion
      [pageRange "pp. 484-485"
        "the macroscopic phase-space dynamics has classical Liouville drift plus very small stochastic diffusion"],
    paperClaim .phaseSpaceExactnessBridge .phaseSpaceExactnessBridge
      .intermediate
      [journalPage 484
        "the first term alone is pure classical Liouville motion, while the retained second term produces nonzero stochastic diffusion and therefore prevents exact replacement by pure classical motion"
        .reconstructedStep],
    paperClaim .effectiveClassicalResult .effectiveClassicalRecovery
      .mainConclusion
      [journalPage 485
        "the modified quantum dynamics yields stochastic phase-space mechanics with classical features, not exact deterministic classical mechanics"
        .reconstructedStep],
    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [pageRange "pp. 471-472, 479-480, 482, and 485"
        "collect the postulated localization origin, free one-dimensional calculations, rigid-body approximations, and promised future measurement treatment"],
    paperClaim .scopeResult .qualifiedScope .mainConclusion
      [pageRange "pp. 471-472 and 482"
        "the physical origin of spontaneous localization is not supplied and the exhaustive measurement analysis is deferred"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMasterSetup, premises := [], conclusion := .masterSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .retainLocalizationMasterFormulaPackage,
      premises := [.masterSetup], conclusion := .masterFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyMasterCalculation, premises := [],
      conclusion := .masterCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .statePureInitialState, premises := [],
      conclusion := .pureInitialState, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveMasterResult,
      premises := [.masterSetup, .masterCalculation, .pureInitialState],
      conclusion := .masterResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateStochasticSetup, premises := [],
      conclusion := .stochasticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStochasticCalculation, premises := [],
      conclusion := .stochasticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStochasticResult,
      premises := [.masterResult, .stochasticSetup, .stochasticCalculation],
      conclusion := .stochasticResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateFreeSetup, premises := [],
      conclusion := .freeSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyFreeCalculation, premises := [],
      conclusion := .freeCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveFreeResult,
      premises := [.freeSetup, .freeCalculation],
      conclusion := .freeResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateTrajectorySetup, premises := [],
      conclusion := .trajectorySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTrajectoryCalculation, premises := [],
      conclusion := .trajectoryCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveTrajectoryResult,
      premises := [.trajectorySetup, .trajectoryCalculation],
      conclusion := .trajectoryResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateConstituentSetup, premises := [],
      conclusion := .constituentSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMacroscopicBranchPairSetup, premises := [],
      conclusion := .branchPairSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAmplificationCalculation,
      premises := [],
      conclusion := .amplificationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveAmplificationResult,
      premises := [.constituentSetup, .branchPairSetup,
        .amplificationCalculation],
      conclusion := .amplificationResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateRigidSetup, premises := [],
      conclusion := .rigidSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyRigidCalculation, premises := [],
      conclusion := .rigidCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveRigidResult,
      premises := [.rigidSetup, .rigidCalculation],
      conclusion := .rigidResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateParameterInputs, premises := [],
      conclusion := .parameterInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveParameterSetup,
      premises := [.freeResult, .trajectoryResult,
        .amplificationResult, .rigidResult, .parameterInputs],
      conclusion := .parameterSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyParameterCalculation, premises := [],
      conclusion := .parameterCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveParameterResult,
      premises := [.parameterInputs, .amplificationResult,
        .parameterSetup, .parameterCalculation],
      conclusion := .parameterResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .stateMeasurementInputs, premises := [],
      conclusion := .measurementInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveMeasurementSetup,
      premises := [.amplificationResult, .parameterResult,
        .measurementInputs],
      conclusion := .measurementSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyMeasurementCalculation,
      premises := [],
      conclusion := .measurementCalculation, inference := .reduction,
      justification := .interpretiveInference },
    { id := .deriveMeasurementResult,
      premises := [.measurementSetup, .measurementCalculation],
      conclusion := .measurementResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateEnergySetup, premises := [],
      conclusion := .energySetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyEnergyCalculation, premises := [],
      conclusion := .energyCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveEnergyResult,
      premises := [.energySetup, .energyCalculation],
      conclusion := .energyResult, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .statePhaseSpaceInputs, premises := [],
      conclusion := .phaseSpaceInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .derivePhaseSpaceSetup,
      premises := [.freeResult, .phaseSpaceInputs],
      conclusion := .phaseSpaceSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyPhaseSpaceCalculation,
      premises := [],
      conclusion := .phaseSpaceCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .derivePhaseSpaceResult,
      premises := [.phaseSpaceSetup, .phaseSpaceCalculation],
      conclusion := .phaseSpaceResult,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyPhaseSpaceExactnessBridge,
      premises := [],
      conclusion := .phaseSpaceExactnessBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveEffectiveClassicalResult,
      premises := [.phaseSpaceSetup, .phaseSpaceCalculation,
        .phaseSpaceExactnessBridge],
      conclusion := .effectiveClassicalResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .deriveScopeResult, premises := [.scopeAssessment],
      conclusion := .scopeResult, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateMasterSetup =>
      [pageRange "pp. 472-474" "state the random localization master equation with actual forward derivatives and normalized kernel endpoints"]
  | .retainLocalizationMasterFormulaPackage =>
      [journalPage 473
        "retain the printed localization-map and master-equation formula package"
        .reconstructedStep]
  | .supplyMasterCalculation =>
      [journalPage 473 "supply trace-square differentiation and Hamiltonian trace cyclicity for equation (3.3)"
        .reconstructedStep]
  | .statePureInitialState =>
      [journalPage 473
        "select the initially pure state used in the mixture conclusion"]
  | .deriveMasterResult =>
      [journalPage 473 "derive strict actual purity decrease and mixedness, separately from any actual outcome"]
  | .stateStochasticSetup =>
      [journalPage 471 "postulate spontaneous localization"]
  | .supplyStochasticCalculation =>
      [journalPage 473 "use the localization-operation probabilities"
        .reconstructedStep]
  | .deriveStochasticResult =>
      [pageRange "pp. 471-473" "distinguish individual randomness from ensemble evolution"]
  | .stateFreeSetup =>
      [journalPage 473 "specialize to a free particle"]
  | .supplyFreeCalculation =>
      [pageRange "pp. 474-477" "solve and compare the free evolution"
        .reconstructedStep]
  | .deriveFreeResult =>
      [journalPage 477 "obtain suppression and classical mean motion"]
  | .stateTrajectorySetup =>
      [journalPage 477 "select forward-time evolution and uniformly finite tubes with explicit resolution and expected-count margins"]
  | .supplyTrajectoryCalculation =>
      [pageRange "p. 477, eqs. (5.1)-(5.5)" "supply the trace and Gaussian calculations separately from practical accuracy"
        .reconstructedStep]
  | .deriveTrajectoryResult =>
      [journalPage 477 "derive the trace survival bound and retain independently supplied practical accuracy"]
  | .stateConstituentSetup =>
      [journalPage 478 "postulate localizations for every constituent"]
  | .stateMacroscopicBranchPairSetup =>
      [pageRange "pp. 478-480 and p. 482"
        "select the macroscopically distinct pointer branches whose differing constituents make one localization suppress their coherence"]
  | .supplyAmplificationCalculation =>
      [pageRange "pp. 478-479" "derive rate addition and reduced dynamics"
        .reconstructedStep]
  | .deriveAmplificationResult =>
      [pageRange "pp. 478-480" "derive amplified center-of-mass localization"]
  | .stateRigidSetup =>
      [journalPage 479 "assume narrowly confined internal coordinates"]
  | .supplyRigidCalculation =>
      [pageRange "pp. 479-480" "perform the rigid-body factorization"
        .reconstructedStep]
  | .deriveRigidResult =>
      [journalPage 480 "derive decoupling and internal stability"]
  | .stateParameterInputs =>
      [journalPage 480
        "retain constituent localization and choose elementary parameters"]
  | .deriveParameterSetup =>
      [pageRange "pp. 480-482"
        "assemble the calibration basis from prior physical outputs"
        .reconstructedStep]
  | .supplyParameterCalculation =>
      [pageRange "pp. 480-482" "estimate microscopic and macroscopic effects"
        .reconstructedStep]
  | .deriveParameterResult =>
      [pageRange "pp. 480-482" "derive the scale-separated behavior"]
  | .stateMeasurementInputs =>
      [pageRange "pp. 478-480 and p. 482"
        "state the local rapid pointer-triggering inputs"]
  | .deriveMeasurementSetup =>
      [pageRange "pp. 478-480 and p. 482"
        "combine branch decorrelation and calibrated rapid suppression"
        .reconstructedStep]
  | .supplyMeasurementCalculation =>
      [journalPage 482 "apply amplified localization to the apparatus"
        .reconstructedStep]
  | .deriveMeasurementResult =>
      [journalPage 482 "derive reduction and definite pointer position"]
  | .stateEnergySetup =>
      [journalPage 482 "retain the non-Hamiltonian energy contribution"]
  | .supplyEnergyCalculation =>
      [pageRange "pp. 482-483" "estimate energy and temperature increase"
        .reconstructedStep]
  | .deriveEnergyResult =>
      [journalPage 483 "retain small but nonzero energy violation"]
  | .statePhaseSpaceInputs =>
      [journalPage 483 "select the calibrated free-particle ensemble"]
  | .derivePhaseSpaceSetup =>
      [journalPage 483
        "combine free-particle outputs with the phase-space regime"
        .reconstructedStep]
  | .supplyPhaseSpaceCalculation =>
      [pageRange "pp. 483-484, with Appendix E check on pp. 488-489"
        "derive the Fokker-Planck equation"
        .reconstructedStep]
  | .derivePhaseSpaceResult =>
      [pageRange "pp. 484-485"
        "identify classical drift and small diffusion"]
  | .supplyPhaseSpaceExactnessBridge =>
      [journalPage 484
        "use the retained diffusion term to exclude exact pure-Liouville replacement"
        .reconstructedStep]
  | .deriveEffectiveClassicalResult =>
      [journalPage 485
        "retain stochastic mechanics with classical features as effective rather than exact classical recovery"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [pageRange "pp. 471-472 and p. 482" "state unresolved origin and deferred measurement work"]
  | .deriveScopeResult =>
      [pageRange "pp. 471-472 and p. 482" "retain the explicit limitations"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def masterRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .ensembleMasterEquation, kind := .randomLocalizationMasterEquation,
    dependsOn := [],
    steps := [.stateMasterSetup, .retainLocalizationMasterFormulaPackage,
      .supplyMasterCalculation,
      .statePureInitialState,
      .deriveMasterResult],
    outputs := [.masterFormula, .masterResult] }

def stochasticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .individualStochasticProcess,
    kind := .stochasticIndividualEvolution,
    dependsOn := [.ensembleMasterEquation],
    steps := [.stateStochasticSetup, .supplyStochasticCalculation,
      .deriveStochasticResult],
    outputs := [.stochasticResult] }

def freeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .freeMacroscopicBehavior, kind := .exactFreeParticleSolution,
    dependsOn := [],
    steps := [.stateFreeSetup, .supplyFreeCalculation, .deriveFreeResult],
    outputs := [.freeResult] }

def trajectoryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .trajectoryDescription, kind := .selectiveTrajectoryConstruction,
    dependsOn := [],
    steps := [.stateTrajectorySetup, .supplyTrajectoryCalculation,
      .deriveTrajectoryResult],
    outputs := [.trajectoryResult] }

def amplificationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .constituentAmplification, kind := .compositeRateAmplification,
    dependsOn := [],
    steps := [.stateConstituentSetup, .stateMacroscopicBranchPairSetup,
      .supplyAmplificationCalculation, .deriveAmplificationResult],
    outputs := [.amplificationResult] }

def rigidRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rigidBodyReduction, kind := .controlledRigidBodyApproximation,
    dependsOn := [],
    steps := [.stateRigidSetup, .supplyRigidCalculation, .deriveRigidResult],
    outputs := [.rigidResult] }

def parameterRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parameterCalibration, kind := .phenomenologicalParameterChoice,
    dependsOn := [.freeMacroscopicBehavior, .trajectoryDescription,
      .constituentAmplification, .rigidBodyReduction],
    steps := [.stateParameterInputs, .deriveParameterSetup,
      .supplyParameterCalculation,
      .deriveParameterResult],
    outputs := [.parameterResult] }

def measurementRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .measurementReduction, kind := .scopedMeasurementInterpretation,
    dependsOn := [.constituentAmplification, .parameterCalibration],
    steps := [.stateMeasurementInputs, .deriveMeasurementSetup,
      .supplyMeasurementCalculation,
      .deriveMeasurementResult],
    outputs := [.measurementResult] }

def energyRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .energyAssessment, kind := .energyViolationEstimate,
    dependsOn := [],
    steps := [.stateEnergySetup, .supplyEnergyCalculation,
      .deriveEnergyResult],
    outputs := [.energyResult] }

def phaseSpaceRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phaseSpaceClassicalLimit,
    kind := .controlledPhaseSpaceApproximation,
    dependsOn := [.freeMacroscopicBehavior],
    steps := [.statePhaseSpaceInputs, .derivePhaseSpaceSetup,
      .supplyPhaseSpaceCalculation,
      .derivePhaseSpaceResult, .supplyPhaseSpaceExactnessBridge,
      .deriveEffectiveClassicalResult],
    outputs := [.effectiveClassicalResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .explicitLimitations, dependsOn := [],
    steps := [.stateScopeAssessment, .deriveScopeResult],
    outputs := [.scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [masterRoute, stochasticRoute, freeRoute, trajectoryRoute,
    amplificationRoute, rigidRoute, parameterRoute, measurementRoute,
    energyRoute, phaseSpaceRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Ghirardi-Rimini-Weber unified microscopic and macroscopic dynamics (1986)"
    sources :=
      [originalPaper "complete original article, journal pp. 470-491"
        "primary journal source"]
    claims := claims
    steps := steps
    mainConclusion := .parameterResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem master_route_exposes_printed_localization_formula_package :
    masterRoute.steps =
        [.stateMasterSetup, .retainLocalizationMasterFormulaPackage,
          .supplyMasterCalculation, .statePureInitialState,
          .deriveMasterResult] ∧
      masterRoute.outputs = [.masterFormula, .masterResult] ∧
      argument.stepRule? .retainLocalizationMasterFormulaPackage =
        some ([.masterSetup], .masterFormula) ∧
      argument.ClaimReliesOnStep .masterFormula .stateMasterSetup := by
  decide

theorem routes_have_exact_predecessor_graph :
    masterRoute.dependsOn = [] ∧
      stochasticRoute.dependsOn = [.ensembleMasterEquation] ∧
      freeRoute.dependsOn = [] ∧
      trajectoryRoute.dependsOn = [] ∧
      amplificationRoute.dependsOn = [] ∧
      rigidRoute.dependsOn = [] ∧
      parameterRoute.dependsOn = [.freeMacroscopicBehavior,
        .trajectoryDescription, .constituentAmplification,
        .rigidBodyReduction] ∧
      measurementRoute.dependsOn = [.constituentAmplification,
        .parameterCalibration] ∧
      energyRoute.dependsOn = [] ∧
      phaseSpaceRoute.dependsOn = [.freeMacroscopicBehavior] ∧
      scopeRoute.dependsOn = [] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds masterRoute = [] ∧
      routedArgument.routeDependencyIds stochasticRoute =
        [.ensembleMasterEquation] ∧
      routedArgument.routeDependencyIds freeRoute = [] ∧
      routedArgument.routeDependencyIds trajectoryRoute = [] ∧
      routedArgument.routeDependencyIds amplificationRoute = [] ∧
      routedArgument.routeDependencyIds rigidRoute = [] ∧
      routedArgument.routeDependencyIds parameterRoute =
        [.freeMacroscopicBehavior, .trajectoryDescription,
          .constituentAmplification, .rigidBodyReduction] ∧
      routedArgument.routeDependencyIds measurementRoute =
        [.constituentAmplification, .parameterCalibration,
          .freeMacroscopicBehavior, .trajectoryDescription,
          .rigidBodyReduction] ∧
      routedArgument.routeDependencyIds energyRoute = [] ∧
      routedArgument.routeDependencyIds phaseSpaceRoute =
        [.freeMacroscopicBehavior] ∧
      routedArgument.routeDependencyIds scopeRoute = [] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    masterRoute.outputs = [.masterFormula, .masterResult] ∧
      stochasticRoute.outputs = [.stochasticResult] ∧
      freeRoute.outputs = [.freeResult] ∧
      trajectoryRoute.outputs = [.trajectoryResult] ∧
      amplificationRoute.outputs = [.amplificationResult] ∧
      rigidRoute.outputs = [.rigidResult] ∧
      parameterRoute.outputs = [.parameterResult] ∧
      measurementRoute.outputs = [.measurementResult] ∧
      energyRoute.outputs = [.energyResult] ∧
      phaseSpaceRoute.outputs = [.effectiveClassicalResult] ∧
      scopeRoute.outputs = [.scopeResult] := by
  native_decide

theorem early_source_local_setups_are_independent_hypotheses :
    argument.stepRule? .stateMasterSetup =
        some ([], .masterSetup) ∧
      argument.stepRule? .statePureInitialState =
        some ([], .pureInitialState) ∧
      argument.stepRule? .stateStochasticSetup =
        some ([], .stochasticSetup) ∧
      argument.stepRule? .stateFreeSetup =
        some ([], .freeSetup) ∧
      argument.stepRule? .stateTrajectorySetup =
        some ([], .trajectorySetup) ∧
      argument.stepRule? .stateConstituentSetup =
        some ([], .constituentSetup) ∧
      argument.stepRule? .stateMacroscopicBranchPairSetup =
        some ([], .branchPairSetup) ∧
      argument.stepRule? .stateRigidSetup =
        some ([], .rigidSetup) := by
  native_decide

theorem late_source_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateParameterInputs =
        some ([], .parameterInputs) ∧
      argument.stepRule? .stateMeasurementInputs =
        some ([], .measurementInputs) ∧
      argument.stepRule? .stateEnergySetup =
        some ([], .energySetup) ∧
      argument.stepRule? .statePhaseSpaceInputs =
        some ([], .phaseSpaceInputs) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem derived_setups_use_selected_predecessor_outputs :
    argument.stepRule? .deriveParameterSetup =
        some ([.freeResult, .trajectoryResult, .amplificationResult,
          .rigidResult, .parameterInputs], .parameterSetup) ∧
      argument.stepRule? .deriveMeasurementSetup =
        some ([.amplificationResult, .parameterResult,
          .measurementInputs], .measurementSetup) ∧
      argument.stepRule? .derivePhaseSpaceSetup =
        some ([.freeResult, .phaseSpaceInputs],
          .phaseSpaceSetup) := by
  native_decide

/-!
These implication-valued calculations and the exactness bridge are supplied
paper-local contracts. They are not consequences of the setup or result
claims to which the corresponding result steps later apply them.
-/
theorem early_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyMasterCalculation =
        some ([], .masterCalculation) ∧
      argument.stepRule? .supplyStochasticCalculation =
        some ([], .stochasticCalculation) ∧
      argument.stepRule? .supplyFreeCalculation =
        some ([], .freeCalculation) ∧
      argument.stepRule? .supplyTrajectoryCalculation =
        some ([], .trajectoryCalculation) ∧
      argument.stepRule? .supplyAmplificationCalculation =
        some ([], .amplificationCalculation) ∧
      argument.stepRule? .supplyRigidCalculation =
        some ([], .rigidCalculation) := by
  native_decide

theorem late_calculation_and_exactness_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyParameterCalculation =
        some ([], .parameterCalculation) ∧
      argument.stepRule? .supplyMeasurementCalculation =
        some ([], .measurementCalculation) ∧
      argument.stepRule? .supplyEnergyCalculation =
        some ([], .energyCalculation) ∧
      argument.stepRule? .supplyPhaseSpaceCalculation =
        some ([], .phaseSpaceCalculation) ∧
      argument.stepRule? .supplyPhaseSpaceExactnessBridge =
        some ([], .phaseSpaceExactnessBridge) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .retainLocalizationMasterFormulaPackage =
        some ([.masterSetup], .masterFormula) ∧
      argument.stepRule? .deriveMasterResult =
        some ([.masterSetup, .masterCalculation, .pureInitialState],
          .masterResult) ∧
      argument.stepRule? .deriveStochasticResult =
        some ([.masterResult, .stochasticSetup, .stochasticCalculation],
          .stochasticResult) ∧
      argument.stepRule? .deriveFreeResult =
        some ([.freeSetup, .freeCalculation], .freeResult) ∧
      argument.stepRule? .deriveTrajectoryResult =
        some ([.trajectorySetup, .trajectoryCalculation],
          .trajectoryResult) ∧
      argument.stepRule? .deriveAmplificationResult =
        some ([.constituentSetup, .branchPairSetup,
          .amplificationCalculation], .amplificationResult) ∧
      argument.stepRule? .deriveRigidResult =
        some ([.rigidSetup, .rigidCalculation], .rigidResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveParameterResult =
        some ([.parameterInputs, .amplificationResult,
          .parameterSetup, .parameterCalculation], .parameterResult) ∧
      argument.stepRule? .deriveMeasurementResult =
        some ([.measurementSetup, .measurementCalculation],
          .measurementResult) ∧
      argument.stepRule? .deriveEnergyResult =
        some ([.energySetup, .energyCalculation], .energyResult) ∧
      argument.stepRule? .derivePhaseSpaceResult =
        some ([.phaseSpaceSetup, .phaseSpaceCalculation],
          .phaseSpaceResult) ∧
      argument.stepRule? .deriveEffectiveClassicalResult =
        some ([.phaseSpaceSetup, .phaseSpaceCalculation,
          .phaseSpaceExactnessBridge],
          .effectiveClassicalResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.scopeAssessment], .scopeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .masterFormula .stateMasterSetup ∧
      argument.ClaimReliesOnStep
        .stochasticResult .deriveMasterResult ∧
      argument.ClaimReliesOnStep
        .parameterSetup .deriveFreeResult ∧
      argument.ClaimReliesOnStep
        .parameterSetup .deriveTrajectoryResult ∧
      argument.ClaimReliesOnStep
        .parameterSetup .deriveAmplificationResult ∧
      argument.ClaimReliesOnStep
        .parameterSetup .deriveRigidResult ∧
      argument.ClaimReliesOnStep
        .measurementSetup .deriveAmplificationResult ∧
      argument.ClaimReliesOnStep
        .measurementSetup .deriveParameterResult ∧
      argument.ClaimReliesOnStep
        .phaseSpaceSetup .deriveFreeResult := by
  native_decide

theorem free_particle_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .freeResult .controlledApproximation := by
  decide

theorem rigid_body_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .rigidResult .controlledApproximation := by
  decide

theorem effective_classical_recovery_retains_approximate_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .effectiveClassicalResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .effectiveClassicalResult .interpretiveInference := by
  decide

theorem pointer_reduction_retains_interpretive_bridge :
    argument.ClaimReliesOnJustification
      .measurementResult .interpretiveInference := by
  decide

theorem qualified_scope_retains_open_obligations :
    argument.ClaimReliesOnJustification
      .scopeResult .openObligation := by
  decide

end PhysicsLogic.Papers.GRW1986
