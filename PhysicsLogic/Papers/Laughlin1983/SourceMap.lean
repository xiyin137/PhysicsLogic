import PhysicsLogic.Logic.Route

/-!
# Laughlin 1983 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status. The semantic formalization is in
`PhysicsLogic.Papers.Laughlin1983`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Laughlin1983

open PhysicsLogic.Logic

inductive Atom where
  | trialStateSetup
  | trialStateCalculation
  | monomialPairFactor
  | jastrowStateIdentity
  | equationSixWavefunction
  | antisymmetricFillingCandidate
  | finiteSystemEvidenceSetup
  | smallSystemCalculation
  | plasmaEnergyEvidenceSetup
  | plasmaEnergyCalculation
  | independentEvidenceSetup
  | robustVariationalSupport
  | plasmaAnalogyCalculation
  | boltzmannPlasmaMapping
  | plasmaFluidAssessment
  | plasmaFluidPhase
  | plasmaQuantumBridge
  | uniformQuantumFluid
  | fluxInsertionSetup
  | fluxInsertionCalculation
  | quasiholeAndPhantomInsertion
  | completeScreening
  | screeningChargeCalculation
  | screeningFractionalCharge
  | stateCountingInputs
  | stateCountingSetup
  | stateCountingCalculation
  | countingFractionalCharge
  | quasielectronApproximationSetup
  | quasielectronChargeCalculation
  | quasielectronFractionalCharge
  | chargeRouteAgreement
  | excitationAlgebraSetup
  | excitationAlgebraCalculation
  | stateSpaceGeneration
  | compressionInputs
  | compressionAndGapSetup
  | incompressibilityTransportCalculation
  | gappedCompressionAndLosslessTransport
  | chargePreservedUnderLocalization
  | localizedAdmissibility
  | localizedFractionalCharge
  | impurityLocalization
  | gaugeChargeConductanceRelation
  | hallPlateauCalculation
  | fractionalHallPlateau
  | paperScopeAssessment
  | qualifiedScope
deriving DecidableEq, Repr

inductive ClaimId where
  | trialSetup
  | trialCalculation
  | monomialFactor
  | jastrowIdentity
  | wavefunctionFormula
  | antisymmetricFilling
  | finiteEvidence
  | diagonalizationCalculation
  | energyEvidence
  | energyCalculation
  | evidenceIndependence
  | robustSupport
  | plasmaCalculation
  | plasmaMapping
  | fluidAssessment
  | fluidPhase
  | quantumBridge
  | quantumFluid
  | fluxSetup
  | fluxCalculation
  | quasiholeInsertion
  | screening
  | screeningCalculation
  | screeningCharge
  | countingInputs
  | countingSetup
  | countingCalculation
  | countingCharge
  | quasielectronSetup
  | quasielectronCalculation
  | quasielectronCharge
  | chargeAgreement
  | algebraSetup
  | algebraCalculation
  | stateSpaceGeneration
  | compressionInputs
  | compressionSetup
  | transportCalculation
  | transportConclusion
  | chargePreservation
  | localizedAdmissibility
  | localizedCharge
  | localization
  | gaugeRelation
  | hallCalculation
  | hallPlateau
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateTrialSetup
  | supplyTrialCalculation
  | deriveMonomialFactor
  | deriveJastrowIdentity
  | deriveEquationSixWavefunction
  | deriveAntisymmetricFilling
  | stateFiniteEvidence
  | supplyDiagonalizationCalculation
  | stateEnergyEvidence
  | supplyEnergyCalculation
  | stateEvidenceIndependence
  | deriveRobustSupport
  | supplyPlasmaCalculation
  | derivePlasmaMapping
  | supplyFluidAssessment
  | deriveFluidPhase
  | stateQuantumBridge
  | deriveUniformQuantumFluid
  | stateFluxSetup
  | supplyFluxCalculation
  | deriveQuasiholeInsertion
  | stateCompleteScreening
  | supplyScreeningCalculation
  | deriveScreeningCharge
  | stateCountingInputs
  | stateCountingSetup
  | supplyCountingCalculation
  | deriveCountingCharge
  | stateQuasielectronSetup
  | supplyQuasielectronCalculation
  | deriveQuasielectronCharge
  | deriveChargeAgreement
  | stateAlgebraSetup
  | supplyAlgebraCalculation
  | deriveStateSpaceGeneration
  | stateCompressionInputs
  | stateCompressionSetup
  | supplyTransportCalculation
  | deriveTransportConclusion
  | stateChargePreservation
  | stateLocalizedAdmissibility
  | stateLocalizedCharge
  | stateImpurityLocalization
  | stateGaugeRelation
  | supplyHallCalculation
  | deriveHallPlateau
  | statePaperScope
  | retainQualifiedScope
deriving DecidableEq, Repr

inductive RouteId where
  | trialStateConstruction
  | variationalSupport
  | plasmaFluid
  | screeningFractionalCharge
  | countingFractionalCharge
  | quasielectronApproximation
  | excitationAlgebra
  | transportHallAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | lowestLandauJastrowConstruction
  | independentFiniteSystemEvidence
  | plasmaAnalogyWithInterpretationBridge
  | fluxInsertionAndScreening
  | orbitalShiftStateCounting
  | projectedApproximateExcitation
  | symmetricOperatorGeneration
  | incompressibilityLocalizationAndGaugeResponse
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "R. B. Laughlin, Anomalous Quantum Hall Effect: An Incompressible Quantum Fluid with Fractionally Charged Excitations, Physical Review Letters 50 (1983) 1395-1398"
    locator := locator
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review Letters p. " ++ toString page ++ ": " ++ description)
      relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .trialSetup .trialStateSetup .setupPremise
      [journalPage 1395
        "nonempty N-particle system, magnetic length set to one, lowest-Landau-level polynomial condition, odd pair factor, angular-momentum homogeneity, and Jastrow product ansatz"],
    paperClaim .trialCalculation .trialStateCalculation .intermediate
      [journalPage 1396
        "equations (6)-(8) select f(z)=z^m with odd m"
        .reconstructedStep],
    paperClaim .monomialFactor .monomialPairFactor .intermediate
      [journalPage 1396 "the pair factor is the odd monomial z^m"],
    paperClaim .jastrowIdentity .jastrowStateIdentity .intermediate
      [journalPage 1396
        "the selected state is the Jastrow state indexed by odd m"],
    paperClaim .wavefunctionFormula .equationSixWavefunction .intermediate
      [journalPage 1395
        "equation (6), pair-product wavefunction times exp(-1/4 sum_j |z_j|^2)",
       journalPage 1396
        "lowest-Landau holomorphy, antisymmetry, and angular momentum select f(z)=z^m"],
    paperClaim .antisymmetricFilling .antisymmetricFillingCandidate
      .mainConclusion
      [journalPage 1396
        "the odd-m state is fermionic and has density corresponding to filling 1/m"],

    paperClaim .finiteEvidence .finiteSystemEvidenceSetup .setupPremise
      [journalPage 1396
        "Table I and the four-particle Coulomb calculation compare trial states with exact finite-system eigenstates"],
    paperClaim .diagonalizationCalculation .smallSystemCalculation
      .intermediate
      [journalPage 1396
        "three-particle projections are nearly one and four-particle projections remain high"
        .reconstructedStep],
    paperClaim .energyEvidence .plasmaEnergyEvidenceSetup .setupPremise
      [journalPage 1396
        "OCP correlation-energy estimates are compared with charge-density-wave energies"],
    paperClaim .energyCalculation .plasmaEnergyCalculation .intermediate
      [journalPage 1396
        "the m=3 and m=5 liquid energies lie below the quoted charge-density-wave values"
        .reconstructedStep],
    paperClaim .evidenceIndependence .independentEvidenceSetup .setupPremise
      [journalPage 1396
        "the finite diagonalization overlaps and OCP energy comparison are retained as distinct supporting evidence"
        .reconstructedStep],
    paperClaim .robustSupport .robustVariationalSupport .mainConclusion
      [journalPage 1396
        "finite diagonalization and energy comparisons support adequacy of the variational wavefunction without claiming an exact general solution"
        .reconstructedStep],

    paperClaim .plasmaCalculation .plasmaAnalogyCalculation .intermediate
      [journalPage 1396
        "equations (7)-(8) identify |psi_m|^2 = exp(-beta Phi), beta = 1/m, with the logarithmic one-component-plasma potential"
        .reconstructedStep],
    paperClaim .plasmaMapping .boltzmannPlasmaMapping .intermediate
      [journalPage 1396
        "the mapped plasma retains equations (7)-(8), particle charge m, coupling Gamma=2m, and the selected uniform density"],
    paperClaim .fluidAssessment .plasmaFluidAssessment .setupPremise
      [journalPage 1396
        "Monte Carlo OCP phase information: fluid below the reported crystallization coupling"],
    paperClaim .fluidPhase .plasmaFluidPhase .intermediate
      [journalPage 1396 "the selected small odd-m plasma lies in the fluid regime"],
    paperClaim .quantumBridge .plasmaQuantumBridge .setupPremise
      [journalPage 1396
        "the OCP uniform-fluid interpretation is transferred back to the electronic state"
        .reconstructedStep],
    paperClaim .quantumFluid .uniformQuantumFluid
      .mainConclusion
      [journalPage 1396
        "the plasma analogy gives a uniform quantum-fluid state before the separate compression argument"],

    paperClaim .fluxSetup .fluxInsertionSetup .setupPremise
      [journalPage 1396
        "an infinitesimal solenoid adiabatically inserts one flux quantum at z0"],
    paperClaim .fluxCalculation .fluxInsertionCalculation .intermediate
      [journalPage 1396
        "equations (12)-(13) multiply every lowest-Landau orbital by z-z0 and produce the quasihole state"
        .reconstructedStep],
    paperClaim .quasiholeInsertion .quasiholeAndPhantomInsertion
      .intermediate
      [journalPage 1396 "equation (13), quasihole wavefunction",
       journalPage 1397
        "equation (15), the plasma sees a phantom point charge"],
    paperClaim .screening .completeScreening .setupPremise
      [journalPage 1397
        "the plasma completely screens the phantom charge by an opposite local accumulation"],
    paperClaim .screeningCalculation .screeningChargeCalculation
      .intermediate
      [journalPage 1397
        "plasma charge m versus electronic charge one converts the screening accumulation to charge 1/m"
        .reconstructedStep],
    paperClaim .screeningCharge .screeningFractionalCharge .mainConclusion
      [journalPage 1397
        "the quasihole excitation has charge magnitude e/m"],

    paperClaim .countingInputs .stateCountingInputs .setupPremise
      [journalPage 1397
        "the quasihole remains admissible while adiabatic flux insertion moves the fluid rigidly by one orbital state"],
    paperClaim .countingSetup .stateCountingSetup .intermediate
      [journalPage 1397
        "combine the inherited filling 1/m with admissibility and the one-orbital shift"
        .reconstructedStep],
    paperClaim .countingCalculation .stateCountingCalculation .intermediate
      [journalPage 1397
        "Schrieffer counting applied at filling 1/m"
        .reconstructedStep],
    paperClaim .countingCharge .countingFractionalCharge .mainConclusion
      [journalPage 1397
        "the independent state-counting argument also gives excitation charge 1/m"],
    paperClaim .quasielectronSetup .quasielectronApproximationSetup
      .setupPremise
      [journalPage 1396
        "equation (14) proposes the derivative quasielelectron state",
       journalPage 1397
        "the projected inverse-factor representation is explicitly approximate"],
    paperClaim .quasielectronCalculation .quasielectronChargeCalculation
      .intermediate
      [journalPage 1397
        "similar screening and counting reasoning is applied to the approximate quasielelectron state"
        .reconstructedStep],
    paperClaim .quasielectronCharge .quasielectronFractionalCharge
      .mainConclusion
      [journalPage 1397
        "the approximate quasielelectron route assigns charge magnitude e/m while retaining its approximation status"],
    paperClaim .chargeAgreement .chargeRouteAgreement .mainConclusion
      [journalPage 1397
        "screening and state counting assign the same selected quasihole charge"
        .reconstructedStep],

    paperClaim .algebraSetup .excitationAlgebraSetup .setupPremise
      [journalPage 1397
        "quasihole creation is expanded in elementary symmetric-polynomial operators"],
    paperClaim .algebraCalculation .excitationAlgebraCalculation
      .intermediate
      [journalPage 1397
        "elementary symmetric polynomials span symmetric functions and every antisymmetric function factors through the ground state"
        .reconstructedStep],
    paperClaim .stateSpaceGeneration .stateSpaceGeneration .mainConclusion
      [journalPage 1397
        "the creation operators and adjoints generate the entire state space and are interpreted as independent particle operators"],

    paperClaim .compressionInputs .compressionInputs .setupPremise
      [journalPage 1397
        "area change injects particles and particle creation has finite energy"],
    paperClaim .compressionSetup .compressionAndGapSetup .intermediate
      [journalPage 1397
        "combine the electronic fluid with particle injection and finite creation energy"
        .reconstructedStep],
    paperClaim .transportCalculation .incompressibilityTransportCalculation
      .intermediate
      [journalPage 1397
        "finite injection energy moves the compression mode to finite long-wavelength energy and supports lossless zero-temperature current"
        .reconstructedStep],
    paperClaim .transportConclusion .gappedCompressionAndLosslessTransport
      .mainConclusion
      [journalPage 1397
        "the longitudinal compression mode is absent at zero energy and resistive loss vanishes at zero temperature"],
    paperClaim .chargePreservation .chargePreservedUnderLocalization
      .setupPremise
      [journalPage 1398
        "impurity trapping changes quasiparticle position and energy band, not its fractional charge"
        .reconstructedStep],
    paperClaim .localizedAdmissibility .localizedAdmissibility
      .setupPremise
      [journalPage 1398
        "the extra quasihole remains an admissible excitation in the broadened localized-state band"
        .reconstructedStep],
    paperClaim .localizedCharge .localizedFractionalCharge .intermediate
      [journalPage 1398
        "extra fractionally charged excitations occupy the broadened localized-state band"],
    paperClaim .localization .impurityLocalization .setupPremise
      [journalPage 1398
        "small density changes trap extra quasiparticles at impurity sites"],
    paperClaim .gaugeRelation .gaugeChargeConductanceRelation .setupPremise
      [journalPage 1398
        "gauge invariance relates Hall conductance to quasiparticle charge"],
    paperClaim .hallCalculation .hallPlateauCalculation .intermediate
      [journalPage 1398
        "localized fractional charge and the gauge relation yield sigma_xy=(1/m)e^2/h"
        .reconstructedStep],
    paperClaim .hallPlateau .fractionalHallPlateau .mainConclusion
      [journalPage 1398
        "small density variations preserve the fractional Hall conductance while the Fermi level remains in localized states"],
    paperClaim .scopeAssessment .paperScopeAssessment .setupPremise
      [journalPage 1396
        "the ansatz is variational and the precise crystallization point is not fixed",
       journalPage 1397
        "the quasielelectron construction is explicitly approximate",
       journalPage 1398
        "sufficient disorder destroys the Hall effect"],
    paperClaim .scopeConclusion .qualifiedScope .mainConclusion
      [journalPage 1396
        "finite-system agreement supports but does not prove exactness",
       journalPage 1398
        "transport conclusions are limited by localization and disorder"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateTrialSetup, premises := [], conclusion := .trialSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyTrialCalculation, premises := [],
      conclusion := .trialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMonomialFactor,
      premises := [.trialSetup, .trialCalculation],
      conclusion := .monomialFactor, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveJastrowIdentity,
      premises := [.trialSetup, .trialCalculation],
      conclusion := .jastrowIdentity, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveEquationSixWavefunction,
      premises := [.trialSetup, .trialCalculation],
      conclusion := .wavefunctionFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveAntisymmetricFilling,
      premises := [.trialSetup, .trialCalculation],
      conclusion := .antisymmetricFilling,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateFiniteEvidence, premises := [],
      conclusion := .finiteEvidence, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyDiagonalizationCalculation, premises := [],
      conclusion := .diagonalizationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateEnergyEvidence, premises := [],
      conclusion := .energyEvidence, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyEnergyCalculation, premises := [],
      conclusion := .energyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateEvidenceIndependence, premises := [],
      conclusion := .evidenceIndependence, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveRobustSupport,
      premises := [.finiteEvidence, .diagonalizationCalculation,
        .energyEvidence, .energyCalculation, .evidenceIndependence],
      conclusion := .robustSupport, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyPlasmaCalculation, premises := [],
      conclusion := .plasmaCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePlasmaMapping,
      premises := [.jastrowIdentity, .wavefunctionFormula, .plasmaCalculation],
      conclusion := .plasmaMapping, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyFluidAssessment, premises := [],
      conclusion := .fluidAssessment, inference := .transport,
      justification := .importedResult },
    { id := .deriveFluidPhase,
      premises := [.plasmaMapping, .fluidAssessment],
      conclusion := .fluidPhase, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateQuantumBridge, premises := [],
      conclusion := .quantumBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveUniformQuantumFluid,
      premises := [.plasmaMapping, .fluidPhase, .quantumBridge],
      conclusion := .quantumFluid,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateFluxSetup, premises := [], conclusion := .fluxSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyFluxCalculation, premises := [],
      conclusion := .fluxCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveQuasiholeInsertion,
      premises := [.fluxSetup, .fluxCalculation],
      conclusion := .quasiholeInsertion,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateCompleteScreening, premises := [],
      conclusion := .screening, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyScreeningCalculation, premises := [],
      conclusion := .screeningCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveScreeningCharge,
      premises := [.fluxSetup, .plasmaMapping, .quasiholeInsertion,
        .screening, .screeningCalculation],
      conclusion := .screeningCharge, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCountingInputs, premises := [],
      conclusion := .countingInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCountingSetup,
      premises := [.antisymmetricFilling, .countingInputs],
      conclusion := .countingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCountingCalculation, premises := [],
      conclusion := .countingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCountingCharge,
      premises := [.countingSetup, .countingCalculation],
      conclusion := .countingCharge, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateQuasielectronSetup, premises := [],
      conclusion := .quasielectronSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyQuasielectronCalculation, premises := [],
      conclusion := .quasielectronCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveQuasielectronCharge,
      premises := [.plasmaMapping, .antisymmetricFilling,
        .quasielectronSetup, .screening, .quasielectronCalculation],
      conclusion := .quasielectronCharge,
      inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .deriveChargeAgreement,
      premises := [.screeningCharge, .countingCharge],
      conclusion := .chargeAgreement, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAlgebraSetup, premises := [],
      conclusion := .algebraSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAlgebraCalculation, premises := [],
      conclusion := .algebraCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveStateSpaceGeneration,
      premises := [.jastrowIdentity, .algebraSetup, .algebraCalculation],
      conclusion := .stateSpaceGeneration,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateCompressionInputs, premises := [],
      conclusion := .compressionInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCompressionSetup,
      premises := [.quantumFluid, .compressionInputs],
      conclusion := .compressionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTransportCalculation, premises := [],
      conclusion := .transportCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTransportConclusion,
      premises := [.compressionSetup, .transportCalculation],
      conclusion := .transportConclusion,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateChargePreservation, premises := [],
      conclusion := .chargePreservation, inference := .transport,
      justification := .physicalPrinciple },
    { id := .stateLocalizedAdmissibility, premises := [],
      conclusion := .localizedAdmissibility, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateLocalizedCharge,
      premises := [.screeningCharge, .localizedAdmissibility,
        .chargePreservation],
      conclusion := .localizedCharge, inference := .transport,
      justification := .paperDerivation },
    { id := .stateImpurityLocalization, premises := [],
      conclusion := .localization, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateGaugeRelation, premises := [],
      conclusion := .gaugeRelation, inference := .transport,
      justification := .physicalPrinciple },
    { id := .supplyHallCalculation, premises := [],
      conclusion := .hallCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHallPlateau,
      premises := [.localizedCharge, .localization, .gaugeRelation,
        .hallCalculation],
      conclusion := .hallPlateau, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .statePaperScope, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedScope, premises := [.scopeAssessment],
      conclusion := .scopeConclusion, inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateTrialSetup =>
      [journalPage 1395 "state lowest-Landau and pair-product restrictions" .reconstructedStep]
  | .supplyTrialCalculation =>
      [journalPage 1396 "derive the odd monomial Jastrow family" .reconstructedStep]
  | .deriveMonomialFactor =>
      [journalPage 1396 "select f(z)=z^m" .reconstructedStep]
  | .deriveJastrowIdentity =>
      [journalPage 1396 "identify the selected Jastrow state" .reconstructedStep]
  | .deriveEquationSixWavefunction =>
      [journalPage 1395
        "retain equation (6)'s pair product and Gaussian"
        .reconstructedStep,
       journalPage 1396 "substitute f(z)=z^m" .reconstructedStep]
  | .deriveAntisymmetricFilling =>
      [journalPage 1396 "identify fermionic odd m and density 1/m" .reconstructedStep]
  | .stateFiniteEvidence =>
      [journalPage 1396 "state finite diagonalization comparison" .reconstructedStep]
  | .supplyDiagonalizationCalculation =>
      [journalPage 1396 "evaluate Table I and four-particle projections" .reconstructedStep]
  | .stateEnergyEvidence =>
      [journalPage 1396 "state liquid-versus-CDW energy comparison" .reconstructedStep]
  | .supplyEnergyCalculation =>
      [journalPage 1396 "compare quoted energies for m=3 and m=5" .reconstructedStep]
  | .stateEvidenceIndependence =>
      [journalPage 1396
        "retain overlap and energy comparisons as distinct support channels"
        .reconstructedStep]
  | .deriveRobustSupport =>
      [journalPage 1396 "combine independent support routes without asserting exactness" .reconstructedStep]
  | .supplyPlasmaCalculation =>
      [journalPage 1396
        "rewrite equation (7) using the explicit beta = 1/m and logarithmic equation-(8) potential"
        .reconstructedStep]
  | .derivePlasmaMapping =>
      [journalPage 1396
        "retain equations (7)-(8) while identifying the OCP parameters and density"
        .reconstructedStep]
  | .supplyFluidAssessment =>
      [journalPage 1396 "import the cited OCP phase calculation" .reconstructedStep]
  | .deriveFluidPhase =>
      [journalPage 1396 "place selected m in the fluid phase" .reconstructedStep]
  | .stateQuantumBridge =>
      [journalPage 1396 "interpret the uniform OCP as the electronic fluid" .reconstructedStep]
  | .deriveUniformQuantumFluid =>
      [journalPage 1396
        "transfer the uniform OCP fluid phase through the electronic interpretation bridge"
        .reconstructedStep]
  | .stateFluxSetup =>
      [journalPage 1396 "insert one flux quantum adiabatically" .reconstructedStep]
  | .supplyFluxCalculation =>
      [journalPage 1396 "apply equation (12) to all orbitals" .reconstructedStep]
  | .deriveQuasiholeInsertion =>
      [journalPage 1397 "identify the phantom-charge plasma deformation" .reconstructedStep]
  | .stateCompleteScreening =>
      [journalPage 1397 "state complete plasma screening" .reconstructedStep]
  | .supplyScreeningCalculation =>
      [journalPage 1397 "translate plasma screening to electronic charge" .reconstructedStep]
  | .deriveScreeningCharge =>
      [journalPage 1397 "obtain quasihole charge e/m" .reconstructedStep]
  | .stateCountingInputs =>
      [journalPage 1397
        "state quasihole admissibility and the one-orbital rigid shift"
        .reconstructedStep]
  | .stateCountingSetup =>
      [journalPage 1397
        "combine inherited filling with the one-orbital rigid shift"
        .reconstructedStep]
  | .supplyCountingCalculation =>
      [journalPage 1397 "apply the Schrieffer counting argument" .reconstructedStep]
  | .deriveCountingCharge =>
      [journalPage 1397 "obtain charge e/m by counting" .reconstructedStep]
  | .stateQuasielectronSetup =>
      [journalPage 1396 "state the equation-(14) quasielelectron approximation" .reconstructedStep]
  | .supplyQuasielectronCalculation =>
      [journalPage 1397 "apply the analogous fractional-charge reasoning" .reconstructedStep]
  | .deriveQuasielectronCharge =>
      [journalPage 1397 "retain charge e/m with approximation status" .reconstructedStep]
  | .deriveChargeAgreement =>
      [journalPage 1397 "identify both charge calculations with one carrier" .reconstructedStep]
  | .stateAlgebraSetup =>
      [journalPage 1397 "expand quasihole creation in z0" .reconstructedStep]
  | .supplyAlgebraCalculation =>
      [journalPage 1397 "use the symmetric-polynomial spanning result" .reconstructedStep]
  | .deriveStateSpaceGeneration =>
      [journalPage 1397 "generate the full antisymmetric state space" .reconstructedStep]
  | .stateCompressionInputs =>
      [journalPage 1397
        "state compression-as-injection and finite creation energy"
        .reconstructedStep]
  | .stateCompressionSetup =>
      [journalPage 1397
        "combine the fluid output with compression and creation inputs"
        .reconstructedStep]
  | .supplyTransportCalculation =>
      [journalPage 1397 "infer the finite long-wavelength compression energy" .reconstructedStep]
  | .deriveTransportConclusion =>
      [journalPage 1397 "state the zero-temperature transport consequence" .reconstructedStep]
  | .stateChargePreservation =>
      [journalPage 1398 "preserve charge magnitude when impurities localize the excitation" .reconstructedStep]
  | .stateLocalizedAdmissibility =>
      [journalPage 1398
        "retain admissibility of the localized-band quasihole"
        .reconstructedStep]
  | .stateLocalizedCharge =>
      [journalPage 1398 "transport fractional charge into the localized band" .reconstructedStep]
  | .stateImpurityLocalization =>
      [journalPage 1398 "trap extra quasiparticles at impurities" .reconstructedStep]
  | .stateGaugeRelation =>
      [journalPage 1398 "invoke the gauge-invariance conductance relation" .reconstructedStep]
  | .supplyHallCalculation =>
      [journalPage 1398 "derive sigma_xy=(1/m)e^2/h" .reconstructedStep]
  | .deriveHallPlateau =>
      [journalPage 1398 "retain conductance under small density changes" .reconstructedStep]
  | .statePaperScope =>
      [journalPage 1396 "record variational and crystallization limits" .reconstructedStep,
       journalPage 1397 "record quasielelectron approximation" .reconstructedStep,
       journalPage 1398 "record strong-disorder failure" .reconstructedStep]
  | .retainQualifiedScope =>
      [journalPage 1398 "keep the conclusions within their stated regime" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def trialStateRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .trialStateConstruction, kind := .lowestLandauJastrowConstruction,
    dependsOn := [],
    steps := [.stateTrialSetup, .supplyTrialCalculation,
      .deriveMonomialFactor, .deriveJastrowIdentity,
      .deriveEquationSixWavefunction,
      .deriveAntisymmetricFilling],
    outputs := [.monomialFactor, .jastrowIdentity, .wavefunctionFormula,
      .antisymmetricFilling] }

def variationalSupportRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .variationalSupport, kind := .independentFiniteSystemEvidence,
    dependsOn := [],
    steps := [.stateFiniteEvidence, .supplyDiagonalizationCalculation,
      .stateEnergyEvidence, .supplyEnergyCalculation,
      .stateEvidenceIndependence,
      .deriveRobustSupport],
    outputs := [.robustSupport] }

def plasmaFluidRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .plasmaFluid, kind := .plasmaAnalogyWithInterpretationBridge,
    dependsOn := [.trialStateConstruction],
    steps := [.supplyPlasmaCalculation, .derivePlasmaMapping,
      .supplyFluidAssessment, .deriveFluidPhase, .stateQuantumBridge,
      .deriveUniformQuantumFluid],
    outputs := [.plasmaMapping, .fluidPhase, .quantumFluid] }

def screeningChargeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .screeningFractionalCharge, kind := .fluxInsertionAndScreening,
    dependsOn := [.plasmaFluid],
    steps := [.stateFluxSetup, .supplyFluxCalculation,
      .deriveQuasiholeInsertion, .stateCompleteScreening,
      .supplyScreeningCalculation, .deriveScreeningCharge],
    outputs := [.quasiholeInsertion, .screening, .screeningCharge] }

def countingChargeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .countingFractionalCharge, kind := .orbitalShiftStateCounting,
    dependsOn := [.trialStateConstruction],
    steps := [.stateCountingInputs, .stateCountingSetup,
      .supplyCountingCalculation,
      .deriveCountingCharge],
    outputs := [.countingCharge] }

def quasielectronRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasielectronApproximation,
    kind := .projectedApproximateExcitation,
    dependsOn := [.trialStateConstruction, .screeningFractionalCharge],
    steps := [.stateQuasielectronSetup, .supplyQuasielectronCalculation,
      .deriveQuasielectronCharge],
    outputs := [.quasielectronCharge] }

def excitationAlgebraRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .excitationAlgebra, kind := .symmetricOperatorGeneration,
    dependsOn := [.trialStateConstruction],
    steps := [.stateAlgebraSetup, .supplyAlgebraCalculation,
      .deriveStateSpaceGeneration],
    outputs := [.stateSpaceGeneration] }

def transportHallScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transportHallAndScope,
    kind := .incompressibilityLocalizationAndGaugeResponse,
    dependsOn := [.plasmaFluid, .screeningFractionalCharge,
      .countingFractionalCharge],
    steps := [.deriveChargeAgreement, .stateCompressionInputs,
      .stateCompressionSetup,
      .supplyTransportCalculation, .deriveTransportConclusion,
      .stateChargePreservation, .stateLocalizedAdmissibility,
      .stateLocalizedCharge,
      .stateImpurityLocalization,
      .stateGaugeRelation, .supplyHallCalculation, .deriveHallPlateau,
      .statePaperScope, .retainQualifiedScope],
    outputs := [.chargeAgreement, .transportConclusion, .hallPlateau,
      .scopeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [trialStateRoute, variationalSupportRoute, plasmaFluidRoute,
    screeningChargeRoute, countingChargeRoute, quasielectronRoute,
    excitationAlgebraRoute, transportHallScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Laughlin incompressible fractional quantum Hall fluid argument (1983)"
    sources :=
      [originalPaper "complete original Letter, pp. 1395-1398"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .hallPlateau }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem fractional_charge_retains_screening_calculation :
    argument.ClaimReliesOnJustification
      .screeningCharge .paperDerivation := by decide

theorem quasielectron_charge_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .quasielectronCharge .controlledApproximation := by decide

theorem hall_plateau_retains_localization_and_gauge_inputs :
    argument.ClaimReliesOnJustification
      .hallPlateau .physicalPrinciple := by decide

theorem scope_conclusion_remains_openly_qualified :
    argument.ClaimReliesOnJustification
      .scopeConclusion .openObligation := by decide

theorem routes_have_exact_predecessor_graph :
    trialStateRoute.dependsOn = [] ∧
      variationalSupportRoute.dependsOn = [] ∧
      plasmaFluidRoute.dependsOn = [.trialStateConstruction] ∧
      screeningChargeRoute.dependsOn = [.plasmaFluid] ∧
      countingChargeRoute.dependsOn = [.trialStateConstruction] ∧
      quasielectronRoute.dependsOn =
        [.trialStateConstruction, .screeningFractionalCharge] ∧
      excitationAlgebraRoute.dependsOn = [.trialStateConstruction] ∧
      transportHallScopeRoute.dependsOn =
        [.plasmaFluid, .screeningFractionalCharge,
          .countingFractionalCharge] := by
  native_decide

theorem dependent_steps_name_inherited_outputs :
    argument.stepRule? .stateCountingSetup =
        some ([.antisymmetricFilling, .countingInputs],
          .countingSetup) ∧
      argument.stepRule? .stateCompressionSetup =
        some ([.quantumFluid, .compressionInputs], .compressionSetup) ∧
      argument.stepRule? .deriveChargeAgreement =
        some ([.screeningCharge, .countingCharge], .chargeAgreement) ∧
      argument.stepRule? .stateLocalizedCharge =
        some ([.screeningCharge, .localizedAdmissibility,
          .chargePreservation], .localizedCharge) := by
  native_decide

theorem trial_variational_and_plasma_source_contracts_are_premise_free :
    argument.stepRule? .stateTrialSetup =
        some ([], .trialSetup) ∧
      argument.stepRule? .supplyTrialCalculation =
        some ([], .trialCalculation) ∧
      argument.stepRule? .stateFiniteEvidence =
        some ([], .finiteEvidence) ∧
      argument.stepRule? .supplyDiagonalizationCalculation =
        some ([], .diagonalizationCalculation) ∧
      argument.stepRule? .stateEnergyEvidence =
        some ([], .energyEvidence) ∧
      argument.stepRule? .supplyEnergyCalculation =
        some ([], .energyCalculation) ∧
      argument.stepRule? .stateEvidenceIndependence =
        some ([], .evidenceIndependence) ∧
      argument.stepRule? .supplyPlasmaCalculation =
        some ([], .plasmaCalculation) ∧
      argument.stepRule? .supplyFluidAssessment =
        some ([], .fluidAssessment) ∧
      argument.stepRule? .stateQuantumBridge =
        some ([], .quantumBridge) := by
  native_decide

theorem charge_and_algebra_source_contracts_are_premise_free :
    argument.stepRule? .stateFluxSetup =
        some ([], .fluxSetup) ∧
      argument.stepRule? .supplyFluxCalculation =
        some ([], .fluxCalculation) ∧
      argument.stepRule? .stateCompleteScreening =
        some ([], .screening) ∧
      argument.stepRule? .supplyScreeningCalculation =
        some ([], .screeningCalculation) ∧
      argument.stepRule? .stateCountingInputs =
        some ([], .countingInputs) ∧
      argument.stepRule? .supplyCountingCalculation =
        some ([], .countingCalculation) ∧
      argument.stepRule? .stateQuasielectronSetup =
        some ([], .quasielectronSetup) ∧
      argument.stepRule? .supplyQuasielectronCalculation =
        some ([], .quasielectronCalculation) ∧
      argument.stepRule? .stateAlgebraSetup =
        some ([], .algebraSetup) ∧
      argument.stepRule? .supplyAlgebraCalculation =
        some ([], .algebraCalculation) := by
  native_decide

theorem transport_and_scope_source_contracts_are_premise_free :
    argument.stepRule? .stateCompressionInputs =
        some ([], .compressionInputs) ∧
      argument.stepRule? .supplyTransportCalculation =
        some ([], .transportCalculation) ∧
      argument.stepRule? .stateChargePreservation =
        some ([], .chargePreservation) ∧
      argument.stepRule? .stateLocalizedAdmissibility =
        some ([], .localizedAdmissibility) ∧
      argument.stepRule? .stateImpurityLocalization =
        some ([], .localization) ∧
      argument.stepRule? .stateGaugeRelation =
        some ([], .gaugeRelation) ∧
      argument.stepRule? .supplyHallCalculation =
        some ([], .hallCalculation) ∧
      argument.stepRule? .statePaperScope =
        some ([], .scopeAssessment) := by
  native_decide

theorem trial_variational_and_plasma_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveMonomialFactor =
        some ([.trialSetup, .trialCalculation], .monomialFactor) ∧
      argument.stepRule? .deriveJastrowIdentity =
        some ([.trialSetup, .trialCalculation], .jastrowIdentity) ∧
      argument.stepRule? .deriveEquationSixWavefunction =
        some ([.trialSetup, .trialCalculation], .wavefunctionFormula) ∧
      argument.stepRule? .deriveAntisymmetricFilling =
        some ([.trialSetup, .trialCalculation],
          .antisymmetricFilling) ∧
      argument.stepRule? .deriveRobustSupport =
        some ([.finiteEvidence, .diagonalizationCalculation,
          .energyEvidence, .energyCalculation, .evidenceIndependence],
          .robustSupport) ∧
      argument.stepRule? .derivePlasmaMapping =
        some ([.jastrowIdentity, .wavefunctionFormula, .plasmaCalculation],
          .plasmaMapping) ∧
      argument.stepRule? .deriveFluidPhase =
        some ([.plasmaMapping, .fluidAssessment], .fluidPhase) ∧
      argument.stepRule? .deriveUniformQuantumFluid =
        some ([.plasmaMapping, .fluidPhase, .quantumBridge],
          .quantumFluid) := by
  native_decide

theorem charge_and_algebra_result_steps_apply_exact_inputs :
    argument.stepRule? .deriveQuasiholeInsertion =
        some ([.fluxSetup, .fluxCalculation], .quasiholeInsertion) ∧
      argument.stepRule? .deriveScreeningCharge =
        some ([.fluxSetup, .plasmaMapping, .quasiholeInsertion,
          .screening, .screeningCalculation], .screeningCharge) ∧
      argument.stepRule? .stateCountingSetup =
        some ([.antisymmetricFilling, .countingInputs],
          .countingSetup) ∧
      argument.stepRule? .deriveCountingCharge =
        some ([.countingSetup, .countingCalculation], .countingCharge) ∧
      argument.stepRule? .deriveQuasielectronCharge =
        some ([.plasmaMapping, .antisymmetricFilling,
          .quasielectronSetup, .screening, .quasielectronCalculation],
          .quasielectronCharge) ∧
      argument.stepRule? .deriveChargeAgreement =
        some ([.screeningCharge, .countingCharge], .chargeAgreement) ∧
      argument.stepRule? .deriveStateSpaceGeneration =
        some ([.jastrowIdentity, .algebraSetup, .algebraCalculation],
          .stateSpaceGeneration) := by
  native_decide

theorem transport_and_scope_result_steps_apply_exact_inputs :
    argument.stepRule? .stateCompressionSetup =
        some ([.quantumFluid, .compressionInputs], .compressionSetup) ∧
      argument.stepRule? .deriveTransportConclusion =
        some ([.compressionSetup, .transportCalculation],
          .transportConclusion) ∧
      argument.stepRule? .stateLocalizedCharge =
        some ([.screeningCharge, .localizedAdmissibility,
          .chargePreservation], .localizedCharge) ∧
      argument.stepRule? .deriveHallPlateau =
        some ([.localizedCharge, .localization, .gaugeRelation,
          .hallCalculation], .hallPlateau) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([.scopeAssessment], .scopeConclusion) := by
  native_decide

end PhysicsLogic.Papers.Laughlin1983
