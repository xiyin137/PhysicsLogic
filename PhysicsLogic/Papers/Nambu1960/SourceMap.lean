import PhysicsLogic.Logic.Route

/-!
# Nambu 1960 Source Map

This module records provenance, paper order, and epistemic status for Nambu's
original superconductivity argument. The formal semantics remain in
`PhysicsLogic.Papers.Nambu1960`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nambu1960

open PhysicsLogic.Logic

inductive Atom where
  | selfConsistentGapSetup
  | nonperturbativeGapCalculation
  | gapInterpretationBridge
  | anomalousNonperturbativeSolution
  | finiteQuasiparticleGap
  | twoComponentMatrixFormulas
  | quasiparticleGapFormula

  | gaugePhaseFamilySetup
  | foundationBreaking
  | selectedGaugeRepresentatives
  | correctedResponseInvariant
  | gaugeRepresentativeAgreement
  | gaugePhaseFormula

  | wardIdentityLocalSetup
  | wardIdentitySetup
  | wardIdentityCalculation
  | exactWardSolution
  | conservingQuasiparticleCurrent
  | chargeWardFormula

  | gaugeInvariantMeissnerLocalSetup
  | gaugeInvariantMeissnerSetup
  | meissnerResponseCalculation
  | longitudinalCollectiveCancellation
  | pureGaugeResponseVanishes
  | transverseResponseRetained
  | transverseScreeningInterpretationBridge
  | gaugeInvariantMeissnerResponse
  | longitudinalCancellationFormula

  | zeroMomentumCollectiveLocalSetup
  | zeroMomentumCollectiveSetup
  | zeroMomentumPairCalculation
  | sharedLadderSpectrumBridge
  | zeroEnergyPairInLadderSpectrum

  | finiteMomentumCollectiveLocalSetup
  | finiteMomentumCollectiveSetup
  | finiteMomentumDispersionCalculation
  | gaplessCollectiveBranch
  | collectiveDispersionFormula

  | chargeCloudLocalSetup
  | chargeCloudSetup
  | chargeCloudCalculation
  | nonlocalChargeExchange

  | coulombPlasmaLocalSetup
  | coulombPlasmaSetup
  | coulombPlasmaCalculation
  | sharedCoulombConversionBridge
  | plasmaFrequencyShift
  | zeroFrequencyPoleRemoved
  | totalChargeEigenstateLimit
  | plasmaFrequencyFormula

  | approximationScope
  | higherFieldOrdersOpen
  | neglectedTermsUncontrolled
  | beyondHartreeFockOpen
deriving DecidableEq, Repr

inductive ClaimId where
  | gapSetup
  | gapCalculation
  | gapBridge
  | nonperturbativeSolution
  | finiteGap
  | twoComponentFormulas
  | gapFormula

  | phaseSetup
  | brokenPhase
  | representatives
  | responseInvariant
  | representativeAgreement
  | phaseFormula

  | wardLocalSetup
  | wardSetup
  | wardCalculation
  | wardIdentity
  | conservingCurrent
  | wardFormula

  | meissnerLocalSetup
  | meissnerSetup
  | meissnerCalculation
  | longitudinalCancellation
  | vanishingGaugeResponse
  | retainedTransverseResponse
  | meissnerBridge
  | invariantMeissner
  | cancellationFormula

  | zeroModeLocalSetup
  | zeroModeSetup
  | zeroModeCalculation
  | ladderBridge
  | zeroModeSpectrum

  | dispersionLocalSetup
  | dispersionSetup
  | dispersionCalculation
  | collectiveBranch
  | dispersionFormula

  | cloudLocalSetup
  | cloudSetup
  | cloudCalculation
  | chargeCloud

  | plasmaLocalSetup
  | plasmaSetup
  | plasmaCalculation
  | plasmaBridge
  | plasmaShift
  | zeroPoleRemoval
  | chargeLimit
  | plasmaFormula

  | scope
  | higherFieldScope
  | neglectedTermScope
  | hartreeFockScope
deriving DecidableEq, Repr

inductive StepId where
  | stateGapSetup
  | supplyGapCalculation
  | supplyGapInterpretation
  | deriveNonperturbativeSolution
  | deriveFiniteGap
  | retainTwoComponentFormulas
  | retainGapFormula

  | stateGaugePhaseSetup
  | realizeBrokenPhase
  | stateSelectedRepresentatives
  | retainCorrectedResponseInvariance
  | deriveRepresentativeAgreement
  | retainGaugePhaseFormula

  | stateWardLocalSetup
  | assembleWardSetup
  | supplyWardCalculation
  | deriveWardIdentity
  | deriveConservingCurrent
  | retainWardFormula

  | stateMeissnerLocalSetup
  | assembleMeissnerSetup
  | supplyMeissnerCalculation
  | deriveLongitudinalCancellation
  | deriveVanishingGaugeResponse
  | retainTransverseResponse
  | stateMeissnerBridge
  | deriveGaugeInvariantMeissner
  | retainCancellationFormula

  | stateZeroModeLocalSetup
  | assembleZeroModeSetup
  | supplyZeroModeCalculation
  | realizeLadderSpectrumBridge
  | deriveZeroModeSpectrum

  | stateDispersionLocalSetup
  | assembleDispersionSetup
  | supplyDispersionCalculation
  | deriveCollectiveBranch
  | retainDispersionFormula

  | stateChargeCloudLocalSetup
  | assembleChargeCloudSetup
  | supplyChargeCloudCalculation
  | deriveNonlocalChargeExchange

  | statePlasmaLocalSetup
  | assemblePlasmaSetup
  | supplyPlasmaCalculation
  | realizePlasmaBridge
  | derivePlasmaShift
  | removeZeroFrequencyPole
  | deriveChargeEigenstateLimit
  | retainPlasmaFormula

  | stateApproximationScope
  | retainHigherFieldScope
  | retainNeglectedTermScope
  | retainBeyondHartreeFockScope
deriving DecidableEq, Repr

inductive RouteId where
  | selfConsistentGap
  | gaugePhaseFamily
  | wardIdentity
  | gaugeInvariantMeissner
  | zeroMomentumCollective
  | finiteMomentumDispersion
  | quasiparticleChargeCloud
  | coulombPlasmaShift
  | approximationBoundary
deriving DecidableEq, Repr

inductive RouteKind where
  | nonperturbativeSelfConsistency
  | gaugeRelatedBrokenRepresentation
  | matchedVertexIdentity
  | gaugeRestoredLinearResponse
  | homogeneousPairMode
  | controlledDispersion
  | nonlocalConservedCharge
  | coulombPolarizationConversion
  | unresolvedApproximationScope
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "Y. Nambu, Quasi-Particles and Gauge Invariance in the Theory of Superconductivity, Physical Review 117 (1960) 648-663"
    locator := locator
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review p. " ++ toString page ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .gapSetup .selfConsistentGapSetup .setupPremise
      [journalPage 652
        "generalized Hartree-Fock self-consistency equations (2.12)-(2.13) with the momentum-dependent two-component self-energy, Hamiltonian, and Green-function formulas (2.14)-(2.16)"],
    paperClaim .gapCalculation .nonperturbativeGapCalculation .intermediate
      [journalPage 652
        "off-diagonal self-energy solution cannot arise perturbatively"
        .reconstructedStep,
       journalPage 652
         "retain quasiparticle dispersion (2.15) and twice-pairing-scale gap",
       journalPage 653 "gap equation (2.19)"],
    paperClaim .gapBridge .gapInterpretationBridge .intermediate
      [journalPage 652
        "finite anomalous self-energy separates quasiparticle branches by a gap"
        .reconstructedStep],
    paperClaim .nonperturbativeSolution
      .anomalousNonperturbativeSolution .intermediate
      [journalPage 652
        "finite off-diagonal solution has no perturbative inhomogeneous seed"],
    paperClaim .finiteGap .finiteQuasiparticleGap .mainConclusion
      [journalPage 652
        "positive and negative quasiparticle states are separated by twice the pairing scale",
       journalPage 653 "equation (2.19) is the BCS energy-gap equation"],
    paperClaim .twoComponentFormulas .twoComponentMatrixFormulas
      .intermediate
      [journalPage 652
        "retain equations (2.14) and (2.16) as the two-component self-energy, Hamiltonian, and causal Green-function formulas"],
    paperClaim .gapFormula .quasiparticleGapFormula .intermediate
      [journalPage 652
        "retain equation (2.15) as the quasiparticle dispersion and twice-pairing-scale gap"],

    paperClaim .phaseSetup .gaugePhaseFamilySetup .setupPremise
      [journalPage 653
        "retain equation (2.20) as the cosine-sine rotation family of anomalous self-energy components"],
    paperClaim .brokenPhase .foundationBreaking .intermediate
      [journalPage 653
        "arbitrary direction of the pairing field reflects gauge invariance"
        .reconstructedStep],
    paperClaim .representatives .selectedGaugeRepresentatives .setupPremise
      [journalPage 650
        "gauge-dependent pairing fields must describe gauge-independent physics"],
    paperClaim .responseInvariant .correctedResponseInvariant .intermediate
      [journalPage 657
        "corrected response obeys the gauge condition for longitudinal potentials"],
    paperClaim .representativeAgreement .gaugeRepresentativeAgreement
      .mainConclusion
      [journalPage 650
        "physical quantities must not depend on the selected gauge representative"
        .reconstructedStep],
    paperClaim .phaseFormula .gaugePhaseFormula .intermediate
      [journalPage 653
        "retain equation (2.20) as the cosine-sine anomalous-self-energy family"],

    paperClaim .wardLocalSetup .wardIdentityLocalSetup .setupPremise
      [journalPage 652
        "reuse the selected self-consistency equation in the matched vertex construction"
        .reconstructedStep,
       journalPage 655
        "attach the external photon at every possible charged line of the self-energy diagrams"],
    paperClaim .wardSetup .wardIdentitySetup .intermediate
      [journalPage 655
        "attach the external photon at every possible charged line of the self-energy diagrams",
       journalPage 656 "vertex integral equation (4.3)"],
    paperClaim .wardCalculation .wardIdentityCalculation .intermediate
      [journalPage 656
        "retain matrix-valued charge Ward solution (4.4b) derived from the self-energy equation"
        .reconstructedStep],
    paperClaim .wardIdentity .exactWardSolution .mainConclusion
      [journalPage 656
        "zero-transfer limit gives the matrix Ward identity between vertex and inverse propagator"],
    paperClaim .conservingCurrent .conservingQuasiparticleCurrent
      .mainConclusion
      [journalPage 656
        "dressed quasiparticle spin and charge currents satisfy continuity equations"],
    paperClaim .wardFormula .chargeWardFormula .intermediate
      [journalPage 656
        "retain equation (4.4b) as the matrix-valued charge Ward relation"],

    paperClaim .meissnerLocalSetup .gaugeInvariantMeissnerLocalSetup
      .setupPremise
      [journalPage 657
        "bare quasiparticle response is longitudinally defective, while the selected static transverse response includes the collective intermediate state"],
    paperClaim .meissnerSetup .gaugeInvariantMeissnerSetup .intermediate
      [journalPage 657
        "bare quasiparticle response gives an unphysical longitudinal current and requires vertex corrections"],
    paperClaim .meissnerCalculation .meissnerResponseCalculation
      .intermediate
      [journalPage 657
        "the finite-wavevector tensor response (5.1) uses one corrected vertex in (5.5)"
        .reconstructedStep,
       journalPage 658
        "contact-plus-vertex longitudinal cancellation (5.9), separately gauge-invariant c-number contribution (5.10), and vanishing static polarization imply cancellation of the full current; divergent integrals and momentum-translation ambiguity remain explicit calculation limitations"
        .reconstructedStep],
    paperClaim .longitudinalCancellation
      .longitudinalCollectiveCancellation .intermediate
      [journalPage 658
        "equation (5.9) cancels the contact-plus-vertex tensor contraction; the finite small-wavevector calculation (5.11)-(5.13) identifies the collective intermediate-state contribution"],
    paperClaim .vanishingGaugeResponse .pureGaugeResponseVanishes
      .mainConclusion
      [journalPage 657
        "longitudinal pure-gauge vector potential produces no induced current"],
    paperClaim .retainedTransverseResponse .transverseResponseRetained
      .mainConclusion
      [journalPage 648
        "abstract states that the BCS result is kept unaltered for transverse fields",
       journalPage 658
        "vertex correction leaves the transverse BCS result essentially unchanged up to order g-squared N corrections, apart from renormalization; no exact equality or numerical finite-coupling error bar is asserted"],
    paperClaim .meissnerBridge
      .transverseScreeningInterpretationBridge .intermediate
      [journalPage 648
        "the retained transverse response is identified as the Meissner effect"
        .reconstructedStep,
       journalPage 657
        "the static transverse current response is the Meissner-effect problem"],
    paperClaim .invariantMeissner .gaugeInvariantMeissnerResponse
      .mainConclusion
      [journalPage 648
        "the Meissner calculation is strictly gauge invariant while retaining the transverse BCS result",
       journalPage 658
        "collective state saves gauge invariance of the Meissner calculation"],
    paperClaim .cancellationFormula .longitudinalCancellationFormula
      .intermediate
      [journalPage 658
        "retain equation (5.9) as the nonzero-wavevector longitudinal cancellation"],

    paperClaim .zeroModeLocalSetup .zeroMomentumCollectiveLocalSetup
      .setupPremise
      [journalPage 658
        "retain phonon ladder scattering while omitting Coulomb annihilation-creation in the pair spectrum"],
    paperClaim .zeroModeSetup .zeroMomentumCollectiveSetup .intermediate
      [journalPage 658
        "same self-energy and ladder vertex equations with Coulomb annihilation-creation omitted"],
    paperClaim .zeroModeCalculation .zeroMomentumPairCalculation
      .intermediate
      [journalPage 658
        "zero-transfer exact vertex solution becomes homogeneous, equation (6.2)"
        .reconstructedStep],
    paperClaim .ladderBridge .sharedLadderSpectrumBridge .intermediate
      [journalPage 658
        "scope the homogeneous pair solution to the ladder pair spectrum"
        .reconstructedStep],
    paperClaim .zeroModeSpectrum .zeroEnergyPairInLadderSpectrum
      .mainConclusion
      [journalPage 658
        "bound quasiparticle pair has zero total energy and momentum"],

    paperClaim .dispersionLocalSetup .finiteMomentumCollectiveLocalSetup
      .setupPremise
      [journalPage 659
        "use weak coupling and keep Coulomb annihilation-creation omitted while continuing the zero mode"],
    paperClaim .dispersionSetup .finiteMomentumCollectiveSetup
      .intermediate
      [journalPage 659
        "perturb away from the zero-energy homogeneous pair solution"],
    paperClaim .dispersionCalculation .finiteMomentumDispersionCalculation
      .intermediate
      [journalPage 659
        "solvability calculation retains the squared linear dispersion equation (6.11)"
        .reconstructedStep],
    paperClaim .collectiveBranch .gaplessCollectiveBranch
      .mainConclusion
      [journalPage 659
        "continuum of moving pair states begins at zero with the retained linear dispersion formula"],
    paperClaim .dispersionFormula .collectiveDispersionFormula
      .intermediate
      [journalPage 659
        "retain equation (6.11) as the squared linear collective dispersion"],

    paperClaim .cloudLocalSetup .chargeCloudLocalSetup .setupPremise
      [journalPage 660
        "select the non-eigenstate quasiparticle core and its collective charge cloud"],
    paperClaim .cloudSetup .chargeCloudSetup .intermediate
      [journalPage 660
        "corrected charge-current vertices contain a collective pole and satisfy continuity"],
    paperClaim .cloudCalculation .chargeCloudCalculation .intermediate
      [journalPage 661
        "real-space decomposition (7.11)-(7.12) into quasiparticle core and excitation cloud"
        .reconstructedStep],
    paperClaim .chargeCloud .nonlocalChargeExchange .mainConclusion
      [journalPage 661
        "accelerated quasiparticle exchanges charge with an infinite surrounding cloud, so finite-region charge is not constant"],

    paperClaim .plasmaLocalSetup .coulombPlasmaLocalSetup .setupPremise
      [ journalPage 650
          "retain the initially Coulomb-omitted ladder spectrum",
        journalPage 661
          "add Coulomb annihilation-creation, polarization bubbles, and mode coupling in the coupled spectrum" ],
    paperClaim .plasmaSetup .coulombPlasmaSetup .intermediate
      [ journalPage 650
          "omit Coulomb interaction from the initial ladder-spectrum calculation",
        journalPage 661
          "include pair annihilation-creation and polarization bubbles together with Coulomb interaction in the coupled spectrum" ],
    paperClaim .plasmaCalculation .coulombPlasmaCalculation .intermediate
      [journalPage 661
        "polarization equation (8.8) and long-wavelength evaluation retaining plasma frequency (8.11)"
        .reconstructedStep],
    paperClaim .plasmaBridge .sharedCoulombConversionBridge .intermediate
      [journalPage 662
        "scope the Coulomb calculation as conversion from the Coulomb-omitted ladder spectrum to the Coulomb-coupled plasma spectrum"
        .reconstructedStep],
    paperClaim .plasmaShift .plasmaFrequencyShift .mainConclusion
      [journalPage 662
        "previous zero-energy collective state shifts to ordinary plasma frequency with equation (8.11) retained under Coulomb interaction"],
    paperClaim .zeroPoleRemoval .zeroFrequencyPoleRemoved
      .mainConclusion
      [journalPage 662
        "Coulomb-coupled dispersion has finite plasma frequency rather than the former zero-frequency pole"
        .reconstructedStep],
    paperClaim .chargeLimit .totalChargeEigenstateLimit
      .mainConclusion
      [journalPage 662
        "charge-density correlation has the correct total-charge eigenstate limit despite the bare vacuum"],
    paperClaim .plasmaFormula .plasmaFrequencyFormula .intermediate
      [journalPage 662
        "retain equation (8.11) as the Coulomb-shifted plasma frequency"],

    paperClaim .scope .approximationScope .setupPremise
      [journalPage 662
        "concluding statement of generalized Hartree-Fock, linear-response, and weak-coupling scope"],
    paperClaim .higherFieldScope .higherFieldOrdersOpen .intermediate
      [journalPage 656
        "higher orders in the external field are beyond the paper's scope"],
    paperClaim .neglectedTermScope .neglectedTermsUncontrolled
      .intermediate
      [journalPage 663
        "importance of neglected terms of order coupling times density and higher is unknown"],
    paperClaim .hartreeFockScope .beyondHartreeFockOpen .intermediate
      [journalPage 662
        "corrections beyond the selected Hartree-Fock diagram class remain an open question"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateGapSetup, premises := [], conclusion := .gapSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .retainTwoComponentFormulas, premises := [.gapSetup],
      conclusion := .twoComponentFormulas,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyGapCalculation, premises := [],
      conclusion := .gapCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainGapFormula,
      premises := [.gapSetup, .gapCalculation],
      conclusion := .gapFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyGapInterpretation, premises := [],
      conclusion := .gapBridge, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .deriveNonperturbativeSolution,
      premises := [.gapSetup, .gapCalculation],
      conclusion := .nonperturbativeSolution,
      inference := .obstruction, justification := .paperDerivation },
    { id := .deriveFiniteGap,
      premises := [.gapSetup, .gapCalculation, .gapBridge],
      conclusion := .finiteGap, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateGaugePhaseSetup, premises := [],
      conclusion := .phaseSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainGaugePhaseFormula, premises := [.phaseSetup],
      conclusion := .phaseFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .realizeBrokenPhase, premises := [.phaseSetup],
      conclusion := .brokenPhase, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSelectedRepresentatives, premises := [],
      conclusion := .representatives, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateWardLocalSetup, premises := [],
      conclusion := .wardLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleWardSetup,
      premises := [.nonperturbativeSolution, .wardLocalSetup],
      conclusion := .wardSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyWardCalculation, premises := [],
      conclusion := .wardCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveWardIdentity,
      premises := [.wardSetup, .wardCalculation],
      conclusion := .wardIdentity, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainWardFormula,
      premises := [.wardSetup, .wardCalculation],
      conclusion := .wardFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveConservingCurrent,
      premises := [.wardSetup, .wardCalculation],
      conclusion := .conservingCurrent,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMeissnerLocalSetup, premises := [],
      conclusion := .meissnerLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleMeissnerSetup,
      premises :=
        [.wardSetup, .wardIdentity, .conservingCurrent,
          .meissnerLocalSetup],
      conclusion := .meissnerSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyMeissnerCalculation, premises := [],
      conclusion := .meissnerCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLongitudinalCancellation,
      premises := [.meissnerSetup, .meissnerCalculation],
      conclusion := .longitudinalCancellation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainCancellationFormula,
      premises := [.meissnerSetup, .meissnerCalculation],
      conclusion := .cancellationFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveVanishingGaugeResponse,
      premises :=
        [.meissnerSetup, .longitudinalCancellation, .meissnerCalculation],
      conclusion := .vanishingGaugeResponse,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainTransverseResponse,
      premises := [.meissnerSetup, .meissnerCalculation],
      conclusion := .retainedTransverseResponse,
      inference := .approximation,
      justification := .paperDerivation },
    { id := .stateMeissnerBridge, premises := [],
      conclusion := .meissnerBridge,
      inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .deriveGaugeInvariantMeissner,
      premises :=
        [.meissnerSetup, .meissnerCalculation, .vanishingGaugeResponse,
          .retainedTransverseResponse, .meissnerBridge],
      conclusion := .invariantMeissner,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainCorrectedResponseInvariance,
      premises := [.invariantMeissner],
      conclusion := .responseInvariant,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveRepresentativeAgreement,
      premises := [.representatives, .responseInvariant],
      conclusion := .representativeAgreement,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateZeroModeLocalSetup, premises := [],
      conclusion := .zeroModeLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleZeroModeSetup,
      premises := [.phaseSetup, .wardSetup, .zeroModeLocalSetup],
      conclusion := .zeroModeSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyZeroModeCalculation, premises := [],
      conclusion := .zeroModeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .realizeLadderSpectrumBridge,
      premises := [.zeroModeSetup, .zeroModeCalculation],
      conclusion := .ladderBridge,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveZeroModeSpectrum,
      premises := [.zeroModeSetup, .zeroModeCalculation],
      conclusion := .zeroModeSpectrum,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDispersionLocalSetup, premises := [],
      conclusion := .dispersionLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .assembleDispersionSetup,
      premises := [.zeroModeSpectrum, .dispersionLocalSetup],
      conclusion := .dispersionSetup, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .supplyDispersionCalculation, premises := [],
      conclusion := .dispersionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCollectiveBranch,
      premises := [.dispersionSetup, .dispersionCalculation],
      conclusion := .collectiveBranch, inference := .logicalComposition,
      justification := .controlledApproximation },
    { id := .retainDispersionFormula,
      premises := [.dispersionSetup, .dispersionCalculation],
      conclusion := .dispersionFormula,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateChargeCloudLocalSetup, premises := [],
      conclusion := .cloudLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleChargeCloudSetup,
      premises :=
        [.conservingCurrent, .zeroModeSpectrum, .cloudLocalSetup],
      conclusion := .cloudSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyChargeCloudCalculation, premises := [],
      conclusion := .cloudCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNonlocalChargeExchange,
      premises := [.cloudSetup, .cloudCalculation],
      conclusion := .chargeCloud, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .statePlasmaLocalSetup, premises := [],
      conclusion := .plasmaLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assemblePlasmaSetup,
      premises := [.zeroModeSpectrum, .plasmaLocalSetup],
      conclusion := .plasmaSetup, inference := .logicalComposition,
      justification := .physicalPrinciple },
    { id := .supplyPlasmaCalculation, premises := [],
      conclusion := .plasmaCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .realizePlasmaBridge,
      premises := [.plasmaSetup, .plasmaCalculation],
      conclusion := .plasmaBridge, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .derivePlasmaShift,
      premises := [.plasmaSetup, .plasmaCalculation, .plasmaBridge],
      conclusion := .plasmaShift, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPlasmaFormula,
      premises := [.plasmaSetup, .plasmaCalculation],
      conclusion := .plasmaFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .removeZeroFrequencyPole,
      premises := [.plasmaSetup, .plasmaCalculation],
      conclusion := .zeroPoleRemoval, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveChargeEigenstateLimit,
      premises := [.plasmaSetup, .plasmaCalculation],
      conclusion := .chargeLimit, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateApproximationScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .retainHigherFieldScope, premises := [.scope],
      conclusion := .higherFieldScope, inference := .obstruction,
      justification := .openObligation },
    { id := .retainNeglectedTermScope, premises := [.scope],
      conclusion := .neglectedTermScope, inference := .obstruction,
      justification := .openObligation },
    { id := .retainBeyondHartreeFockScope, premises := [.scope],
      conclusion := .hartreeFockScope, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateGapSetup =>
      [journalPage 652
        "state the self-consistent approximation with equations (2.14) and (2.16)"
        .reconstructedStep]
  | .supplyGapCalculation =>
      [journalPage 653 "solve the off-diagonal gap equation"
        .reconstructedStep]
  | .supplyGapInterpretation =>
      [journalPage 652 "interpret finite pairing as a spectral gap"
        .reconstructedStep]
  | .deriveNonperturbativeSolution =>
      [journalPage 652 "exclude a finite perturbative construction"
        .reconstructedStep]
  | .deriveFiniteGap =>
      [journalPage 653 "derive the gapped quasiparticle spectrum"
        .reconstructedStep]
  | .retainTwoComponentFormulas =>
      [journalPage 652 "retain equations (2.14) and (2.16)"
        .reconstructedStep]
  | .retainGapFormula =>
      [journalPage 652 "retain equation (2.15)"
        .reconstructedStep]
  | .stateGaugePhaseSetup =>
      [journalPage 653
        "state the constant-phase family with both gauge-related vacuum representatives in the superconducting phase"
        .reconstructedStep]
  | .realizeBrokenPhase =>
      [journalPage 653 "realize the non-invariant phase state"
        .reconstructedStep]
  | .stateSelectedRepresentatives =>
      [journalPage 650 "identify gauge-related representatives"
        .reconstructedStep]
  | .retainGaugePhaseFormula =>
      [journalPage 653 "retain equation (2.20)"
        .reconstructedStep]
  | .retainCorrectedResponseInvariance =>
      [journalPage 658 "retain corrected response invariance"
        .reconstructedStep]
  | .deriveRepresentativeAgreement =>
      [journalPage 650 "derive gauge-independent response values"
        .reconstructedStep]
  | .retainCancellationFormula =>
      [journalPage 658 "retain equation (5.9)"
        .reconstructedStep]
  | .stateWardLocalSetup =>
      [journalPage 655 "state the local matched-vertex construction"
        .reconstructedStep]
  | .assembleWardSetup =>
      [journalPage 655 "assemble the nonperturbative solution with the matched vertex equation"
        .reconstructedStep]
  | .supplyWardCalculation =>
      [journalPage 656 "supply the exact vertex solutions"
        .reconstructedStep]
  | .deriveWardIdentity =>
      [journalPage 656 "take the Ward-identity limit"
        .reconstructedStep]
  | .deriveConservingCurrent =>
      [journalPage 656 "derive the conserved dressed current"
        .reconstructedStep]
  | .retainWardFormula =>
      [journalPage 656 "retain equation (4.4b)"
        .reconstructedStep]
  | .stateMeissnerLocalSetup =>
      [journalPage 657 "state the local static response inputs"
        .reconstructedStep]
  | .assembleMeissnerSetup =>
      [journalPage 657 "assemble the Ward result with the static response problem"
        .reconstructedStep]
  | .supplyMeissnerCalculation =>
      [journalPage 657 "evaluate corrected response kernels"
        .reconstructedStep]
  | .deriveLongitudinalCancellation =>
      [journalPage 658 "identify collective longitudinal cancellation"
        .reconstructedStep]
  | .deriveVanishingGaugeResponse =>
      [journalPage 657 "derive zero response to a pure gauge"
        .reconstructedStep]
  | .retainTransverseResponse =>
      [journalPage 658 "retain the transverse BCS response"
        .reconstructedStep]
  | .stateMeissnerBridge =>
      [journalPage 648
        "interpret the retained transverse screening response as the Meissner effect"
        .reconstructedStep]
  | .deriveGaugeInvariantMeissner =>
      [journalPage 658 "combine longitudinal and transverse conclusions"
        .reconstructedStep]
  | .stateZeroModeLocalSetup =>
      [journalPage 658 "state the local Coulomb-omitted ladder pair inputs"
        .reconstructedStep]
  | .assembleZeroModeSetup =>
      [journalPage 658 "assemble the phase and Ward inputs with the ladder pair problem"
        .reconstructedStep]
  | .supplyZeroModeCalculation =>
      [journalPage 658 "turn the exact vertex into a homogeneous solution"
        .reconstructedStep]
  | .realizeLadderSpectrumBridge =>
      [journalPage 658 "scope the zero mode to the ladder spectrum"
        .reconstructedStep]
  | .deriveZeroModeSpectrum =>
      [journalPage 658 "derive the zero-energy bound pair"
        .reconstructedStep]
  | .stateDispersionLocalSetup =>
      [journalPage 659 "state the local weak-coupling continuation inputs"
        .reconstructedStep]
  | .assembleDispersionSetup =>
      [journalPage 659 "assemble the zero mode with the finite-momentum continuation"
        .reconstructedStep]
  | .supplyDispersionCalculation =>
      [journalPage 659 "solve the finite-momentum condition"
        .reconstructedStep]
  | .deriveCollectiveBranch =>
      [journalPage 659 "derive the gapless collective branch"
        .reconstructedStep]
  | .retainDispersionFormula =>
      [journalPage 659 "retain equation (6.11)"
        .reconstructedStep]
  | .stateChargeCloudLocalSetup =>
      [journalPage 660 "state the local quasiparticle-core and collective-cloud inputs"
        .reconstructedStep]
  | .assembleChargeCloudSetup =>
      [journalPage 660 "assemble the conserving current and zero mode with the charge-current vertices"
        .reconstructedStep]
  | .supplyChargeCloudCalculation =>
      [journalPage 661 "Fourier transform to core and cloud"
        .reconstructedStep]
  | .deriveNonlocalChargeExchange =>
      [journalPage 661 "derive charge exchange with the medium"
        .reconstructedStep]
  | .statePlasmaLocalSetup =>
      [ journalPage 650 "retain the initially Coulomb-omitted ladder spectrum",
        journalPage 661 "include Coulomb polarization in the coupled spectrum"
          .reconstructedStep ]
  | .assemblePlasmaSetup =>
      [journalPage 662 "assemble the zero mode with the Coulomb-coupled conversion setup"
        .reconstructedStep]
  | .supplyPlasmaCalculation =>
      [journalPage 662 "solve the polarization pole equation"
        .reconstructedStep]
  | .realizePlasmaBridge =>
      [journalPage 662 "realize the before-and-after spectrum-conversion calculation"
        .reconstructedStep]
  | .derivePlasmaShift =>
      [journalPage 662 "derive the finite plasma frequency"
        .reconstructedStep]
  | .removeZeroFrequencyPole =>
      [journalPage 662 "remove the uncoupled zero-frequency pole"
        .reconstructedStep]
  | .deriveChargeEigenstateLimit =>
      [journalPage 662 "verify the total-charge correlation limit"
        .reconstructedStep]
  | .retainPlasmaFormula =>
      [journalPage 662 "retain equation (8.11)"
        .reconstructedStep]
  | .stateApproximationScope =>
      [journalPage 662 "state the approximation boundary"
        .reconstructedStep]
  | .retainHigherFieldScope =>
      [journalPage 656 "retain the uncomputed higher-field orders"
        .reconstructedStep]
  | .retainNeglectedTermScope =>
      [journalPage 663 "retain uncertainty in neglected weak-coupling terms"
        .reconstructedStep]
  | .retainBeyondHartreeFockScope =>
      [journalPage 662 "retain the open beyond-Hartree-Fock correction"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def selfConsistentGapRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .selfConsistentGap
    kind := .nonperturbativeSelfConsistency
    dependsOn := []
    steps :=
      [.stateGapSetup, .retainTwoComponentFormulas,
        .supplyGapCalculation, .retainGapFormula,
        .supplyGapInterpretation, .deriveNonperturbativeSolution,
        .deriveFiniteGap]
    outputs :=
      [.nonperturbativeSolution, .finiteGap, .twoComponentFormulas,
        .gapFormula] }

def gaugePhaseFamilyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gaugePhaseFamily
    kind := .gaugeRelatedBrokenRepresentation
    dependsOn := []
    steps :=
      [.stateGaugePhaseSetup, .retainGaugePhaseFormula,
        .realizeBrokenPhase, .stateSelectedRepresentatives]
    outputs :=
      [.phaseSetup, .brokenPhase, .representatives, .phaseFormula] }

def wardIdentityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .wardIdentity
    kind := .matchedVertexIdentity
    dependsOn := [.selfConsistentGap]
    steps :=
      [.stateWardLocalSetup, .assembleWardSetup,
        .supplyWardCalculation, .deriveWardIdentity,
          .retainWardFormula, .deriveConservingCurrent]
    outputs :=
      [.wardSetup, .wardIdentity, .conservingCurrent, .wardFormula] }

def gaugeInvariantMeissnerRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gaugeInvariantMeissner
    kind := .gaugeRestoredLinearResponse
    dependsOn := [.gaugePhaseFamily, .wardIdentity]
    steps :=
      [.stateMeissnerLocalSetup, .assembleMeissnerSetup,
        .supplyMeissnerCalculation, .deriveLongitudinalCancellation,
          .retainCancellationFormula, .deriveVanishingGaugeResponse,
          .retainTransverseResponse, .stateMeissnerBridge,
          .deriveGaugeInvariantMeissner, .retainCorrectedResponseInvariance,
          .deriveRepresentativeAgreement]
    outputs :=
      [.longitudinalCancellation, .vanishingGaugeResponse,
        .retainedTransverseResponse, .meissnerBridge, .invariantMeissner,
        .responseInvariant, .representativeAgreement,
        .cancellationFormula] }

def zeroMomentumCollectiveRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .zeroMomentumCollective
    kind := .homogeneousPairMode
    dependsOn := [.gaugePhaseFamily, .wardIdentity]
    steps :=
      [.stateZeroModeLocalSetup, .assembleZeroModeSetup,
        .supplyZeroModeCalculation, .realizeLadderSpectrumBridge,
          .deriveZeroModeSpectrum]
    outputs := [.ladderBridge, .zeroModeSpectrum] }

def finiteMomentumDispersionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteMomentumDispersion
    kind := .controlledDispersion
    dependsOn := [.zeroMomentumCollective]
    steps :=
      [.stateDispersionLocalSetup, .assembleDispersionSetup,
        .supplyDispersionCalculation, .deriveCollectiveBranch,
        .retainDispersionFormula]
    outputs := [.collectiveBranch, .dispersionFormula] }

def quasiparticleChargeCloudRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quasiparticleChargeCloud
    kind := .nonlocalConservedCharge
    dependsOn := [.wardIdentity, .zeroMomentumCollective]
    steps :=
      [.stateChargeCloudLocalSetup, .assembleChargeCloudSetup,
        .supplyChargeCloudCalculation, .deriveNonlocalChargeExchange]
    outputs := [.chargeCloud] }

def coulombPlasmaShiftRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .coulombPlasmaShift
    kind := .coulombPolarizationConversion
    dependsOn := [.zeroMomentumCollective]
    steps :=
      [.statePlasmaLocalSetup, .assemblePlasmaSetup,
        .supplyPlasmaCalculation, .realizePlasmaBridge,
        .derivePlasmaShift, .retainPlasmaFormula,
          .removeZeroFrequencyPole, .deriveChargeEigenstateLimit]
    outputs :=
      [.plasmaBridge, .plasmaShift, .zeroPoleRemoval, .chargeLimit,
        .plasmaFormula] }

def approximationBoundaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .approximationBoundary
    kind := .unresolvedApproximationScope
    dependsOn := []
    steps :=
      [.stateApproximationScope, .retainHigherFieldScope,
        .retainNeglectedTermScope, .retainBeyondHartreeFockScope]
    outputs :=
      [.higherFieldScope, .neglectedTermScope, .hartreeFockScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [selfConsistentGapRoute, gaugePhaseFamilyRoute, wardIdentityRoute,
    gaugeInvariantMeissnerRoute, zeroMomentumCollectiveRoute,
    finiteMomentumDispersionRoute, quasiparticleChargeCloudRoute,
    coulombPlasmaShiftRoute, approximationBoundaryRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Nambu's 1960 quasiparticle, gauge-invariance, collective-mode, and plasma argument"
    sources :=
      [originalPaper "complete original article, pp. 648-663"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .invariantMeissner }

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
    selfConsistentGapRoute.dependsOn = [] ∧
      gaugePhaseFamilyRoute.dependsOn = [] ∧
      wardIdentityRoute.dependsOn = [.selfConsistentGap] ∧
      gaugeInvariantMeissnerRoute.dependsOn =
        [.gaugePhaseFamily, .wardIdentity] ∧
      zeroMomentumCollectiveRoute.dependsOn =
        [.gaugePhaseFamily, .wardIdentity] ∧
      finiteMomentumDispersionRoute.dependsOn =
        [.zeroMomentumCollective] ∧
      quasiparticleChargeCloudRoute.dependsOn =
        [.wardIdentity, .zeroMomentumCollective] ∧
      coulombPlasmaShiftRoute.dependsOn = [.zeroMomentumCollective] ∧
      approximationBoundaryRoute.dependsOn = [] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds selfConsistentGapRoute = [] ∧
      routedArgument.routeDependencyIds gaugePhaseFamilyRoute = [] ∧
      routedArgument.routeDependencyIds wardIdentityRoute =
        [.selfConsistentGap] ∧
      routedArgument.routeDependencyIds gaugeInvariantMeissnerRoute =
        [.gaugePhaseFamily, .wardIdentity, .selfConsistentGap] ∧
      routedArgument.routeDependencyIds zeroMomentumCollectiveRoute =
        [.gaugePhaseFamily, .wardIdentity, .selfConsistentGap] ∧
      routedArgument.routeDependencyIds finiteMomentumDispersionRoute =
        [.zeroMomentumCollective, .gaugePhaseFamily, .wardIdentity,
          .selfConsistentGap] ∧
      routedArgument.routeDependencyIds quasiparticleChargeCloudRoute =
        [.wardIdentity, .zeroMomentumCollective, .selfConsistentGap,
          .gaugePhaseFamily] ∧
      routedArgument.routeDependencyIds coulombPlasmaShiftRoute =
        [.zeroMomentumCollective, .gaugePhaseFamily, .wardIdentity,
          .selfConsistentGap] ∧
      routedArgument.routeDependencyIds approximationBoundaryRoute = [] := by
  decide

-- These implication-shaped calculations and interpretation bridges are
-- applied by later result steps; declaring them is not a consequence of the
-- antecedent setup they mention.
theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyGapCalculation =
        some ([], .gapCalculation) ∧
      argument.stepRule? .supplyGapInterpretation =
        some ([], .gapBridge) ∧
      argument.stepRule? .supplyWardCalculation =
        some ([], .wardCalculation) ∧
      argument.stepRule? .supplyMeissnerCalculation =
        some ([], .meissnerCalculation) ∧
      argument.stepRule? .stateMeissnerBridge =
        some ([], .meissnerBridge) ∧
      argument.stepRule? .supplyZeroModeCalculation =
        some ([], .zeroModeCalculation) ∧
      argument.stepRule? .supplyDispersionCalculation =
        some ([], .dispersionCalculation) ∧
      argument.stepRule? .supplyChargeCloudCalculation =
        some ([], .cloudCalculation) ∧
      argument.stepRule? .supplyPlasmaCalculation =
        some ([], .plasmaCalculation) := by
  decide

theorem root_local_representative_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateGapSetup =
        some ([], .gapSetup) ∧
      argument.stepRule? .stateGaugePhaseSetup =
        some ([], .phaseSetup) ∧
      argument.stepRule? .stateSelectedRepresentatives =
        some ([], .representatives) ∧
      argument.stepRule? .stateWardLocalSetup =
        some ([], .wardLocalSetup) ∧
      argument.stepRule? .stateMeissnerLocalSetup =
        some ([], .meissnerLocalSetup) ∧
      argument.stepRule? .stateZeroModeLocalSetup =
        some ([], .zeroModeLocalSetup) ∧
      argument.stepRule? .stateDispersionLocalSetup =
        some ([], .dispersionLocalSetup) ∧
      argument.stepRule? .stateChargeCloudLocalSetup =
        some ([], .cloudLocalSetup) ∧
      argument.stepRule? .statePlasmaLocalSetup =
        some ([], .plasmaLocalSetup) ∧
      argument.stepRule? .stateApproximationScope =
        some ([], .scope) := by
  decide

theorem dependent_setup_assembly_steps_name_all_selected_inputs :
    argument.stepRule? .assembleWardSetup =
        some ([.nonperturbativeSolution, .wardLocalSetup], .wardSetup) ∧
      argument.stepRule? .assembleMeissnerSetup =
        some ([.wardSetup, .wardIdentity, .conservingCurrent,
          .meissnerLocalSetup],
          .meissnerSetup) ∧
      argument.stepRule? .assembleZeroModeSetup =
        some ([.phaseSetup, .wardSetup, .zeroModeLocalSetup],
          .zeroModeSetup) ∧
      argument.stepRule? .assembleDispersionSetup =
        some ([.zeroModeSpectrum, .dispersionLocalSetup],
          .dispersionSetup) ∧
      argument.stepRule? .assembleChargeCloudSetup =
        some ([.conservingCurrent, .zeroModeSpectrum, .cloudLocalSetup],
          .cloudSetup) ∧
      argument.stepRule? .assemblePlasmaSetup =
        some ([.zeroModeSpectrum, .plasmaLocalSetup], .plasmaSetup) := by
  decide

theorem gap_ward_and_meissner_result_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .deriveNonperturbativeSolution =
        some ([.gapSetup, .gapCalculation], .nonperturbativeSolution) ∧
      argument.stepRule? .deriveFiniteGap =
        some ([.gapSetup, .gapCalculation, .gapBridge], .finiteGap) ∧
      argument.stepRule? .deriveWardIdentity =
        some ([.wardSetup, .wardCalculation], .wardIdentity) ∧
      argument.stepRule? .deriveConservingCurrent =
        some ([.wardSetup, .wardCalculation], .conservingCurrent) ∧
      argument.stepRule? .deriveLongitudinalCancellation =
        some ([.meissnerSetup, .meissnerCalculation],
          .longitudinalCancellation) ∧
      argument.stepRule? .deriveVanishingGaugeResponse =
        some ([.meissnerSetup, .longitudinalCancellation,
          .meissnerCalculation], .vanishingGaugeResponse) ∧
      argument.stepRule? .retainTransverseResponse =
        some ([.meissnerSetup, .meissnerCalculation],
          .retainedTransverseResponse) ∧
      argument.stepRule? .deriveGaugeInvariantMeissner =
        some ([.meissnerSetup, .meissnerCalculation,
          .vanishingGaugeResponse, .retainedTransverseResponse,
          .meissnerBridge], .invariantMeissner) := by
  decide

theorem collective_and_plasma_result_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .realizeLadderSpectrumBridge =
        some ([.zeroModeSetup, .zeroModeCalculation], .ladderBridge) ∧
      argument.stepRule? .deriveZeroModeSpectrum =
        some ([.zeroModeSetup, .zeroModeCalculation], .zeroModeSpectrum) ∧
      argument.stepRule? .deriveCollectiveBranch =
        some ([.dispersionSetup, .dispersionCalculation],
          .collectiveBranch) ∧
      argument.stepRule? .deriveNonlocalChargeExchange =
        some ([.cloudSetup, .cloudCalculation], .chargeCloud) ∧
      argument.stepRule? .realizePlasmaBridge =
        some ([.plasmaSetup, .plasmaCalculation], .plasmaBridge) ∧
      argument.stepRule? .derivePlasmaShift =
        some ([.plasmaSetup, .plasmaCalculation, .plasmaBridge],
          .plasmaShift) ∧
      argument.stepRule? .removeZeroFrequencyPole =
        some ([.plasmaSetup, .plasmaCalculation], .zeroPoleRemoval) ∧
      argument.stepRule? .deriveChargeEigenstateLimit =
        some ([.plasmaSetup, .plasmaCalculation], .chargeLimit) := by
  decide

theorem printed_formula_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .retainTwoComponentFormulas =
        some ([.gapSetup], .twoComponentFormulas) ∧
      argument.stepRule? .retainGapFormula =
        some ([.gapSetup, .gapCalculation], .gapFormula) ∧
      argument.stepRule? .retainGaugePhaseFormula =
        some ([.phaseSetup], .phaseFormula) ∧
      argument.stepRule? .retainWardFormula =
        some ([.wardSetup, .wardCalculation], .wardFormula) ∧
      argument.stepRule? .retainCancellationFormula =
        some ([.meissnerSetup, .meissnerCalculation],
          .cancellationFormula) ∧
      argument.stepRule? .retainDispersionFormula =
        some ([.dispersionSetup, .dispersionCalculation],
          .dispersionFormula) ∧
      argument.stepRule? .retainPlasmaFormula =
        some ([.plasmaSetup, .plasmaCalculation], .plasmaFormula) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .wardSetup .deriveNonperturbativeSolution ∧
      argument.ClaimReliesOnStep
        .invariantMeissner .deriveWardIdentity ∧
      argument.ClaimReliesOnStep
        .invariantMeissner .deriveConservingCurrent ∧
      argument.ClaimReliesOnStep
        .zeroModeSetup .stateGaugePhaseSetup ∧
      argument.ClaimReliesOnStep
        .zeroModeSetup .assembleWardSetup ∧
      argument.ClaimReliesOnStep
        .zeroModeSpectrum .supplyZeroModeCalculation ∧
      argument.ClaimReliesOnStep
        .collectiveBranch .deriveZeroModeSpectrum ∧
      argument.ClaimReliesOnStep
        .chargeCloud .deriveConservingCurrent ∧
      argument.ClaimReliesOnStep
        .chargeCloud .deriveZeroModeSpectrum ∧
      argument.ClaimReliesOnStep
        .plasmaShift .deriveZeroModeSpectrum := by
  decide

theorem gap_route_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .finiteGap .controlledApproximation := by
  decide

theorem collective_branch_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .collectiveBranch .controlledApproximation := by
  decide

theorem higher_order_scope_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .higherFieldScope .openObligation := by
  decide

end PhysicsLogic.Papers.Nambu1960
