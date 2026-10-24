import PhysicsLogic.Logic.Route

/-!
# Anderson 1963 Source Map

This module records provenance, paper order, and epistemic status for
Anderson's original plasmon argument. The formal semantics remain in
`PhysicsLogic.Papers.Anderson1963`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Anderson1963

open PhysicsLogic.Logic

inductive Atom where
  | uncoupledMatterBrokenSetup
  | uncoupledGoldstoneCalculation
  | sharedUncoupledSpectrumBridge
  | gaplessModeInUncoupledMatterSpectrum

  | plasmaResponseSetup
  | plasmaResponseCalculation
  | plasmaPoleFormula
  | finiteFrequencyPole
  | noTransversePropagationBelowThreshold
  | longitudinalAndTransverseModes

  | gaugeInvariantPlasmaLocalSetup
  | gaugeInvariantPlasmaSetup
  | observableGaugeInvariance
  | chargeConservation
  | gaugeInvariantFiniteFrequencySpectrum

  | undressedMatterResponseSetup
  | undressedResponseSpectrumCriterion
  | undressedSpectrumExtendsToZeroMass

  | superconductingConversionLocalSetup
  | superconductingConversionSetup
  | coulombModeConversionCalculation
  | sharedModeConversionBridge
  | finiteMassPlasmonInPhysicalSpectrum
  | uncoupledGoldstoneAbsentFromPhysicalSpectrum
  | noZeroMassPhysicalExcitations
  | undressedPhysicalSpectrumContrast

  | representationNoninvariance
  | observableResponseGaugeInvariant
  | representationGaugeDistinction

  | relativisticAnalogyLocalSetup
  | relativisticAnalogySetup
  | relativisticAnalogyInterpretation
  | massiveVectorAnalogy
  | nonrelativisticQualification

  | programScope
  | nonAbelianExtensionUnanalyzed
  | baryonConservationModelUnestablished
deriving DecidableEq, Repr

inductive ClaimId where
  | matterSetup
  | goldstoneCalculation
  | uncoupledBridge
  | uncoupledGapless

  | responseSetup
  | responseCalculation
  | responseFormula
  | finitePole
  | lowFrequencyExclusion
  | threeModeResponse

  | gaugeLocalSetup
  | gaugeSetup
  | gaugeInvariance
  | chargeConservation
  | invariantMassiveResponse

  | undressedResponseSetup
  | undressedCriterion
  | undressedZeroMassSupport

  | conversionLocalSetup
  | conversionSetup
  | conversionCalculation
  | conversionBridge
  | finitePlasmon
  | originalModeAbsent
  | noMasslessPhysicalSpectrum
  | undressedPhysicalContrast

  | representationNoninvariance
  | observableGaugeInvariance
  | gaugeDistinction

  | analogyLocalSetup
  | analogySetup
  | analogyInterpretation
  | vectorAnalogy
  | analogyQualification

  | scope
  | nonAbelianScope
  | baryonScope
deriving DecidableEq, Repr

inductive StepId where
  | stateMatterSetup
  | supplyGoldstoneCalculation
  | realizeUncoupledBridge
  | deriveUncoupledGaplessMode

  | stateResponseSetup
  | supplyResponseCalculation
  | retainPlasmaPoleFormula
  | deriveFinitePole
  | deriveLowFrequencyExclusion
  | deriveThreeModeResponse

  | stateGaugeLocalSetup
  | stateGaugeSetup
  | retainGaugeInvariance
  | retainChargeConservation
  | deriveInvariantMassiveResponse

  | stateUndressedResponseSetup
  | supplyUndressedSpectrumCriterion
  | deriveUndressedZeroMassSupport

  | stateConversionLocalSetup
  | stateConversionSetup
  | supplyConversionCalculation
  | realizeConversionBridge
  | deriveFinitePlasmon
  | removeOriginalModeFromPhysicalSpectrum
  | deriveNoMasslessPhysicalSpectrum
  | retainUndressedPhysicalSpectrumContrast

  | stateRepresentationNoninvariance
  | stateObservableGaugeInvariance
  | distinguishRepresentationFromObservables

  | stateAnalogyLocalSetup
  | stateAnalogySetup
  | stateAnalogyInterpretation
  | inferMassiveVectorAnalogy
  | retainNonrelativisticQualification

  | stateProgramScope
  | retainNonAbelianScope
  | retainBaryonScope
deriving DecidableEq, Repr

inductive RouteId where
  | uncoupledMatterSetup
  | uncoupledGoldstone
  | plasmaResponse
  | gaugeInvariantMass
  | undressedSpectrumCriterion
  | superconductingConversion
  | representationAndGauge
  | relativisticAnalogy
  | programScope
deriving DecidableEq, Repr

inductive RouteKind where
  | brokenMatterPremise
  | scopedGoldstoneApplication
  | selfConsistentLinearResponse
  | gaugeInvariantMassiveResponse
  | bareResponseSpectrumCriterion
  | coulombModeConversion
  | gaugeRepresentationDistinction
  | qualifiedRelativisticAnalogy
  | unresolvedExtension
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "P. W. Anderson, Plasmons, Gauge Invariance, and Mass, Physical Review 130 (1963) 439-442"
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
    paperClaim .matterSetup .uncoupledMatterBrokenSetup .setupPremise
      [journalPage 441
        "superconducting matter system before long-range electromagnetic interaction",
       journalPage 441
        "retain the noninvariant superconducting vacuum and its symmetry-transformed vacuum in the same uncoupled matter phase family"
        .reconstructedStep],
    paperClaim .goldstoneCalculation .uncoupledGoldstoneCalculation
      .intermediate
      [journalPage 441
        "Goldstone mode in the matter spectrum before the gauge interaction"
        .reconstructedStep],
    paperClaim .uncoupledBridge .sharedUncoupledSpectrumBridge
      .intermediate
      [journalPage 441
        "scope the zero-mass mode to the undressed matter spectrum"
        .reconstructedStep],
    paperClaim .uncoupledGapless .gaplessModeInUncoupledMatterSpectrum
      .mainConclusion
      [journalPage 441
        "the unrenormalized superconducting matter system contains a zero-mass boson"],

    paperClaim .responseSetup .plasmaResponseSetup .setupPremise
      [journalPage 439
        "electromagnetic field equation and matter-current response"],
    paperClaim .responseCalculation .plasmaResponseCalculation
      .intermediate
      [journalPage 440
        "self-consistent induced field and pole equation, equations (1)-(8)"
        .reconstructedStep],
    paperClaim .responseFormula .plasmaPoleFormula .intermediate
      [journalPage 440
        "equations (4), (7), and (8): K = n e^2/M, m^2 = -p^2 = 4 pi K, and m^2 = omega^2 - k^2 = omega_p^2"
        .reconstructedStep,
       journalPage 440
        "K=n e^2/M; A_total=[p^2/(p^2+4pi K)]A_external; K_dressed=K p^2/(p^2+4pi K)"
        .reconstructedStep,
       journalPage 440
        "m^2=-p^2=4pi K; omega_p^2=4pi n e^2/M"
        .reconstructedStep,
       journalPage 441
        "int_0^infty B(m^2)dm^2=1; Z=1-int_0^infty B(m^2)dm^2"
        .reconstructedStep,
       journalPage 441
        "Q_bare=Q_localized+Q_surface; conserved particle number need not imply localized bare charge"
        .reconstructedStep],
    paperClaim .finitePole .finiteFrequencyPole .mainConclusion
      [journalPage 440
        "free propagation pole occurs at finite plasma frequency",
       journalPage 441
        "normal final matter gap=0; gauge gap>0"
        .reconstructedStep],
    paperClaim .lowFrequencyExclusion
      .noTransversePropagationBelowThreshold .mainConclusion
      [journalPage 439
        "transverse electromagnetic waves do not propagate below plasma frequency"],
    paperClaim .threeModeResponse .longitudinalAndTransverseModes
      .mainConclusion
      [journalPage 439
        "one longitudinal and two transverse modes above threshold",
       journalPage 440
        "one longitudinal plus two transverse modes share their long-wavelength threshold but have inequivalent finite-momentum dispersions"
        .reconstructedStep],

    paperClaim .gaugeLocalSetup .gaugeInvariantPlasmaLocalSetup
      .setupPremise
      [journalPage 439
        "observable gauge invariance and particle conservation retained as local plasma-response premises"],
    paperClaim .gaugeSetup .gaugeInvariantPlasmaSetup .setupPremise
      [journalPage 439
        "plasma response together with gauge invariance and particle conservation"],
    paperClaim .gaugeInvariance .observableGaugeInvariance .setupPremise
      [journalPage 439
        "gauge invariance remains satisfied despite absence of low-frequency photons"],
    paperClaim .chargeConservation .chargeConservation .setupPremise
      [journalPage 439
        "particle and charge conservation remain satisfied in the plasma"],
    paperClaim .invariantMassiveResponse
      .gaugeInvariantFiniteFrequencySpectrum .mainConclusion
      [journalPage 439
        "gauge invariance does not require a zero-mass physical vector mode"],

    paperClaim .undressedResponseSetup
      .undressedMatterResponseSetup .setupPremise
      [journalPage 441
        "the selected matter spectrum is undressed and its bare response has a pole at zero mass"],
    paperClaim .undressedCriterion
      .undressedResponseSpectrumCriterion .intermediate
      [journalPage 441
        "a zero-mass pole in the bare response places zero-mass support in the undressed matter spectrum"
        .reconstructedStep],
    paperClaim .undressedZeroMassSupport
      .undressedSpectrumExtendsToZeroMass .intermediate
      [journalPage 441
        "the undressed matter spectrum must extend all the way to zero mass"],

    paperClaim .conversionLocalSetup
      .superconductingConversionLocalSetup .setupPremise
      [journalPage 441
        "Coulomb absence and activity, electromagnetic mixing, and the fermion gap retained as local conversion premises"],
    paperClaim .conversionSetup .superconductingConversionSetup
      .setupPremise
      [ journalPage 441
          "matter spectrum before electromagnetic interaction contains the zero-mass mode",
        journalPage 441
          "physical interacting spectrum includes the electromagnetic field and long-range Coulomb force" ],
    paperClaim .conversionCalculation .coulombModeConversionCalculation
      .intermediate
      [journalPage 441
        "zero-mass boson converted into a finite-mass plasmon"
        .reconstructedStep],
    paperClaim .conversionBridge .sharedModeConversionBridge
      .intermediate
      [journalPage 441
        "scope the Coulomb and gauge-field calculation as conversion from the uncoupled matter spectrum to the physical interacting spectrum"
        .reconstructedStep],
    paperClaim .finitePlasmon .finiteMassPlasmonInPhysicalSpectrum
      .mainConclusion
      [journalPage 441
        "finite-mass plasmon belongs to the final interacting spectrum"],
    paperClaim .originalModeAbsent
      .uncoupledGoldstoneAbsentFromPhysicalSpectrum .mainConclusion
      [journalPage 441
        "the original Goldstone zero mode is absent from the physical spectrum"],
    paperClaim .noMasslessPhysicalSpectrum
      .noZeroMassPhysicalExcitations .mainConclusion
      [journalPage 441
        "the superconducting electron gas has no zero-mass excitations",
       journalPage 441
        "superconducting final matter gap>0"
        .reconstructedStep],
    paperClaim .undressedPhysicalContrast
      .undressedPhysicalSpectrumContrast .mainConclusion
      [journalPage 441
        "the undressed matter spectrum reaches zero mass although the interacting physical spectrum need not",
       journalPage 441
        "the normal plasma final spectrum extends to zero frequency whereas the superconducting electron gas has no zero-mass excitations"],

    paperClaim .representationNoninvariance .representationNoninvariance
      .setupPremise
      [journalPage 442
        "superconducting ground state is described as violating gauge invariance in the paper's terminology"],
    paperClaim .observableGaugeInvariance .observableResponseGaugeInvariant
      .setupPremise
      [journalPage 439
        "observable plasma response remains gauge invariant"],
    paperClaim .gaugeDistinction .representationGaugeDistinction
      .mainConclusion
      [journalPage 439
        "noninvariant matter representation is not identified with failure of gauge-invariant observables"
        .reconstructedStep],

    paperClaim .analogyLocalSetup .relativisticAnalogyLocalSetup
      .setupPremise
      [journalPage 439
        "nonrelativistic plasma scope and inequivalent longitudinal and transverse dispersions"],
    paperClaim .analogySetup .relativisticAnalogySetup .setupPremise
      [journalPage 439
        "long-wavelength three-mode plasma response and finite threshold"],
    paperClaim .analogyInterpretation .relativisticAnalogyInterpretation
      .intermediate
      [journalPage 440
        "conditional comparison with three components of a massive relativistic vector boson"],
    paperClaim .vectorAnalogy .massiveVectorAnalogy .mainConclusion
      [journalPage 440
        "plasma modes provide a nonrelativistic analog of a massive vector boson"],
    paperClaim .analogyQualification .nonrelativisticQualification
      .intermediate
      [journalPage 439
        "Galilean and dispersion differences from a Lorentz-covariant theory",
       journalPage 442
        "omega_gravity^2=4pi G rho; signed gravitational mode omega^2=-4pi G rho"
        .reconstructedStep,
       journalPage 442
        "3 phonons+2 gravitons=5 tensor polarizations; the attractive gravitational sign gives instability rather than positive mass"
        .reconstructedStep],

    paperClaim .scope .programScope .setupPremise
      [journalPage 442
        "explicit limitations of the proposed particle-physics extension",
       journalPage 442
        "non-Abelian model count=0; baryon gauge model count=0"
        .reconstructedStep],
    paperClaim .nonAbelianScope .nonAbelianExtensionUnanalyzed
      .intermediate
      [journalPage 441
        "non-Abelian gauge groups are not discussed"],
    paperClaim .baryonScope .baryonConservationModelUnestablished
      .intermediate
      [journalPage 442
        "finite-mass gauge description of baryon conservation remains unclear"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMatterSetup, premises := [], conclusion := .matterSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyGoldstoneCalculation, premises := [],
      conclusion := .goldstoneCalculation, inference := .computation,
      justification := .importedResult },
    { id := .realizeUncoupledBridge,
      premises := [.matterSetup, .goldstoneCalculation],
      conclusion := .uncoupledBridge, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveUncoupledGaplessMode,
      premises := [.matterSetup, .goldstoneCalculation],
      conclusion := .uncoupledGapless,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateResponseSetup, premises := [],
      conclusion := .responseSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyResponseCalculation, premises := [],
      conclusion := .responseCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPlasmaPoleFormula,
      premises := [.responseSetup, .responseCalculation],
      conclusion := .responseFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFinitePole,
      premises := [.responseSetup, .responseCalculation],
      conclusion := .finitePole, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLowFrequencyExclusion,
      premises := [.responseSetup, .responseCalculation],
      conclusion := .lowFrequencyExclusion, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveThreeModeResponse,
      premises := [.responseSetup, .responseCalculation],
      conclusion := .threeModeResponse, inference := .computation,
      justification := .paperDerivation },

    { id := .stateGaugeLocalSetup, premises := [],
      conclusion := .gaugeLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateGaugeSetup,
      premises := [.responseSetup, .gaugeLocalSetup],
      conclusion := .gaugeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .retainGaugeInvariance, premises := [.gaugeSetup],
      conclusion := .gaugeInvariance, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainChargeConservation, premises := [.gaugeSetup],
      conclusion := .chargeConservation, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveInvariantMassiveResponse,
      premises := [.responseFormula, .finitePole, .lowFrequencyExclusion,
        .gaugeInvariance, .chargeConservation],
      conclusion := .invariantMassiveResponse,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateUndressedResponseSetup, premises := [],
      conclusion := .undressedResponseSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyUndressedSpectrumCriterion,
      premises := [],
      conclusion := .undressedCriterion, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveUndressedZeroMassSupport,
      premises := [.undressedResponseSetup, .undressedCriterion],
      conclusion := .undressedZeroMassSupport,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateConversionLocalSetup, premises := [],
      conclusion := .conversionLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateConversionSetup,
      premises := [.uncoupledGapless, .conversionLocalSetup],
      conclusion := .conversionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConversionCalculation, premises := [],
      conclusion := .conversionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .realizeConversionBridge,
      premises := [.conversionSetup, .conversionCalculation],
      conclusion := .conversionBridge,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveFinitePlasmon,
      premises := [.conversionSetup, .conversionBridge],
      conclusion := .finitePlasmon, inference := .computation,
      justification := .paperDerivation },
    { id := .removeOriginalModeFromPhysicalSpectrum,
      premises := [.conversionSetup, .conversionCalculation],
      conclusion := .originalModeAbsent, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveNoMasslessPhysicalSpectrum,
      premises := [.conversionSetup, .conversionCalculation],
      conclusion := .noMasslessPhysicalSpectrum,
      inference := .obstruction,
      justification := .paperDerivation },
    { id := .retainUndressedPhysicalSpectrumContrast,
      premises := [.undressedZeroMassSupport, .noMasslessPhysicalSpectrum],
      conclusion := .undressedPhysicalContrast,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRepresentationNoninvariance, premises := [],
      conclusion := .representationNoninvariance,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateObservableGaugeInvariance, premises := [],
      conclusion := .observableGaugeInvariance,
      inference := .introduce, justification := .paperDerivation },
    { id := .distinguishRepresentationFromObservables,
      premises := [.representationNoninvariance,
        .observableGaugeInvariance],
      conclusion := .gaugeDistinction,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAnalogyLocalSetup, premises := [],
      conclusion := .analogyLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateAnalogySetup,
      premises := [.finitePole, .threeModeResponse, .analogyLocalSetup],
      conclusion := .analogySetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateAnalogyInterpretation, premises := [],
      conclusion := .analogyInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .inferMassiveVectorAnalogy,
      premises := [.analogySetup, .analogyInterpretation],
      conclusion := .vectorAnalogy, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainNonrelativisticQualification,
      premises := [.analogySetup],
      conclusion := .analogyQualification, inference := .logicalComposition,
      justification := .controlledApproximation },

    { id := .stateProgramScope, premises := [], conclusion := .scope,
      inference := .introduce, justification := .openObligation },
    { id := .retainNonAbelianScope, premises := [.scope],
      conclusion := .nonAbelianScope, inference := .obstruction,
      justification := .openObligation },
    { id := .retainBaryonScope, premises := [.scope],
      conclusion := .baryonScope, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateMatterSetup =>
      [journalPage 441 "state the uncoupled superconducting matter setup"
        .reconstructedStep,
       journalPage 441
        "retain both endpoints of the symmetry action in the superconducting matter phase"
        .reconstructedStep]
  | .supplyGoldstoneCalculation =>
      [journalPage 441 "invoke the zero-mass matter-mode result"
        .reconstructedStep]
  | .realizeUncoupledBridge =>
      [journalPage 441 "scope the Goldstone result to the matter spectrum"
        .reconstructedStep]
  | .deriveUncoupledGaplessMode =>
      [journalPage 441 "derive the uncoupled zero-mass mode"
        .reconstructedStep]
  | .stateResponseSetup =>
      [journalPage 439 "state field and current response equations"
        .reconstructedStep]
  | .supplyResponseCalculation =>
      [journalPage 440 "solve the self-consistent response"
        .reconstructedStep]
  | .retainPlasmaPoleFormula =>
      [journalPage 440
        "retain equations (4), (7), and (8) from the self-consistent response"
        .reconstructedStep]
  | .deriveFinitePole =>
      [journalPage 440 "derive the finite propagation pole"
        .reconstructedStep]
  | .deriveLowFrequencyExclusion =>
      [journalPage 439 "exclude transverse propagation below threshold"
        .reconstructedStep]
  | .deriveThreeModeResponse =>
      [journalPage 439 "identify one longitudinal and two transverse modes"
        .reconstructedStep]
  | .stateGaugeLocalSetup =>
      [journalPage 439
        "state local gauge-invariance and conservation premises"
        .reconstructedStep]
  | .stateGaugeSetup =>
      [journalPage 439 "add gauge invariance and conservation premises"
        .reconstructedStep]
  | .retainGaugeInvariance =>
      [journalPage 439 "retain observable gauge invariance"
        .reconstructedStep]
  | .retainChargeConservation =>
      [journalPage 439 "retain particle conservation" .reconstructedStep]
  | .deriveInvariantMassiveResponse =>
      [journalPage 439 "combine finite threshold with gauge invariance"
        .reconstructedStep]
  | .stateUndressedResponseSetup =>
      [journalPage 441 "state the bare zero-mass response pole in the uncoupled matter system"
        .reconstructedStep]
  | .supplyUndressedSpectrumCriterion =>
      [journalPage 441 "retain the pole-to-undressed-spectrum criterion"
        .reconstructedStep]
  | .deriveUndressedZeroMassSupport =>
      [journalPage 441 "place zero-mass support in the undressed matter spectrum"
        .reconstructedStep]
  | .stateConversionLocalSetup =>
      [journalPage 441
        "state local Coulomb, electromagnetic-mixing, and fermion-gap premises"
        .reconstructedStep]
  | .stateConversionSetup =>
      [ journalPage 441 "select the matter spectrum before interaction",
        journalPage 441 "couple the superconducting mode to electromagnetism in the physical spectrum"
          .reconstructedStep ]
  | .supplyConversionCalculation =>
      [journalPage 441 "supply Coulomb mode-conversion calculation"
        .reconstructedStep]
  | .realizeConversionBridge =>
      [journalPage 441 "realize the shared before-and-after spectrum-conversion calculation"
        .reconstructedStep]
  | .deriveFinitePlasmon =>
      [journalPage 441 "derive finite-mass plasmon" .reconstructedStep]
  | .removeOriginalModeFromPhysicalSpectrum =>
      [journalPage 441 "remove uncoupled zero mode from final spectrum"
        .reconstructedStep]
  | .deriveNoMasslessPhysicalSpectrum =>
      [journalPage 441 "combine fermion gap and converted boson"
        .reconstructedStep]
  | .retainUndressedPhysicalSpectrumContrast =>
      [journalPage 441
        "contrast the zero-mass undressed spectrum with the fully gapped physical spectrum"
        .reconstructedStep]
  | .stateRepresentationNoninvariance =>
      [journalPage 442 "state the paper's broken-gauge terminology"
        .reconstructedStep]
  | .stateObservableGaugeInvariance =>
      [journalPage 439 "state gauge invariance of observable response"
        .reconstructedStep]
  | .distinguishRepresentationFromObservables =>
      [journalPage 439 "separate representation from observable invariance"
        .reconstructedStep]
  | .stateAnalogyLocalSetup =>
      [journalPage 439
        "state nonrelativistic and unequal-dispersion qualifications"
        .reconstructedStep]
  | .stateAnalogySetup =>
      [journalPage 439 "state the long-wavelength mode comparison"
        .reconstructedStep]
  | .stateAnalogyInterpretation =>
      [journalPage 440 "state the massive-vector analogy"
        .reconstructedStep]
  | .inferMassiveVectorAnalogy =>
      [journalPage 440 "interpret three modes as vector components"
        .reconstructedStep]
  | .retainNonrelativisticQualification =>
      [journalPage 439 "retain dispersion and covariance limitations"
        .reconstructedStep]
  | .stateProgramScope =>
      [journalPage 442 "state unresolved particle-physics scope"
        .reconstructedStep]
  | .retainNonAbelianScope =>
      [journalPage 441 "record absent non-Abelian analysis"
        .reconstructedStep]
  | .retainBaryonScope =>
      [journalPage 442 "record unresolved baryon-conservation model"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def matterSetupRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .uncoupledMatterSetup
    kind := .brokenMatterPremise
    dependsOn := []
    steps := [.stateMatterSetup]
    outputs := [.matterSetup] }

def uncoupledGoldstoneRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .uncoupledGoldstone
    kind := .scopedGoldstoneApplication
    dependsOn := [.uncoupledMatterSetup]
    steps :=
      [.supplyGoldstoneCalculation, .realizeUncoupledBridge,
        .deriveUncoupledGaplessMode]
    outputs := [.uncoupledBridge, .uncoupledGapless] }

def plasmaResponseRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .plasmaResponse
    kind := .selfConsistentLinearResponse
    dependsOn := []
    steps :=
      [.stateResponseSetup, .supplyResponseCalculation,
        .retainPlasmaPoleFormula, .deriveFinitePole,
        .deriveLowFrequencyExclusion,
        .deriveThreeModeResponse]
    outputs :=
      [.responseSetup, .responseFormula, .finitePole, .lowFrequencyExclusion,
        .threeModeResponse] }

def gaugeInvariantMassRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gaugeInvariantMass
    kind := .gaugeInvariantMassiveResponse
    dependsOn := [.plasmaResponse]
    steps :=
      [.stateGaugeLocalSetup, .stateGaugeSetup, .retainGaugeInvariance,
        .retainChargeConservation, .deriveInvariantMassiveResponse]
    outputs :=
      [.gaugeInvariance, .chargeConservation, .invariantMassiveResponse] }

def undressedSpectrumCriterionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .undressedSpectrumCriterion
    kind := .bareResponseSpectrumCriterion
    dependsOn := []
    steps :=
      [.stateUndressedResponseSetup,
        .supplyUndressedSpectrumCriterion,
        .deriveUndressedZeroMassSupport]
    outputs := [.undressedZeroMassSupport] }

def superconductingConversionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .superconductingConversion
    kind := .coulombModeConversion
    dependsOn := [.uncoupledGoldstone, .undressedSpectrumCriterion]
    steps :=
      [.stateConversionLocalSetup, .stateConversionSetup,
        .supplyConversionCalculation,
        .realizeConversionBridge, .deriveFinitePlasmon,
        .removeOriginalModeFromPhysicalSpectrum,
        .deriveNoMasslessPhysicalSpectrum,
        .retainUndressedPhysicalSpectrumContrast]
    outputs :=
      [.conversionBridge, .finitePlasmon, .originalModeAbsent,
        .noMasslessPhysicalSpectrum, .undressedPhysicalContrast] }

def representationAndGaugeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .representationAndGauge
    kind := .gaugeRepresentationDistinction
    dependsOn := []
    steps :=
      [.stateRepresentationNoninvariance,
        .stateObservableGaugeInvariance,
        .distinguishRepresentationFromObservables]
    outputs := [.gaugeDistinction] }

def relativisticAnalogyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativisticAnalogy
    kind := .qualifiedRelativisticAnalogy
    dependsOn := [.plasmaResponse]
    steps :=
      [.stateAnalogyLocalSetup, .stateAnalogySetup,
        .stateAnalogyInterpretation,
        .inferMassiveVectorAnalogy,
        .retainNonrelativisticQualification]
    outputs := [.vectorAnalogy, .analogyQualification] }

def programScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .programScope
    kind := .unresolvedExtension
    dependsOn := []
    steps :=
      [.stateProgramScope, .retainNonAbelianScope, .retainBaryonScope]
    outputs := [.nonAbelianScope, .baryonScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [matterSetupRoute, uncoupledGoldstoneRoute, plasmaResponseRoute,
    gaugeInvariantMassRoute, undressedSpectrumCriterionRoute,
    superconductingConversionRoute,
    representationAndGaugeRoute, relativisticAnalogyRoute,
    programScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Anderson's 1963 plasmon, gauge-invariance, and mass argument"
    sources :=
      [originalPaper "complete original article, pp. 439-442"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .noMasslessPhysicalSpectrum }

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
    matterSetupRoute.dependsOn = [] ∧
      uncoupledGoldstoneRoute.dependsOn = [.uncoupledMatterSetup] ∧
      plasmaResponseRoute.dependsOn = [] ∧
      gaugeInvariantMassRoute.dependsOn = [.plasmaResponse] ∧
      undressedSpectrumCriterionRoute.dependsOn = [] ∧
      superconductingConversionRoute.dependsOn =
        [.uncoupledGoldstone, .undressedSpectrumCriterion] ∧
      representationAndGaugeRoute.dependsOn = [] ∧
      relativisticAnalogyRoute.dependsOn = [.plasmaResponse] ∧
      programScopeRoute.dependsOn = [] := by
  decide

-- These implication-shaped calculations, criteria, and interpretations are
-- applied by result steps; declaring them is not a consequence of the
-- antecedent setup they mention.
theorem calculation_criterion_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyGoldstoneCalculation =
        some ([], .goldstoneCalculation) ∧
      argument.stepRule? .supplyResponseCalculation =
        some ([], .responseCalculation) ∧
      argument.stepRule? .supplyUndressedSpectrumCriterion =
        some ([], .undressedCriterion) ∧
      argument.stepRule? .supplyConversionCalculation =
        some ([], .conversionCalculation) ∧
      argument.stepRule? .stateAnalogyInterpretation =
        some ([], .analogyInterpretation) := by
  decide

theorem root_and_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateMatterSetup =
        some ([], .matterSetup) ∧
      argument.stepRule? .stateResponseSetup =
        some ([], .responseSetup) ∧
      argument.stepRule? .stateUndressedResponseSetup =
        some ([], .undressedResponseSetup) ∧
      argument.stepRule? .stateGaugeLocalSetup =
        some ([], .gaugeLocalSetup) ∧
      argument.stepRule? .stateConversionLocalSetup =
        some ([], .conversionLocalSetup) ∧
      argument.stepRule? .stateRepresentationNoninvariance =
        some ([], .representationNoninvariance) ∧
      argument.stepRule? .stateObservableGaugeInvariance =
        some ([], .observableGaugeInvariance) ∧
      argument.stepRule? .stateAnalogyLocalSetup =
        some ([], .analogyLocalSetup) ∧
      argument.stepRule? .stateProgramScope =
        some ([], .scope) := by
  decide

theorem dependent_setup_steps_name_certified_outputs :
    argument.stepRule? .stateGaugeSetup =
        some ([.responseSetup, .gaugeLocalSetup], .gaugeSetup) ∧
      argument.stepRule? .stateConversionSetup =
        some ([.uncoupledGapless, .conversionLocalSetup],
          .conversionSetup) ∧
      argument.stepRule? .stateAnalogySetup =
        some ([.finitePole, .threeModeResponse, .analogyLocalSetup],
          .analogySetup) := by
  decide

theorem result_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .realizeUncoupledBridge =
        some ([.matterSetup, .goldstoneCalculation], .uncoupledBridge) ∧
      argument.stepRule? .deriveUncoupledGaplessMode =
        some ([.matterSetup, .goldstoneCalculation], .uncoupledGapless) ∧
      argument.stepRule? .retainPlasmaPoleFormula =
        some ([.responseSetup, .responseCalculation], .responseFormula) ∧
      argument.stepRule? .deriveFinitePole =
        some ([.responseSetup, .responseCalculation], .finitePole) ∧
      argument.stepRule? .deriveLowFrequencyExclusion =
        some ([.responseSetup, .responseCalculation],
          .lowFrequencyExclusion) ∧
      argument.stepRule? .deriveThreeModeResponse =
        some ([.responseSetup, .responseCalculation], .threeModeResponse) ∧
      argument.stepRule? .deriveUndressedZeroMassSupport =
        some ([.undressedResponseSetup, .undressedCriterion],
          .undressedZeroMassSupport) ∧
      argument.stepRule? .realizeConversionBridge =
        some ([.conversionSetup, .conversionCalculation],
          .conversionBridge) ∧
      argument.stepRule? .deriveFinitePlasmon =
        some ([.conversionSetup, .conversionBridge], .finitePlasmon) ∧
      argument.stepRule? .removeOriginalModeFromPhysicalSpectrum =
        some ([.conversionSetup, .conversionCalculation],
          .originalModeAbsent) ∧
      argument.stepRule? .deriveNoMasslessPhysicalSpectrum =
        some ([.conversionSetup, .conversionCalculation],
          .noMasslessPhysicalSpectrum) ∧
      argument.stepRule? .inferMassiveVectorAnalogy =
        some ([.analogySetup, .analogyInterpretation], .vectorAnalogy) := by
  native_decide

theorem plasma_response_route_exposes_equations_four_seven_and_eight :
    argument.stepRule? .retainPlasmaPoleFormula =
        some ([.responseSetup, .responseCalculation], .responseFormula) ∧
      plasmaResponseRoute.outputs.contains .responseFormula = true := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .gaugeSetup .stateResponseSetup ∧
      argument.ClaimReliesOnStep
        .gaugeSetup .stateGaugeLocalSetup ∧
      argument.ClaimReliesOnStep
        .invariantMassiveResponse .retainPlasmaPoleFormula ∧
      argument.ClaimReliesOnStep
        .invariantMassiveResponse .deriveFinitePole ∧
      argument.ClaimReliesOnStep
        .invariantMassiveResponse .deriveLowFrequencyExclusion ∧
      argument.ClaimReliesOnStep
        .conversionSetup .deriveUncoupledGaplessMode ∧
      argument.ClaimReliesOnStep
        .conversionSetup .stateConversionLocalSetup ∧
      argument.ClaimReliesOnStep
        .finitePlasmon .deriveUncoupledGaplessMode ∧
      argument.ClaimReliesOnStep
        .undressedPhysicalContrast .deriveUndressedZeroMassSupport ∧
      argument.ClaimReliesOnStep
        .undressedPhysicalContrast .deriveNoMasslessPhysicalSpectrum ∧
      argument.ClaimReliesOnStep
        .analogySetup .deriveFinitePole ∧
      argument.ClaimReliesOnStep
        .analogySetup .deriveThreeModeResponse ∧
      argument.ClaimReliesOnStep
        .analogySetup .stateAnalogyLocalSetup ∧
      argument.ClaimReliesOnStep
        .vectorAnalogy .deriveFinitePole ∧
      argument.ClaimReliesOnStep
        .vectorAnalogy .deriveThreeModeResponse := by
  native_decide

theorem uncoupled_mode_retains_imported_goldstone_result :
    argument.ClaimReliesOnJustification
      .uncoupledGapless .importedResult := by
  decide

theorem massive_vector_analogy_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .vectorAnalogy .interpretiveInference := by
  decide

theorem particle_physics_scope_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .baryonScope .openObligation := by
  decide

end PhysicsLogic.Papers.Anderson1963
