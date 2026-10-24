import PhysicsLogic.Logic.Route

/-!
# Polchinski 1995 Source Map

Auxiliary provenance and paper order for
`PhysicsLogic.Papers.Polchinski1995`. The graph records no physical premise or
conclusion by itself.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Polchinski1995

open PhysicsLogic.Logic

inductive Atom where
  | constructionSetup
  | dbraneConstructionCalculation
  | admissibleDbraneConstruction
  | dynamicalBPSCalculation
  | dynamicalBPSBrane
  | boundaryStateSetup
  | boundaryStateCalculation
  | boundaryRRSource
  | annulusSetup
  | openAnnulusCalculation
  | closedAnnulusCalculation
  | openClosedCylinderFactorization
  | annulusRRNormalization
  | diracPairSetup
  | diracPairingCalculation
  | diracFluxSourceFormula
  | minimalQuantumCalculation
  | minimalDiracPairing
  | normalizationConflict
  | normalizationExpectation
  | normalizationAssessment
  | intrinsicInterpretation
  | qualifiedIntrinsicConclusion
  | rrSpectrumSetup
  | rrSpectrumCalculation
  | completenessInterpretation
  | completeRRSpectrum
  | orientifoldSetup
  | compactCancellationCalculation
  | d9TenFormCoupling
  | crosscapTenFormSource
  | tenFormZeroSourceEquation
  | d9TadpoleCalculation
  | orientifoldResult
  | d9TadpoleSourceFormula
  | topFormSetup
  | topFormCalculation
  | topFormScope
  | topFormResult
  | iiaTopFormSourceFormula
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | constructionSetup
  | constructionCalculation
  | constructionResult
  | dynamicalCalculation
  | dynamicalResult
  | boundarySetup
  | boundaryCalculation
  | boundaryResult
  | annulusSetup
  | openAnnulusCalculation
  | closedAnnulusCalculation
  | annulusFactorization
  | annulusResult
  | diracSetup
  | pairingCalculation
  | diracFluxSourceFormula
  | minimalCalculation
  | diracResult
  | normalizationConflict
  | normalizationExpectation
  | normalizationAssessment
  | intrinsicInterpretation
  | intrinsicResult
  | spectrumSetup
  | spectrumCalculation
  | completenessInterpretation
  | spectrumResult
  | orientifoldSetup
  | compactCancellation
  | d9Coupling
  | crosscapSource
  | tenFormEquation
  | d9Calculation
  | orientifoldResult
  | d9TadpoleFormula
  | topFormSetup
  | topFormCalculation
  | topFormScope
  | topFormResult
  | iiaTopFormFormula
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateConstructionSetup
  | supplyConstructionCalculation
  | deriveConstructionResult
  | supplyDynamicalCalculation
  | deriveDynamicalResult
  | stateBoundarySetup
  | supplyBoundaryCalculation
  | deriveBoundaryResult
  | stateAnnulusSetup
  | supplyOpenAnnulusCalculation
  | supplyClosedAnnulusCalculation
  | stateAnnulusFactorization
  | deriveAnnulusResult
  | stateDiracSetup
  | supplyPairingCalculation
  | retainDiracFluxSourceFormula
  | supplyMinimalCalculation
  | deriveDiracResult
  | recordNormalizationConflict
  | recordNormalizationExpectation
  | assembleNormalizationAssessment
  | interpretIntrinsicSource
  | stateQualifiedIntrinsicResult
  | stateSpectrumSetup
  | supplySpectrumCalculation
  | interpretCompleteness
  | deriveSpectrumResult
  | stateOrientifoldSetup
  | supplyCompactCancellation
  | stateD9Coupling
  | stateCrosscapSource
  | stateTenFormEquation
  | supplyD9Calculation
  | deriveOrientifoldResult
  | retainD9TadpoleSourceFormula
  | stateTopFormSetup
  | supplyTopFormCalculation
  | recordTopFormScope
  | deriveTopFormResult
  | retainIIATopFormSourceFormula
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | dbraneConstruction
  | dynamicalBPSConstruction
  | boundaryRRSource
  | annulusNormalization
  | minimalDiracPairing
  | qualifiedIntrinsicIdentification
  | completeRRSpectrum
  | orientifoldConsistency
  | topFormCosmology
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | mixedBoundaryConditionConstruction
  | dynamicalBPSIdentification
  | boundaryStateSourceIdentification
  | openClosedAnnulusFactorization
  | electricMagneticDiracPairing
  | qualifiedNonperturbativeInterpretation
  | rrFormSourceCompleteness
  | compactChargeCancellation
  | nondynamicalTopFormAssessment
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. Polchinski, Dirichlet-Branes and Ramond-Ramond Charges, arXiv:hep-th/9510017v3 and Phys. Rev. Lett. 75 (1995), 4724-4727"
    locator := locator ++ ": " ++ description
    relation := relation }

def texLines
    (lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("author TeX lines " ++ lines) description relation

def equation
    (label lines description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("equation " ++ label ++ ", author TeX lines " ++ lines)
      description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .constructionSetup .constructionSetup .setupPremise
      [equation "(4)" "119-133"
        "mixed Neumann-Dirichlet boundary conditions define a parity-allowed Dp hyperplane"],
    paperClaim .constructionCalculation .dbraneConstructionCalculation
      .intermediate
      [texLines "119-133"
        "endpoint confinement, bulk propagation, parity, and T-dual consistency identify an admissible Dp construction"
        .reconstructedStep],
    paperClaim .constructionResult .admissibleDbraneConstruction
      .intermediate
      [texLines "119-133"
        "the mixed boundary conditions define an admissible D-brane before the BPS and Ramond calculations"],
    paperClaim .dynamicalCalculation .dynamicalBPSCalculation .intermediate
      [texLines "135-152"
        "from the established D-brane construction, massless transverse modes, disk tension scaling, and reflected supercharges establish dynamical half-BPS behavior"
        .reconstructedStep],
    paperClaim .dynamicalResult .dynamicalBPSBrane .mainConclusion
      [texLines "135-152"
        "the Dirichlet hyperplane is a dynamical BPS brane"],

    paperClaim .boundarySetup .boundaryStateSetup .setupPremise
      [texLines "154-179"
        "apply Ramond boundary-state gluing to the mixed boundary condition"],
    paperClaim .boundaryCalculation .boundaryStateCalculation .intermediate
      [equation "(5)-(7)" "156-187"
        "calculate the Ramond ground-state component using imported boundary-state formalism"
        .reconstructedStep],
    paperClaim .boundaryResult .boundaryRRSource .mainConclusion
      [texLines "186-191"
        "identify coupling to the rank p+1 RR potential with the IIA/IIB parity condition"],

    paperClaim .annulusSetup .annulusSetup .setupPremise
      [texLines "193-214"
        "select two parallel separated Dp-branes and the stretched open-string spectrum"],
    paperClaim .openAnnulusCalculation .openAnnulusCalculation .intermediate
      [equation "(8)-(9)" "202-228"
        "evaluate the open-string one-loop vacuum amplitude and sector sum"
        .reconstructedStep],
    paperClaim .closedAnnulusCalculation .closedAnnulusCalculation
      .intermediate
      [equation "(10)-(13)" "230-272"
        "given cylinder factorization, calculate the closed channel, separate NSNS and RR exchange, and match the RR normalization"
        .reconstructedStep],
    paperClaim .annulusFactorization .openClosedCylinderFactorization
      .intermediate
      [equation "(10)-(13)" "230-272"
        "retain the open-closed cylinder factorization used to read the closed-string exchange"
        .reconstructedStep],
    paperClaim .annulusResult .annulusRRNormalization .mainConclusion
      [equation "(10)-(13)" "230-272"
        "the BPS no-force cancellation contains a nonzero RR exchange with the stated source normalization"],

    paperClaim .diracSetup .diracPairSetup .setupPremise
      [texLines "274-290"
        "pair p and 6-p branes through Hodge-dual field strengths and an invisible Dirac string"],
    paperClaim .pairingCalculation .diracPairingCalculation .intermediate
      [equation "(14)-(15)" "279-295"
        "derive the generalized electric-magnetic Dirac quantization condition"
        .reconstructedStep],
    paperClaim .diracFluxSourceFormula .diracFluxSourceFormula
      .intermediate
      [equation "(14)-(15)" "279-295"
        "retain the linking-sphere flux, small-sphere potential holonomy, Dirac-string invisibility equation, and derived electric-magnetic pairing before selecting the minimum quantum"
        .directStatement],
    paperClaim .minimalCalculation .minimalQuantumCalculation .intermediate
      [texLines "296-306"
        "substitute the annulus charge normalizations and obtain the minimum quantum"
        .reconstructedStep],
    paperClaim .diracResult .minimalDiracPairing .mainConclusion
      [texLines "296-306"
        "D-brane electric and magnetic charges saturate one Dirac unit"],

    paperClaim .normalizationConflict .normalizationConflict .intermediate
      [texLines "308-329"
        "individual duality normalization agrees with one convention, conflicts with another, and is not reconciled"],
    paperClaim .normalizationExpectation .normalizationExpectation
      .evidence
      [texLines "328-329"
        "the author strongly expects the duality-required individual charge"],
    paperClaim .normalizationAssessment .normalizationAssessment
      .intermediate
      [texLines "308-329"
        "retain both the unresolved conflict and the author expectation"],
    paperClaim .intrinsicInterpretation .intrinsicInterpretation
      .intermediate
      [texLines "301-342"
        "combine BPS, source, minimal-pairing, and duality evidence for an intrinsic nonperturbative interpretation"],
    paperClaim .intrinsicResult .qualifiedIntrinsicConclusion
      .mainConclusion
      [texLines "301-342"
        "state strong evidence and the conjecture that D-branes are intrinsic RR sources and alternate black-brane representations"],

    paperClaim .spectrumSetup .rrSpectrumSetup .setupPremise
      [texLines "375-385"
        "select the IIA and IIB RR form spectra"],
    paperClaim .spectrumCalculation .rrSpectrumCalculation .intermediate
      [texLines "379-390"
        "match potential rank and Dp dimension across the electric and magnetic spectra"
        .reconstructedStep],
    paperClaim .completenessInterpretation .completenessInterpretation
      .intermediate
      [texLines "375-390"
        "interpret the dimension-form dictionary as source completeness"],
    paperClaim .spectrumResult .completeRRSpectrum .mainConclusion
      [texLines "375-390"
        "D-branes comprise the complete displayed set of electric and magnetic RR sources"],

    paperClaim .orientifoldSetup .orientifoldSetup .setupPremise
      [equation "(17)-(18)" "344-371"
        "compact orientifold fixed points carry RR charge that cannot remain uncanceled"],
    paperClaim .compactCancellation .compactCancellationCalculation
      .intermediate
      [texLines "361-373"
        "screen the compact orientifold charge with sixteen D-branes and take the small-radius limit"
        .reconstructedStep],
    paperClaim .d9Coupling .d9TenFormCoupling .setupPremise
      [texLines "387-402"
        "state that D9-branes couple to the ten-form source"],
    paperClaim .crosscapSource .crosscapTenFormSource .setupPremise
      [texLines "400-414"
        "retain the orientifold crosscap source of minus thirty-two units"],
    paperClaim .tenFormEquation .tenFormZeroSourceEquation .setupPremise
      [texLines "398-414"
        "impose the ten-form equation requiring zero net source"],
    paperClaim .d9Calculation .d9TadpoleCalculation .intermediate
      [equation "(19)-(20)" "387-414"
        "retain the D9 and crosscap ten-form source coefficients, impose the zero-source field equation, and derive the D9 count"
        .reconstructedStep],
    paperClaim .orientifoldResult .orientifoldResult .mainConclusion
      [texLines "361-373, 387-414"
        "obtain the type-I limit and the SO(32) D9 tadpole requirement while retaining the selected source formula"],
    paperClaim .d9TadpoleFormula .d9TadpoleSourceFormula .intermediate
      [equation "(19)-(20)" "387-414"
        "retain the selected D9 and crosscap source-coefficient formula package as a route output"
        .directStatement],

    paperClaim .topFormSetup .topFormSetup .setupPremise
      [texLines "387-418"
        "retain the nonpropagating IIA nine-form potential and its ten-form field equation"],
    paperClaim .topFormCalculation .topFormCalculation .intermediate
      [texLines "416-430"
        "retain the ten-form kinetic action, field equation, and squared-field contribution while deriving constant dual field strength, absence of nonzero-momentum modes, and positivity"
        .reconstructedStep],
    paperClaim .topFormScope .topFormScope .intermediate
      [texLines "427-456"
        "leave the magnitude, possible quantization, and four-dimensional implications unresolved"],
    paperClaim .topFormResult .topFormResult .mainConclusion
      [texLines "416-456"
        "state the constant positive but undetermined top-form contribution while retaining the selected formula and open scope"],
    paperClaim .iiaTopFormFormula .iiaTopFormSourceFormula .intermediate
      [texLines "416-430"
        "retain the selected ten-form kinetic, field-equation, and squared-field formula package as a route output"
        .directStatement],

    paperClaim .completeResult .completeScopedResult .mainConclusion
      [texLines "119-456"
        "assemble the construction, source, quantization, interpretation, completeness, orientifold, and top-form routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateConstructionSetup, premises := [],
      conclusion := .constructionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyConstructionCalculation, premises := [],
      conclusion := .constructionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConstructionResult,
      premises := [.constructionSetup, .constructionCalculation],
      conclusion := .constructionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyDynamicalCalculation, premises := [],
      conclusion := .dynamicalCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveDynamicalResult,
      premises := [.constructionResult, .dynamicalCalculation],
      conclusion := .dynamicalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateBoundarySetup, premises := [],
      conclusion := .boundarySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBoundaryCalculation, premises := [],
      conclusion := .boundaryCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveBoundaryResult,
      premises := [.constructionResult, .boundarySetup, .boundaryCalculation],
      conclusion := .boundaryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAnnulusSetup, premises := [],
      conclusion := .annulusSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyOpenAnnulusCalculation, premises := [],
      conclusion := .openAnnulusCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyClosedAnnulusCalculation, premises := [],
      conclusion := .closedAnnulusCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateAnnulusFactorization, premises := [],
      conclusion := .annulusFactorization, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveAnnulusResult,
      premises := [.boundaryResult, .annulusSetup, .openAnnulusCalculation,
        .annulusFactorization, .closedAnnulusCalculation],
      conclusion := .annulusResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDiracSetup, premises := [],
      conclusion := .diracSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPairingCalculation, premises := [],
      conclusion := .pairingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainDiracFluxSourceFormula,
      premises := [.pairingCalculation],
      conclusion := .diracFluxSourceFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyMinimalCalculation, premises := [],
      conclusion := .minimalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveDiracResult,
      premises := [.annulusResult, .diracSetup, .pairingCalculation,
        .minimalCalculation],
      conclusion := .diracResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .recordNormalizationConflict, premises := [],
      conclusion := .normalizationConflict, inference := .obstruction,
      justification := .openObligation },
    { id := .recordNormalizationExpectation, premises := [],
      conclusion := .normalizationExpectation,
      inference := .evidentialSupport,
      justification := .authorExpectation },
    { id := .assembleNormalizationAssessment,
      premises := [.normalizationConflict, .normalizationExpectation],
      conclusion := .normalizationAssessment,
      inference := .logicalComposition,
      justification := .logicalRule },
    { id := .interpretIntrinsicSource,
      premises := [],
      conclusion := .intrinsicInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateQualifiedIntrinsicResult,
      premises := [.dynamicalResult, .boundaryResult, .diracResult,
        .normalizationAssessment, .intrinsicInterpretation],
      conclusion := .intrinsicResult,
      inference := .logicalComposition,
      justification := .conjecture },

    { id := .stateSpectrumSetup, premises := [],
      conclusion := .spectrumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySpectrumCalculation, premises := [],
      conclusion := .spectrumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .interpretCompleteness, premises := [],
      conclusion := .completenessInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSpectrumResult,
      premises := [.spectrumSetup, .spectrumCalculation,
        .completenessInterpretation],
      conclusion := .spectrumResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOrientifoldSetup, premises := [],
      conclusion := .orientifoldSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCompactCancellation, premises := [],
      conclusion := .compactCancellation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateD9Coupling, premises := [],
      conclusion := .d9Coupling, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCrosscapSource, premises := [],
      conclusion := .crosscapSource, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateTenFormEquation, premises := [],
      conclusion := .tenFormEquation, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyD9Calculation, premises := [],
      conclusion := .d9Calculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOrientifoldResult,
      premises := [.orientifoldSetup, .compactCancellation, .d9Coupling,
        .crosscapSource, .tenFormEquation, .d9Calculation],
      conclusion := .orientifoldResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainD9TadpoleSourceFormula,
      premises := [.orientifoldResult],
      conclusion := .d9TadpoleFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTopFormSetup, premises := [],
      conclusion := .topFormSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTopFormCalculation, premises := [],
      conclusion := .topFormCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .recordTopFormScope, premises := [],
      conclusion := .topFormScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveTopFormResult,
      premises := [.topFormSetup, .topFormCalculation, .topFormScope],
      conclusion := .topFormResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainIIATopFormSourceFormula,
      premises := [.topFormResult],
      conclusion := .iiaTopFormFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .assembleCompleteResult,
      premises := [.dynamicalResult, .boundaryResult, .annulusResult,
        .diracResult, .intrinsicResult, .spectrumResult,
        .orientifoldResult, .topFormResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId → List SourceRef
  | .stateConstructionSetup =>
      [equation "(4)" "119-133" "state mixed boundary conditions"]
  | .supplyConstructionCalculation =>
      [texLines "119-133"
        "supply endpoint, bulk, parity, and T-dual consistency"
        .reconstructedStep]
  | .deriveConstructionResult =>
      [texLines "119-133" "identify the admissible D-brane construction"]
  | .supplyDynamicalCalculation =>
      [texLines "135-152" "supply the transverse-mode, tension, and supercharge calculation"
        .reconstructedStep]
  | .deriveDynamicalResult =>
      [texLines "135-152" "identify a dynamical BPS brane"]
  | .stateBoundarySetup =>
      [texLines "154-179" "state the mixed Ramond gluing problem"]
  | .supplyBoundaryCalculation =>
      [equation "(5)-(7)" "156-187" "supply the boundary-state calculation"
        .reconstructedStep]
  | .deriveBoundaryResult =>
      [texLines "186-191" "derive the RR potential coupling"]
  | .stateAnnulusSetup =>
      [texLines "193-214" "state the parallel-brane cylinder setup"]
  | .supplyOpenAnnulusCalculation =>
      [equation "(8)-(9)" "202-228" "evaluate the open channel"
        .reconstructedStep]
  | .supplyClosedAnnulusCalculation =>
      [equation "(10)-(13)" "230-272" "given factorization, match the closed channel"
        .reconstructedStep]
  | .stateAnnulusFactorization =>
      [equation "(10)-(13)" "230-272"
        "retain the open-closed cylinder factorization"
        .reconstructedStep]
  | .deriveAnnulusResult =>
      [equation "(10)-(13)" "230-272" "derive no-force cancellation and RR normalization"]
  | .stateDiracSetup =>
      [texLines "274-290" "state the Hodge-dual electric-magnetic pair"]
  | .supplyPairingCalculation =>
      [equation "(14)-(15)" "279-295" "derive generalized Dirac quantization"
        .reconstructedStep]
  | .retainDiracFluxSourceFormula =>
      [equation "(14)-(15)" "279-295"
        "retain the flux, holonomy, invisibility, and pairing formulas"
        .directStatement]
  | .supplyMinimalCalculation =>
      [texLines "296-306" "evaluate the quantum as n=1"
        .reconstructedStep]
  | .deriveDiracResult =>
      [texLines "296-306" "state minimum Dirac saturation"]
  | .recordNormalizationConflict =>
      [texLines "308-329" "record the unreconciled convention conflict"]
  | .recordNormalizationExpectation =>
      [texLines "328-329" "record the author's strong expectation"]
  | .assembleNormalizationAssessment =>
      [texLines "308-329" "retain conflict and expectation separately"
        .reconstructedStep]
  | .interpretIntrinsicSource =>
      [texLines "301-342" "combine the independent evidence"
        .reconstructedStep]
  | .stateQualifiedIntrinsicResult =>
      [texLines "331-342" "state the intrinsic-source conjecture"]
  | .stateSpectrumSetup =>
      [texLines "375-385" "state the IIA and IIB form spectra"]
  | .supplySpectrumCalculation =>
      [texLines "379-390" "match form rank to D-brane dimension"
        .reconstructedStep]
  | .interpretCompleteness =>
      [texLines "375-390" "interpret the matched lists as complete sources"]
  | .deriveSpectrumResult =>
      [texLines "375-390" "state source completeness"]
  | .stateOrientifoldSetup =>
      [equation "(17)-(18)" "344-371" "state compact orientifold charge"]
  | .supplyCompactCancellation =>
      [texLines "361-373" "screen with sixteen branes and take the type-I limit"
        .reconstructedStep]
  | .stateD9Coupling =>
      [texLines "387-402" "state the D9-brane ten-form coupling"]
  | .stateCrosscapSource =>
      [texLines "400-414" "state the minus-thirty-two crosscap source"]
  | .stateTenFormEquation =>
      [texLines "398-414" "state the zero-net-source ten-form equation"]
  | .supplyD9Calculation =>
      [equation "(19)-(20)" "387-414" "cancel the D9/crosscap ten-form source"
        .reconstructedStep]
  | .deriveOrientifoldResult =>
      [texLines "361-373, 387-414" "derive type-I and SO(32) requirements"]
  | .retainD9TadpoleSourceFormula =>
      [equation "(19)-(20)" "387-414"
        "project the selected D9 and crosscap source-coefficient formulas from the checked orientifold result"
        .directStatement]
  | .stateTopFormSetup =>
      [texLines "387-418" "state the IIA nine-form and field equation"]
  | .supplyTopFormCalculation =>
      [texLines "416-430" "derive the constant positive contribution"
        .reconstructedStep]
  | .recordTopFormScope =>
      [texLines "427-456" "record unresolved magnitude and quantization"]
  | .deriveTopFormResult =>
      [texLines "416-456" "state the scoped top-form result"]
  | .retainIIATopFormSourceFormula =>
      [texLines "416-430"
        "project the selected ten-form kinetic, field-equation, and squared-field formulas from the checked top-form result"
        .directStatement]
  | .assembleCompleteResult =>
      [texLines "119-456" "assemble all independent routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def dbraneConstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dbraneConstruction,
    kind := .mixedBoundaryConditionConstruction,
    dependsOn := [],
    steps := [.stateConstructionSetup, .supplyConstructionCalculation,
      .deriveConstructionResult],
    outputs := [.constructionResult] }

def constructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dynamicalBPSConstruction,
    kind := .dynamicalBPSIdentification,
    dependsOn := [.dbraneConstruction],
    steps := [.supplyDynamicalCalculation, .deriveDynamicalResult],
    outputs := [.dynamicalResult] }

def boundaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryRRSource,
    kind := .boundaryStateSourceIdentification,
    dependsOn := [.dbraneConstruction],
    steps := [.stateBoundarySetup, .supplyBoundaryCalculation,
      .deriveBoundaryResult],
    outputs := [.boundaryResult] }

def annulusRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .annulusNormalization,
    kind := .openClosedAnnulusFactorization,
    dependsOn := [.boundaryRRSource],
    steps := [.stateAnnulusSetup, .supplyOpenAnnulusCalculation,
      .supplyClosedAnnulusCalculation, .stateAnnulusFactorization,
      .deriveAnnulusResult],
    outputs := [.annulusResult] }

def diracRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .minimalDiracPairing,
    kind := .electricMagneticDiracPairing,
    dependsOn := [.annulusNormalization],
    steps := [.stateDiracSetup, .supplyPairingCalculation,
      .retainDiracFluxSourceFormula, .supplyMinimalCalculation,
      .deriveDiracResult],
    outputs := [.diracFluxSourceFormula, .diracResult] }

def intrinsicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedIntrinsicIdentification,
    kind := .qualifiedNonperturbativeInterpretation,
    dependsOn := [.dynamicalBPSConstruction, .boundaryRRSource,
      .minimalDiracPairing],
    steps := [.recordNormalizationConflict,
      .recordNormalizationExpectation, .assembleNormalizationAssessment,
      .interpretIntrinsicSource, .stateQualifiedIntrinsicResult],
    outputs := [.intrinsicResult] }

def spectrumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeRRSpectrum,
    kind := .rrFormSourceCompleteness,
    dependsOn := [],
    steps := [.stateSpectrumSetup, .supplySpectrumCalculation,
      .interpretCompleteness, .deriveSpectrumResult],
    outputs := [.spectrumResult] }

def orientifoldRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .orientifoldConsistency,
    kind := .compactChargeCancellation,
    dependsOn := [],
    steps := [.stateOrientifoldSetup, .supplyCompactCancellation,
      .stateD9Coupling, .stateCrosscapSource, .stateTenFormEquation,
      .supplyD9Calculation, .deriveOrientifoldResult,
      .retainD9TadpoleSourceFormula],
    outputs := [.d9TadpoleFormula, .orientifoldResult] }

def topFormRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .topFormCosmology,
    kind := .nondynamicalTopFormAssessment,
    dependsOn := [],
    steps := [.stateTopFormSetup, .supplyTopFormCalculation,
      .recordTopFormScope, .deriveTopFormResult,
      .retainIIATopFormSourceFormula],
    outputs := [.iiaTopFormFormula, .topFormResult] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult,
    kind := .completePaperAssessment,
    dependsOn := [.dynamicalBPSConstruction, .boundaryRRSource,
      .annulusNormalization, .minimalDiracPairing,
      .qualifiedIntrinsicIdentification, .completeRRSpectrum,
      .orientifoldConsistency, .topFormCosmology],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dbraneConstructionRoute, constructionRoute, boundaryRoute,
    annulusRoute, diracRoute,
    intrinsicRoute, spectrumRoute, orientifoldRoute, topFormRoute,
    completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Polchinski D-branes and Ramond-Ramond charges (1995)"
    sources :=
      [originalPaper "complete author version v3"
        "first available substantive arXiv version and PRL paper"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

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
    dbraneConstructionRoute.dependsOn = [] ∧
      constructionRoute.dependsOn = [.dbraneConstruction] ∧
      boundaryRoute.dependsOn = [.dbraneConstruction] ∧
      annulusRoute.dependsOn = [.boundaryRRSource] ∧
      diracRoute.dependsOn = [.annulusNormalization] ∧
      intrinsicRoute.dependsOn =
        [.dynamicalBPSConstruction, .boundaryRRSource,
          .minimalDiracPairing] ∧
      spectrumRoute.dependsOn = [] ∧
      orientifoldRoute.dependsOn = [] ∧
      topFormRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.dynamicalBPSConstruction, .boundaryRRSource,
          .annulusNormalization, .minimalDiracPairing,
          .qualifiedIntrinsicIdentification, .completeRRSpectrum,
          .orientifoldConsistency, .topFormCosmology] := by
  native_decide

private theorem local_setups_are_independent_hypotheses :
    argument.stepRule? .stateConstructionSetup =
        some ([], .constructionSetup) ∧
      argument.stepRule? .stateBoundarySetup =
        some ([], .boundarySetup) ∧
      argument.stepRule? .stateAnnulusSetup =
        some ([], .annulusSetup) ∧
      argument.stepRule? .stateDiracSetup =
        some ([], .diracSetup) ∧
      argument.stepRule? .stateSpectrumSetup =
        some ([], .spectrumSetup) ∧
      argument.stepRule? .stateOrientifoldSetup =
        some ([], .orientifoldSetup) ∧
      argument.stepRule? .stateTopFormSetup =
        some ([], .topFormSetup) := by
  native_decide

private theorem paper_specific_raw_inputs_are_independent_hypotheses :
    argument.stepRule? .stateAnnulusFactorization =
        some ([], .annulusFactorization) ∧
      argument.stepRule? .recordNormalizationConflict =
        some ([], .normalizationConflict) ∧
      argument.stepRule? .recordNormalizationExpectation =
        some ([], .normalizationExpectation) ∧
      argument.stepRule? .stateD9Coupling =
        some ([], .d9Coupling) ∧
      argument.stepRule? .stateCrosscapSource =
        some ([], .crosscapSource) ∧
      argument.stepRule? .stateTenFormEquation =
        some ([], .tenFormEquation) ∧
      argument.stepRule? .recordTopFormScope =
        some ([], .topFormScope) := by
  native_decide

theorem local_setups_and_raw_inputs_are_independent_hypotheses :
    argument.stepRule? .stateConstructionSetup =
        some ([], .constructionSetup) ∧
      argument.stepRule? .stateBoundarySetup =
        some ([], .boundarySetup) ∧
      argument.stepRule? .stateAnnulusSetup =
        some ([], .annulusSetup) ∧
      argument.stepRule? .stateAnnulusFactorization =
        some ([], .annulusFactorization) ∧
      argument.stepRule? .stateDiracSetup =
        some ([], .diracSetup) ∧
      argument.stepRule? .recordNormalizationConflict =
        some ([], .normalizationConflict) ∧
      argument.stepRule? .recordNormalizationExpectation =
        some ([], .normalizationExpectation) ∧
      argument.stepRule? .stateSpectrumSetup =
        some ([], .spectrumSetup) ∧
      argument.stepRule? .stateOrientifoldSetup =
        some ([], .orientifoldSetup) ∧
      argument.stepRule? .stateD9Coupling =
        some ([], .d9Coupling) ∧
      argument.stepRule? .stateCrosscapSource =
        some ([], .crosscapSource) ∧
      argument.stepRule? .stateTenFormEquation =
        some ([], .tenFormEquation) ∧
      argument.stepRule? .stateTopFormSetup =
        some ([], .topFormSetup) ∧
      argument.stepRule? .recordTopFormScope =
        some ([], .topFormScope) := by
  exact ⟨local_setups_are_independent_hypotheses.1,
    local_setups_are_independent_hypotheses.2.1,
    local_setups_are_independent_hypotheses.2.2.1,
    paper_specific_raw_inputs_are_independent_hypotheses.1,
    local_setups_are_independent_hypotheses.2.2.2.1,
    paper_specific_raw_inputs_are_independent_hypotheses.2.1,
    paper_specific_raw_inputs_are_independent_hypotheses.2.2.1,
    local_setups_are_independent_hypotheses.2.2.2.2.1,
    local_setups_are_independent_hypotheses.2.2.2.2.2.1,
    paper_specific_raw_inputs_are_independent_hypotheses.2.2.2.1,
    paper_specific_raw_inputs_are_independent_hypotheses.2.2.2.2.1,
    paper_specific_raw_inputs_are_independent_hypotheses.2.2.2.2.2.1,
    local_setups_are_independent_hypotheses.2.2.2.2.2.2,
    paper_specific_raw_inputs_are_independent_hypotheses.2.2.2.2.2.2⟩

private theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyConstructionCalculation =
        some ([], .constructionCalculation) ∧
      argument.stepRule? .supplyDynamicalCalculation =
        some ([], .dynamicalCalculation) ∧
      argument.stepRule? .supplyBoundaryCalculation =
        some ([], .boundaryCalculation) ∧
      argument.stepRule? .supplyOpenAnnulusCalculation =
        some ([], .openAnnulusCalculation) ∧
      argument.stepRule? .supplyClosedAnnulusCalculation =
        some ([], .closedAnnulusCalculation) ∧
      argument.stepRule? .supplyPairingCalculation =
        some ([], .pairingCalculation) ∧
      argument.stepRule? .supplyMinimalCalculation =
        some ([], .minimalCalculation) := by
  native_decide

private theorem interpretation_and_late_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .interpretIntrinsicSource =
        some ([], .intrinsicInterpretation) ∧
      argument.stepRule? .supplySpectrumCalculation =
        some ([], .spectrumCalculation) ∧
      argument.stepRule? .interpretCompleteness =
        some ([], .completenessInterpretation) ∧
      argument.stepRule? .supplyCompactCancellation =
        some ([], .compactCancellation) ∧
      argument.stepRule? .supplyD9Calculation =
        some ([], .d9Calculation) ∧
      argument.stepRule? .supplyTopFormCalculation =
        some ([], .topFormCalculation) := by
  native_decide

/-!
The contracts below are deliberately not consequences of earlier result
claims. They are paper-local hypotheses consumed by the corresponding result
steps, so a renamed atom cannot disguise a false dependency edge.
-/

theorem calculation_and_interpretation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyConstructionCalculation =
        some ([], .constructionCalculation) ∧
      argument.stepRule? .supplyDynamicalCalculation =
        some ([], .dynamicalCalculation) ∧
      argument.stepRule? .supplyBoundaryCalculation =
        some ([], .boundaryCalculation) ∧
      argument.stepRule? .supplyOpenAnnulusCalculation =
        some ([], .openAnnulusCalculation) ∧
      argument.stepRule? .supplyClosedAnnulusCalculation =
        some ([], .closedAnnulusCalculation) ∧
      argument.stepRule? .supplyPairingCalculation =
        some ([], .pairingCalculation) ∧
      argument.stepRule? .supplyMinimalCalculation =
        some ([], .minimalCalculation) ∧
      argument.stepRule? .interpretIntrinsicSource =
        some ([], .intrinsicInterpretation) ∧
      argument.stepRule? .supplySpectrumCalculation =
        some ([], .spectrumCalculation) ∧
      argument.stepRule? .interpretCompleteness =
        some ([], .completenessInterpretation) ∧
      argument.stepRule? .supplyCompactCancellation =
        some ([], .compactCancellation) ∧
      argument.stepRule? .supplyD9Calculation =
        some ([], .d9Calculation) ∧
      argument.stepRule? .supplyTopFormCalculation =
        some ([], .topFormCalculation) := by
  exact ⟨calculation_contracts_are_independent_hypotheses.1,
    calculation_contracts_are_independent_hypotheses.2.1,
    calculation_contracts_are_independent_hypotheses.2.2.1,
    calculation_contracts_are_independent_hypotheses.2.2.2.1,
    calculation_contracts_are_independent_hypotheses.2.2.2.2.1,
    calculation_contracts_are_independent_hypotheses.2.2.2.2.2.1,
    calculation_contracts_are_independent_hypotheses.2.2.2.2.2.2,
    interpretation_and_late_calculation_contracts_are_independent_hypotheses.1,
    interpretation_and_late_calculation_contracts_are_independent_hypotheses.2.1,
    interpretation_and_late_calculation_contracts_are_independent_hypotheses.2.2.1,
    interpretation_and_late_calculation_contracts_are_independent_hypotheses.2.2.2.1,
    interpretation_and_late_calculation_contracts_are_independent_hypotheses.2.2.2.2.1,
    interpretation_and_late_calculation_contracts_are_independent_hypotheses.2.2.2.2.2⟩

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveConstructionResult =
        some ([.constructionSetup, .constructionCalculation],
          .constructionResult) ∧
      argument.stepRule? .deriveDynamicalResult =
        some ([.constructionResult, .dynamicalCalculation],
          .dynamicalResult) ∧
      argument.stepRule? .deriveBoundaryResult =
        some ([.constructionResult, .boundarySetup, .boundaryCalculation],
          .boundaryResult) ∧
      argument.stepRule? .deriveAnnulusResult =
        some ([.boundaryResult, .annulusSetup, .openAnnulusCalculation,
          .annulusFactorization, .closedAnnulusCalculation],
          .annulusResult) ∧
      argument.stepRule? .deriveDiracResult =
        some ([.annulusResult, .diracSetup, .pairingCalculation,
          .minimalCalculation], .diracResult) ∧
      argument.stepRule? .assembleNormalizationAssessment =
        some ([.normalizationConflict, .normalizationExpectation],
          .normalizationAssessment) ∧
      argument.stepRule? .stateQualifiedIntrinsicResult =
        some ([.dynamicalResult, .boundaryResult, .diracResult,
          .normalizationAssessment, .intrinsicInterpretation],
          .intrinsicResult) ∧
      argument.stepRule? .deriveSpectrumResult =
        some ([.spectrumSetup, .spectrumCalculation,
          .completenessInterpretation], .spectrumResult) ∧
      argument.stepRule? .deriveOrientifoldResult =
        some ([.orientifoldSetup, .compactCancellation, .d9Coupling,
          .crosscapSource, .tenFormEquation, .d9Calculation],
          .orientifoldResult) ∧
      argument.stepRule? .deriveTopFormResult =
        some ([.topFormSetup, .topFormCalculation, .topFormScope],
          .topFormResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.dynamicalResult, .boundaryResult, .annulusResult,
          .diracResult, .intrinsicResult, .spectrumResult,
          .orientifoldResult, .topFormResult], .completeResult) := by
  native_decide

theorem dirac_formula_step_applies_pairing_calculation :
    argument.stepRule? .retainDiracFluxSourceFormula =
      some ([.pairingCalculation], .diracFluxSourceFormula) := by
  native_decide

theorem orientifold_route_exposes_selected_d9_tadpole_formula :
    orientifoldRoute.steps =
        [.stateOrientifoldSetup, .supplyCompactCancellation,
          .stateD9Coupling, .stateCrosscapSource, .stateTenFormEquation,
          .supplyD9Calculation, .deriveOrientifoldResult,
          .retainD9TadpoleSourceFormula] ∧
      orientifoldRoute.outputs =
        [.d9TadpoleFormula, .orientifoldResult] ∧
      argument.stepRule? .retainD9TadpoleSourceFormula =
        some ([.orientifoldResult], .d9TadpoleFormula) := by
  native_decide

theorem top_form_route_exposes_selected_iia_top_form_formula :
    topFormRoute.steps =
        [.stateTopFormSetup, .supplyTopFormCalculation,
          .recordTopFormScope, .deriveTopFormResult,
          .retainIIATopFormSourceFormula] ∧
      topFormRoute.outputs =
        [.iiaTopFormFormula, .topFormResult] ∧
      argument.stepRule? .retainIIATopFormSourceFormula =
        some ([.topFormResult], .iiaTopFormFormula) := by
  native_decide

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateBoundarySetup =
        some ([], .boundarySetup) ∧
      argument.stepRule? .stateAnnulusSetup =
        some ([], .annulusSetup) ∧
      argument.stepRule? .stateDiracSetup =
        some ([], .diracSetup) ∧
      argument.stepRule? .stateSpectrumSetup =
        some ([], .spectrumSetup) ∧
      argument.stepRule? .stateOrientifoldSetup =
        some ([], .orientifoldSetup) ∧
      argument.stepRule? .stateTopFormSetup =
        some ([], .topFormSetup) := by
  native_decide

theorem independent_late_routes_have_no_spurious_dependencies :
    spectrumRoute.dependsOn = [] ∧
      orientifoldRoute.dependsOn = [] ∧
        topFormRoute.dependsOn = [] := by
  native_decide

theorem direct_boundary_source_depends_on_construction_not_bps :
    boundaryRoute.dependsOn = [.dbraneConstruction] ∧
      argument.ClaimReliesOnStep
        .boundaryResult .deriveConstructionResult ∧
        ¬argument.ClaimReliesOnStep
          .boundaryResult .deriveDynamicalResult := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .dynamicalResult .deriveConstructionResult ∧
      argument.ClaimReliesOnStep
        .boundaryResult .deriveConstructionResult ∧
      argument.ClaimReliesOnStep
        .annulusResult .deriveBoundaryResult ∧
      argument.ClaimReliesOnStep
        .diracResult .deriveAnnulusResult ∧
      argument.ClaimReliesOnStep
        .intrinsicResult .deriveDynamicalResult ∧
      argument.ClaimReliesOnStep
        .intrinsicResult .deriveBoundaryResult ∧
      argument.ClaimReliesOnStep
        .intrinsicResult .deriveDiracResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDynamicalResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveBoundaryResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveAnnulusResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveDiracResult ∧
      argument.ClaimReliesOnStep
        .completeResult .stateQualifiedIntrinsicResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSpectrumResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveOrientifoldResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveTopFormResult := by
  native_decide

theorem boundary_result_retains_imported_boundary_state_status :
    argument.ClaimReliesOnJustification
      .boundaryResult .importedResult := by
  decide

theorem intrinsic_result_retains_open_expectational_interpretive_and_conjectural_status :
    argument.ClaimReliesOnJustification
        .intrinsicResult .openObligation ∧
      argument.ClaimReliesOnJustification
          .intrinsicResult .authorExpectation ∧
        argument.ClaimReliesOnJustification
            .intrinsicResult .interpretiveInference ∧
          argument.ClaimReliesOnJustification
            .intrinsicResult .conjecture := by
  decide

theorem top_form_result_retains_open_status :
    argument.ClaimReliesOnJustification
      .topFormResult .openObligation := by
  decide

theorem complete_result_retains_conjectural_and_unresolved_scope :
    argument.ClaimReliesOnJustification
        .completeResult .conjecture ∧
      argument.ClaimReliesOnJustification
        .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.Polchinski1995
