import PhysicsLogic.Logic.Route

/-!
# Garwin, Lederman, and Weinrich 1957 Source Map

This auxiliary module records paper order, primary-source provenance, and
epistemic classification for the thirteen logical routes in the original
Physical Review letter. Proposition-valued experimental semantics live in
`PhysicsLogic.Papers.GarwinLedermanWeinrich1957`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace PhysicsLogic.Papers.GarwinLedermanWeinrich1957

open PhysicsLogic.Logic

inductive Atom where
  | decayProposalSetup
  | decayProposalCalculation
  | decayProposalResult
  | stoppedMuonApparatusSetup
  | delayedDetectionCalculation
  | stoppedMuonApparatusResult
  | precessionScanSetup
  | precessionScanCalculation
  | polarizationInterpretationCalculation
  | precessionScanResult
  | stoppedPionControlSetup
  | stoppedPionControlCalculation
  | stoppedPionControlInterpretation
  | stoppedPionControlScope
  | stoppedPionControlResult
  | performedPrecessionInfluenceResult
  | parityInferenceSetup
  | parityConservationPredictionCalculation
  | parityViolationInterpretationCalculation
  | parityViolationResult
  | importedChargeConjugationTheorem
  | discreteSymmetryScopeAssessment
  | chargeConjugationResult
  | angularFitSetup
  | angularFitCalculation
  | angularFitScopeAssessment
  | angularFitResult
  | magneticMomentSetup
  | fieldIntervalMomentCalculation
  | transitMomentCalculation
  | momentPrecisionScope
  | magneticMomentResult
  | rotationCheckSetup
  | rotationCheckCalculation
  | spinAssessment
  | rotationAndSpinResult
  | modelComparisonSetup
  | modelComparisonCalculation
  | proofNoteModelAssessment
  | modelComparisonResult
  | extensionSetup
  | extensionCalculation
  | extensionScopeAssessment
  | extensionResult
  | completePaperResult
deriving DecidableEq, Repr

inductive ClaimId where
  | proposalSetup
  | proposalCalculation
  | proposalResult
  | apparatusSetup
  | delayedCalculation
  | apparatusResult
  | precessionSetup
  | precessionCalculation
  | polarizationInterpretation
  | precessionResult
  | controlSetup
  | controlCalculation
  | controlInterpretation
  | controlScope
  | controlResult
  | causalInfluenceResult
  | paritySetup
  | parityPrediction
  | parityInterpretation
  | parityResult
  | importedChargeTheorem
  | discreteScope
  | chargeResult
  | fitSetup
  | fitCalculation
  | fitScope
  | fitResult
  | momentSetup
  | fieldMomentCalculation
  | transitMomentCalculation
  | momentScope
  | momentResult
  | rotationSetup
  | rotationCalculation
  | spinAssessment
  | rotationResult
  | modelSetup
  | modelCalculation
  | proofNoteAssessment
  | modelResult
  | extensionSetup
  | extensionCalculation
  | extensionScope
  | extensionResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateProposalSetup
  | supplyProposalCalculation
  | deriveProposalResult
  | stateApparatusSetup
  | supplyDelayedCalculation
  | deriveApparatusResult
  | statePrecessionSetup
  | supplyPrecessionCalculation
  | supplyPolarizationInterpretation
  | derivePrecessionResult
  | stateControlSetup
  | supplyControlCalculation
  | supplyControlInterpretation
  | retainControlScope
  | deriveControlResult
  | derivePerformedCausalInfluence
  | stateParitySetup
  | supplyParityPrediction
  | supplyParityInterpretation
  | deriveParityResult
  | stateImportedChargeTheorem
  | retainDiscreteScope
  | deriveChargeResult
  | stateFitSetup
  | supplyFitCalculation
  | retainFitScope
  | deriveFitResult
  | stateMomentSetup
  | supplyFieldMomentCalculation
  | supplyTransitMomentCalculation
  | retainMomentScope
  | deriveMomentResult
  | stateRotationSetup
  | supplyRotationCalculation
  | assessSpin
  | deriveRotationResult
  | stateModelSetup
  | supplyModelCalculation
  | assessProofNote
  | deriveModelResult
  | stateExtensionSetup
  | supplyExtensionCalculation
  | retainExtensionScope
  | deriveExtensionResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | decayProposal
  | stoppedMuonApparatus
  | precessionScan
  | stoppedPionControl
  | performedPrecessionInfluence
  | parityViolation
  | chargeConjugation
  | angularFit
  | magneticMoment
  | detectorRotation
  | neutrinoModelComparison
  | negativeMuonAndMaterials
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | proposedDecayChainAndConditionalPrediction
  | stoppedMuonDelayedCoincidenceMeasurement
  | polarizationPreservationAndPrecessionReadout
  | isotropicControlAndSelectedArtifactExclusion
  | performedControlledPrecessionInfluence
  | controlledPhysicalParityFalsification
  | importedChargeInferenceWithOpenTimeReversal
  | polarizationScopedAngularFit
  | twoFiniteAccuracyMomentDeterminations
  | rotationCheckAndQualifiedSpinAssessment
  | approximateTwoComponentNeutrinoComparison
  | targetScopedNegativeMuonAndMaterialExtensions
  | completeQualifiedExperimentalAssessment
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. L. Garwin, L. M. Lederman, and M. Weinrich, Observations of the Failure of Conservation of Parity and Charge Conjugation in Meson Decays: the Magnetic Moment of the Free Muon, Physical Review 105 (1957), 1415-1417"
    locator := pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .proposalSetup .decayProposalSetup .setupPremise
      [originalPaper "p. 1415, first column"
        "state the Lee-Yang proposal, the successive positive-pion and positive-muon decays, and the distinction between a proposed weak-symmetry failure and an observation"],
    paperClaim .proposalCalculation .decayProposalCalculation .intermediate
      [originalPaper "p. 1415, first column"
        "conditionally obtain longitudinal muon polarization, positron angular analysis, and access to the magnetic moment"
        .reconstructedStep],
    paperClaim .proposalResult .decayProposalResult .intermediate
      [originalPaper "p. 1415, first column"
        "retain the selected decay-chain test and its conditional predictions without promoting the Lee-Yang proposal to evidence"
        .normalizedStatement],

    paperClaim .apparatusSetup .stoppedMuonApparatusSetup .setupPremise
      [originalPaper "pp. 1415-1416 and Fig. 1"
        "form the positive-muon beam by forward pion decay in flight, stop it in carbon, tag the stop, and select electrons above 25 MeV from 0.75 to 2.0 microseconds"],
    paperClaim .delayedCalculation .delayedDetectionCalculation .intermediate
      [originalPaper "pp. 1415-1416 and Fig. 1"
        "obtain the delayed gated-electron record with the selected apparatus"
        .reconstructedStep],
    paperClaim .apparatusResult .stoppedMuonApparatusResult .evidence
      [originalPaper "pp. 1415-1416 and Fig. 1"
        "establish the paper's selected stopped-muon measurement record"
        .normalizedStatement],

    paperClaim .precessionSetup .precessionScanSetup .setupPremise
      [originalPaper "p. 1416, left column"
        "assume polarization preservation for g near two and through stopping, retain the printed 1+a cos(theta) angular distribution, and configure the vertical-field current scan"],
    paperClaim .precessionCalculation .precessionScanCalculation .intermediate
      [originalPaper "p. 1416, left column and Fig. 2"
        "carry the angular distribution with the precessing spin and obtain distinct count rates as current scans the distribution"
        .reconstructedStep],
    paperClaim .polarizationInterpretation
      .polarizationInterpretationCalculation .intermediate
      [originalPaper "pp. 1415-1416, conclusions I-II and Fig. 2"
        "interpret the current-dependent asymmetry as strong positive-muon polarization only through the preservation, precession, and detector-response bridges"
        .reconstructedStep],
    paperClaim .precessionResult .precessionScanResult .evidence
      [originalPaper "pp. 1415-1416 and Fig. 2"
        "retain the observed directional asymmetry and its controlled polarization interpretation"
        .normalizedStatement],

    paperClaim .controlSetup .stoppedPionControlSetup .setupPremise
      [originalPaper "p. 1416, both columns"
        "reduce the absorber so pions stop at the carbon target and prepare the isotropic stopped-pion control"],
    paperClaim .controlCalculation .stoppedPionControlCalculation .intermediate
      [originalPaper "p. 1416, both columns"
        "record the tenfold electron-rate increase and null current ratio 0.989 plus or minus 0.028"
        .reconstructedStep],
    paperClaim .controlInterpretation .stoppedPionControlInterpretation
      .intermediate
      [originalPaper "p. 1416, both columns"
        "use the selected-effect bridge to exclude field-induced counting change for this control"
        .reconstructedStep],
    paperClaim .controlScope .stoppedPionControlScope .intermediate
      [originalPaper "p. 1416, both columns"
        "limit the control conclusion to the selected alternative rather than every conceivable artifact"
        .normalizedStatement],
    paperClaim .controlResult .stoppedPionControlResult .evidence
      [originalPaper "p. 1416, both columns"
        "retain the isotropic null scan, its uncertainty, and selected artifact exclusion"
        .normalizedStatement],

    paperClaim .causalInfluenceResult
      .performedPrecessionInfluenceResult .evidence
      [originalPaper "p. 1416, left column and Fig. 2"
        "with a fixed counter system and selected time delay, perform the magnetizing-current scan and observe the shifted counting pattern"
        .normalizedStatement,
       originalPaper "p. 1416, both columns"
        "combine the performed scan with the stopped-pion null control while retaining that only the selected field-induced alternative is excluded"
        .reconstructedStep],

    paperClaim .paritySetup .parityInferenceSetup .setupPremise
      [originalPaper "p. 1415, conclusions III-IV, and p. 1416"
        "identify space reflection as the physical comparison and combine the controlled precession and stopped-pion records"],
    paperClaim .parityPrediction .parityConservationPredictionCalculation
      .intermediate
      [originalPaper "pp. 1415-1416"
        "under parity invariance, predict equal reflected angular count rates"
        .reconstructedStep],
    paperClaim .parityInterpretation .parityViolationInterpretationCalculation
      .intermediate
      [originalPaper "p. 1415, conclusions III-IV, and p. 1416"
        "interpret the broken physical reflection symmetry as parity failure in both selected reactions"
        .reconstructedStep],
    paperClaim .parityResult .parityViolationResult .mainConclusion
      [originalPaper "p. 1415, conclusion III, and p. 1416"
        "conclude that parity is not conserved in the positive-pion and positive-muon reactions"],

    paperClaim .importedChargeTheorem .importedChargeConjugationTheorem
      .setupPremise
      [originalPaper "p. 1415, conclusion IV and reference 2"
        "invoke the theorem of Lee, Oehme, and Yang as an imported conditional route from the observed asymmetry to charge-conjugation violation"],
    paperClaim .discreteScope .discreteSymmetryScopeAssessment .intermediate
      [originalPaper "p. 1415, proposal and conclusions III-IV"
        "retain that the paper reaches parity and conditional charge-conjugation conclusions but no time-reversal conclusion"
        .normalizedStatement],
    paperClaim .chargeResult .chargeConjugationResult .mainConclusion
      [originalPaper "p. 1415, conclusion IV"
        "derive charge-conjugation violation only through the imported theorem while leaving time reversal unresolved"
        .normalizedStatement],

    paperClaim .fitSetup .angularFitSetup .setupPremise
      [originalPaper "p. 1416, Fig. 2 discussion"
        "retain the printed raw 1-(1/3) cos(theta) curve before folding in g equal to two, detector breadth, gate smearing, decay, and residual field"],
    paperClaim .fitCalculation .angularFitCalculation .intermediate
      [originalPaper "p. 1416, Fig. 2 discussion"
        "fit the record, obtain only a lower bound without known decay-time polarization, and conditionally estimate a as -0.33 plus or minus 0.03"
        .reconstructedStep],
    paperClaim .fitScope .angularFitScopeAssessment .intermediate
      [originalPaper "p. 1416, Fig. 2 discussion"
        "withhold an intrinsic exact coefficient because the polarization fraction at decay is unknown"],
    paperClaim .fitResult .angularFitResult .mainConclusion
      [originalPaper "p. 1416, Fig. 2 discussion"
        "retain the fit, lower-bound scope, and complete-polarization conditional estimate"
        .normalizedStatement],

    paperClaim .momentSetup .magneticMomentSetup .setupPremise
      [originalPaper "p. 1416, Fig. 2, and p. 1417, footnote 11"
        "select the peak-to-valley field interval and finite-gate correction 1.06"],
    paperClaim .fieldMomentCalculation .fieldIntervalMomentCalculation
      .intermediate
      [originalPaper "p. 1415, conclusion V, and p. 1417, footnote 11"
        "extract g equal to +2.00 plus or minus 0.10 with about five-percent field-dominated uncertainty"
        .reconstructedStep],
    paperClaim .transitMomentCalculation .transitMomentCalculation
      .intermediate
      [originalPaper "p. 1417, footnote 11"
        "obtain independent roughly ten-percent g-equals-two evidence from equality of spin and cyclotron frequencies during beam deflection"
        .reconstructedStep],
    paperClaim .momentScope .momentPrecisionScope .intermediate
      [originalPaper "p. 1417, footnote 11"
        "withhold exact g equality and retain the higher-precision resonance experiment as proposed rather than performed"],
    paperClaim .momentResult .magneticMomentResult .mainConclusion
      [originalPaper "p. 1415, conclusion V, and p. 1417, footnote 11"
        "retain two independent finite-accuracy magnetic-moment determinations and their distinct uncertainty scopes"
        .normalizedStatement],

    paperClaim .rotationSetup .rotationCheckSetup .setupPremise
      [originalPaper "p. 1416, right column"
        "shift the detector from 100 to 65 degrees and repeat the magnetizing run"],
    paperClaim .rotationCalculation .rotationCheckCalculation .intermediate
      [originalPaper "p. 1416, right column"
        "observe a roughly 37-degree precession shift matching the detector rotation and establish 2 pi periodicity and moment sign"
        .reconstructedStep],
    paperClaim .spinAssessment .spinAssessment .intermediate
      [originalPaper "p. 1415, conclusion VI"
        "assess spin one-half as very strongly probable from the moment and angular distribution rather than as deductively established"],
    paperClaim .rotationResult .rotationAndSpinResult .mainConclusion
      [originalPaper "p. 1415, conclusion VI, and p. 1416, right column"
        "combine the rotation check, moment sign, and qualified spin assessment"
        .normalizedStatement],

    paperClaim .modelSetup .modelComparisonSetup .setupPremise
      [originalPaper "p. 1416, right column"
        "introduce the proposed two-component-neutrino model and the greater-than-35-MeV comparison"],
    paperClaim .modelCalculation .modelComparisonCalculation .intermediate
      [originalPaper "p. 1416, right column"
        "compare the predicted ratio near 2.5 with the observed 1.92 plus or minus 0.19"
        .reconstructedStep],
    paperClaim .proofNoteAssessment .proofNoteModelAssessment .intermediate
      [originalPaper "p. 1417, note added in proof"
        "record ratios 1.80 plus or minus 0.07, 1.84 plus or minus 0.11, and 2.20 plus or minus 0.10 and assess only rough qualitative agreement"],
    paperClaim .modelResult .modelComparisonResult .mainConclusion
      [originalPaper "p. 1416, right column, and p. 1417, note added in proof"
        "retain approximate, nonexact, and nonunique support for the proposed model"
        .normalizedStatement],

    paperClaim .extensionSetup .extensionSetup .setupPremise
      [originalPaper "p. 1415, conclusions VIII-X, and p. 1416, right column"
        "select negative muons in carbon and positive muons stopped in polyethylene, calcium, and emulsion"],
    paperClaim .extensionCalculation .extensionCalculation .intermediate
      [originalPaper "p. 1415, conclusions VIII-X, and p. 1416, right column"
        "record the roughly -1/20 backward negative-muon asymmetry, negative moment, selected material asymmetries, and emulsion ratio 1.40 plus or minus 0.07"
        .reconstructedStep],
    paperClaim .extensionScope .extensionScopeAssessment .intermediate
      [originalPaper "pp. 1415-1416"
        "withhold target independence and retain polarized muons as a proposed future material probe"],
    paperClaim .extensionResult .extensionResult .mainConclusion
      [originalPaper "pp. 1415-1416"
        "retain the negative-muon and target-material observations with their limited and prospective scope"
        .normalizedStatement],

    paperClaim .completeResult .completePaperResult .mainConclusion
      [originalPaper "pp. 1415-1417"
        "assemble all experimental, conditional, approximate, interpretive, prospective, and unresolved routes without erasing their different statuses"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateProposalSetup, premises := [], conclusion := .proposalSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyProposalCalculation, premises := [],
      conclusion := .proposalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveProposalResult,
      premises := [.proposalSetup, .proposalCalculation],
      conclusion := .proposalResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateApparatusSetup, premises := [],
      conclusion := .apparatusSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDelayedCalculation, premises := [],
      conclusion := .delayedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveApparatusResult,
      premises := [.apparatusSetup, .delayedCalculation],
      conclusion := .apparatusResult, inference := .evidentialSupport,
      justification := .logicalRule },

    { id := .statePrecessionSetup, premises := [],
      conclusion := .precessionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPrecessionCalculation, premises := [],
      conclusion := .precessionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPolarizationInterpretation, premises := [],
      conclusion := .polarizationInterpretation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .derivePrecessionResult,
      premises := [.apparatusResult, .precessionSetup,
        .precessionCalculation,
        .polarizationInterpretation],
      conclusion := .precessionResult, inference := .evidentialSupport,
      justification := .logicalRule },

    { id := .stateControlSetup, premises := [],
      conclusion := .controlSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyControlCalculation, premises := [],
      conclusion := .controlCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyControlInterpretation, premises := [],
      conclusion := .controlInterpretation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainControlScope, premises := [],
      conclusion := .controlScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveControlResult,
      premises := [.apparatusResult, .controlSetup, .controlCalculation,
        .controlInterpretation, .controlScope],
      conclusion := .controlResult, inference := .evidentialSupport,
      justification := .logicalRule },

    { id := .derivePerformedCausalInfluence,
      premises := [.apparatusResult, .precessionResult, .controlResult],
      conclusion := .causalInfluenceResult,
      inference := .evidentialSupport,
      justification := .logicalRule },

    { id := .stateParitySetup, premises := [],
      conclusion := .paritySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyParityPrediction, premises := [],
      conclusion := .parityPrediction, inference := .computation,
      justification := .physicalPrinciple },
    { id := .supplyParityInterpretation, premises := [],
      conclusion := .parityInterpretation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveParityResult,
      premises := [.precessionResult, .controlResult, .paritySetup,
        .parityPrediction, .parityInterpretation],
      conclusion := .parityResult, inference := .obstruction,
      justification := .logicalRule },

    { id := .stateImportedChargeTheorem, premises := [],
      conclusion := .importedChargeTheorem, inference := .introduce,
      justification := .importedResult },
    { id := .retainDiscreteScope, premises := [],
      conclusion := .discreteScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveChargeResult,
      premises := [.parityResult, .importedChargeTheorem, .discreteScope],
      conclusion := .chargeResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateFitSetup, premises := [],
      conclusion := .fitSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFitCalculation, premises := [],
      conclusion := .fitCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainFitScope, premises := [],
      conclusion := .fitScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveFitResult,
      premises := [.precessionResult, .fitSetup, .fitCalculation,
        .fitScope],
      conclusion := .fitResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateMomentSetup, premises := [],
      conclusion := .momentSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFieldMomentCalculation, premises := [],
      conclusion := .fieldMomentCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyTransitMomentCalculation, premises := [],
      conclusion := .transitMomentCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainMomentScope, premises := [],
      conclusion := .momentScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveMomentResult,
      premises := [.precessionResult, .momentSetup, .fieldMomentCalculation,
        .transitMomentCalculation, .momentScope],
      conclusion := .momentResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateRotationSetup, premises := [],
      conclusion := .rotationSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyRotationCalculation, premises := [],
      conclusion := .rotationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .assessSpin, premises := [],
      conclusion := .spinAssessment, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deriveRotationResult,
      premises := [.momentResult, .rotationSetup, .rotationCalculation,
        .spinAssessment],
      conclusion := .rotationResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateModelSetup, premises := [],
      conclusion := .modelSetup, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyModelCalculation, premises := [],
      conclusion := .modelCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .assessProofNote, premises := [],
      conclusion := .proofNoteAssessment, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveModelResult,
      premises := [.fitResult, .modelSetup, .modelCalculation,
        .proofNoteAssessment],
      conclusion := .modelResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateExtensionSetup, premises := [],
      conclusion := .extensionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyExtensionCalculation, premises := [],
      conclusion := .extensionCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .retainExtensionScope, premises := [],
      conclusion := .extensionScope, inference := .obstruction,
      justification := .openObligation },
    { id := .deriveExtensionResult,
      premises := [.apparatusResult, .extensionSetup,
        .extensionCalculation, .extensionScope],
      conclusion := .extensionResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .assembleCompleteResult,
      premises := [.proposalResult, .apparatusResult, .precessionResult,
        .controlResult, .causalInfluenceResult, .parityResult, .chargeResult,
        .fitResult, .momentResult, .rotationResult, .modelResult,
        .extensionResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateProposalSetup =>
      [originalPaper "p. 1415" "state the proposal and selected reactions"]
  | .supplyProposalCalculation =>
      [originalPaper "p. 1415" "supply the conditional polarization, analyzer, and moment-access predictions" .reconstructedStep]
  | .deriveProposalResult =>
      [originalPaper "p. 1415" "retain the proposal route as conditional"]
  | .stateApparatusSetup =>
      [originalPaper "pp. 1415-1416 and Fig. 1" "state beam, target, coincidence, gate, and threshold setup"]
  | .supplyDelayedCalculation =>
      [originalPaper "p. 1416" "supply the delayed-electron record calculation" .reconstructedStep]
  | .deriveApparatusResult =>
      [originalPaper "pp. 1415-1416" "derive the selected apparatus record"]
  | .statePrecessionSetup =>
      [originalPaper "p. 1416"
        "state preservation assumptions, printed 1+a cos(theta) form, and precession scan"]
  | .supplyPrecessionCalculation =>
      [originalPaper "p. 1416 and Fig. 2" "calculate the current-dependent directional asymmetry" .reconstructedStep]
  | .supplyPolarizationInterpretation =>
      [originalPaper "pp. 1415-1416" "interpret the controlled asymmetry as strong polarization" .reconstructedStep]
  | .derivePrecessionResult =>
      [originalPaper "pp. 1415-1416" "retain the precession-scan evidence"]
  | .stateControlSetup =>
      [originalPaper "p. 1416" "state the stopped-pion control setup"]
  | .supplyControlCalculation =>
      [originalPaper "p. 1416" "supply the isotropic null scan and reported ratio" .reconstructedStep]
  | .supplyControlInterpretation =>
      [originalPaper "p. 1416" "exclude the selected field-induced alternative" .reconstructedStep]
  | .retainControlScope =>
      [originalPaper "p. 1416" "limit the control to the selected alternative"]
  | .deriveControlResult =>
      [originalPaper "p. 1416" "retain the qualified control result"]
  | .derivePerformedCausalInfluence =>
      [originalPaper "p. 1416 and Fig. 2"
        "derive performed interventionist influence from the actual current scan, changed pattern, fixed apparatus, and selected null control"
        .reconstructedStep]
  | .stateParitySetup =>
      [originalPaper "pp. 1415-1416" "state the physical reflection comparison"]
  | .supplyParityPrediction =>
      [originalPaper "pp. 1415-1416" "supply the parity-conserving equal-rate prediction" .reconstructedStep]
  | .supplyParityInterpretation =>
      [originalPaper "pp. 1415-1416" "interpret its controlled failure as parity violation" .reconstructedStep]
  | .deriveParityResult =>
      [originalPaper "p. 1415, conclusion III" "derive parity failure in both reactions"]
  | .stateImportedChargeTheorem =>
      [originalPaper "p. 1415, conclusion IV" "state the imported Lee-Oehme-Yang theorem"]
  | .retainDiscreteScope =>
      [originalPaper "p. 1415" "retain the absence of a time-reversal conclusion"]
  | .deriveChargeResult =>
      [originalPaper "p. 1415, conclusion IV" "derive the conditional charge-conjugation result"]
  | .stateFitSetup =>
      [originalPaper "p. 1416 and Fig. 2"
        "state the printed raw 1-(1/3) cos(theta) fit and folded corrections"]
  | .supplyFitCalculation =>
      [originalPaper "p. 1416" "supply the lower bound and conditional coefficient estimate" .reconstructedStep]
  | .retainFitScope =>
      [originalPaper "p. 1416" "retain unknown decay-time polarization"]
  | .deriveFitResult =>
      [originalPaper "p. 1416" "derive the polarization-scoped fit result"]
  | .stateMomentSetup =>
      [originalPaper "p. 1417, footnote 11" "state the field interval and gate correction"]
  | .supplyFieldMomentCalculation =>
      [originalPaper "p. 1417, footnote 11" "supply the field-interval moment estimate" .reconstructedStep]
  | .supplyTransitMomentCalculation =>
      [originalPaper "p. 1417, footnote 11" "supply independent transit-precession evidence" .reconstructedStep]
  | .retainMomentScope =>
      [originalPaper "p. 1417, footnote 11" "retain finite accuracy and prospective precision"]
  | .deriveMomentResult =>
      [originalPaper "p. 1415, conclusion V, and p. 1417" "derive the two finite-accuracy moment routes"]
  | .stateRotationSetup =>
      [originalPaper "p. 1416" "state the rotated-counter run"]
  | .supplyRotationCalculation =>
      [originalPaper "p. 1416" "calculate shift agreement, periodicity, and sign" .reconstructedStep]
  | .assessSpin =>
      [originalPaper "p. 1415, conclusion VI" "qualify spin one-half as very strongly probable"]
  | .deriveRotationResult =>
      [originalPaper "pp. 1415-1416" "retain the rotation and qualified spin result"]
  | .stateModelSetup =>
      [originalPaper "p. 1416" "state the proposed model and high-energy cut"]
  | .supplyModelCalculation =>
      [originalPaper "p. 1416" "compare predicted and observed ratios" .reconstructedStep]
  | .assessProofNote =>
      [originalPaper "p. 1417, note added in proof" "retain rough qualitative energy-dependence agreement"]
  | .deriveModelResult =>
      [originalPaper "pp. 1416-1417" "derive approximate nonunique model support"]
  | .stateExtensionSetup =>
      [originalPaper "pp. 1415-1416" "state negative-muon and material targets"]
  | .supplyExtensionCalculation =>
      [originalPaper "pp. 1415-1416" "supply the negative-muon and material observations" .reconstructedStep]
  | .retainExtensionScope =>
      [originalPaper "pp. 1415-1416" "retain target dependence and prospective material probing"]
  | .deriveExtensionResult =>
      [originalPaper "pp. 1415-1416" "derive the qualified extension result"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 1415-1417" "assemble every route without erasing epistemic scope" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def proposalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .decayProposal, kind := .proposedDecayChainAndConditionalPrediction,
    dependsOn := [],
    steps := [.stateProposalSetup, .supplyProposalCalculation,
      .deriveProposalResult],
    outputs := [.proposalResult] }

def apparatusRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stoppedMuonApparatus,
    kind := .stoppedMuonDelayedCoincidenceMeasurement,
    dependsOn := [],
    steps := [.stateApparatusSetup, .supplyDelayedCalculation,
      .deriveApparatusResult],
    outputs := [.apparatusResult] }

def precessionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .precessionScan,
    kind := .polarizationPreservationAndPrecessionReadout,
    dependsOn := [.stoppedMuonApparatus],
    steps := [.statePrecessionSetup, .supplyPrecessionCalculation,
      .supplyPolarizationInterpretation, .derivePrecessionResult],
    outputs := [.precessionResult] }

def controlRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stoppedPionControl,
    kind := .isotropicControlAndSelectedArtifactExclusion,
    dependsOn := [.stoppedMuonApparatus],
    steps := [.stateControlSetup, .supplyControlCalculation,
      .supplyControlInterpretation, .retainControlScope,
      .deriveControlResult],
    outputs := [.controlResult] }

def causalInfluenceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .performedPrecessionInfluence,
    kind := .performedControlledPrecessionInfluence,
    dependsOn := [.precessionScan, .stoppedPionControl],
    steps := [.derivePerformedCausalInfluence],
    outputs := [.causalInfluenceResult] }

def parityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .parityViolation, kind := .controlledPhysicalParityFalsification,
    dependsOn := [.precessionScan, .stoppedPionControl],
    steps := [.stateParitySetup, .supplyParityPrediction,
      .supplyParityInterpretation, .deriveParityResult],
    outputs := [.parityResult] }

def chargeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chargeConjugation,
    kind := .importedChargeInferenceWithOpenTimeReversal,
    dependsOn := [.parityViolation],
    steps := [.stateImportedChargeTheorem, .retainDiscreteScope,
      .deriveChargeResult],
    outputs := [.chargeResult] }

def fitRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .angularFit, kind := .polarizationScopedAngularFit,
    dependsOn := [.precessionScan],
    steps := [.stateFitSetup, .supplyFitCalculation, .retainFitScope,
      .deriveFitResult],
    outputs := [.fitResult] }

def momentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magneticMoment, kind := .twoFiniteAccuracyMomentDeterminations,
    dependsOn := [.precessionScan],
    steps := [.stateMomentSetup, .supplyFieldMomentCalculation,
      .supplyTransitMomentCalculation, .retainMomentScope,
      .deriveMomentResult],
    outputs := [.momentResult] }

def rotationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .detectorRotation,
    kind := .rotationCheckAndQualifiedSpinAssessment,
    dependsOn := [.magneticMoment],
    steps := [.stateRotationSetup, .supplyRotationCalculation,
      .assessSpin, .deriveRotationResult],
    outputs := [.rotationResult] }

def modelRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .neutrinoModelComparison,
    kind := .approximateTwoComponentNeutrinoComparison,
    dependsOn := [.angularFit],
    steps := [.stateModelSetup, .supplyModelCalculation,
      .assessProofNote, .deriveModelResult],
    outputs := [.modelResult] }

def extensionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .negativeMuonAndMaterials,
    kind := .targetScopedNegativeMuonAndMaterialExtensions,
    dependsOn := [.stoppedMuonApparatus],
    steps := [.stateExtensionSetup, .supplyExtensionCalculation,
      .retainExtensionScope, .deriveExtensionResult],
    outputs := [.extensionResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment,
    kind := .completeQualifiedExperimentalAssessment,
    dependsOn := [.decayProposal, .stoppedMuonApparatus, .precessionScan,
      .stoppedPionControl, .performedPrecessionInfluence, .parityViolation,
      .chargeConjugation, .angularFit, .magneticMoment, .detectorRotation,
      .neutrinoModelComparison, .negativeMuonAndMaterials],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [proposalRoute, apparatusRoute, precessionRoute, controlRoute,
    causalInfluenceRoute, parityRoute, chargeRoute, fitRoute, momentRoute,
    rotationRoute, modelRoute, extensionRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Garwin, Lederman, and Weinrich pion-muon parity experiment (1957)"
    sources :=
      [originalPaper "pp. 1415-1417"
        "complete original Physical Review letter, including footnote 11 and the note added in proof"]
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
    proposalRoute.dependsOn = [] ∧
      apparatusRoute.dependsOn = [] ∧
      precessionRoute.dependsOn = [.stoppedMuonApparatus] ∧
      controlRoute.dependsOn = [.stoppedMuonApparatus] ∧
      causalInfluenceRoute.dependsOn =
        [.precessionScan, .stoppedPionControl] ∧
      parityRoute.dependsOn =
        [.precessionScan, .stoppedPionControl] ∧
      chargeRoute.dependsOn = [.parityViolation] ∧
      fitRoute.dependsOn = [.precessionScan] ∧
      momentRoute.dependsOn = [.precessionScan] ∧
      rotationRoute.dependsOn = [.magneticMoment] ∧
      modelRoute.dependsOn = [.angularFit] ∧
      extensionRoute.dependsOn = [.stoppedMuonApparatus] ∧
      completeRoute.dependsOn =
        [.decayProposal, .stoppedMuonApparatus, .precessionScan,
          .stoppedPionControl, .performedPrecessionInfluence,
          .parityViolation, .chargeConjugation, .angularFit,
          .magneticMoment, .detectorRotation,
          .neutrinoModelComparison, .negativeMuonAndMaterials] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds proposalRoute = [] ∧
      routedArgument.routeDependencyIds apparatusRoute = [] ∧
      routedArgument.routeDependencyIds precessionRoute =
        [.stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds controlRoute =
        [.stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds causalInfluenceRoute =
        [.precessionScan, .stoppedPionControl,
          .stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds parityRoute =
        [.precessionScan, .stoppedPionControl,
          .stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds chargeRoute =
        [.parityViolation, .precessionScan, .stoppedPionControl,
          .stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds fitRoute =
        [.precessionScan, .stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds momentRoute =
        [.precessionScan, .stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds rotationRoute =
        [.magneticMoment, .precessionScan,
          .stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds modelRoute =
        [.angularFit, .precessionScan, .stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds extensionRoute =
        [.stoppedMuonApparatus] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.decayProposal, .stoppedMuonApparatus, .precessionScan,
          .stoppedPionControl, .performedPrecessionInfluence,
          .parityViolation, .chargeConjugation, .angularFit,
          .magneticMoment, .detectorRotation,
          .neutrinoModelComparison, .negativeMuonAndMaterials] := by
  native_decide

theorem routes_expose_only_terminal_outputs :
    proposalRoute.outputs = [.proposalResult] ∧
      apparatusRoute.outputs = [.apparatusResult] ∧
      precessionRoute.outputs = [.precessionResult] ∧
      controlRoute.outputs = [.controlResult] ∧
      causalInfluenceRoute.outputs = [.causalInfluenceResult] ∧
      parityRoute.outputs = [.parityResult] ∧
      chargeRoute.outputs = [.chargeResult] ∧
      fitRoute.outputs = [.fitResult] ∧
      momentRoute.outputs = [.momentResult] ∧
      rotationRoute.outputs = [.rotationResult] ∧
      modelRoute.outputs = [.modelResult] ∧
      extensionRoute.outputs = [.extensionResult] ∧
      completeRoute.outputs = [.completeResult] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateProposalSetup =
        some ([], .proposalSetup) ∧
      argument.stepRule? .supplyProposalCalculation =
        some ([], .proposalCalculation) ∧
      argument.stepRule? .stateApparatusSetup =
        some ([], .apparatusSetup) ∧
      argument.stepRule? .supplyDelayedCalculation =
        some ([], .delayedCalculation) ∧
      argument.stepRule? .statePrecessionSetup =
        some ([], .precessionSetup) ∧
      argument.stepRule? .supplyPrecessionCalculation =
        some ([], .precessionCalculation) ∧
      argument.stepRule? .supplyPolarizationInterpretation =
        some ([], .polarizationInterpretation) ∧
      argument.stepRule? .stateControlSetup =
        some ([], .controlSetup) := by
  native_decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyControlCalculation =
        some ([], .controlCalculation) ∧
      argument.stepRule? .supplyControlInterpretation =
        some ([], .controlInterpretation) ∧
      argument.stepRule? .retainControlScope =
        some ([], .controlScope) ∧
      argument.stepRule? .stateParitySetup =
        some ([], .paritySetup) ∧
      argument.stepRule? .supplyParityPrediction =
        some ([], .parityPrediction) ∧
      argument.stepRule? .supplyParityInterpretation =
        some ([], .parityInterpretation) ∧
      argument.stepRule? .stateImportedChargeTheorem =
        some ([], .importedChargeTheorem) ∧
      argument.stepRule? .retainDiscreteScope =
        some ([], .discreteScope) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateFitSetup =
        some ([], .fitSetup) ∧
      argument.stepRule? .supplyFitCalculation =
        some ([], .fitCalculation) ∧
      argument.stepRule? .retainFitScope =
        some ([], .fitScope) ∧
      argument.stepRule? .stateMomentSetup =
        some ([], .momentSetup) ∧
      argument.stepRule? .supplyFieldMomentCalculation =
        some ([], .fieldMomentCalculation) ∧
      argument.stepRule? .supplyTransitMomentCalculation =
        some ([], .transitMomentCalculation) ∧
      argument.stepRule? .retainMomentScope =
        some ([], .momentScope) ∧
      argument.stepRule? .stateRotationSetup =
        some ([], .rotationSetup) := by
  native_decide

theorem final_source_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyRotationCalculation =
        some ([], .rotationCalculation) ∧
      argument.stepRule? .assessSpin =
        some ([], .spinAssessment) ∧
      argument.stepRule? .stateModelSetup =
        some ([], .modelSetup) ∧
      argument.stepRule? .supplyModelCalculation =
        some ([], .modelCalculation) ∧
      argument.stepRule? .assessProofNote =
        some ([], .proofNoteAssessment) ∧
      argument.stepRule? .stateExtensionSetup =
        some ([], .extensionSetup) ∧
      argument.stepRule? .supplyExtensionCalculation =
        some ([], .extensionCalculation) ∧
      argument.stepRule? .retainExtensionScope =
        some ([], .extensionScope) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveProposalResult =
        some ([.proposalSetup, .proposalCalculation], .proposalResult) ∧
      argument.stepRule? .deriveApparatusResult =
        some ([.apparatusSetup, .delayedCalculation], .apparatusResult) ∧
      argument.stepRule? .derivePrecessionResult =
        some ([.apparatusResult, .precessionSetup,
          .precessionCalculation, .polarizationInterpretation],
          .precessionResult) ∧
      argument.stepRule? .deriveControlResult =
        some ([.apparatusResult, .controlSetup, .controlCalculation,
          .controlInterpretation, .controlScope], .controlResult) ∧
      argument.stepRule? .derivePerformedCausalInfluence =
        some ([.apparatusResult, .precessionResult, .controlResult],
          .causalInfluenceResult) ∧
      argument.stepRule? .deriveParityResult =
        some ([.precessionResult, .controlResult, .paritySetup,
          .parityPrediction, .parityInterpretation], .parityResult) ∧
      argument.stepRule? .deriveChargeResult =
        some ([.parityResult, .importedChargeTheorem,
          .discreteScope], .chargeResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFitResult =
        some ([.precessionResult, .fitSetup, .fitCalculation,
          .fitScope], .fitResult) ∧
      argument.stepRule? .deriveMomentResult =
        some ([.precessionResult, .momentSetup,
          .fieldMomentCalculation, .transitMomentCalculation,
          .momentScope], .momentResult) ∧
      argument.stepRule? .deriveRotationResult =
        some ([.momentResult, .rotationSetup, .rotationCalculation,
          .spinAssessment], .rotationResult) ∧
      argument.stepRule? .deriveModelResult =
        some ([.fitResult, .modelSetup, .modelCalculation,
          .proofNoteAssessment], .modelResult) ∧
      argument.stepRule? .deriveExtensionResult =
        some ([.apparatusResult, .extensionSetup,
          .extensionCalculation, .extensionScope], .extensionResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.proposalResult, .apparatusResult, .precessionResult,
          .controlResult, .causalInfluenceResult, .parityResult,
          .chargeResult, .fitResult, .momentResult, .rotationResult,
          .modelResult, .extensionResult], .completeResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.stepRule? .derivePrecessionResult =
        some ([.apparatusResult, .precessionSetup,
          .precessionCalculation, .polarizationInterpretation],
          .precessionResult) ∧
      argument.stepRule? .deriveControlResult =
        some ([.apparatusResult, .controlSetup, .controlCalculation,
          .controlInterpretation, .controlScope], .controlResult) ∧
      argument.stepRule? .derivePerformedCausalInfluence =
        some ([.apparatusResult, .precessionResult, .controlResult],
          .causalInfluenceResult) ∧
      argument.stepRule? .deriveParityResult =
        some ([.precessionResult, .controlResult, .paritySetup,
          .parityPrediction, .parityInterpretation], .parityResult) ∧
      argument.stepRule? .deriveChargeResult =
        some ([.parityResult, .importedChargeTheorem,
          .discreteScope], .chargeResult) ∧
      argument.stepRule? .deriveFitResult =
        some ([.precessionResult, .fitSetup, .fitCalculation,
          .fitScope], .fitResult) ∧
      argument.stepRule? .deriveMomentResult =
        some ([.precessionResult, .momentSetup,
          .fieldMomentCalculation, .transitMomentCalculation,
          .momentScope], .momentResult) ∧
      argument.stepRule? .deriveRotationResult =
        some ([.momentResult, .rotationSetup, .rotationCalculation,
          .spinAssessment], .rotationResult) ∧
      argument.stepRule? .deriveModelResult =
        some ([.fitResult, .modelSetup, .modelCalculation,
          .proofNoteAssessment], .modelResult) ∧
      argument.stepRule? .deriveExtensionResult =
        some ([.apparatusResult, .extensionSetup,
          .extensionCalculation, .extensionScope], .extensionResult) := by
  native_decide

theorem apparatus_route_is_independent_of_proposal :
    apparatusRoute.dependsOn = [] /\
      argument.stepRule? .stateApparatusSetup =
        some ([], .apparatusSetup) := by
  decide

theorem dependent_setups_are_local_to_their_routes :
    argument.stepRule? .statePrecessionSetup =
        some ([], .precessionSetup) /\
      argument.stepRule? .stateControlSetup =
        some ([], .controlSetup) /\
      argument.stepRule? .stateParitySetup =
        some ([], .paritySetup) /\
      argument.stepRule? .stateFitSetup =
        some ([], .fitSetup) /\
      argument.stepRule? .stateMomentSetup =
        some ([], .momentSetup) /\
      argument.stepRule? .stateRotationSetup =
        some ([], .rotationSetup) /\
      argument.stepRule? .stateModelSetup =
        some ([], .modelSetup) /\
      argument.stepRule? .stateExtensionSetup =
        some ([], .extensionSetup) := by
  decide

theorem proposal_rejoins_only_at_complete_assessment :
    ¬argument.ClaimReliesOnStep
        .apparatusResult .deriveProposalResult /\
      ¬argument.ClaimReliesOnStep
        .precessionResult .deriveProposalResult /\
      ¬argument.ClaimReliesOnStep
        .controlResult .deriveProposalResult /\
      argument.ClaimReliesOnStep
        .completeResult .deriveProposalResult := by
  decide

theorem experimental_dependency_chain_uses_predecessor_results :
    argument.ClaimReliesOnStep
        .precessionResult .deriveApparatusResult /\
      argument.ClaimReliesOnStep
        .controlResult .deriveApparatusResult /\
      argument.ClaimReliesOnStep
        .causalInfluenceResult .derivePrecessionResult /\
      argument.ClaimReliesOnStep
        .causalInfluenceResult .deriveControlResult /\
      argument.ClaimReliesOnStep
        .parityResult .derivePrecessionResult /\
      argument.ClaimReliesOnStep
        .parityResult .deriveControlResult /\
      argument.ClaimReliesOnStep
        .chargeResult .deriveParityResult /\
      argument.ClaimReliesOnStep
        .fitResult .derivePrecessionResult /\
      argument.ClaimReliesOnStep
        .momentResult .derivePrecessionResult /\
      argument.ClaimReliesOnStep
        .rotationResult .deriveMomentResult /\
      argument.ClaimReliesOnStep
        .modelResult .deriveFitResult /\
      argument.ClaimReliesOnStep
        .extensionResult .deriveApparatusResult := by
  decide

theorem parity_result_retains_physical_and_interpretive_bridges :
    argument.ClaimReliesOnJustification .parityResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .parityResult .interpretiveInference := by
  decide

theorem charge_result_retains_imported_input_and_open_time_reversal :
    argument.ClaimReliesOnJustification .chargeResult .importedResult ∧
      argument.ClaimReliesOnJustification .chargeResult .openObligation := by
  decide

theorem performed_influence_result_retains_observation_and_open_control_scope :
    argument.ClaimReliesOnJustification
        .causalInfluenceResult .paperDerivation ∧
      argument.ClaimReliesOnJustification
        .causalInfluenceResult .openObligation := by
  decide

theorem moment_result_retains_approximation_and_prospective_precision :
    argument.ClaimReliesOnJustification
        .momentResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification .momentResult .openObligation := by
  decide

theorem model_result_retains_proposal_and_approximate_nonuniqueness :
    argument.ClaimReliesOnJustification .modelResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .modelResult .controlledApproximation := by
  decide

theorem complete_result_retains_physical_imported_approximate_interpretive_and_open_inputs :
    argument.ClaimReliesOnJustification .completeResult .physicalPrinciple ∧
      argument.ClaimReliesOnJustification .completeResult .importedResult ∧
      argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .completeResult .interpretiveInference ∧
      argument.ClaimReliesOnJustification
        .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.GarwinLedermanWeinrich1957
