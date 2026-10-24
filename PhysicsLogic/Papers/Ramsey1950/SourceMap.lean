import PhysicsLogic.Logic.Route

/-!
# Ramsey 1950 Source Map

This auxiliary module records provenance, paper order, route dependencies, and
epistemic status for Ramsey's original separated-oscillating-fields article.
The route graph follows the actual calculation: pulse/free/pulse evolution,
spin-one-half and higher-spin magnetic specialization, resonance mechanism,
beam averaging, interpolation scope, pulse-strength and width extraction,
reported comparison, two distinct interpretations, scoped precision claims,
applications, and operational access.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ramsey1950

open PhysicsLogic.Logic

inductive Atom where
  | separatedFieldSetup
  | separatedEvolutionCalculation
  | establishedSeparatedFieldTransition
  | magneticMomentSpecializationSetup
  | magneticMomentSpecializationCalculation
  | establishedMagneticMomentSpecialization
  | velocityAveragingSetup
  | resonanceMechanismCalculation
  | establishedResonanceMechanism
  | velocityDistributionAverageCalculation
  | establishedVelocityAveragedResonance
  | intermediateIntervalAssessment
  | establishedApproximationAndInterpolationScope
  | torreyPeakOptimizationInput
  | pulseStrengthAndWidthCalculation
  | equationsTwentyThroughTwentyTwoFormula
  | establishedPulseStrengthAndWidths
  | empiricalComparisonSetup
  | empiricalComparisonCalculation
  | establishedEmpiricalComparison
  | resonanceOffsetInterpretationAssessment
  | establishedResonanceOffsetInterpretation
  | discrepancyInterpretationAssessment
  | establishedDiscrepancyInterpretation
  | fieldAveragingAndPrecisionAssessment
  | establishedFieldAveragingAndPrecision
  | spectroscopyApplicationAssessment
  | establishedSpectroscopyApplications
  | methodAdvantagesSetup
  | establishedIntermediateSplittingAccess
  | completeRamseyConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | separatedSetup
  | separatedCalculation
  | separatedResult
  | magneticSetup
  | magneticCalculation
  | magneticResult
  | averagingSetup
  | mechanismCalculation
  | mechanismResult
  | beamAverageCalculation
  | beamAverageResult
  | intervalAssessment
  | interpolationScopeResult
  | torreyOptimization
  | lineShapeCalculation
  | lineShapeFormula
  | lineShapeResult
  | empiricalSetup
  | empiricalCalculation
  | empiricalResult
  | offsetAssessment
  | offsetResult
  | discrepancyAssessment
  | discrepancyResult
  | precisionAssessment
  | precisionResult
  | applicationAssessment
  | applicationResult
  | accessSetup
  | accessResult
  | completeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateSeparatedSetup
  | supplySeparatedCalculation
  | deriveSeparatedResult
  | stateMagneticSetup
  | supplyMagneticCalculation
  | deriveMagneticResult
  | stateAveragingSetup
  | supplyMechanismCalculation
  | deriveMechanismResult
  | supplyBeamAverageCalculation
  | deriveBeamAverageResult
  | supplyIntervalAssessment
  | deriveInterpolationScope
  | importTorreyOptimization
  | supplyLineShapeCalculation
  | deriveLineShapeFormula
  | deriveLineShapeResult
  | stateEmpiricalSetup
  | supplyEmpiricalCalculation
  | deriveEmpiricalResult
  | supplyOffsetAssessment
  | deriveOffsetResult
  | supplyDiscrepancyAssessment
  | deriveDiscrepancyResult
  | supplyPrecisionAssessment
  | derivePrecisionResult
  | supplyApplicationAssessment
  | deriveApplicationResult
  | stateAccessSetup
  | deriveAccessResult
  | composeCompleteConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | separatedTransition
  | magneticMomentSpecialization
  | resonanceMechanism
  | velocityDistributionAverage
  | interpolationScope
  | pulseStrengthAndWidths
  | empiricalComparison
  | resonanceOffsetInterpretation
  | discrepancyInterpretation
  | fieldAveragingAndPrecision
  | spectroscopyApplications
  | operationalAccess
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | pulseFreePulseEvolution
  | spinHalfAndHigherSpinSpecialization
  | exactAndOffResonantMechanism
  | beamVelocityAverage
  | controlledInterpolationScope
  | pulseStrengthOptimizationAndWidths
  | reportedPotassiumComparison
  | probableMeanFieldOffsetInterpretation
  | probableLocalFieldWidthInterpretation
  | fieldAveragingAndPrecisionScope
  | noDriveSpectroscopyApplications
  | operationalSplittingAccess
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "N. F. Ramsey, A Molecular Beam Resonance Method with Separated Oscillating Fields, Physical Review 78 (1950) 695-699"
    locator := "journal " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def torreyOriginal (pages description : String) : SourceRef :=
  { work := "H. C. Torrey, Notes on Intensities of Radiofrequency Spectra, Physical Review 59 (1941) 293-299"
    locator := "journal " ++ pages ++ ": " ++ description
    relation := .normalizedStatement }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .separatedSetup .separatedFieldSetup .setupPremise
      [originalPaper "pp. 695-696"
        "a two-state beam crosses two matched oscillating-field regions separated by a drive-free fixed-field region; fixed dimensions make the selected pulse and free times inverse to velocity"],
    paperClaim .separatedCalculation .separatedEvolutionCalculation
      .intermediate
      [originalPaper "pp. 696-697, equations (1)-(12)"
        "retain the energy-valued laboratory Hamiltonian, common free-region energy basis, positive segment lengths, and constant molecular speed; supply the two pulse evolutions, actual chronological free propagator, three complex endpoint equations, and Born readout; derive the time-to-space mean reduction, detuning phase, successive amplitude, and equation (12)'s bounded one-velocity transition probability"
        .reconstructedStep],
    paperClaim .separatedResult .establishedSeparatedFieldTransition
      .mainConclusion
      [originalPaper "pp. 696-697, equations (1)-(12)"
        "the ordered pulse-free-pulse evolution retains equation (12)'s detuning, positive generalized pulse frequency, normalized mixing-angle coefficients, pulse-phase, derived free-region energy phase, selected one-velocity probability in [0,1], and complementary outcome; its unitary complex composition, calibrated source Schrodinger generator, and equation (9) space means are retained rather than supplied as the final probability"
        .normalizedStatement],

    paperClaim .magneticSetup .magneticMomentSpecializationSetup
      .setupPremise
      [originalPaper "p. 697, equation (13)"
        "select the spin-one-half magnetic-moment case with a weak perpendicular field rotating about the fixed field, together with a higher-spin case"],
    paperClaim .magneticCalculation .magneticMomentSpecializationCalculation
      .intermediate
      [originalPaper "p. 697, equation (13) and note 7"
        "specialize the transition probability to spin one-half and import Majorana's formula for the higher-spin extension"
        .reconstructedStep],
    paperClaim .magneticResult .establishedMagneticMomentSpecialization
      .mainConclusion
      [originalPaper "p. 697, equation (13)"
        "the spin-one-half magnetic-moment transition is calculated and the higher-spin extension is obtained through the stated Majorana formula"
        .normalizedStatement],

    paperClaim .averagingSetup .velocityAveragingSetup .setupPremise
      [originalPaper "pp. 695-697"
        "the positive-speed molecular beam distribution changes the interaction and free-evolution transit times at fixed apparatus lengths"],
    paperClaim .mechanismCalculation .resonanceMechanismCalculation
      .intermediate
      [originalPaper "pp. 695-697"
        "derive exact equality between drive and mean transition frequencies, zero free-evolution phase at every positive molecular velocity, and an off-resonant nonzero integer-cycle coincidence that fails at a distinct positive velocity"
        .reconstructedStep],
    paperClaim .mechanismResult .establishedResonanceMechanism
      .mainConclusion
      [originalPaper "pp. 695-697"
        "actual frequency equality yields all-speed zero-phase resonance, whereas a distinct drive frequency produces full-cycle reinforcement at one molecular speed but not a second"
        .normalizedStatement],

    paperClaim .beamAverageCalculation
      .velocityDistributionAverageCalculation .intermediate
      [originalPaper "p. 697, equations (14)-(18)"
        "identify every positive-speed response with the actual coherent two-state evolution, evaluate its normalized continuous beam integral, and supply explicit pointwise near-resonance and envelope-weighted far-dephasing estimates; the source gives no numerical error budget"
        .reconstructedStep],
    paperClaim .beamAverageResult .establishedVelocityAveragedResonance
      .mainConclusion
      [originalPaper "p. 697, equations (14)-(18) and Fig. 2"
        "derive a bounded exact beam probability and separately controlled, inhabited near/far frequency sweeps; equation (14) gives printed equation (17), while equation (15) gives a doubled final harmonic that is retained separately from the half harmonic literally printed in equation (18)"
        .normalizedStatement],

    paperClaim .intervalAssessment .intermediateIntervalAssessment
      .intermediate
      [originalPaper "p. 697, discussion of Fig. 2"
        "the middle-frequency part is interpolated because neither limiting approximation is valid there"
        .normalizedStatement],
    paperClaim .interpolationScopeResult
      .establishedApproximationAndInterpolationScope .mainConclusion
      [originalPaper "p. 697, equations (14)-(18) and Fig. 2"
        "the calculated near and far regimes remain distinct from the explicitly interpolated middle interval"
        .normalizedStatement],

    paperClaim .torreyOptimization .torreyPeakOptimizationInput .intermediate
      [torreyOriginal "pp. 295-296, equations (7)-(9); p. 299, Appendix II"
        "import the peak-response maximum at an unrounded beta_0; the asymptotic stationary-point calculation reports 1.200 pi, not an exact symbolic equality",
       originalPaper "p. 698, equations (19)-(20)"
        "Torrey's beta_0 equals twice Ramsey's pulse area" .normalizedStatement],
    paperClaim .lineShapeCalculation .pulseStrengthAndWidthCalculation
      .intermediate
      [originalPaper "pp. 697-698, equations (19)-(22) and Figs. 1-2"
        "retain the printed prescriptions, a separately supplied response-error budget for rounding, and positive central FWHM and peak-height comparisons of the actual near-response integral; numerical validation is not a proof supplied by the original paper"
        .reconstructedStep,
       originalPaper "pp. 697-698, Fig. 2 and equation (22)"
        "supply the first positive strict side maximum with an intervening valley; separately complete a continuous bounded broad background whose far tails agree with the derived equation (15), with actual FWHM, frequency calibration, and explicit nominal-width errors; this is not a unique calculated interpolation or an unconditional identification with literal equation (18)"
        .reconstructedStep,
       originalPaper "pp. 698-699, equation (22) and conventional-width comparison"
        "retain both errors between nominal coefficients and actual widths of the calculated profiles; transferring the comparison requires an explicitly resolved error margin, and a ratio bound requires a positive reference lower bound; these are validation controls, not historical uncertainties"
        .reconstructedStep],
    paperClaim .lineShapeFormula .equationsTwentyThroughTwentyTwoFormula
      .intermediate
      [originalPaper "pp. 697-698, equations (20)-(22)"
        "retain the printed 0.600 pi and 0.200 pulse-area values, identify the selected area with 2 b l/alpha from the actual coupling and beam geometry, and retain the 0.64 alpha/L, 1.23 alpha/L, and 1.4 alpha/l width formulas"
        .normalizedStatement,
       originalPaper "p. 695, Fig. 1 caption; p. 698, equations (20)-(21)"
        "retain equation (21)'s literal 0.200 separately from the caption's one-third field, which gives pulse area 0.200 pi at the selected 0.600 pi setting"
        .normalizedStatement,
       originalPaper "p. 697, Fig. 2; p. 698, equation (22)"
        "retain Figure 2's 0.65, 1.22, and 1.4 separately from equation (22)'s 0.64, 1.23, and 1.4; the first two multiply alpha/L, while the broad label multiplies alpha/l"
        .normalizedStatement],
    paperClaim .lineShapeResult .establishedPulseStrengthAndWidths
      .mainConclusion
      [originalPaper "pp. 697-698, equations (19)-(22)"
        "transfer the imported unrounded optimizer and derive a bounded near-optimality claim for the calibrated selected pulse; retain actual response FWHM and peak-height comparisons without identifying a rounded prescription with an exact optimizer or linewidth with usable precision"
        .normalizedStatement,
       originalPaper "p. 698, paragraph after equation (20); equation (19)"
        "reconstruct slower-molecule selection from the actual sin-squared transition probability and normalized incident beam; distinguish the selected speed law, its positive-field limit, and regime-qualified relative enhancement from the independently calculated width comparison; zero drive is not a conditioned beam"
        .reconstructedStep,
       originalPaper "pp. 697-698, equations (14), (17), (19), (22) and the paragraph after (20)"
        "normalize the near-response fringe by its positive peak to obtain the transition-selected cosine-squared interference average; the calculated near-model weak-field limit retains this phase average but finite detuning can leave the near regime as the coupling decreases; positive peak normalization preserves an independently established FWHM, and an absolute approximation error is divided by the specified reference peak without establishing an exact-profile width"
        .reconstructedStep,
       originalPaper "pp. 697-698, Fig. 2 and equations (15), (18), (22)"
        "transport the resolved side peak by alpha/L; retain the completed broad-background FWHM but inherit exact-response error control only in the far domain; agreement with the literal printed equation (18) still requires its separate harmonic condition"
        .reconstructedStep,
       torreyOriginal "pp. 294-296, equations (4)-(12)"
        "the conventional comparison is a single-region two-level response with a cyclic-frequency scale, actual FWHM calculation, and separate rounded 1.072 transit-width coefficient",
       originalPaper "pp. 698-699, width and precision comparisons"
        "the retained near and conventional calculated profiles carry both numerical width errors; conditional follow-up deductions propagate them, without identifying these profiles with the exact coherent response or empirical linewidths"
        .reconstructedStep],

    paperClaim .empiricalSetup .empiricalComparisonSetup .setupPremise
      [originalPaper "p. 698, Fig. 3 and Table I"
        "Kusch's potassium observation uses a 24 cm region separation, 2.5 cm interaction regions, and 4.3 times 10^4 cm/sec most-probable molecular speed"],
    paperClaim .empiricalCalculation .empiricalComparisonCalculation
      .evidence
      [originalPaper "p. 698, Fig. 3 and Table I"
        "compare the theoretical 1.16, 2.2, and 24.0 kc widths with the independent observed 1.2, 2.3, and 30.0 kc potassium widths, retaining the independently printed apparatus values and cycle-to-kilocycle conversion"
        .reconstructedStep],
    paperClaim .empiricalResult .establishedEmpiricalComparison
      .mainConclusion
      [originalPaper "p. 698, Fig. 3 and Table I"
        "the two narrow widths agree closely but inexactly, while (30.0 - 24.0) / 30.0 = 0.20 is the reported observed-normalized broad-width discrepancy"
        .normalizedStatement,
       originalPaper "p. 698, discussion following Table I"
        "the reported broad-to-central observed width ratio is 30.0 / 1.2 = 25, so about twentyfold narrowing is experiment-specific and not exactly twenty"
        .normalizedStatement],

    paperClaim .offsetAssessment .resonanceOffsetInterpretationAssessment
      .intermediate
      [originalPaper "p. 698, discussion before Table I"
        "presumably attribute the sharp-versus-broad offset to different mean fields in the intermediate and wire-vicinity regions, without establishing causation"],
    paperClaim .offsetResult .establishedResonanceOffsetInterpretation
      .intermediate
      [originalPaper "p. 698, discussion before Table I"
        "retain the observed offset together with its probable but unestablished mean-field interpretation"
        .normalizedStatement],
    paperClaim .discrepancyAssessment .discrepancyInterpretationAssessment
      .intermediate
      [originalPaper "p. 698, discussion after Table I"
        "probably attribute the separate broad-width discrepancy to local field-strength variation near the wires, without establishing causation"],
    paperClaim .discrepancyResult .establishedDiscrepancyInterpretation
      .intermediate
      [originalPaper "p. 698, discussion after Table I"
        "retain the broad-width discrepancy together with its distinct probable but unestablished local-field interpretation"
        .normalizedStatement],

    paperClaim .precisionAssessment .fieldAveragingAndPrecisionAssessment
      .intermediate
      [originalPaper "pp. 698-699"
        "supply common total magnetic length, a finite-pulse geometry allowance and a nominal-ratio validation budget, and the experiment-specific assessment; derive rather than assume the qualified width comparison and longitudinal response invariance"
        .reconstructedStep,
       originalPaper "pp. 695-696, short entrance/exit regions and the l, L, l sequence"
        "distinguish the free interval L from total magnetic length L+2l; explicit error budgets are validation controls, not historical error bars"
        .reconstructedStep],
    paperClaim .precisionResult .establishedFieldAveragingAndPrecision
      .mainConclusion
      [originalPaper "pp. 698-699"
        "the source's 0.6 comparison is a qualified nominal-width ratio, not exact equality: 0.64/1.072 is 40/67, with an explicit finite-pulse length allowance; common-basis longitudinal profiles preserve the full coherent and velocity-averaged response, but transverse mixing has no unconditional mean-field identity and observed gain is not universal"
        .normalizedStatement],

    paperClaim .applicationAssessment .spectroscopyApplicationAssessment
      .intermediate
      [originalPaper "p. 699"
        "state high-frequency convenience, no-drive-region spectroscopy, and the proposed neutron-in-magnetized-iron use"],
    paperClaim .applicationResult .establishedSpectroscopyApplications
      .mainConclusion
      [originalPaper "p. 699"
        "the method accesses a no-drive-region splitting and supports the proposed, not completed, neutron application"
        .normalizedStatement],

    paperClaim .accessSetup .methodAdvantagesSetup .setupPremise
      [originalPaper "pp. 695-699"
        "the directed procedure, implementing apparatus, and agent access are available"],
    paperClaim .accessResult .establishedIntermediateSplittingAccess
      .mainConclusion
      [originalPaper "p. 699"
        "the separated-field procedure makes the intermediate-region mean splitting operationally accessible"
        .normalizedStatement],

    paperClaim .completeConclusion .completeRamseyConclusion .mainConclusion
      [originalPaper "pp. 695-699"
        "the magnetic specialization, two interpretations, precision scope, application scope, and operational access complete the paper's qualified argument"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSeparatedSetup, premises := [],
      conclusion := .separatedSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySeparatedCalculation, premises := [],
      conclusion := .separatedCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveSeparatedResult,
      premises := [.separatedSetup, .separatedCalculation],
      conclusion := .separatedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMagneticSetup, premises := [],
      conclusion := .magneticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMagneticCalculation, premises := [],
      conclusion := .magneticCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveMagneticResult,
      premises := [.separatedResult, .magneticSetup, .magneticCalculation],
      conclusion := .magneticResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateAveragingSetup, premises := [],
      conclusion := .averagingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMechanismCalculation, premises := [],
      conclusion := .mechanismCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveMechanismResult,
      premises := [.separatedResult, .averagingSetup, .mechanismCalculation],
      conclusion := .mechanismResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyBeamAverageCalculation, premises := [],
      conclusion := .beamAverageCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveBeamAverageResult,
      premises := [.mechanismResult, .beamAverageCalculation],
      conclusion := .beamAverageResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyIntervalAssessment, premises := [],
      conclusion := .intervalAssessment, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveInterpolationScope,
      premises := [.beamAverageResult, .intervalAssessment],
      conclusion := .interpolationScopeResult, inference := .approximation,
      justification := .controlledApproximation },

    { id := .importTorreyOptimization, premises := [],
      conclusion := .torreyOptimization, inference := .introduce,
      justification := .importedResult },
    { id := .supplyLineShapeCalculation, premises := [],
      conclusion := .lineShapeCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveLineShapeFormula,
      premises := [.interpolationScopeResult, .lineShapeCalculation],
      conclusion := .lineShapeFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveLineShapeResult,
      premises := [.interpolationScopeResult, .lineShapeCalculation,
        .lineShapeFormula, .torreyOptimization],
      conclusion := .lineShapeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateEmpiricalSetup, premises := [],
      conclusion := .empiricalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyEmpiricalCalculation, premises := [],
      conclusion := .empiricalCalculation, inference := .evidentialSupport,
      justification := .deferredCalculation },
    { id := .deriveEmpiricalResult,
      premises := [.lineShapeResult, .empiricalSetup, .empiricalCalculation],
      conclusion := .empiricalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyOffsetAssessment, premises := [],
      conclusion := .offsetAssessment, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveOffsetResult,
      premises := [.empiricalResult, .offsetAssessment],
      conclusion := .offsetResult, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyDiscrepancyAssessment, premises := [],
      conclusion := .discrepancyAssessment, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveDiscrepancyResult,
      premises := [.empiricalResult, .discrepancyAssessment],
      conclusion := .discrepancyResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .supplyPrecisionAssessment, premises := [],
      conclusion := .precisionAssessment, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePrecisionResult,
      premises := [.lineShapeResult, .empiricalResult, .precisionAssessment],
      conclusion := .precisionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .supplyApplicationAssessment, premises := [],
      conclusion := .applicationAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveApplicationResult,
      premises := [.separatedResult, .applicationAssessment],
      conclusion := .applicationResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .stateAccessSetup, premises := [],
      conclusion := .accessSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveAccessResult, premises := [.accessSetup],
      conclusion := .accessResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .composeCompleteConclusion,
      premises := [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult],
      conclusion := .completeConclusion, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSeparatedSetup =>
      [originalPaper "pp. 695-696"
        "state the selected two-state and ordered separated-field setup"
        .reconstructedStep]
  | .supplySeparatedCalculation =>
      [originalPaper "pp. 696-697, equations (1)-(12)"
        "supply the pulse/free/pulse evolution calculation with equation (12)'s selected probability formula"
        .reconstructedStep]
  | .deriveSeparatedResult =>
      [originalPaper "pp. 696-697"
        "apply the evolution calculation and retain equation (12) at the selected velocity"
        .reconstructedStep]
  | .stateMagneticSetup =>
      [originalPaper "p. 697, equation (13)"
        "state the spin-one-half field geometry and higher-spin target"
        .reconstructedStep]
  | .supplyMagneticCalculation =>
      [originalPaper "p. 697, equation (13) and note 7"
        "supply the magnetic-moment specialization and imported Majorana extension"
        .reconstructedStep]
  | .deriveMagneticResult =>
      [originalPaper "p. 697"
        "apply the specialization to the established one-velocity transition"
        .reconstructedStep]
  | .stateAveragingSetup =>
      [originalPaper "pp. 695-697"
        "state the beam distribution and its transit-time variation"
        .reconstructedStep]
  | .supplyMechanismCalculation =>
      [originalPaper "pp. 695-697"
        "supply the exact- and off-resonant reinforcement calculation"
        .reconstructedStep]
  | .deriveMechanismResult =>
      [originalPaper "pp. 695-697"
        "apply the resonance calculation to the established transition and beam setup"
        .reconstructedStep]
  | .supplyBeamAverageCalculation =>
      [originalPaper "p. 697, equations (14)-(18)"
        "supply the all-speed coherent readout and numerical integral evaluation, together with explicit near/far error estimates for the source's two limiting arguments"
        .reconstructedStep]
  | .deriveBeamAverageResult =>
      [originalPaper "p. 697, Fig. 2"
        "derive normalized exact averaging and the two controlled frequency sweeps; retain the printed-versus-derived equation (18) harmonic discrepancy"
        .reconstructedStep]
  | .supplyIntervalAssessment =>
      [originalPaper "p. 697, discussion of Fig. 2"
        "state that the middle interval is interpolated, not calculated"
        .normalizedStatement]
  | .deriveInterpolationScope =>
      [originalPaper "p. 697"
        "combine the limiting calculations with the middle-interval qualification"
        .reconstructedStep]
  | .importTorreyOptimization =>
      [torreyOriginal "pp. 295-296, equations (7)-(9); p. 299, Appendix II"
        "the imported optimization concerns the response integral; its printed parameter is numerical",
       originalPaper "p. 698, equations (19)-(20)"
        "change the parameter convention beta_0 = 2 a" .reconstructedStep]
  | .supplyLineShapeCalculation =>
      [originalPaper "pp. 697-698, equations (19)-(22)"
        "supply pulse-strength response error controls, actual near-profile FWHM, the first resolved subsidiary peak, a separately completed broad background constrained by derived equation-(15) tails, and nominal width calculations"
        .reconstructedStep,
       torreyOriginal "p. 296, equations (11) and (14)"
        "half-width denotes full width at half maximum: the Lorentzian example has width 2 b_pq"]
  | .deriveLineShapeFormula =>
      [originalPaper "pp. 697-698, equations (20)-(22)"
        "project the printed pulse-area and three width formulas from the scoped line-shape calculation"
        .reconstructedStep,
       originalPaper "p. 695, Fig. 1 caption; p. 698, equation (21)"
        "the same selected pulse gives 0.200 pi under the caption's one-third coupling and 0.200 under the printed equation; retain their distinction"
        .reconstructedStep]
  | .deriveLineShapeResult =>
      [originalPaper "pp. 697-698"
        "combine the independent imported Torrey maximum with response-error control and scoped line-shape calculations; derive the named structure outputs from actual peak and completion predicates, retaining the printed formulas without calculating a unique middle interval"
        .reconstructedStep]
  | .stateEmpiricalSetup =>
      [originalPaper "p. 698, Fig. 3"
        "state Kusch's potassium observation setup"
        .reconstructedStep]
  | .supplyEmpiricalCalculation =>
      [originalPaper "p. 698, Fig. 3 and Table I"
        "supply the calculated-observed curve and width comparison"
        .reconstructedStep]
  | .deriveEmpiricalResult =>
      [originalPaper "p. 698"
        "apply the comparison to the calculated line shape and observation"
        .reconstructedStep]
  | .supplyOffsetAssessment =>
      [originalPaper "p. 698, discussion before Table I"
        "state the probable mean-field explanation of the frequency offset"
        .normalizedStatement]
  | .deriveOffsetResult =>
      [originalPaper "p. 698"
        "retain the observed offset with its non-established interpretation"
        .reconstructedStep]
  | .supplyDiscrepancyAssessment =>
      [originalPaper "p. 698, discussion after Table I"
        "state the probable local-field explanation of the broad-width discrepancy"
        .normalizedStatement]
  | .deriveDiscrepancyResult =>
      [originalPaper "p. 698"
        "retain the broad-width discrepancy with its separate interpretation"
        .reconstructedStep]
  | .supplyPrecisionAssessment =>
      [originalPaper "pp. 698-699"
        "supply common physical magnetic length and explicit finite-pulse and nominal-ratio validation budgets, with the experiment-specific assessment"
        .reconstructedStep]
  | .derivePrecisionResult =>
      [originalPaper "pp. 698-699"
        "derive the qualified nominal-width ratio from the line-shape coefficients and length data, alongside the separate longitudinal and experimental deductions"
        .reconstructedStep,
       torreyOriginal "p. 296, equations (11)-(12)"
        "the rounded 1.072 coefficient and Ramsey's 0.64 coefficient yield 40/67 at a common effective length, not exact 0.6"]
  | .supplyApplicationAssessment =>
      [originalPaper "p. 699"
        "state the high-frequency, no-drive, and proposed-neutron applications"
        .normalizedStatement]
  | .deriveApplicationResult =>
      [originalPaper "p. 699"
        "retain the proposed rather than completed neutron application"
        .reconstructedStep]
  | .stateAccessSetup =>
      [originalPaper "pp. 695-699"
        "state the procedure, apparatus, and agent-access inputs"
        .reconstructedStep]
  | .deriveAccessResult =>
      [originalPaper "p. 699"
        "derive operational access to the intermediate mean splitting"
        .reconstructedStep]
  | .composeCompleteConclusion =>
      [originalPaper "pp. 695-699"
        "compose the terminal routes without broadening their scope"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def separatedTransitionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .separatedTransition, kind := .pulseFreePulseEvolution
    dependsOn := []
    steps := [.stateSeparatedSetup, .supplySeparatedCalculation,
      .deriveSeparatedResult]
    outputs := [.separatedResult] }

def magneticMomentSpecializationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magneticMomentSpecialization,
    kind := .spinHalfAndHigherSpinSpecialization
    dependsOn := [.separatedTransition]
    steps := [.stateMagneticSetup, .supplyMagneticCalculation,
      .deriveMagneticResult]
    outputs := [.magneticResult] }

def resonanceMechanismRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .resonanceMechanism, kind := .exactAndOffResonantMechanism
    dependsOn := [.separatedTransition]
    steps := [.stateAveragingSetup, .supplyMechanismCalculation,
      .deriveMechanismResult]
    outputs := [.mechanismResult] }

def velocityDistributionAverageRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .velocityDistributionAverage, kind := .beamVelocityAverage
    dependsOn := [.resonanceMechanism]
    steps := [.supplyBeamAverageCalculation, .deriveBeamAverageResult]
    outputs := [.beamAverageResult] }

def interpolationScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .interpolationScope, kind := .controlledInterpolationScope
    dependsOn := [.velocityDistributionAverage]
    steps := [.supplyIntervalAssessment, .deriveInterpolationScope]
    outputs := [.interpolationScopeResult] }

def pulseStrengthAndWidthsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pulseStrengthAndWidths,
    kind := .pulseStrengthOptimizationAndWidths
    dependsOn := [.interpolationScope]
    steps := [.importTorreyOptimization, .supplyLineShapeCalculation, .deriveLineShapeFormula,
      .deriveLineShapeResult]
    outputs := [.lineShapeResult] }

def empiricalComparisonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .empiricalComparison, kind := .reportedPotassiumComparison
    dependsOn := [.pulseStrengthAndWidths]
    steps := [.stateEmpiricalSetup, .supplyEmpiricalCalculation,
      .deriveEmpiricalResult]
    outputs := [.empiricalResult] }

def resonanceOffsetInterpretationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .resonanceOffsetInterpretation,
    kind := .probableMeanFieldOffsetInterpretation
    dependsOn := [.empiricalComparison]
    steps := [.supplyOffsetAssessment, .deriveOffsetResult]
    outputs := [.offsetResult] }

def discrepancyInterpretationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .discrepancyInterpretation,
    kind := .probableLocalFieldWidthInterpretation
    dependsOn := [.empiricalComparison]
    steps := [.supplyDiscrepancyAssessment, .deriveDiscrepancyResult]
    outputs := [.discrepancyResult] }

def fieldAveragingAndPrecisionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fieldAveragingAndPrecision,
    kind := .fieldAveragingAndPrecisionScope
    dependsOn := [.pulseStrengthAndWidths, .empiricalComparison]
    steps := [.supplyPrecisionAssessment, .derivePrecisionResult]
    outputs := [.precisionResult] }

def spectroscopyApplicationsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .spectroscopyApplications, kind := .noDriveSpectroscopyApplications
    dependsOn := [.separatedTransition]
    steps := [.supplyApplicationAssessment, .deriveApplicationResult]
    outputs := [.applicationResult] }

def operationalAccessRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .operationalAccess, kind := .operationalSplittingAccess
    dependsOn := []
    steps := [.stateAccessSetup, .deriveAccessResult]
    outputs := [.accessResult] }

def completeScopedResultRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment
    dependsOn := [.magneticMomentSpecialization,
      .resonanceOffsetInterpretation,
      .discrepancyInterpretation, .fieldAveragingAndPrecision,
      .spectroscopyApplications, .operationalAccess]
    steps := [.composeCompleteConclusion]
    outputs := [.completeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [separatedTransitionRoute, magneticMomentSpecializationRoute,
    resonanceMechanismRoute,
    velocityDistributionAverageRoute, interpolationScopeRoute,
    pulseStrengthAndWidthsRoute, empiricalComparisonRoute,
    resonanceOffsetInterpretationRoute, discrepancyInterpretationRoute,
    fieldAveragingAndPrecisionRoute, spectroscopyApplicationsRoute,
    operationalAccessRoute, completeScopedResultRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Ramsey's 1950 separated-oscillating-fields argument"
    sources := [originalPaper "pp. 695-699" "complete article"]
    claims := claims
    steps := steps
    mainConclusion := .completeConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    separatedTransitionRoute.dependsOn = [] /\
      magneticMomentSpecializationRoute.dependsOn = [.separatedTransition] /\
      resonanceMechanismRoute.dependsOn = [.separatedTransition] /\
      velocityDistributionAverageRoute.dependsOn = [.resonanceMechanism] /\
      interpolationScopeRoute.dependsOn = [.velocityDistributionAverage] /\
      pulseStrengthAndWidthsRoute.dependsOn = [.interpolationScope] /\
      empiricalComparisonRoute.dependsOn = [.pulseStrengthAndWidths] /\
      resonanceOffsetInterpretationRoute.dependsOn = [.empiricalComparison] /\
      discrepancyInterpretationRoute.dependsOn = [.empiricalComparison] /\
      fieldAveragingAndPrecisionRoute.dependsOn =
        [.pulseStrengthAndWidths, .empiricalComparison] /\
      spectroscopyApplicationsRoute.dependsOn = [.separatedTransition] /\
      operationalAccessRoute.dependsOn = [] /\
      completeScopedResultRoute.dependsOn =
        [.magneticMomentSpecialization, .resonanceOffsetInterpretation,
          .discrepancyInterpretation, .fieldAveragingAndPrecision,
          .spectroscopyApplications, .operationalAccess] := by
  decide

theorem local_setups_are_independent_hypotheses :
    argument.stepRule? .stateSeparatedSetup =
        some ([], .separatedSetup) /\
      argument.stepRule? .stateAveragingSetup =
        some ([], .averagingSetup) /\
      argument.stepRule? .stateMagneticSetup =
        some ([], .magneticSetup) /\
      argument.stepRule? .stateEmpiricalSetup =
        some ([], .empiricalSetup) /\
      argument.stepRule? .stateAccessSetup =
        some ([], .accessSetup) := by
  decide

theorem calculation_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .supplySeparatedCalculation =
        some ([], .separatedCalculation) /\
      argument.stepRule? .supplyMechanismCalculation =
        some ([], .mechanismCalculation) /\
      argument.stepRule? .supplyMagneticCalculation =
        some ([], .magneticCalculation) /\
      argument.stepRule? .supplyBeamAverageCalculation =
        some ([], .beamAverageCalculation) /\
      argument.stepRule? .supplyIntervalAssessment =
        some ([], .intervalAssessment) /\
      argument.stepRule? .supplyLineShapeCalculation =
        some ([], .lineShapeCalculation) /\
      argument.stepRule? .importTorreyOptimization =
        some ([], .torreyOptimization) /\
      argument.stepRule? .supplyEmpiricalCalculation =
        some ([], .empiricalCalculation) /\
      argument.stepRule? .supplyOffsetAssessment =
        some ([], .offsetAssessment) /\
      argument.stepRule? .supplyDiscrepancyAssessment =
        some ([], .discrepancyAssessment) /\
      argument.stepRule? .supplyPrecisionAssessment =
        some ([], .precisionAssessment) /\
      argument.stepRule? .supplyApplicationAssessment =
        some ([], .applicationAssessment) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveSeparatedResult =
        some ([.separatedSetup, .separatedCalculation], .separatedResult) /\
      argument.stepRule? .deriveMechanismResult =
        some ([.separatedResult, .averagingSetup, .mechanismCalculation],
          .mechanismResult) /\
      argument.stepRule? .deriveMagneticResult =
        some ([.separatedResult, .magneticSetup, .magneticCalculation],
          .magneticResult) /\
      argument.stepRule? .deriveBeamAverageResult =
        some ([.mechanismResult, .beamAverageCalculation],
          .beamAverageResult) /\
      argument.stepRule? .deriveInterpolationScope =
        some ([.beamAverageResult, .intervalAssessment],
          .interpolationScopeResult) /\
      argument.stepRule? .deriveLineShapeResult =
        some ([.interpolationScopeResult, .lineShapeCalculation,
          .lineShapeFormula, .torreyOptimization],
          .lineShapeResult) /\
      argument.stepRule? .deriveEmpiricalResult =
        some ([.lineShapeResult, .empiricalSetup, .empiricalCalculation],
          .empiricalResult) /\
      argument.stepRule? .deriveOffsetResult =
        some ([.empiricalResult, .offsetAssessment], .offsetResult) /\
      argument.stepRule? .deriveDiscrepancyResult =
        some ([.empiricalResult, .discrepancyAssessment],
          .discrepancyResult) /\
      argument.stepRule? .derivePrecisionResult =
        some ([.lineShapeResult, .empiricalResult, .precisionAssessment],
          .precisionResult) /\
      argument.stepRule? .deriveApplicationResult =
        some ([.separatedResult, .applicationAssessment],
          .applicationResult) := by
  decide

theorem line_shape_result_retains_equations_twenty_through_twenty_two_formula :
    argument.stepRule? .deriveLineShapeFormula =
        some ([.interpolationScopeResult, .lineShapeCalculation],
          .lineShapeFormula) /\
      argument.stepRule? .deriveLineShapeResult =
        some ([.interpolationScopeResult, .lineShapeCalculation,
          .lineShapeFormula, .torreyOptimization], .lineShapeResult) := by
  decide

theorem access_and_complete_steps_apply_exact_inputs :
    argument.stepRule? .deriveAccessResult =
        some ([.accessSetup], .accessResult) /\
      argument.stepRule? .composeCompleteConclusion =
        some ([.magneticResult, .offsetResult, .discrepancyResult,
          .precisionResult, .applicationResult, .accessResult],
          .completeConclusion) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .magneticResult .deriveSeparatedResult /\
      argument.ClaimReliesOnStep .mechanismResult .deriveSeparatedResult /\
      argument.ClaimReliesOnStep
        .beamAverageResult .deriveMechanismResult /\
      argument.ClaimReliesOnStep
        .interpolationScopeResult .deriveBeamAverageResult /\
      argument.ClaimReliesOnStep
        .lineShapeResult .deriveInterpolationScope /\
      argument.ClaimReliesOnStep
        .empiricalResult .deriveLineShapeResult /\
      argument.ClaimReliesOnStep
        .offsetResult .deriveEmpiricalResult /\
      argument.ClaimReliesOnStep
        .discrepancyResult .deriveEmpiricalResult /\
      argument.ClaimReliesOnStep
        .precisionResult .deriveLineShapeResult /\
      argument.ClaimReliesOnStep
        .precisionResult .deriveEmpiricalResult /\
      argument.ClaimReliesOnStep
        .applicationResult .deriveSeparatedResult /\
      argument.ClaimReliesOnStep
        .completeConclusion .deriveOffsetResult /\
      argument.ClaimReliesOnStep
        .completeConclusion .deriveMagneticResult /\
      argument.ClaimReliesOnStep
        .completeConclusion .deriveDiscrepancyResult /\
      argument.ClaimReliesOnStep
        .completeConclusion .derivePrecisionResult /\
      argument.ClaimReliesOnStep
        .completeConclusion .deriveApplicationResult /\
      argument.ClaimReliesOnStep
        .completeConclusion .deriveAccessResult := by
  decide

theorem middle_interval_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
      .interpolationScopeResult .controlledApproximation := by
  decide

theorem magnetic_specialization_retains_imported_majorana_status :
    argument.ClaimReliesOnJustification
      .magneticResult .importedResult := by
  decide

theorem resonance_offset_explanation_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .offsetResult .interpretiveInference := by
  decide

theorem discrepancy_explanation_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .discrepancyResult .interpretiveInference := by
  decide

theorem neutron_application_retains_author_expectation_status :
    argument.ClaimReliesOnJustification
      .applicationResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.Ramsey1950
