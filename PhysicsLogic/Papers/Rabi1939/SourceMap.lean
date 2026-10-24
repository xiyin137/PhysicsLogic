import PhysicsLogic.Logic.Route

/-!
# Rabi et al. 1939 Source Map

This auxiliary module records provenance, paper order, route dependencies, and
epistemic status for the complete molecular-beam resonance paper. Physical
semantics and checked deductions remain in `PhysicsLogic.Papers.Rabi1939`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rabi1939

open PhysicsLogic.Logic

inductive Atom where
  | resonanceDynamicsSetup
  | resonanceDynamicsCalculation
  | resonanceFormula
  | normalizedDrivenTransitionOutcomes
  | oscillatingSignedMomentAmbiguity
  | establishedResonanceDynamics
  | beamReadoutSetup
  | beamReadoutCalculation
  | molecularBeamForceSetup
  | molecularBeamForceCalculation
  | establishedMolecularBeamReduction
  | establishedBeamResonanceReadout
  | calibratedObservationSetup
  | calibrationAndObservationCalculation
  | establishedCalibratedResonanceObservation
  | nuclearMomentInferenceSetup
  | nuclearMomentInferenceCalculation
  | nuclearMomentFormula
  | establishedNuclearMoments
  | li7FormulaSetup
  | establishedLi7MomentRepresentation
  | molecularHighFieldSetup
  | molecularInteractionCalculation
  | establishedMolecularMomentPrecision
  | reportedPrecisionAssessment
  | tentativeLineShiftAssessment
  | precisionCalculationAssessment
  | lineShapeOpenScope
  | methodLimitationScope
  | establishedPrecisionScope
  | directHyperfineComparison
  | alternativeInterpretationScope
  | unresolvedComparisonScope
  | modelComparisonScope
  | establishedQualifiedDiscussion
  | completeRabiConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | dynamicsSetup
  | dynamicsCalculation
  | dynamicsFormula
  | dynamicsProbability
  | dynamicsSignAmbiguity
  | dynamicsResult
  | readoutSetup
  | readoutCalculation
  | forceSetup
  | forceCalculation
  | forceReduction
  | readoutResult
  | observationSetup
  | observationCalculation
  | observationResult
  | momentSetup
  | momentCalculation
  | momentFormula
  | momentResult
  | representationSetup
  | representationResult
  | molecularSetup
  | molecularCalculation
  | molecularPrecision
  | reportedPrecision
  | tentativeShiftAssessment
  | precisionAssessment
  | lineShapeScope
  | methodScope
  | precisionResult
  | directComparison
  | alternativeInterpretation
  | unresolvedComparison
  | modelComparison
  | discussionResult
  | completeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateDynamicsSetup
  | supplyDynamicsCalculation
  | retainResonanceFormula
  | deriveNormalizedTransitionProbability
  | deriveOscillatingSignedMomentAmbiguity
  | deriveDynamicsResult
  | stateReadoutSetup
  | supplyReadoutCalculation
  | stateMolecularBeamForceSetup
  | supplyMolecularBeamForceCalculation
  | deriveMolecularBeamReduction
  | deriveReadoutResult
  | stateObservationSetup
  | supplyObservationCalculation
  | deriveObservationResult
  | stateMomentSetup
  | supplyMomentCalculation
  | retainNuclearMomentFormula
  | deriveMomentResult
  | stateRepresentationSetup
  | deriveRepresentationResult
  | stateMolecularHighFieldSetup
  | supplyMolecularInteractionCalculation
  | deriveMolecularMomentPrecision
  | stateReportedPrecision
  | stateTentativeShiftAssessment
  | statePrecisionAssessment
  | stateLineShapeScope
  | stateMethodScope
  | derivePrecisionResult
  | stateDirectComparison
  | stateAlternativeInterpretation
  | stateUnresolvedComparison
  | stateModelComparison
  | deriveDiscussionResult
  | composeCompleteConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | resonantTransitionDynamics
  | beamRefocusingReadout
  | calibratedObservation
  | isotopeMomentInference
  | precisionAndMethodScope
  | qualifiedDiscussion
deriving DecidableEq, Repr

inductive RouteKind where
  | larmorAndDrivenTransition
  | gradientRefocusingAndIntensityMinimum
  | alignedCalibratedFieldScan
  | crossMoleculeAssignmentAndMomentExtraction
  | precisionLineShapeAndMethodLimits
  | openComparisonWithHyperfineTheory
deriving DecidableEq, Repr

def originalPaper
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "I. I. Rabi, S. Millman, P. Kusch, and J. R. Zacharias, The Molecular Beam Resonance Method for Measuring Nuclear Magnetic Moments, Physical Review 55 (1939) 526-535"
    locator := "journal " ++ pages ++ ": " ++ description
    relation := relation }

def majoranaOriginal (description : String) : SourceRef :=
  { work := "Ettore Majorana, Atomi orientati in campo magnetico variabile, Il Nuovo Cimento 9 (1932) 43-50"
    locator := "journal pp. 44-46, equation (4): " ++ description
    relation := .reconstructedStep }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .dynamicsSetup .resonanceDynamicsSetup .setupPremise
      [originalPaper "pp. 526-528"
        "a magnetic system in a known homogeneous field is subjected to a weak transverse radiofrequency field"],
    paperClaim .dynamicsCalculation .resonanceDynamicsCalculation
      .intermediate
      [originalPaper "pp. 527-529, equations (1)-(3)"
        "calculate Larmor precession and the auxiliary spin-half response with the same moment-to-spin ratio; a distinct finite-sublevel kernel gives the higher-spin transitions and resonance selectivity"
        .reconstructedStep,
       majoranaOriginal "retain all four denominator factorials and the plus sign in j+m-r; the 1939 omitted factorial and the 1937 changed sign remain distinct printed-expression diagnostics, not silently corrected source claims"],
    paperClaim .dynamicsFormula .resonanceFormula .intermediate
      [originalPaper "pp. 527-529, equations (1)-(2)"
        "retain nu = mu H_0/(J h), Delta = H_1/(2 H_0), q = f/nu, and the selected weak-oscillating-field squared-sine transition equation as value-level formulas; its normalized complex pulse realization does not establish exact laboratory evolution or silently replace the ratio by the reciprocal used in the cited 1937 paper"],
    paperClaim .dynamicsProbability .normalizedDrivenTransitionOutcomes
      .intermediate
      [originalPaper "p. 529, equations (2)-(3)"
        "derive the positive detuning denominator, bounded auxiliary probability, and complementary spin-half outcome; preserve the distinction from selected higher-spin transitions"
        .reconstructedStep,
       majoranaOriginal "the finite factorial sum gives the reconstructed polynomial kernel; derive the spin-half, spin-one, and spin-three-half rows and their normalization, while retaining the tangent domain and continuous full-reversal endpoint"],
    paperClaim .dynamicsSignAmbiguity .oscillatingSignedMomentAmbiguity
      .intermediate
      [originalPaper "pp. 527-528, rotating versus oscillating fields"
        "derive two opposite signed magnetic moments with identical oscillating-field resonance observables; a single rotating sense distinguishes them"
        .reconstructedStep],
    paperClaim .dynamicsResult .establishedResonanceDynamics .mainConclusion
      [originalPaper "pp. 526-529"
        "the known-field driven transition locates the Larmor frequency while a pure oscillating field remains insensitive to moment sign"
        .normalizedStatement],

    paperClaim .readoutSetup .beamReadoutSetup .setupPremise
      [originalPaper "pp. 527-530, Figs. 1-2"
        "oppositely graded A and B magnets surround the homogeneous C and radiofrequency R region and are adjusted to refocus unchanged projections"],
    paperClaim .readoutCalculation .beamReadoutCalculation .intermediate
      [originalPaper "pp. 528-532, Fig. 1 and the two unnumbered deflection formulas"
        "retain d_A = mu_before gradient_A G_A/(2 m v^2) and the oppositely directed B deflection; sum actual Majorana transition probabilities over an incoherent initial magnetic-sublevel population and every final aperture acceptance, using one speed measure, positive populated rejected-transition weight, uniform baseline transmission, and controlled calibrated mean response"
        .reconstructedStep],
    paperClaim .forceSetup .molecularBeamForceSetup .setupPremise
      [originalPaper "pp. 528-530, molecular deflection and path-field control"
        "select the physically interpreted joint molecular beam, its constant-gradient paraxial realization, adiabatic force laws, positive fields, and the secular field-independent interaction-slope approximation; these conditions do not follow from the relative nuclear moment-error bound"
        .reconstructedStep],
    paperClaim .forceCalculation .molecularBeamForceCalculation .intermediate
      [originalPaper "pp. 528-530, deflection formulas and suppressed uncontrolled transitions"
        "differentiate the same molecular energies, calibrate the signed nuclear projection, retain spectator-slope matching and transport, calculate the populated joint kernel's nuclear marginal, and average actual spectator-dependent source transmission; the discrete spectator support need not be finite"
        .reconstructedStep],
    paperClaim .forceReduction .establishedMolecularBeamReduction .intermediate
      [originalPaper "pp. 528-530, total molecular projection and detector readout"
        "derive equality of the spectator-resolved and nuclear-only mean signals only under the explicit force, joint-marginal, and preparation controls; establish all conditional and velocity integration domains; residual force-slope errors require a separate aperture margin, and a distinct spectator-resonant pulse is not the selected nuclear drive"
        .reconstructedStep],
    paperClaim .readoutResult .establishedBeamResonanceReadout .mainConclusion
      [originalPaper "pp. 528-530"
        "magnetic-state transitions in R alter refocusing by B and reduce the detected beam intensity in the resonance method"
        .normalizedStatement,
       originalPaper "pp. 528, 530-532"
        "the reconstruction distinguishes point refocusing from finite-aperture rejection, normalized velocity statistics from perfect transmission, and a controlled mean detector loss from observed readings and background pickup; the loss requires some populated off-diagonal multiplet transition, not an identified pair or the auxiliary probability; the baseline is about 95 percent, and locating a scan minimum remains separate"
        .reconstructedStep],

    paperClaim .observationSetup .calibratedObservationSetup .setupPremise
      [originalPaper "pp. 530-532"
        "the apparatus is aligned by equal separate weakening, establishes a refocused baseline, and implements the performed resonance procedure"],
    paperClaim .observationCalculation
      .calibrationAndObservationCalculation .evidence
      [originalPaper "pp. 531-533, Figs. 3-5"
        "hold radiofrequency fixed, scan the homogeneous field, calibrate frequency and field, and record the three resonance minima"
        .reconstructedStep],
    paperClaim .observationResult
      .establishedCalibratedResonanceObservation .mainConclusion
      [originalPaper "pp. 531-533, Figs. 3-5"
        "calibrated Li-6, Li-7, and F-19 resonance minima are observed through an operationally available and performed procedure"
        .normalizedStatement],

    paperClaim .momentSetup .nuclearMomentInferenceSetup .setupPremise
      [originalPaper "pp. 532-534, Table I"
        "resonance minima and frequency-field ratios are available in multiple molecular carriers"],
    paperClaim .momentCalculation .nuclearMomentInferenceCalculation
      .intermediate
      [originalPaper "pp. 532-534, Tables I-II"
        "use constant f/H, cross-molecule recurrence, abundance, known spins, and the g-factor formula to assign nuclei and calculate moments"
        .reconstructedStep],
    paperClaim .momentFormula .nuclearMomentFormula .intermediate
      [originalPaper "pp. 533-534, Table II"
        "retain g = (4 pi/(e/Mc))(f/H) = 1.3122 x 10^(-3)(f/H), the moment-equals-g-times-spin step, and the three-decimal Li-6, Li-7, and F-19 table readout"],
    paperClaim .momentResult .establishedNuclearMoments .mainConclusion
      [originalPaper "pp. 533-534, Table II"
        "Li-6, Li-7, and F-19 are assigned represented magnetic moments 0.820, 3.250, and 2.622 nuclear magnetons"
        .normalizedStatement],
    paperClaim .representationSetup .li7FormulaSetup .setupPremise
      [originalPaper "pp. 532-534"
        "the accepted Li-7 observation, isotope assignment, and calibrated formula are selected for the represented estimate"],
    paperClaim .representationResult .establishedLi7MomentRepresentation
      .mainConclusion
      [originalPaper "pp. 532-534, equations and Table II"
        "the performed calibrated resonance record feeds a value-bearing Li-7 moment estimate without establishing exact physical equality to that estimate"
        .normalizedStatement],

    paperClaim .molecularSetup .molecularHighFieldSetup .setupPremise
      [originalPaper "p. 529, molecular systems and high fields"
        "select a physically interpreted nuclear multiplet, a nonempty electronic sector with zero restricted first-order moment operator, and a valid field large enough for the requested relative moment precision; h, spin, field, and the independent signed physical moment agree with the Li-7 dynamics, not necessarily its reported estimate"
        .reconstructedStep],
    paperClaim .molecularCalculation .molecularInteractionCalculation .intermediate
      [originalPaper "p. 529, internal nuclear and rotational interactions"
        "the molecular calculation supplies a bound on adjacent interaction-energy gaps in the selected regime; the scale estimate and bounded fine structure do not assert exact decoupling or validity at arbitrarily large fields"
        .reconstructedStep],
    paperClaim .molecularPrecision .establishedMolecularMomentPrecision .intermediate
      [originalPaper "p. 529, high-field precision argument"
        "derive the relative moment-error bound from the actual adjacent gaps and positive frequency divided by field; arbitrary precision additionally requires a uniform family bound and unbounded access to valid fields, and neither result establishes an unshifted pulse or a measured line minimum"
        .reconstructedStep],
    paperClaim .reportedPrecision .reportedPrecisionAssessment .intermediate
      [originalPaper "pp. 532-534"
        "retain about 0.5 percent absolute and 0.1 percent relative precision, calibration, reproducibility, curve location, and the no-asymmetric-shift assumption; these reported scales are not certified hard bounds"],
    paperClaim .tentativeShiftAssessment .tentativeLineShiftAssessment .evidence
      [originalPaper "p. 534"
        "roughly 1 percent half-widths and symmetric curves make shifts exceeding 0.2 or 0.3 percent seem unlikely; this is a tentative judgment, not the separate 0.1 percent relative precision or an established displacement bound"],
    paperClaim .precisionAssessment .precisionCalculationAssessment
      .intermediate
      [originalPaper "pp. 532-534"
        "combine the reported precision with the separately retained tentative line-shift assessment"
        .reconstructedStep],
    paperClaim .lineShapeScope .lineShapeOpenScope .intermediate
      [originalPaper "p. 534"
        "the simple model is insufficient for detailed widths and shapes, whose interaction analysis is deferred"],
    paperClaim .methodScope .methodLimitationScope .intermediate
      [originalPaper "pp. 527-529"
        "the oscillating-field implementation does not determine moment sign and the method takes angular momentum as known rather than measuring it"],
    paperClaim .precisionResult .establishedPrecisionScope .mainConclusion
      [originalPaper "p. 529"
        "retain the controlled molecular contribution to the inferred moment error separately from line shape and apparatus calibration"
        .reconstructedStep,
       originalPaper "pp. 532-534"
        "the moment results retain 0.5 percent absolute, 0.1 percent relative, tentative 0.2-0.3 percent line-shift assessment, unresolved line shape, sign, and angular-momentum scope"
        .normalizedStatement],

    paperClaim .directComparison .directHyperfineComparison .evidence
      [originalPaper "pp. 534-535"
        "compare the direct lithium-isotope moment ratio with the hyperfine-based value and record the discrepancy"],
    paperClaim .alternativeInterpretation .alternativeInterpretationScope
      .intermediate
      [originalPaper "pp. 534-535"
        "the discrepancy may be a real physical effect or an experimental error"
        .normalizedStatement],
    paperClaim .unresolvedComparison .unresolvedComparisonScope .intermediate
      [originalPaper "p. 535"
        "neither alternative is selected and further experimental and atomic-wave-function work is required"],
    paperClaim .modelComparison .modelComparisonScope .intermediate
      [originalPaper "p. 535"
        "the alpha-particle model agrees more satisfactorily, but whether that improvement is accidental remains unresolved"],
    paperClaim .discussionResult .establishedQualifiedDiscussion
      .mainConclusion
      [originalPaper "pp. 534-535"
        "the direct result, open alternatives, qualified model comparison, and future obligations remain distinct"
        .normalizedStatement],
    paperClaim .completeConclusion .completeRabiConclusion .mainConclusion
      [originalPaper "pp. 526-535"
        "the six routes form the complete scoped molecular-beam resonance result"
        .normalizedStatement]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateDynamicsSetup, premises := [],
      conclusion := .dynamicsSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyDynamicsCalculation, premises := [],
      conclusion := .dynamicsCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainResonanceFormula,
      premises := [.dynamicsSetup, .dynamicsCalculation],
      conclusion := .dynamicsFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveNormalizedTransitionProbability,
      premises := [.dynamicsFormula],
      conclusion := .dynamicsProbability, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveOscillatingSignedMomentAmbiguity,
      premises := [.dynamicsFormula],
      conclusion := .dynamicsSignAmbiguity, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveDynamicsResult,
      premises := [.dynamicsSetup, .dynamicsCalculation],
      conclusion := .dynamicsResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateReadoutSetup, premises := [.dynamicsResult],
      conclusion := .readoutSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyReadoutCalculation, premises := [],
      conclusion := .readoutCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateMolecularBeamForceSetup,
      premises := [.readoutSetup, .readoutCalculation],
      conclusion := .forceSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyMolecularBeamForceCalculation,
      premises := [.readoutSetup, .readoutCalculation],
      conclusion := .forceCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveMolecularBeamReduction,
      premises := [.readoutSetup, .readoutCalculation, .forceSetup, .forceCalculation],
      conclusion := .forceReduction, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveReadoutResult,
      premises := [.readoutSetup, .readoutCalculation, .forceReduction],
      conclusion := .readoutResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateObservationSetup, premises := [.readoutResult],
      conclusion := .observationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyObservationCalculation,
      premises := [],
      conclusion := .observationCalculation, inference := .evidentialSupport,
      justification := .deferredCalculation },
    { id := .deriveObservationResult,
      premises := [.observationSetup, .observationCalculation],
      conclusion := .observationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMomentSetup, premises := [.observationResult],
      conclusion := .momentSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMomentCalculation, premises := [],
      conclusion := .momentCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainNuclearMomentFormula,
      premises := [.momentSetup, .momentCalculation],
      conclusion := .momentFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveMomentResult,
      premises := [.momentSetup, .momentCalculation],
      conclusion := .momentResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateRepresentationSetup, premises := [.momentResult],
      conclusion := .representationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveRepresentationResult,
      premises := [.representationSetup],
      conclusion := .representationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMolecularHighFieldSetup, premises := [],
      conclusion := .molecularSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyMolecularInteractionCalculation, premises := [],
      conclusion := .molecularCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveMolecularMomentPrecision,
      premises := [.molecularSetup, .molecularCalculation],
      conclusion := .molecularPrecision, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateReportedPrecision, premises := [],
      conclusion := .reportedPrecision, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateTentativeShiftAssessment, premises := [],
      conclusion := .tentativeShiftAssessment, inference := .evidentialSupport,
      justification := .authorExpectation },
    { id := .statePrecisionAssessment,
      premises := [.reportedPrecision, .tentativeShiftAssessment],
      conclusion := .precisionAssessment, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateLineShapeScope, premises := [],
      conclusion := .lineShapeScope, inference := .introduce,
      justification := .openObligation },
    { id := .stateMethodScope, premises := [],
      conclusion := .methodScope, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .derivePrecisionResult,
      premises := [.momentResult, .precisionAssessment, .lineShapeScope,
        .methodScope, .molecularPrecision],
      conclusion := .precisionResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateDirectComparison, premises := [],
      conclusion := .directComparison, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .stateAlternativeInterpretation, premises := [],
      conclusion := .alternativeInterpretation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .stateUnresolvedComparison, premises := [],
      conclusion := .unresolvedComparison, inference := .introduce,
      justification := .openObligation },
    { id := .stateModelComparison, premises := [],
      conclusion := .modelComparison, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveDiscussionResult,
      premises := [.precisionResult, .directComparison,
        .alternativeInterpretation, .unresolvedComparison, .modelComparison],
      conclusion := .discussionResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .composeCompleteConclusion,
      premises := [.dynamicsResult, .readoutResult, .observationResult,
        .momentResult, .representationResult, .precisionResult,
          .discussionResult],
      conclusion := .completeConclusion, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateDynamicsSetup =>
      [originalPaper "pp. 526-528" "select the known-field driven magnetic system" .reconstructedStep]
  | .supplyDynamicsCalculation =>
      [originalPaper "pp. 527-529, equations (1)-(3)" "supply the precession and transition calculations" .reconstructedStep]
  | .retainResonanceFormula =>
      [originalPaper "pp. 527-529, equations (1)-(2)" "project the printed Larmor and selected weak-oscillating-field formulas from the retained dynamics calculation" .reconstructedStep]
  | .deriveNormalizedTransitionProbability =>
      [originalPaper "p. 529, equations (2)-(3)" "derive the bounded auxiliary probability from the positive detuning envelope and squared sine, then distinguish its complement from the normalized Li-7 transition matrix" .reconstructedStep,
       majoranaOriginal "normalize the explicit finite-sublevel polynomial rows instead of assigning a higher-spin calculation flag"]
  | .deriveOscillatingSignedMomentAmbiguity =>
      [originalPaper "pp. 527-528, rotating versus oscillating fields" "derive opposite signed physical moments with identical positive measured magnitude, Larmor frequency, and pure-oscillating-field transition observations" .reconstructedStep]
  | .deriveDynamicsResult =>
      [originalPaper "pp. 527-529" "compose Larmor precession, resonance selectivity, and oscillating-field scope" .reconstructedStep]
  | .stateReadoutSetup =>
      [originalPaper "pp. 527-530, Figs. 1-2" "select the ordered A-C/R-B molecular-beam apparatus" .reconstructedStep]
  | .supplyReadoutCalculation =>
      [originalPaper "pp. 528-532" "supply an incoherent sublevel mixture, one field history with interaction time length/speed, the velocity-resolved auxiliary calculation, integral domains, and calibrated mean detector response" .reconstructedStep]
  | .stateMolecularBeamForceSetup =>
      [originalPaper "pp. 528-530" "retain the adiabatic and secular force interpretation of the actual molecular beam as explicit controlled-model input, not an implication of precise nuclear frequencies" .reconstructedStep]
  | .supplyMolecularBeamForceCalculation =>
      [originalPaper "pp. 528-530" "supply actual energy derivatives, moment calibration, spectator transport, populated nuclear marginals, and spectator-dependent source transmission averages" .reconstructedStep]
  | .deriveMolecularBeamReduction =>
      [originalPaper "pp. 528-530" "derive the molecular-to-nuclear detector reduction with all population and integration domains retained; endpoint cancellation does not identify the initial selected ray or source flux" .reconstructedStep]
  | .deriveReadoutResult =>
      [originalPaper "pp. 528-532" "derive magnetic projection changes from distinct sublevels and a nonzero moment, point refocusing, the baseline velocity law, and loss summed over all populated aperture-resolved transitions; infer some multiplet reorientation without identifying a pair; observed readings and scan location remain separate" .reconstructedStep]
  | .stateObservationSetup =>
      [originalPaper "pp. 530-532" "state alignment, baseline, and performed measurement setup" .reconstructedStep]
  | .supplyObservationCalculation =>
      [originalPaper "pp. 531-533" "supply field-scan, calibration, stability, and curve observations" .reconstructedStep]
  | .deriveObservationResult =>
      [originalPaper "pp. 532-533, Figs. 3-5" "derive calibrated operational resonance observations" .reconstructedStep]
  | .stateMomentSetup =>
      [originalPaper "pp. 532-534" "collect multiple molecular carriers and observed ratios" .reconstructedStep]
  | .supplyMomentCalculation =>
      [originalPaper "pp. 533-534, Tables I-II" "supply ratio, assignment, g-factor, spin, and moment calculations" .reconstructedStep]
  | .retainNuclearMomentFormula =>
      [originalPaper "pp. 533-534, Table II" "project the printed f/H-to-g law, g-times-spin relation, and finite-resolution table values from the retained moment calculation" .reconstructedStep]
  | .deriveMomentResult =>
      [originalPaper "pp. 533-534" "establish the three represented nuclear moments" .reconstructedStep]
  | .stateRepresentationSetup =>
      [originalPaper "pp. 532-534" "select the Li-7 observation and formula representation" .reconstructedStep]
  | .deriveRepresentationResult =>
      [originalPaper "pp. 532-534" "connect the performed resonance record to the represented Li-7 estimate, keeping exact physical possession independent" .reconstructedStep]
  | .stateMolecularHighFieldSetup =>
      [originalPaper "p. 529" "retain the electronic first-order sector restriction, selected valid field, common physical parameters, and the requested relative precision" .reconstructedStep]
  | .supplyMolecularInteractionCalculation =>
      [originalPaper "p. 529" "supply the uniform adjacent interaction-energy gap bound as an explicit molecular calculation output" .reconstructedStep]
  | .deriveMolecularMomentPrecision =>
      [originalPaper "p. 529" "derive the moment-error inequality from the adjacent nuclear gaps without dropping the residual interactions or promoting it to pulse or line-minimum control" .reconstructedStep]
  | .stateReportedPrecision =>
      [originalPaper "pp. 532-534" "retain reported absolute and relative precision with the asymmetric-broadening assumption" .reconstructedStep]
  | .stateTentativeShiftAssessment =>
      [originalPaper "p. 534" "retain the authors' tentative shift judgment without certifying a physical bound or assigning a numerical probability" .reconstructedStep]
  | .statePrecisionAssessment =>
      [originalPaper "pp. 532-534" "combine the two inputs without identifying their different scales or epistemic status" .reconstructedStep]
  | .stateLineShapeScope =>
      [originalPaper "p. 534" "retain the unresolved detailed line-shape calculation" .reconstructedStep]
  | .stateMethodScope =>
      [originalPaper "pp. 527-529" "retain sign and angular-momentum limitations" .reconstructedStep]
  | .derivePrecisionResult =>
      [originalPaper "pp. 532-534" "compose measured moments with precision and method scope" .reconstructedStep]
  | .stateDirectComparison =>
      [originalPaper "pp. 534-535" "state direct and hyperfine ratio comparison" .reconstructedStep]
  | .stateAlternativeInterpretation =>
      [originalPaper "pp. 534-535" "retain physical-effect and experimental-error interpretations" .reconstructedStep]
  | .stateUnresolvedComparison =>
      [originalPaper "p. 535" "retain nonselection and future-work obligations" .reconstructedStep]
  | .stateModelComparison =>
      [originalPaper "p. 535" "retain the qualified alpha-particle-model assessment" .reconstructedStep]
  | .deriveDiscussionResult =>
      [originalPaper "pp. 534-535" "compose comparison evidence, interpretations, and open obligations" .reconstructedStep]
  | .composeCompleteConclusion =>
      [originalPaper "pp. 526-535" "compose all six scoped routes" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def dynamicsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .resonantTransitionDynamics, kind := .larmorAndDrivenTransition
    dependsOn := []
    steps := [.stateDynamicsSetup, .supplyDynamicsCalculation,
      .retainResonanceFormula, .deriveNormalizedTransitionProbability,
      .deriveOscillatingSignedMomentAmbiguity, .deriveDynamicsResult]
    outputs := [.dynamicsFormula, .dynamicsProbability,
      .dynamicsSignAmbiguity, .dynamicsResult] }

def readoutRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .beamRefocusingReadout,
    kind := .gradientRefocusingAndIntensityMinimum
    dependsOn := [.resonantTransitionDynamics]
    steps := [.stateReadoutSetup, .supplyReadoutCalculation,
      .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation,
      .deriveMolecularBeamReduction, .deriveReadoutResult]
    outputs := [.forceReduction, .readoutResult] }

def observationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .calibratedObservation, kind := .alignedCalibratedFieldScan
    dependsOn := [.beamRefocusingReadout]
    steps := [.stateObservationSetup, .supplyObservationCalculation,
      .deriveObservationResult]
    outputs := [.observationResult] }

def momentRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .isotopeMomentInference,
    kind := .crossMoleculeAssignmentAndMomentExtraction
    dependsOn := [.calibratedObservation]
    steps := [.stateMomentSetup, .supplyMomentCalculation,
      .retainNuclearMomentFormula, .deriveMomentResult, .stateRepresentationSetup,
        .deriveRepresentationResult]
    outputs := [.momentFormula, .momentResult, .representationResult] }

def precisionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .precisionAndMethodScope,
    kind := .precisionLineShapeAndMethodLimits
    dependsOn := [.isotopeMomentInference]
    steps := [.stateMolecularHighFieldSetup, .supplyMolecularInteractionCalculation,
      .deriveMolecularMomentPrecision, .stateReportedPrecision, .stateTentativeShiftAssessment,
      .statePrecisionAssessment, .stateLineShapeScope,
      .stateMethodScope, .derivePrecisionResult]
    outputs := [.molecularPrecision, .precisionResult] }

def discussionRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedDiscussion, kind := .openComparisonWithHyperfineTheory
    dependsOn := [.precisionAndMethodScope]
    steps := [.stateDirectComparison, .stateAlternativeInterpretation,
      .stateUnresolvedComparison, .stateModelComparison,
        .deriveDiscussionResult, .composeCompleteConclusion]
    outputs := [.discussionResult, .completeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dynamicsRoute, readoutRoute, observationRoute, momentRoute,
    precisionRoute, discussionRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Rabi et al.'s 1939 molecular-beam resonance argument"
    sources := [originalPaper "pp. 526-535" "complete article"]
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
    dynamicsRoute.dependsOn = [] ∧
      readoutRoute.dependsOn = [.resonantTransitionDynamics] ∧
      observationRoute.dependsOn = [.beamRefocusingReadout] ∧
      momentRoute.dependsOn = [.calibratedObservation] ∧
      precisionRoute.dependsOn = [.isotopeMomentInference] ∧
      discussionRoute.dependsOn = [.precisionAndMethodScope] := by
  decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds dynamicsRoute = [] ∧
      routedArgument.routeDependencyIds readoutRoute =
        [.resonantTransitionDynamics] ∧
      routedArgument.routeDependencyIds observationRoute =
        [.beamRefocusingReadout, .resonantTransitionDynamics] ∧
      routedArgument.routeDependencyIds momentRoute =
        [.calibratedObservation, .beamRefocusingReadout,
          .resonantTransitionDynamics] ∧
      routedArgument.routeDependencyIds precisionRoute =
        [.isotopeMomentInference, .calibratedObservation,
          .beamRefocusingReadout, .resonantTransitionDynamics] ∧
      routedArgument.routeDependencyIds discussionRoute =
        [.precisionAndMethodScope, .isotopeMomentInference,
          .calibratedObservation, .beamRefocusingReadout,
          .resonantTransitionDynamics] := by
  decide

theorem transition_calculations_retain_deferred_status :
    argument.ClaimReliesOnJustification
      .dynamicsCalculation .deferredCalculation := by decide

theorem dynamics_route_exposes_equations_one_and_two :
    argument.stepRule? .retainResonanceFormula =
        some ([.dynamicsSetup, .dynamicsCalculation], .dynamicsFormula) ∧
      argument.stepRule? .deriveNormalizedTransitionProbability =
        some ([.dynamicsFormula], .dynamicsProbability) ∧
      dynamicsRoute.outputs =
        [.dynamicsFormula, .dynamicsProbability,
          .dynamicsSignAmbiguity, .dynamicsResult] := by
  decide

theorem dynamics_route_exposes_opposite_signed_moment_ambiguity :
    argument.stepRule? .deriveOscillatingSignedMomentAmbiguity =
        some ([.dynamicsFormula], .dynamicsSignAmbiguity) ∧
      dynamicsRoute.outputs.contains .dynamicsSignAmbiguity = true := by
  decide

theorem moment_route_exposes_ratio_g_factor_and_moment_formula :
    argument.stepRule? .retainNuclearMomentFormula =
        some ([.momentSetup, .momentCalculation], .momentFormula) ∧
      momentRoute.outputs =
        [.momentFormula, .momentResult, .representationResult] := by
  decide

theorem molecular_precision_requires_its_regime_and_interaction_calculation :
    argument.stepRule? .deriveMolecularMomentPrecision =
        some ([.molecularSetup, .molecularCalculation], .molecularPrecision) ∧
      precisionRoute.outputs = [.molecularPrecision, .precisionResult] ∧
      argument.ClaimReliesOnJustification .molecularPrecision .controlledApproximation ∧
      argument.ClaimReliesOnJustification .molecularPrecision .deferredCalculation := by
  decide

theorem the_readout_route_requires_the_molecular_force_and_joint_population_reduction :
    argument.stepRule? .deriveMolecularBeamReduction =
        some ([.readoutSetup, .readoutCalculation, .forceSetup, .forceCalculation], .forceReduction) ∧
      argument.stepRule? .deriveReadoutResult =
        some ([.readoutSetup, .readoutCalculation, .forceReduction], .readoutResult) ∧
      readoutRoute.outputs = [.forceReduction, .readoutResult] ∧
      argument.ClaimReliesOnJustification .readoutResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification .forceReduction .deferredCalculation := by
  decide

theorem local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateDynamicsSetup =
        some ([], .dynamicsSetup) ∧
      argument.stepRule? .stateReportedPrecision =
        some ([], .reportedPrecision) ∧
      argument.stepRule? .stateTentativeShiftAssessment =
        some ([], .tentativeShiftAssessment) ∧
      argument.stepRule? .stateLineShapeScope =
        some ([], .lineShapeScope) ∧
      argument.stepRule? .stateMethodScope =
        some ([], .methodScope) ∧
      argument.stepRule? .stateDirectComparison =
        some ([], .directComparison) ∧
      argument.stepRule? .stateAlternativeInterpretation =
        some ([], .alternativeInterpretation) ∧
      argument.stepRule? .stateUnresolvedComparison =
        some ([], .unresolvedComparison) ∧
      argument.stepRule? .stateModelComparison =
        some ([], .modelComparison) := by
  decide

theorem precision_scope_retains_a_separate_tentative_judgment :
    argument.stepRule? .statePrecisionAssessment =
      some ([.reportedPrecision, .tentativeShiftAssessment], .precisionAssessment) ∧
    argument.ClaimReliesOnJustification .reportedPrecision .controlledApproximation ∧
    ¬argument.ClaimReliesOnJustification .reportedPrecision .authorExpectation ∧
    argument.ClaimReliesOnJustification .tentativeShiftAssessment .authorExpectation ∧
    argument.ClaimReliesOnJustification .precisionResult .authorExpectation ∧
    argument.ClaimReliesOnJustification .completeConclusion .authorExpectation := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyDynamicsCalculation =
        some ([], .dynamicsCalculation) ∧
      argument.stepRule? .supplyReadoutCalculation =
        some ([], .readoutCalculation) ∧
      argument.stepRule? .supplyObservationCalculation =
        some ([], .observationCalculation) ∧
      argument.stepRule? .supplyMomentCalculation =
        some ([], .momentCalculation) := by decide

theorem dependent_setup_steps_consume_predecessor_semantics :
    argument.stepRule? .stateReadoutSetup =
        some ([.dynamicsResult], .readoutSetup) ∧
      argument.stepRule? .stateObservationSetup =
        some ([.readoutResult], .observationSetup) ∧
      argument.stepRule? .stateMomentSetup =
        some ([.observationResult], .momentSetup) ∧
      argument.stepRule? .stateRepresentationSetup =
        some ([.momentResult], .representationSetup) := by
  decide

theorem established_results_consume_setup_and_calculation :
    argument.stepRule? .deriveDynamicsResult =
        some ([.dynamicsSetup, .dynamicsCalculation], .dynamicsResult) ∧
      argument.stepRule? .deriveReadoutResult =
        some ([.readoutSetup, .readoutCalculation, .forceReduction], .readoutResult) ∧
      argument.stepRule? .deriveObservationResult =
        some ([.observationSetup, .observationCalculation],
          .observationResult) ∧
      argument.stepRule? .retainNuclearMomentFormula =
        some ([.momentSetup, .momentCalculation], .momentFormula) ∧
      argument.stepRule? .deriveMomentResult =
        some ([.momentSetup, .momentCalculation], .momentResult) := by decide

theorem downstream_results_apply_selected_inputs :
    argument.stepRule? .deriveRepresentationResult =
        some ([.representationSetup], .representationResult) ∧
      argument.stepRule? .derivePrecisionResult =
        some ([.momentResult, .precisionAssessment, .lineShapeScope,
          .methodScope, .molecularPrecision], .precisionResult) ∧
      argument.stepRule? .deriveDiscussionResult =
        some ([.precisionResult, .directComparison,
          .alternativeInterpretation, .unresolvedComparison,
          .modelComparison], .discussionResult) ∧
      argument.stepRule? .composeCompleteConclusion =
        some ([.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
          .discussionResult], .completeConclusion) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .readoutSetup .deriveDynamicsResult ∧
      argument.ClaimReliesOnStep .observationSetup .deriveReadoutResult ∧
      argument.ClaimReliesOnStep .momentSetup .deriveObservationResult ∧
      argument.ClaimReliesOnStep
        .representationSetup .deriveMomentResult ∧
      argument.ClaimReliesOnStep .precisionResult .deriveMomentResult ∧
      argument.ClaimReliesOnStep
        .discussionResult .derivePrecisionResult ∧
      argument.ClaimReliesOnStep
        .completeConclusion .deriveRepresentationResult ∧
      argument.ClaimReliesOnStep
        .completeConclusion .deriveDiscussionResult := by
  decide

theorem precision_result_retains_controlled_assumption :
    argument.ClaimReliesOnJustification
      .precisionResult .controlledApproximation := by decide

theorem line_shape_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .lineShapeScope .openObligation := by decide

theorem alternative_pair_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .alternativeInterpretation .interpretiveInference := by decide

theorem comparison_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .discussionResult .openObligation := by decide

theorem model_comparison_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .modelComparison .interpretiveInference := by decide

end PhysicsLogic.Papers.Rabi1939
