import PhysicsLogic.Logic.Route

/-!
# Gamow 1928 Source Map

Auxiliary provenance and route order for the primary semantic formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Gamow1928

open PhysicsLogic.Logic

inductive Atom where
  | classicalBarrierSetup
  | rectangularBarrierCalculation
  | establishedRectangularPenetration
  | simpleBarrierWaveFormula
  | orderedFiniteBarrierTransmission
  | dampedOutgoingCalculation
  | establishedDampedDecay
  | simpleBarrierDecayFormula
  | lowerRadialSetup
  | lowerRadialCalculation
  | lowerRadialDecay
  | lowerEquationSixFormula
  | higherRadialSetup
  | higherRadialCalculation
  | higherRadialDecay
  | higherEquationSixFormula
  | geigerNuttallCalculation
  | establishedGeigerNuttall
  | equationSevenFormula
  | unknownExactPotential
  | gammaAccompaniment
  | expectedTransitionGammaAssociation
  | openTransitionGammaMechanism
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | classicalSetup
  | rectangularCalculation
  | rectangularResult
  | rectangularFormula
  | rectangularTransmission
  | dampedCalculation
  | dampedResult
  | dampedFormula
  | lowerRadialSetup
  | lowerRadialCalculation
  | lowerRadialResult
  | lowerRadialFormula
  | higherRadialSetup
  | higherRadialCalculation
  | higherRadialResult
  | higherRadialFormula
  | geigerCalculation
  | geigerResult
  | geigerFormula
  | potentialUnknown
  | gammaAccompaniment
  | transitionGammaExpectation
  | transitionGammaMechanismOpen
  | qualifiedScope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateClassicalBarrier
  | calculateRectangularBarrier
  | deriveRectangularPenetration
  | retainSimpleBarrierWaveFormula
  | deriveOrderedFiniteBarrierTransmission
  | calculateDampedOutgoingState
  | deriveDampedDecay
  | retainSimpleBarrierDecayFormula
  | stateLowerRadialSetup
  | calculateLowerRadialDecay
  | deriveLowerRadialDecay
  | retainLowerEquationSixFormula
  | stateHigherRadialSetup
  | calculateHigherRadialDecay
  | deriveHigherRadialDecay
  | retainHigherEquationSixFormula
  | calculateGeigerNuttallRelation
  | deriveGeigerNuttallResult
  | retainEquationSevenFormula
  | retainUnknownPotential
  | retainGammaAccompaniment
  | retainTransitionGammaExpectation
  | retainOpenTransitionGammaMechanism
  | assembleQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | rectangularPenetration
  | dampedOutgoingDecay
  | lowerRadialDecay
  | higherRadialDecay
  | geigerNuttallComparison
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | classicalObstructionAndBarrierMatching
  | quasistationaryOutgoingFlux
  | radialBarrierTransfer
  | energyRateComparison
  | approximationAndExpectationScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "G. Gamow, Zur Quantentheorie des Atomkernes, Zeitschrift fur Physik 51, 204-212 (1928)"
    locator := locator ++ ": " ++ description
    relation := relation }

def journalPage
    (page description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal page " ++ page) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .classicalSetup .classicalBarrierSetup .setupPremise
      [journalPage "204-205, Fig. 1"
        "select short-range nuclear attraction, exterior Coulomb repulsion, an interior alpha state, emitted energy below the finite maximum, and the classically forbidden interval; reject the neutral-alpha escape proposal"],
    paperClaim .rectangularCalculation .rectangularBarrierCalculation
      .intermediate
      [journalPage "205-208, eqs. (1)-(4)"
        "retain the actual rectangular potential, branch derivatives, bulk equation (1) away from the jumps, equations (2a)-(2b), interface matching, the right standing-wave C squared in equation (3), and the leading post-equation-(4) exponential; distinguish the literal printed cosine derivative from actual derivative matching"
        .reconstructedStep],
    paperClaim .rectangularResult .establishedRectangularPenetration
      .mainConclusion
      [journalPage "208, before section 3"
        "derive the equation-(4a) quadrature travelling wave and its nonzero leftward current, retain the equations-(1)-(3) wave package, and compare the leading exponential factors at fixed barrier data without identifying them with exact transmission coefficients"
        .reconstructedStep],
    paperClaim .rectangularFormula .simpleBarrierWaveFormula .intermediate
      [journalPage "205-208, eqs. (1)-(4)"
        "retain the selected equations-(1)-(3) wave package, actual interface derivatives, right standing-wave amplitude square, and leading post-equation-(4) factor"],
    paperClaim .rectangularTransmission
      .orderedFiniteBarrierTransmission .intermediate
      [journalPage "205-206"
        "for equal particle mass, Planck scale, rectangular width, and barrier height, compare two strictly sub-barrier energies rather than silently conflating different barriers"
        .reconstructedStep,
       journalPage "208, after eq. (4)"
        "derive strictly positive and strictly subunit leading exponential factors, prove the lower-energy factor is smaller at fixed width and height, and retain the nonzero density and outgoing current of the actual equation-(4a) wave"
        .reconstructedStep],

    paperClaim .dampedCalculation .dampedOutgoingCalculation .intermediate
      [journalPage "208-209, eq. (5)"
        "supply the narrow-width and large-opacity leading regime, E = E_0 + i h lambda/(4 pi), actual outgoing boundary derivatives, finite interior normalization, and conservation; these inputs contain neither the desired equation-(5) rate nor an assumed amplitude damping function"
        .reconstructedStep],
    -- The statistical lifetime-law corollary represents the finite probability
    -- ratio; it is not a source claim deriving a quantum first-exit rule.
    paperClaim .dampedResult .establishedDampedDecay .mainConclusion
      [journalPage "209, after eq. (5)"
        "derive positive rate and equation (5) from actual outward flux and finite interior probability; derive exp(-lambda t/2) amplitude damping and full-exponent normalized survival from the complex time phase, propagate conservation, and reject real-energy conservation with the same nonzero outgoing profile"
        .reconstructedStep],
    paperClaim .dampedFormula .simpleBarrierDecayFormula .intermediate
      [journalPage "208-209, eq. (5)"
        "retain the selected complex-energy, half-exponent amplitude damping, full-exponent survival probability, and equation-(5) simple-model decay formula package"],

    paperClaim .lowerRadialSetup .lowerRadialSetup .setupPremise
      [journalPage "209-211, sections 4-5"
        "select the lower-energy family member, its matched radial wave, and the corresponding potential-barrier data"],
    paperClaim .lowerRadialCalculation .lowerRadialCalculation .intermediate
      [journalPage "209-211, sections 4-5"
        "supply the actual radial differential equation, complex spectral energy and s-wave binding, turning points and integrability, and literal equation-(6) rate; retain the adopted prior-transition restriction separately from centrifugal suppression, which does not imply zero escape"
        .reconstructedStep],
    paperClaim .lowerRadialResult .lowerRadialDecay .mainConclusion
      [journalPage "210-211, decay-constant formula"
        "establish attenuation, nonzero radial coupling, positive escape probability, a positive alpha-decay constant, and the displayed equation-(6) exponential barrier-integral value formula for the selected lower-energy radial wave"
        .reconstructedStep],
    paperClaim .lowerRadialFormula .lowerEquationSixFormula .intermediate
      [journalPage "210-211, eq. (6)"
        "retain the selected lower-energy equation-(6) exponential barrier-integral decay formula"],
    paperClaim .higherRadialSetup .higherRadialSetup .setupPremise
      [journalPage "209-211, sections 4-5"
        "select the higher-energy comparison member, its matched radial wave, and the corresponding potential-barrier data"],
    paperClaim .higherRadialCalculation .higherRadialCalculation .intermediate
      [journalPage "209-211, sections 4-5"
        "supply the corresponding actual radial wave, centrifugal potential, s-wave binding, turning-point integral and literal equation-(6) rate for the higher-energy member, with the same separately adopted prior-transition restriction"
        .reconstructedStep],
    paperClaim .higherRadialResult .higherRadialDecay .mainConclusion
      [journalPage "210-211, decay-constant formula"
        "establish the corresponding attenuation, coupling, escape probability, positive alpha-decay constant, and displayed equation-(6) exponential barrier-integral value formula for the selected higher-energy radial wave"
        .reconstructedStep],
    paperClaim .higherRadialFormula .higherEquationSixFormula .intermediate
      [journalPage "210-211, eq. (6)"
        "retain the selected higher-energy equation-(6) exponential barrier-integral decay formula"],

    paperClaim .geigerCalculation .geigerNuttallCalculation .intermediate
      [journalPage "211-212, eqs. (6)-(7)"
        "retain strict ordering of the actual selected alpha energies and decay constants with comparable-family and empirical inputs; supply actual Coulomb-action derivatives at two energies, the sqrt(r'/r2) replacement scale, a frozen-charge and prefactor comparison model, and separate model-transfer and Taylor error bounds; the p. 211 model uses the printed 4 pi exponent, not an exact identification with literal equation (6)"
        .reconstructedStep],
    paperClaim .geigerResult .establishedGeigerNuttall .evidence
      [journalPage "212"
        "retain strictly increasing selected alpha-energy and decay-constant values and take their agreement and observed curvature as support for the finite-barrier alpha-decay mechanism"
        .reconstructedStep],
    paperClaim .geigerFormula .equationSevenFormula .intermediate
      [journalPage "211-212, eq. (7)"
        "derive the actual Coulomb log-rate slope, its E^(-3/2) coefficient divided by log(base), the sum of model-transfer and Taylor error bounds, and the decreasing selected slope; no historical convention for lg or author-approved exponent correction is assumed"],

    paperClaim .potentialUnknown .unknownExactPotential .intermediate
      [journalPage "209"
        "state that the exact nuclear potential near the nucleus is unknown"],
    paperClaim .gammaAccompaniment .gammaAccompaniment .intermediate
      [journalPage "210"
        "state that gamma rays always accompany alpha emission"],
    paperClaim .transitionGammaExpectation
      .expectedTransitionGammaAssociation .intermediate
      [journalPage "210"
        "suggest that the required transition from nonzero angular momentum to n = 0 may cause the gamma rays that always accompany alpha emission"],
    paperClaim .transitionGammaMechanismOpen
      .openTransitionGammaMechanism .intermediate
      [journalPage "210"
        "leave the proposed transition-to-gamma causal mechanism unestablished"],
    paperClaim .qualifiedScope .qualifiedScope .intermediate
      [journalPage "209-210"
        "retain the unknown exact nuclear potential and the proposed transition-to-gamma association as an expectation rather than an established mechanism"],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "complete article"
        "assemble the barrier, damping, radial, comparison, and qualification routes"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateClassicalBarrier, premises := [],
      conclusion := .classicalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateRectangularBarrier, premises := [],
      conclusion := .rectangularCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveRectangularPenetration,
      premises := [.classicalSetup, .rectangularCalculation],
      conclusion := .rectangularResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainSimpleBarrierWaveFormula,
      premises := [.rectangularResult],
      conclusion := .rectangularFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveOrderedFiniteBarrierTransmission,
      premises := [.rectangularResult],
      conclusion := .rectangularTransmission,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateDampedOutgoingState, premises := [],
      conclusion := .dampedCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveDampedDecay,
      premises := [.rectangularResult, .dampedCalculation],
      conclusion := .dampedResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainSimpleBarrierDecayFormula,
      premises := [.dampedResult],
      conclusion := .dampedFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLowerRadialSetup, premises := [],
      conclusion := .lowerRadialSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .calculateLowerRadialDecay, premises := [],
      conclusion := .lowerRadialCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveLowerRadialDecay,
      premises := [.dampedResult, .lowerRadialSetup,
        .lowerRadialCalculation],
      conclusion := .lowerRadialResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainLowerEquationSixFormula,
      premises := [.lowerRadialResult],
      conclusion := .lowerRadialFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateHigherRadialSetup, premises := [],
      conclusion := .higherRadialSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .calculateHigherRadialDecay, premises := [],
      conclusion := .higherRadialCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveHigherRadialDecay,
      premises := [.dampedResult, .higherRadialSetup,
        .higherRadialCalculation],
      conclusion := .higherRadialResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainHigherEquationSixFormula,
      premises := [.higherRadialResult],
      conclusion := .higherRadialFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateGeigerNuttallRelation, premises := [],
      conclusion := .geigerCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveGeigerNuttallResult,
      premises := [.lowerRadialResult, .higherRadialResult,
        .geigerCalculation],
      conclusion := .geigerResult, inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .retainEquationSevenFormula,
      premises := [.geigerResult],
      conclusion := .geigerFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .retainUnknownPotential, premises := [],
      conclusion := .potentialUnknown, inference := .introduce,
      justification := .openObligation },
    { id := .retainGammaAccompaniment, premises := [],
      conclusion := .gammaAccompaniment, inference := .introduce,
      justification := .importedResult },
    { id := .retainTransitionGammaExpectation, premises := [],
      conclusion := .transitionGammaExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainOpenTransitionGammaMechanism, premises := [],
      conclusion := .transitionGammaMechanismOpen, inference := .introduce,
      justification := .openObligation },
    { id := .assembleQualifiedScope,
      premises := [.potentialUnknown, .gammaAccompaniment,
        .transitionGammaExpectation, .transitionGammaMechanismOpen],
      conclusion := .qualifiedScope, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .assembleCompleteResult,
      premises := [.rectangularResult, .dampedResult,
        .lowerRadialResult, .higherRadialResult,
        .geigerResult, .qualifiedScope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateClassicalBarrier =>
      [journalPage "204-205" "state the nuclear potential and classical obstruction"]
  | .calculateRectangularBarrier =>
      [journalPage "205-208, eqs. (1)-(4)"
        "calculate finite-barrier reflection and transmission"]
  | .deriveRectangularPenetration =>
      [journalPage "208" "derive attenuated nonzero penetration"
        .reconstructedStep]
  | .retainSimpleBarrierWaveFormula =>
      [journalPage "205-208, eqs. (1)-(4)"
        "retain the selected simple-barrier wave formula package"]
  | .deriveOrderedFiniteBarrierTransmission =>
      [journalPage "208, after eq. (4)"
        "derive strict nonzero attenuation for both energies and stronger lower-energy suppression while keeping the barrier width and height fixed"]
  | .calculateDampedOutgoingState =>
      [journalPage "208-209, eq. (5)"
        "calculate damping and the decay constant from outgoing flux"]
  | .deriveDampedDecay =>
      [journalPage "209" "derive simple-model spontaneous decay"
        .reconstructedStep]
  | .retainSimpleBarrierDecayFormula =>
      [journalPage "208-209, eq. (5)"
        "retain the selected simple-barrier decay formula package"]
  | .stateLowerRadialSetup =>
      [journalPage "209-211"
        "select the lower-energy radial barrier setup"]
  | .calculateLowerRadialDecay =>
      [journalPage "209-211"
        "separate the higher-angular-momentum preparation step, select the lower-energy matched radial wave, and transfer the barrier calculation to the radial nucleus"]
  | .deriveLowerRadialDecay =>
      [journalPage "210-211"
        "derive the lower-energy decay result for the selected radial wave"
        .reconstructedStep]
  | .retainLowerEquationSixFormula =>
      [journalPage "210-211, eq. (6)"
        "retain the selected lower-energy radial decay formula"]
  | .stateHigherRadialSetup =>
      [journalPage "209-211"
        "select the higher-energy comparison radial barrier setup"]
  | .calculateHigherRadialDecay =>
      [journalPage "209-211"
        "retain the higher-angular-momentum preparation step, select the higher-energy matched radial wave, and apply the radial route to the comparison member"]
  | .deriveHigherRadialDecay =>
      [journalPage "210-211"
        "derive the higher-energy decay result for the selected radial wave"
        .reconstructedStep]
  | .retainHigherEquationSixFormula =>
      [journalPage "210-211, eq. (6)"
        "retain the selected higher-energy radial decay formula"]
  | .calculateGeigerNuttallRelation =>
      [journalPage "211-212, eqs. (6)-(7)"
        "compare the selected radial waves, derive strict physical energy and decay-constant inequalities, and calculate the approximate energy-rate law and curvature"]
  | .deriveGeigerNuttallResult =>
      [journalPage "212" "interpret agreement as support for the mechanism"]
  | .retainEquationSevenFormula =>
      [journalPage "211-212, eq. (7)"
        "retain the selected approximate logarithmic-slope formula"]
  | .retainUnknownPotential =>
      [journalPage "209" "retain the exact nuclear potential as unknown"]
  | .retainGammaAccompaniment =>
      [journalPage "210"
        "retain the stated gamma accompaniment of alpha emission"]
  | .retainTransitionGammaExpectation =>
      [journalPage "210"
        "record the expected association from the prior transition to accompanying gamma radiation"]
  | .retainOpenTransitionGammaMechanism =>
      [journalPage "210"
        "retain the proposed transition-to-gamma mechanism as unresolved"]
  | .assembleQualifiedScope =>
      [journalPage "209-210"
        "combine unknown potential, gamma accompaniment, expected association, and open mechanism"
        .reconstructedStep]
  | .assembleCompleteResult =>
      [originalPaper "complete article" "assemble all scoped routes"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def rectangularRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rectangularPenetration,
    kind := .classicalObstructionAndBarrierMatching,
    dependsOn := [],
    steps := [.stateClassicalBarrier, .calculateRectangularBarrier,
      .deriveRectangularPenetration, .retainSimpleBarrierWaveFormula,
      .deriveOrderedFiniteBarrierTransmission],
    outputs := [.classicalSetup, .rectangularCalculation, .rectangularResult,
      .rectangularFormula, .rectangularTransmission] }

def dampedRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dampedOutgoingDecay, kind := .quasistationaryOutgoingFlux,
    dependsOn := [.rectangularPenetration],
    steps := [.calculateDampedOutgoingState, .deriveDampedDecay,
      .retainSimpleBarrierDecayFormula],
    outputs := [.dampedCalculation, .dampedResult, .dampedFormula] }

def lowerRadialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowerRadialDecay, kind := .radialBarrierTransfer,
    dependsOn := [.dampedOutgoingDecay],
    steps := [.stateLowerRadialSetup, .calculateLowerRadialDecay,
      .deriveLowerRadialDecay, .retainLowerEquationSixFormula],
    outputs := [.lowerRadialSetup, .lowerRadialCalculation,
      .lowerRadialResult, .lowerRadialFormula] }

def higherRadialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherRadialDecay, kind := .radialBarrierTransfer,
    dependsOn := [.dampedOutgoingDecay],
    steps := [.stateHigherRadialSetup, .calculateHigherRadialDecay,
      .deriveHigherRadialDecay, .retainHigherEquationSixFormula],
    outputs := [.higherRadialSetup, .higherRadialCalculation,
      .higherRadialResult, .higherRadialFormula] }

def geigerRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .geigerNuttallComparison, kind := .energyRateComparison,
    dependsOn := [.lowerRadialDecay, .higherRadialDecay],
    steps := [.calculateGeigerNuttallRelation, .deriveGeigerNuttallResult,
      .retainEquationSevenFormula],
    outputs := [.geigerCalculation, .geigerResult, .geigerFormula] }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .approximationAndExpectationScope,
    dependsOn := [],
    steps := [.retainUnknownPotential, .retainGammaAccompaniment,
      .retainTransitionGammaExpectation, .retainOpenTransitionGammaMechanism,
      .assembleQualifiedScope],
    outputs := [.potentialUnknown, .gammaAccompaniment,
      .transitionGammaExpectation, .transitionGammaMechanismOpen,
      .qualifiedScope] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.rectangularPenetration, .dampedOutgoingDecay,
      .lowerRadialDecay, .higherRadialDecay,
      .geigerNuttallComparison, .qualifiedScope],
    steps := [.assembleCompleteResult],
    outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [rectangularRoute, dampedRoute, lowerRadialRoute, higherRadialRoute,
    geigerRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Gamow wave-mechanical alpha decay (1928)"
    sources :=
      [originalPaper "complete original article"
        "original Zeitschrift fur Physik article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem formula_routes_expose_checked_source_formulae :
    rectangularRoute.steps =
        [.stateClassicalBarrier, .calculateRectangularBarrier,
          .deriveRectangularPenetration, .retainSimpleBarrierWaveFormula,
          .deriveOrderedFiniteBarrierTransmission] ∧
      rectangularRoute.outputs =
        [.classicalSetup, .rectangularCalculation, .rectangularResult,
          .rectangularFormula, .rectangularTransmission] ∧
      argument.stepRule? .retainSimpleBarrierWaveFormula =
        some ([.rectangularResult], .rectangularFormula) ∧
      argument.stepRule? .deriveOrderedFiniteBarrierTransmission =
        some ([.rectangularResult], .rectangularTransmission) ∧
      dampedRoute.steps =
        [.calculateDampedOutgoingState, .deriveDampedDecay,
          .retainSimpleBarrierDecayFormula] ∧
      dampedRoute.outputs =
        [.dampedCalculation, .dampedResult, .dampedFormula] ∧
      argument.stepRule? .retainSimpleBarrierDecayFormula =
        some ([.dampedResult], .dampedFormula) ∧
      lowerRadialRoute.steps =
        [.stateLowerRadialSetup, .calculateLowerRadialDecay,
          .deriveLowerRadialDecay, .retainLowerEquationSixFormula] ∧
      lowerRadialRoute.outputs =
        [.lowerRadialSetup, .lowerRadialCalculation,
          .lowerRadialResult, .lowerRadialFormula] ∧
      argument.stepRule? .retainLowerEquationSixFormula =
        some ([.lowerRadialResult], .lowerRadialFormula) ∧
      higherRadialRoute.steps =
        [.stateHigherRadialSetup, .calculateHigherRadialDecay,
          .deriveHigherRadialDecay, .retainHigherEquationSixFormula] ∧
      higherRadialRoute.outputs =
        [.higherRadialSetup, .higherRadialCalculation,
          .higherRadialResult, .higherRadialFormula] ∧
      argument.stepRule? .retainHigherEquationSixFormula =
        some ([.higherRadialResult], .higherRadialFormula) ∧
      geigerRoute.steps =
        [.calculateGeigerNuttallRelation, .deriveGeigerNuttallResult,
          .retainEquationSevenFormula] ∧
      geigerRoute.outputs =
        [.geigerCalculation, .geigerResult, .geigerFormula] ∧
      argument.stepRule? .retainEquationSevenFormula =
        some ([.geigerResult], .geigerFormula) := by
  decide

theorem routes_have_exact_predecessor_graph :
    rectangularRoute.dependsOn = [] ∧
      dampedRoute.dependsOn = [.rectangularPenetration] ∧
        lowerRadialRoute.dependsOn = [.dampedOutgoingDecay] ∧
          higherRadialRoute.dependsOn = [.dampedOutgoingDecay] ∧
            geigerRoute.dependsOn =
              [.lowerRadialDecay, .higherRadialDecay] ∧
              scopeRoute.dependsOn = [] ∧
                completeRoute.dependsOn =
                  [.rectangularPenetration, .dampedOutgoingDecay,
                    .lowerRadialDecay, .higherRadialDecay,
                    .geigerNuttallComparison, .qualifiedScope] := by
  decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateRectangularBarrier =
        some ([], .rectangularCalculation) ∧
      argument.stepRule? .calculateDampedOutgoingState =
        some ([], .dampedCalculation) ∧
      argument.stepRule? .calculateLowerRadialDecay =
        some ([], .lowerRadialCalculation) ∧
      argument.stepRule? .calculateHigherRadialDecay =
        some ([], .higherRadialCalculation) ∧
      argument.stepRule? .calculateGeigerNuttallRelation =
        some ([], .geigerCalculation) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem radial_setups_are_independent_hypotheses :
    argument.stepRule? .stateLowerRadialSetup =
        some ([], .lowerRadialSetup) ∧
      argument.stepRule? .stateHigherRadialSetup =
        some ([], .higherRadialSetup) := by
  exact ⟨by decide, by decide⟩

theorem local_setup_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateClassicalBarrier =
        some ([], .classicalSetup) ∧
      argument.stepRule? .retainUnknownPotential =
        some ([], .potentialUnknown) ∧
      argument.stepRule? .retainGammaAccompaniment =
        some ([], .gammaAccompaniment) ∧
      argument.stepRule? .retainTransitionGammaExpectation =
        some ([], .transitionGammaExpectation) ∧
      argument.stepRule? .retainOpenTransitionGammaMechanism =
        some ([], .transitionGammaMechanismOpen) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveRectangularPenetration =
        some ([.classicalSetup, .rectangularCalculation],
          .rectangularResult) ∧
      argument.stepRule? .deriveDampedDecay =
        some ([.rectangularResult, .dampedCalculation], .dampedResult) ∧
      argument.stepRule? .deriveLowerRadialDecay =
        some ([.dampedResult, .lowerRadialSetup,
          .lowerRadialCalculation], .lowerRadialResult) ∧
      argument.stepRule? .deriveHigherRadialDecay =
        some ([.dampedResult, .higherRadialSetup,
          .higherRadialCalculation], .higherRadialResult) ∧
      argument.stepRule? .deriveGeigerNuttallResult =
        some ([.lowerRadialResult, .higherRadialResult,
          .geigerCalculation], .geigerResult) ∧
      argument.stepRule? .assembleQualifiedScope =
        some ([.potentialUnknown, .gammaAccompaniment,
          .transitionGammaExpectation, .transitionGammaMechanismOpen],
          .qualifiedScope) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.rectangularResult, .dampedResult,
          .lowerRadialResult, .higherRadialResult,
          .geigerResult, .qualifiedScope], .completeResult) := by
  exact
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .rectangularFormula .deriveRectangularPenetration ∧
      argument.ClaimReliesOnStep
        .dampedResult .deriveRectangularPenetration ∧
      argument.ClaimReliesOnStep
        .dampedFormula .deriveDampedDecay ∧
      argument.ClaimReliesOnStep
        .lowerRadialResult .deriveDampedDecay ∧
      argument.ClaimReliesOnStep
        .lowerRadialFormula .deriveLowerRadialDecay ∧
      argument.ClaimReliesOnStep
        .higherRadialResult .deriveDampedDecay ∧
      argument.ClaimReliesOnStep
        .higherRadialFormula .deriveHigherRadialDecay ∧
      argument.ClaimReliesOnStep
        .geigerResult .deriveLowerRadialDecay ∧
      argument.ClaimReliesOnStep
        .geigerResult .deriveHigherRadialDecay ∧
      argument.ClaimReliesOnStep
        .geigerFormula .deriveGeigerNuttallResult ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveGeigerNuttallResult ∧
      argument.ClaimReliesOnStep
        .completeResult .assembleQualifiedScope := by
  decide

theorem radial_results_retain_controlled_approximation_status :
    argument.ClaimReliesOnJustification
        .lowerRadialResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .higherRadialResult .controlledApproximation := by
  decide

theorem radial_results_retain_prior_s_wave_preparation_steps :
    argument.ClaimReliesOnStep
        .lowerRadialResult .calculateLowerRadialDecay ∧
      argument.ClaimReliesOnStep
        .higherRadialResult .calculateHigherRadialDecay := by
  decide

theorem scope_retains_gamma_accompaniment_step :
    argument.ClaimReliesOnStep
      .qualifiedScope .retainGammaAccompaniment := by
  decide

theorem geiger_result_retains_approximate_and_interpretive_status :
    argument.ClaimReliesOnJustification
        .geigerResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .geigerResult .interpretiveInference := by
  decide

theorem scope_retains_imported_expectation_and_open_status :
    argument.ClaimReliesOnJustification
        .qualifiedScope .importedResult ∧
      argument.ClaimReliesOnJustification
        .qualifiedScope .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .qualifiedScope .openObligation := by
  decide

end PhysicsLogic.Papers.Gamow1928
