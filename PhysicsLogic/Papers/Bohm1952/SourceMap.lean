import PhysicsLogic.Logic.Route

/-!
# Bohm 1952 Source Map

This auxiliary module records the order, provenance, and epistemic status of
the two-paper argument. The proposition-valued formalization is in
`PhysicsLogic.Papers.Bohm1952`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohm1952

open PhysicsLogic.Logic

inductive Atom where
  | schrodingerPolarSetup
  | polarDecompositionCalculation
  | printedPolarReductionFormulaBundle
  | continuityAndQuantumHamiltonJacobi
  | configurationGuidancePostulates
  | trajectoryExistenceUniquenessCalculation
  | deterministicContinuousMotion
  | stationaryStateSetup
  | stationaryStateCalculation
  | twoSlitSetup
  | twoSlitCalculation
  | oneParticleExampleConclusions
  | manyBodySetup
  | manyBodyCalculation
  | configurationSpaceNonlocality
  | transitionPacketSetup
  | transitionPacketCalculation
  | correlatedQuantizedTransition
  | measurementPacketSetup
  | measurementPacketCalculation
  | effectiveCollapseWithoutFundamentalCollapse
  | equivarianceSetup
  | equivarianceCalculation
  | equilibriumPreservation
  | relaxationAssessment
  | qualifiedRelaxationClaim
  | standardMomentumMeasurementRun
  | contextualObservableCalculation
  | contextualMomentumConclusion
  | eprSetup
  | eprCalculation
  | nonlocalInfluenceWithoutEquilibriumSignal
  | radiationFieldSetup
  | radiationFieldCalculation
  | radiationQuantumConclusion
  | completionSetup
  | supplementedDeterministicCompletion
  | predictiveBranchingSetup
  | individualOutcomeDetermination
  | probabilisticPredictionWithDeterminateOutcome
  | paperScopeAssessment
  | qualifiedEmpiricalScope
deriving DecidableEq, Repr

inductive ClaimId where
  | polarSetup
  | polarCalculation
  | polarFormula
  | polarConclusion
  | guidancePostulates
  | trajectoryCalculation
  | deterministicMotion
  | stationarySetup
  | stationaryCalculation
  | slitSetup
  | slitCalculation
  | examplesConclusion
  | manyBodySetup
  | manyBodyCalculation
  | nonlocalManyBody
  | transitionSetup
  | transitionCalculation
  | transitionConclusion
  | measurementSetup
  | measurementCalculation
  | effectiveCollapse
  | equilibriumSetup
  | equilibriumCalculation
  | equilibriumPreserved
  | relaxationAssessment
  | relaxationQualified
  | momentumRun
  | contextualCalculation
  | contextualConclusion
  | eprSetup
  | eprCalculation
  | eprConclusion
  | radiationSetup
  | radiationCalculation
  | radiationConclusion
  | completionSetup
  | completionConclusion
  | branchingSetup
  | outcomeDetermination
  | statisticalDeterminism
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive StepId where
  | statePolarSetup
  | supplyPolarCalculation
  | retainPolarFormula
  | derivePolarConclusion
  | stateGuidancePostulates
  | supplyTrajectoryCalculation
  | deriveDeterministicMotion
  | stateStationarySetup
  | supplyStationaryCalculation
  | stateSlitSetup
  | supplySlitCalculation
  | deriveExamplesConclusion
  | stateManyBodySetup
  | supplyManyBodyCalculation
  | deriveManyBodyNonlocality
  | stateTransitionSetup
  | supplyTransitionCalculation
  | deriveTransitionConclusion
  | stateMeasurementSetup
  | supplyMeasurementCalculation
  | deriveEffectiveCollapse
  | stateEquilibriumSetup
  | supplyEquivarianceCalculation
  | deriveEquilibriumPreservation
  | stateRelaxationAssessment
  | retainQualifiedRelaxation
  | stateMomentumRun
  | supplyContextualCalculation
  | deriveContextualConclusion
  | stateEprSetup
  | supplyEprCalculation
  | deriveEprConclusion
  | stateRadiationSetup
  | supplyRadiationCalculation
  | deriveRadiationConclusion
  | stateCompletionSetup
  | deriveCompletionConclusion
  | stateBranchingSetup
  | stateOutcomeDetermination
  | deriveStatisticalDeterminism
  | stateScopeAssessment
  | retainQualifiedScope
deriving DecidableEq, Repr

inductive RouteId where
  | schrodingerDecomposition
  | configurationGuidance
  | oneParticleExamples
  | manyBodyTransitions
  | measurementPackets
  | equilibriumStatistics
  | contextualObservables
  | eprNonlocality
  | radiationField
  | completionAndScope
deriving DecidableEq, Repr

inductive RouteKind where
  | polarSchrodingerReduction
  | addedConfigurationDynamics
  | stationaryAndInterferenceExamples
  | configurationSpaceAndScatteringPackets
  | apparatusPacketSelection
  | equivarianceAndRelaxationStatus
  | apparatusContextualObservable
  | eprConfigurationSpaceInfluence
  | fieldModeConfigurationExtension
  | empiricalCompletionAndQualifiedExtensions
deriving DecidableEq, Repr

def partI
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. Bohm, A Suggested Interpretation of the Quantum Theory in Terms of Hidden Variables. I, Physical Review 85 (1952) 166-179"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def partII
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "D. Bohm, A Suggested Interpretation of the Quantum Theory in Terms of Hidden Variables. II, Physical Review 85 (1952) 180-193"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .polarSetup .schrodingerPolarSetup .setupPremise
      [partI 170
        "section 4, equations (1)-(3), one-particle Schrödinger equation and psi=R exp(iS/hbar)"],
    paperClaim .polarCalculation .polarDecompositionCalculation .intermediate
      [partI 170
        "section 4, equations (4)-(8), separation into real equations and definition of the quantum potential"
        .reconstructedStep],
    paperClaim .polarFormula .printedPolarReductionFormulaBundle .intermediate
      [partI 170
        "equations (5), (6), and (8) print P=R squared, continuity, modified Hamilton-Jacobi, and quantum-potential value relations on a regular polar region",
       partI 170
        "realize the printed derivatives on an open regular coordinate chart, calibrate the selected physical values, and exclude amplitude nodes before using the polar divisions"
        .reconstructedStep],
    paperClaim .polarConclusion .continuityAndQuantumHamiltonJacobi
      .mainConclusion
      [partI 170
        "the polar equations have continuity and Hamilton-Jacobi forms with the additional quantum potential"],

    paperClaim .guidancePostulates .configurationGuidancePostulates
      .setupPremise
      [partI 170
        "section 4 adds a precisely defined particle position, momentum p=grad S, and force from the quantum potential; the printed guidance velocity is v=grad S/m"],
    paperClaim .trajectoryCalculation
      .trajectoryExistenceUniquenessCalculation .intermediate
      [partI 170
        "the actual phase-gradient velocity is integrated on a regular interval; a uniform spatial Lipschitz bound, clock and state decoding, and the identification of selected-state successors with all admissible solutions are explicit reconstructed inputs; the separate universal determinism premise is not derived from one local interval"
        .reconstructedStep],
    paperClaim .deterministicMotion .deterministicContinuousMotion
      .mainConclusion
      [partI 166
        "the completed individual system has precise continuous change determined by definite laws",
       partI 171
        "the wave and initial particle data determine the trajectory through p=grad S and v=grad S/m"],

    paperClaim .stationarySetup .stationaryStateSetup .setupPremise
      [partI 173
        "section 5, stationary states with real spatial wavefunctions"],
    paperClaim .stationaryCalculation .stationaryStateCalculation
      .intermediate
      [partI 173
        "for an s state grad S vanishes while the quantum force balances the classical force; particle velocity and kinetic energy vanish, without fixing the sign or zero of total energy"
        .reconstructedStep],
    paperClaim .slitSetup .twoSlitSetup .setupPremise
      [partI 173
        "section 5, an electron wave crosses a two-slit system while the particle has an actual position"],
    paperClaim .slitCalculation .twoSlitCalculation .intermediate
      [partI 174
        "the actual but uncontrolled slit passage and wave-mediated quantum potential reproduce interference"
        .reconstructedStep],
    paperClaim .examplesConclusion .oneParticleExampleConclusions
      .mainConclusion
      [partI 173
        "stationary energy need not be kinetic particle motion: grad S=0, v=0, and the classical and quantum forces balance; the energy sign is not fixed by this argument",
       partI 174
        "definite trajectories coexist with the interference pattern"],

    paperClaim .manyBodySetup .manyBodySetup .setupPremise
      [partI 174
        "section 6 generalizes the wave and trajectory to configuration space"],
    paperClaim .manyBodyCalculation .manyBodyCalculation .intermediate
      [partI 175
        "equations (16)-(18), the effective force on particles depends on the full many-particle configuration"
        .reconstructedStep],
    paperClaim .nonlocalManyBody .configurationSpaceNonlocality
      .mainConclusion
      [partI 175
        "the many-body quantum force is an additional interaction whose pair effect can depend on every other particle"],
    paperClaim .transitionSetup .transitionPacketSetup .setupPremise
      [partI 176
        "section 7, interacting incident and scattered packets correlated with atomic stationary states"],
    paperClaim .transitionCalculation .transitionPacketCalculation
      .intermediate
      [partI 177
        "separated outgoing packets, actual packet occupancy, and the |psi|^2 ensemble calculation"
        .reconstructedStep],
    paperClaim .transitionConclusion .correlatedQuantizedTransition
      .mainConclusion
      [partI 177
        "one occupied outgoing packet leaves a correlated definite atomic energy and reproduces the standard transition probability"],

    paperClaim .measurementSetup .measurementPacketSetup .setupPremise
      [partII 181
        "section 2, the system-apparatus interaction correlates eigencomponents with displaced apparatus packets whose centers are selected by their eigenvalues"],
    paperClaim .measurementCalculation .measurementPacketCalculation
      .intermediate
      [partII 181
        "equations (8)-(11), nonoverlapping apparatus packets and actual apparatus configuration select one packet, with exactly one occupied apparatus configuration and packet weights |c_q|^2"
        .reconstructedStep],
    paperClaim .effectiveCollapse
      .effectiveCollapseWithoutFundamentalCollapse .mainConclusion
      [partII 182
        "the occupied packet gives a definite record, other packets can be ignored, and the standard outcome weights follow; unoccupied wave packets remain and do not imply fundamental collapse"],

    paperClaim .equilibriumSetup .equivarianceSetup .setupPremise
      [partI 171
        "the particle ensemble initially has density |psi|^2 and follows the same continuity flow"],
    paperClaim .equilibriumCalculation .equivarianceCalculation
      .intermediate
      [partI 171
        "the continuity equation and guidance give common transport of ensemble and squared-wave laws; normalized laws, a calibrated real clock, initial-value phase-gradient trajectories on a regular node-free interval, and measure pushforward transport are separate explicit analytic inputs"
        .reconstructedStep],
    paperClaim .equilibriumPreserved .equilibriumPreservation
      .mainConclusion
      [partI 171
        "once the |psi|^2 ensemble exists, the equations preserve it along configurations whose actual velocity is the Born current divided by its positive density"],
    paperClaim .relaxationAssessment .relaxationAssessment .setupPremise
      [partII 186
        "section 7 compares relaxation to a Boltzmann H-theorem argument but explicitly does not provide a detailed proof"],
    paperClaim .relaxationQualified .qualifiedRelaxationClaim
      .mainConclusion
      [partII 186
        "relaxation from arbitrary nonequilibrium is presented as plausible rather than established"],

    paperClaim .momentumRun .standardMomentumMeasurementRun .setupPremise
      [partII 183
        "sections 4-5 analyze a standard momentum-observable measurement"],
    paperClaim .contextualCalculation .contextualObservableCalculation
      .intermediate
      [partII 184
        "the interaction changes the wave and can transfer momentum even when the interaction operator commutes with momentum; incompatible apparatuses use distinct apparatus-hidden-variable distributions"
        .reconstructedStep],
    paperClaim .contextualConclusion .contextualMomentumConclusion
      .mainConclusion
      [partII 183
        "a standard observable is not generally a premeasurement property of the observed system alone; an initially stationary particle can yield a nonzero momentum record"],

    paperClaim .eprSetup .eprSetup .setupPremise
      [partII 186
        "section 8, the EPR-correlated two-particle wave is represented in configuration space with x1-x2=a and p1+p2=0"],
    paperClaim .eprCalculation .eprCalculation .intermediate
      [partII 186
        "a measurement choice changes the full wave and transmits an instantaneous configuration-space influence"
        .reconstructedStep],
    paperClaim .eprConclusion .nonlocalInfluenceWithoutEquilibriumSignal
      .mainConclusion
      [partII 187
        "the present theory has instantaneous influence but no controllable signal and retains the standard relativistic predictions; the equilibrium operational marginal is unchanged"],

    paperClaim .radiationSetup .radiationFieldSetup .setupPremise
      [partII 189
        "Appendix A assigns actual Fourier-mode coordinates and a super-wave functional to the electromagnetic field"],
    paperClaim .radiationCalculation .radiationFieldCalculation
      .intermediate
      [partII 189
        "equations (A6)-(A20), field quantum potential and separated photoelectric and Compton packets"
        .reconstructedStep],
    paperClaim .radiationConclusion .radiationQuantumConclusion
      .mainConclusion
      [partII 191
        "occupied packets yield quantized energy transfer and the standard photoelectric and Compton probabilities"],

    paperClaim .completionSetup .completionSetup .setupPremise
      [partI 166
        "the wave-only description is treated as incomplete and supplemented by actual configuration",
       partII 180
        "the three special assumptions recover all standard measurement predictions"],
    paperClaim .completionConclusion
      .supplementedDeterministicCompletion .mainConclusion
      [partI 166
        "the wave function is not assumed to be the most complete possible individual-system specification, while hidden variables permit a precise description"
        .normalizedStatement,
       partI 168
        "the alternative adds precisely definable elements absent from the wave-only description"
        .normalizedStatement,
       partII 188
        "summary: a precise particle plus wave description is an empirically equivalent deterministic completion in the present domain"],
    paperClaim .branchingSetup .predictiveBranchingSetup .setupPremise
      [partII 182
        "several measurement outcomes have nonzero ensemble probabilities"],
    paperClaim .outcomeDetermination .individualOutcomeDetermination
      .setupPremise
      [partII 182
        "the initial combined wave and particle-apparatus configuration determine the individual result"],
    paperClaim .statisticalDeterminism
      .probabilisticPredictionWithDeterminateOutcome .mainConclusion
      [partII 180
        "probability is practical ignorance of initial conditions rather than fundamental indeterminism"],
    paperClaim .scopeAssessment .paperScopeAssessment .setupPremise
      [partI 179
        "section 9 proposes short-distance modifications without giving an experimental theory",
       partII 187
        "a relativistic extension is discussed as an open possibility"],
    paperClaim .scopeConclusion .qualifiedEmpiricalScope .mainConclusion
      [partII 188
        "the interpretations are indistinguishable where present quantum theory applies, while proposed departures remain speculative"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .statePolarSetup, premises := [], conclusion := .polarSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyPolarCalculation, premises := [],
      conclusion := .polarCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainPolarFormula,
      premises := [.polarSetup, .polarCalculation],
      conclusion := .polarFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .derivePolarConclusion,
      premises := [.polarSetup, .polarCalculation, .polarFormula],
      conclusion := .polarConclusion, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGuidancePostulates, premises := [],
      conclusion := .guidancePostulates, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTrajectoryCalculation,
      premises := [],
      conclusion := .trajectoryCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveDeterministicMotion,
      premises := [.guidancePostulates, .trajectoryCalculation],
      conclusion := .deterministicMotion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateStationarySetup, premises := [],
      conclusion := .stationarySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyStationaryCalculation,
      premises := [],
      conclusion := .stationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateSlitSetup, premises := [], conclusion := .slitSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplySlitCalculation, premises := [],
      conclusion := .slitCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExamplesConclusion,
      premises := [.stationarySetup, .stationaryCalculation,
        .slitSetup, .slitCalculation],
      conclusion := .examplesConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateManyBodySetup, premises := [],
      conclusion := .manyBodySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyManyBodyCalculation, premises := [],
      conclusion := .manyBodyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveManyBodyNonlocality,
      premises := [.manyBodySetup, .manyBodyCalculation],
      conclusion := .nonlocalManyBody,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateTransitionSetup, premises := [],
      conclusion := .transitionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTransitionCalculation,
      premises := [],
      conclusion := .transitionCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTransitionConclusion,
      premises := [.transitionSetup, .transitionCalculation],
      conclusion := .transitionConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateMeasurementSetup, premises := [],
      conclusion := .measurementSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMeasurementCalculation,
      premises := [],
      conclusion := .measurementCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEffectiveCollapse,
      premises := [.measurementSetup, .measurementCalculation],
      conclusion := .effectiveCollapse,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateEquilibriumSetup, premises := [],
      conclusion := .equilibriumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyEquivarianceCalculation,
      premises := [],
      conclusion := .equilibriumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEquilibriumPreservation,
      premises := [.equilibriumSetup, .equilibriumCalculation],
      conclusion := .equilibriumPreserved,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateRelaxationAssessment, premises := [],
      conclusion := .relaxationAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .retainQualifiedRelaxation,
      premises := [.equilibriumPreserved, .relaxationAssessment],
      conclusion := .relaxationQualified,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateMomentumRun, premises := [],
      conclusion := .momentumRun, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyContextualCalculation, premises := [],
      conclusion := .contextualCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveContextualConclusion,
      premises := [.momentumRun, .contextualCalculation],
      conclusion := .contextualConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateEprSetup, premises := [], conclusion := .eprSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyEprCalculation, premises := [],
      conclusion := .eprCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEprConclusion,
      premises := [.eprSetup, .eprCalculation],
      conclusion := .eprConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateRadiationSetup, premises := [],
      conclusion := .radiationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRadiationCalculation,
      premises := [],
      conclusion := .radiationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveRadiationConclusion,
      premises := [.radiationSetup, .radiationCalculation],
      conclusion := .radiationConclusion,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateCompletionSetup, premises := [],
      conclusion := .completionSetup, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveCompletionConclusion,
      premises := [.completionSetup, .deterministicMotion],
      conclusion := .completionConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateBranchingSetup, premises := [],
      conclusion := .branchingSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateOutcomeDetermination, premises := [],
      conclusion := .outcomeDetermination, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveStatisticalDeterminism,
      premises := [.branchingSetup, .outcomeDetermination],
      conclusion := .statisticalDeterminism,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .retainQualifiedScope, premises := [.scopeAssessment],
      conclusion := .scopeConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .statePolarSetup => [partI 170 "section 4 setup"]
  | .supplyPolarCalculation =>
      [partI 170 "equations (4)-(8)" .reconstructedStep]
  | .retainPolarFormula =>
      [partI 170
        "retain equations (5), (6), and the R-form quantum-potential relation in equation (8)"]
  | .derivePolarConclusion =>
      [partI 170 "continuity and modified Hamilton-Jacobi interpretation"]
  | .stateGuidancePostulates =>
      [partI 170 "actual position, p=grad S, v=grad S/m, and quantum force"]
  | .supplyTrajectoryCalculation =>
      [partI 171 "integration of the guidance field" .reconstructedStep]
  | .deriveDeterministicMotion =>
      [partI 171 "field and initial configuration determine motion"]
  | .stateStationarySetup => [partI 173 "section 5 stationary states"]
  | .supplyStationaryCalculation =>
      [partI 173
        "s-state force balance with grad S=0, zero kinetic energy, and nonzero total energy"
        .reconstructedStep]
  | .stateSlitSetup => [partI 173 "two-slit example"]
  | .supplySlitCalculation =>
      [partI 174 "trajectory and interference analysis" .reconstructedStep]
  | .deriveExamplesConclusion =>
      [partI 174 "single causal model for the examples"]
  | .stateManyBodySetup => [partI 174 "section 6"]
  | .supplyManyBodyCalculation =>
      [partI 175 "equations (16)-(18)" .reconstructedStep]
  | .deriveManyBodyNonlocality =>
      [partI 175 "full-configuration dependence of effective force"]
  | .stateTransitionSetup => [partI 176 "section 7 scattering setup"]
  | .supplyTransitionCalculation =>
      [partI 177 "separated outgoing packets" .reconstructedStep]
  | .deriveTransitionConclusion =>
      [partI 177 "definite correlated final state and standard probability"]
  | .stateMeasurementSetup => [partII 181 "section 2 apparatus coupling"]
  | .supplyMeasurementCalculation =>
      [partII 181
        "equations (8)-(11): separated packet centers, one actual apparatus configuration, and |c_q|^2 weights"
        .reconstructedStep]
  | .deriveEffectiveCollapse =>
      [partII 182
        "occupied packet and effective wavefunction without deleting the unoccupied wave branch"]
  | .stateEquilibriumSetup => [partI 171 "equilibrium ensemble setup"]
  | .supplyEquivarianceCalculation =>
      [partI 171 "continuity preservation" .reconstructedStep]
  | .deriveEquilibriumPreservation =>
      [partI 171 "preserved |psi|^2 density"]
  | .stateRelaxationAssessment =>
      [partII 185 "Boltzmann analogy and omitted proof"]
  | .retainQualifiedRelaxation =>
      [partII 185 "plausibility is retained as expectation"]
  | .stateMomentumRun => [partII 183 "momentum-observable measurement"]
  | .supplyContextualCalculation =>
      [partII 184
        "wave-mediated momentum transfer and apparatus-dependent hidden-variable distributions"
        .reconstructedStep]
  | .deriveContextualConclusion =>
      [partII 183 "observable is apparatus-system potentiality"]
  | .stateEprSetup =>
      [partII 186 "section 8 EPR state with x1-x2=a and p1+p2=0"]
  | .supplyEprCalculation =>
      [partII 186 "instantaneous quantum-force change" .reconstructedStep]
  | .deriveEprConclusion =>
      [partII 187
        "no signal under the present theory because the operational equilibrium marginal is unchanged"]
  | .stateRadiationSetup => [partII 189 "Appendix A field modes"]
  | .supplyRadiationCalculation =>
      [partII 189 "Appendix A calculations" .reconstructedStep]
  | .deriveRadiationConclusion =>
      [partII 191 "photoelectric and Compton conclusions"]
  | .stateCompletionSetup =>
      [partI 166 "supplemented description",
       partII 180 "same standard predictions"]
  | .deriveCompletionConclusion =>
      [partI 166 "wave-only incompleteness and supplemented precise description"
        .reconstructedStep,
       partII 188 "summary of the deterministic completion"]
  | .stateBranchingSetup =>
      [partII 182 "multiple nonzero outcome probabilities"]
  | .stateOutcomeDetermination =>
      [partII 182 "individual result fixed by initial complete state"]
  | .deriveStatisticalDeterminism =>
      [partII 180 "probability as practical ignorance"]
  | .stateScopeAssessment =>
      [partI 179 "proposed modifications",
       partII 187 "open relativistic completion"]
  | .retainQualifiedScope =>
      [partII 188 "empirical equivalence and speculative extension scope"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def schrodingerRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .schrodingerDecomposition, kind := .polarSchrodingerReduction,
    dependsOn := [],
    steps := [.statePolarSetup, .supplyPolarCalculation,
      .retainPolarFormula, .derivePolarConclusion],
    outputs := [.polarConclusion] }

def guidanceRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .configurationGuidance, kind := .addedConfigurationDynamics,
    dependsOn := [],
    steps := [.stateGuidancePostulates, .supplyTrajectoryCalculation,
      .deriveDeterministicMotion],
    outputs := [.deterministicMotion] }

def examplesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneParticleExamples,
    kind := .stationaryAndInterferenceExamples,
    dependsOn := [],
    steps := [.stateStationarySetup, .supplyStationaryCalculation,
      .stateSlitSetup, .supplySlitCalculation,
      .deriveExamplesConclusion],
    outputs := [.examplesConclusion] }

def manyBodyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .manyBodyTransitions,
    kind := .configurationSpaceAndScatteringPackets,
    dependsOn := [],
    steps := [.stateManyBodySetup, .supplyManyBodyCalculation,
      .deriveManyBodyNonlocality, .stateTransitionSetup,
      .supplyTransitionCalculation, .deriveTransitionConclusion],
    outputs := [.nonlocalManyBody, .transitionConclusion] }

def measurementRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .measurementPackets, kind := .apparatusPacketSelection,
    dependsOn := [],
    steps := [.stateMeasurementSetup, .supplyMeasurementCalculation,
      .deriveEffectiveCollapse],
    outputs := [.effectiveCollapse] }

def equilibriumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equilibriumStatistics,
    kind := .equivarianceAndRelaxationStatus,
    dependsOn := [],
    steps := [.stateEquilibriumSetup, .supplyEquivarianceCalculation,
      .deriveEquilibriumPreservation, .stateRelaxationAssessment,
      .retainQualifiedRelaxation],
    outputs := [.equilibriumPreserved, .relaxationQualified] }

def contextualRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .contextualObservables,
    kind := .apparatusContextualObservable,
    dependsOn := [],
    steps := [.stateMomentumRun, .supplyContextualCalculation,
      .deriveContextualConclusion],
    outputs := [.contextualConclusion] }

def eprRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .eprNonlocality, kind := .eprConfigurationSpaceInfluence,
    dependsOn := [],
    steps := [.stateEprSetup, .supplyEprCalculation,
      .deriveEprConclusion],
    outputs := [.eprConclusion] }

def radiationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .radiationField, kind := .fieldModeConfigurationExtension,
    dependsOn := [],
    steps := [.stateRadiationSetup, .supplyRadiationCalculation,
      .deriveRadiationConclusion],
    outputs := [.radiationConclusion] }

def completionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completionAndScope,
    kind := .empiricalCompletionAndQualifiedExtensions,
    dependsOn := [.configurationGuidance],
    steps := [.stateCompletionSetup, .deriveCompletionConclusion,
      .stateBranchingSetup, .stateOutcomeDetermination,
      .deriveStatisticalDeterminism, .stateScopeAssessment,
      .retainQualifiedScope],
    outputs := [.completionConclusion, .statisticalDeterminism,
      .scopeConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [schrodingerRoute, guidanceRoute, examplesRoute, manyBodyRoute,
    measurementRoute, equilibriumRoute, contextualRoute, eprRoute,
    radiationRoute, completionRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Bohm's deterministic configuration completion of quantum theory (1952)"
    sources :=
      [partI 166 "complete original Part I, pp. 166-179",
       partII 180 "complete original Part II, pp. 180-193"]
    claims := claims
    steps := steps
    mainConclusion := .completionConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    schrodingerRoute.dependsOn = [] ∧
      guidanceRoute.dependsOn = [] ∧
      examplesRoute.dependsOn = [] ∧
      manyBodyRoute.dependsOn = [] ∧
      measurementRoute.dependsOn = [] ∧
      equilibriumRoute.dependsOn = [] ∧
      contextualRoute.dependsOn = [] ∧
      eprRoute.dependsOn = [] ∧
      radiationRoute.dependsOn = [] ∧
      completionRoute.dependsOn = [.configurationGuidance] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds schrodingerRoute = [] ∧
      routedArgument.routeDependencyIds guidanceRoute = [] ∧
      routedArgument.routeDependencyIds examplesRoute = [] ∧
      routedArgument.routeDependencyIds manyBodyRoute = [] ∧
      routedArgument.routeDependencyIds measurementRoute = [] ∧
      routedArgument.routeDependencyIds equilibriumRoute = [] ∧
      routedArgument.routeDependencyIds contextualRoute = [] ∧
      routedArgument.routeDependencyIds eprRoute = [] ∧
      routedArgument.routeDependencyIds radiationRoute = [] ∧
      routedArgument.routeDependencyIds completionRoute =
        [.configurationGuidance] := by
  decide

theorem early_local_inputs_are_independent_hypotheses :
    argument.stepRule? .statePolarSetup =
        some ([], .polarSetup) ∧
      argument.stepRule? .stateGuidancePostulates =
        some ([], .guidancePostulates) ∧
      argument.stepRule? .stateStationarySetup =
        some ([], .stationarySetup) ∧
      argument.stepRule? .stateSlitSetup =
        some ([], .slitSetup) ∧
      argument.stepRule? .stateManyBodySetup =
        some ([], .manyBodySetup) ∧
      argument.stepRule? .stateTransitionSetup =
        some ([], .transitionSetup) ∧
      argument.stepRule? .stateMeasurementSetup =
        some ([], .measurementSetup) ∧
      argument.stepRule? .stateEquilibriumSetup =
        some ([], .equilibriumSetup) := by
  native_decide

theorem late_local_inputs_are_independent_hypotheses :
    argument.stepRule? .stateRelaxationAssessment =
        some ([], .relaxationAssessment) ∧
      argument.stepRule? .stateMomentumRun =
        some ([], .momentumRun) ∧
      argument.stepRule? .stateEprSetup =
        some ([], .eprSetup) ∧
      argument.stepRule? .stateRadiationSetup =
        some ([], .radiationSetup) ∧
      argument.stepRule? .stateCompletionSetup =
        some ([], .completionSetup) ∧
      argument.stepRule? .stateBranchingSetup =
        some ([], .branchingSetup) ∧
      argument.stepRule? .stateOutcomeDetermination =
        some ([], .outcomeDetermination) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

-- These implication-shaped calculations are source-supplied contracts.
-- Result steps apply them to the selected setups.
theorem early_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyPolarCalculation =
        some ([], .polarCalculation) ∧
      argument.stepRule? .supplyTrajectoryCalculation =
        some ([], .trajectoryCalculation) ∧
      argument.stepRule? .supplyStationaryCalculation =
        some ([], .stationaryCalculation) ∧
      argument.stepRule? .supplySlitCalculation =
        some ([], .slitCalculation) ∧
      argument.stepRule? .supplyManyBodyCalculation =
        some ([], .manyBodyCalculation) ∧
      argument.stepRule? .supplyTransitionCalculation =
        some ([], .transitionCalculation) := by
  native_decide

theorem late_calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyMeasurementCalculation =
        some ([], .measurementCalculation) ∧
      argument.stepRule? .supplyEquivarianceCalculation =
        some ([], .equilibriumCalculation) ∧
      argument.stepRule? .supplyContextualCalculation =
        some ([], .contextualCalculation) ∧
      argument.stepRule? .supplyEprCalculation =
        some ([], .eprCalculation) ∧
      argument.stepRule? .supplyRadiationCalculation =
        some ([], .radiationCalculation) := by
  native_decide

theorem printed_polar_formula_step_applies_exact_calculation_inputs :
    argument.stepRule? .retainPolarFormula =
      some ([.polarSetup, .polarCalculation], .polarFormula) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .derivePolarConclusion =
        some ([.polarSetup, .polarCalculation, .polarFormula],
          .polarConclusion) ∧
      argument.stepRule? .deriveDeterministicMotion =
        some ([.guidancePostulates, .trajectoryCalculation],
          .deterministicMotion) ∧
      argument.stepRule? .deriveExamplesConclusion =
        some ([.stationarySetup, .stationaryCalculation,
          .slitSetup, .slitCalculation], .examplesConclusion) ∧
      argument.stepRule? .deriveManyBodyNonlocality =
        some ([.manyBodySetup, .manyBodyCalculation],
          .nonlocalManyBody) ∧
      argument.stepRule? .deriveTransitionConclusion =
        some ([.transitionSetup, .transitionCalculation],
          .transitionConclusion) ∧
      argument.stepRule? .deriveEffectiveCollapse =
        some ([.measurementSetup, .measurementCalculation],
          .effectiveCollapse) := by
  native_decide

theorem polar_result_retains_printed_formula_step :
    argument.ClaimReliesOnStep
      .polarConclusion .retainPolarFormula := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveEquilibriumPreservation =
        some ([.equilibriumSetup, .equilibriumCalculation],
          .equilibriumPreserved) ∧
      argument.stepRule? .retainQualifiedRelaxation =
        some ([.equilibriumPreserved, .relaxationAssessment],
          .relaxationQualified) ∧
      argument.stepRule? .deriveContextualConclusion =
        some ([.momentumRun, .contextualCalculation],
          .contextualConclusion) ∧
      argument.stepRule? .deriveEprConclusion =
        some ([.eprSetup, .eprCalculation], .eprConclusion) ∧
      argument.stepRule? .deriveRadiationConclusion =
        some ([.radiationSetup, .radiationCalculation],
          .radiationConclusion) ∧
      argument.stepRule? .deriveCompletionConclusion =
        some ([.completionSetup, .deterministicMotion],
          .completionConclusion) ∧
      argument.stepRule? .deriveStatisticalDeterminism =
        some ([.branchingSetup, .outcomeDetermination],
          .statisticalDeterminism) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([.scopeAssessment], .scopeConclusion) := by
  native_decide

theorem independent_paper_local_routes_do_not_claim_unearned_predecessor_outputs :
    guidanceRoute.dependsOn = [] ∧
      examplesRoute.dependsOn = [] ∧
        manyBodyRoute.dependsOn = [] ∧
          measurementRoute.dependsOn = [] ∧
            equilibriumRoute.dependsOn = [] ∧
              contextualRoute.dependsOn = [] ∧
                eprRoute.dependsOn = [] ∧
                  radiationRoute.dependsOn = [] := by
  decide

theorem completion_route_consumes_certified_deterministic_motion :
    completionRoute.dependsOn = [.configurationGuidance] ∧
      argument.ClaimReliesOnStep
        .completionConclusion .deriveDeterministicMotion := by
  decide

theorem relaxation_claim_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .relaxationQualified .authorExpectation := by decide

theorem radiation_route_retains_deferred_calculation :
    argument.ClaimReliesOnJustification
      .radiationConclusion .deferredCalculation := by decide

theorem completion_retains_added_physical_postulates :
    argument.ClaimReliesOnJustification
      .completionConclusion .physicalPrinciple := by decide

theorem scope_retains_open_short_distance_and_relativistic_obligations :
    argument.ClaimReliesOnJustification
      .scopeConclusion .openObligation := by decide

end PhysicsLogic.Papers.Bohm1952
