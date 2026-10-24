import PhysicsLogic.Papers.AMPS2012.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for the AMPS Firewall Argument

Independent hand-written ledgers distinguish the old-black-hole entropy
contradiction from the typicality-dependent mode argument, the conditional
mining extension, the author's post-scrambling expectation, and the openly
unresolved de Sitter case. Finite physical countermodels keep pair
factorization, projection, actual number-state selection, causal propagation,
and observer-backreaction closure logically separate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AMPS2012

open PhysicsLogic.Logic

namespace Fidelity

universe u v

/-- Page-time entropy contradiction, including the independent pair separation. -/
def entropyContradictionDependencySteps : List StepId :=
  [
    .deriveEntropyIncompatibility,
    .inferEntropyDecrease,
    .statePostulate1,
    .selectOldBlackHole,
    .identifyNaturalLowMode,
    .selectLowPartialWave,
    .inferPureInteriorPair,
    .statePostulate2,
    .statePostulate4,
    .separatePurePairFromEarlyRadiation,
    .deriveLateModeEntropyNonnegative,
    .establishThermalLateMode,
    .invokeStrongSubadditivity
  ]

/-- The distinct typicality, projection, observer, and Bogoliubov route. -/
def modeContradictionDependencySteps : List StepId :=
  [
    .deriveModeIncompatibility,
    .statePostulate4,
    .excludeInfallingVacuum,
    .evolveModeBackward,
    .statePostulate2,
    .identifyNaturalLowMode,
    .selectLowPartialWave,
    .establishModeTransmission,
    .stateBogoliubovExpansion,
    .calculateCreationMixingNorm,
    .invokeBogoliubovMixing,
    .fixLateNumberState,
    .constructEarlyProjection,
    .statePostulate1,
    .selectOldBlackHole,
    .stateTypicalityAssumption,
    .stateObserverKnowledge,
    .identifyZeroEigenstateDefect,
    .calculateVacuumBogoliubovDefect,
    .inferObserverBackreaction,
    .statePhysicalObserverMass,
    .closeObserverBackreactionLoophole,
    .selectSeparatedWavepacket,
    .assumeCausalStretchedHorizon
  ]

/-- High-mode failure retains all independently supplied mining premises. -/
def miningExtensionDependencySteps : List StepId :=
  [
    .extendFailureOfNoDrama,
    .statePostulate1,
    .statePostulate2,
    .selectOldBlackHole,
    .stateTypicalityAssumption,
    .stateObserverKnowledge,
    .establishMiningAccess,
    .selectHighPartialWave,
    .establishMiningExtractability,
    .controlMiningBackreaction,
    .includeMiningRecord
  ]

/-- The pre-Page extension is an author expectation, not the old-hole theorem. -/
def postScramblingExpectationDependencySteps : List StepId :=
  [
    .extendToEarlyBlackHole,
    .statePostulate1,
    .expectIntrinsicOldness,
    .movePastScramblingTime,
    .stateObserverKnowledge,
    .identifyNaturalLowMode,
    .selectLowPartialWave,
    .stateBogoliubovExpansion,
    .establishModeTransmission,
    .invokeBogoliubovMixing
  ]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [
    { claim := .entropyIncompatibility,
      expectedSteps := entropyContradictionDependencySteps },
    { claim := .modeIncompatibility,
      expectedSteps := modeContradictionDependencySteps },
    { claim := .miningNoDramaFailure,
      expectedSteps := miningExtensionDependencySteps },
    { claim := .earlyBlackHoleAlternative,
      expectedSteps := postScramblingExpectationDependencySteps },
    { claim := .deSitterOpenProblem,
      expectedSteps := [.leaveDeSitterOpen] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [
    { claim := .entropyIncompatibility,
      expectedStatuses :=
        [.paperDerivation, .physicalPrinciple, .controlledApproximation,
          .importedResult] },
    { claim := .modeIncompatibility,
      expectedStatuses :=
        [.paperDerivation, .physicalPrinciple, .controlledApproximation,
          .deferredCalculation, .importedResult] },
    { claim := .miningNoDramaFailure,
      expectedStatuses :=
        [.paperDerivation, .physicalPrinciple, .controlledApproximation,
          .deferredCalculation] },
    { claim := .earlyBlackHoleAlternative,
      expectedStatuses :=
        [.authorExpectation, .physicalPrinciple, .controlledApproximation,
          .deferredCalculation] },
    { claim := .deSitterOpenProblem,
      expectedStatuses := [.openObligation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [
    { route := .complementaritySetup, expectedRoutes := [] },
    { route := .entropyContradiction,
      expectedRoutes := [.complementaritySetup] },
    { route := .modeContradiction,
      expectedRoutes := [.complementaritySetup] },
    { route := .miningExtension,
      expectedRoutes := [.modeContradiction] },
    { route := .scramblingExtension,
      expectedRoutes := [.modeContradiction] },
    { route := .resolutions,
      expectedRoutes := [.entropyContradiction] },
    { route := .horizonScope, expectedRoutes := [] }
  ]

inductive BoundaryId where
  | purePairNotIndependentFromEarlyRadiation
  | predictionNotProjection
  | predictionNotFixedLateNumberState
  | packetSeparationNotCausalHorizonDynamics
  | packetSeparationNotObserverIndependence
  | classicalCorrelationNotInteriorPairEntanglement
  | positiveMixedMarginalNotPureInteriorPair
  | purePositiveMarginalNotSeparabilityEntropyBridge
  | nonseparabilityNotControllableSignalling
  | nonseparabilityNotBellViolation
  | actualSmoothPairNotPageDecrease
  | actualPageDecreaseNotPureInteriorPair
deriving DecidableEq, Repr

open PhysicsLogic.Framework.BipartiteEntanglementContext.Countermodels
open PhysicsLogic.Paradigm.QuantumNonseparability.Countermodels
open PhysicsLogic.Framework.FiniteQuantumState

def separableInteriorPairModel :=
  (selectedReadoutContext classicallyCorrelatedSeparable).selectedModel

def unsupportedPureInteriorPairModel :=
  (selectedReadoutContext unsupportedPureMarginalInference).selectedModel

def nonseparableInteriorPairOperationalModel :=
  finiteOperationalContext nonseparableWithoutSignalOrBellViolation

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .purePairNotIndependentFromEarlyRadiation =>
      PaperFidelity.Separates
        (EntropyData.Countermodels.missingSeparationData.DecreasesAfterEmission ∧
          EntropyData.Countermodels.missingSeparationData.InteriorPairIsPure ∧
            EntropyData.Countermodels.missingSeparationData.LateModeEntropyIsNonnegative ∧
              EntropyData.Countermodels.missingSeparationData.StrongSubadditivity)
        EntropyData.Countermodels.missingSeparationData.PurePairSeparatesFromEarly
  | .predictionNotProjection =>
      PaperFidelity.Separates
        Framework.ProjectionCountermodels.predictiveRecordWithoutProjection.PredictsLateNumber
        Framework.ProjectionCountermodels.predictiveRecordWithoutProjection.RepresentsLateNumberProjection
  | .predictionNotFixedLateNumberState =>
      PaperFidelity.Separates
        Framework.ProjectionCountermodels.predictiveRecordWithoutProjection.PredictsLateNumber
        Framework.ProjectionCountermodels.predictiveRecordWithoutProjection.FixesLateNumberState
  | .packetSeparationNotCausalHorizonDynamics =>
      PaperFidelity.Separates
        Framework.BackreactionCountermodels.separatedWithoutCausality.PacketSeparated
        Framework.BackreactionCountermodels.separatedWithoutCausality.HorizonDynamicsCausal
  | .packetSeparationNotObserverIndependence =>
      PaperFidelity.Separates
        Framework.BackreactionCountermodels.separatedWithoutCausality.PacketSeparated
        Framework.BackreactionCountermodels.separatedWithoutCausality.UnaffectedByLaterMerge
  | .classicalCorrelationNotInteriorPairEntanglement =>
      PaperFidelity.Separates
        (separableInteriorPairModel.SelectedBipartiteSetupAt /\
          separableInteriorPairModel.ClassicallyCorrelatedAt /\
            separableInteriorPairModel.SeparableAt)
        separableInteriorPairModel.EntangledAt
  | .positiveMixedMarginalNotPureInteriorPair =>
      PaperFidelity.Separates
        (separableInteriorPairModel.SelectedBipartiteSetupAt /\
          separableInteriorPairModel.PositiveMarginalEntropyAt /\
            separableInteriorPairModel.SeparableAt)
        separableInteriorPairModel.PureJointStateAt
  | .purePositiveMarginalNotSeparabilityEntropyBridge =>
      PaperFidelity.Separates
        (unsupportedPureInteriorPairModel.SelectedBipartiteSetupAt /\
          unsupportedPureInteriorPairModel.PureJointStateAt /\
            unsupportedPureInteriorPairModel.PositiveMarginalEntropyAt /\
              unsupportedPureInteriorPairModel.SeparableAt)
        unsupportedPureInteriorPairModel.PureSeparableMarginalEntropyBridgeAt
  | .nonseparabilityNotControllableSignalling =>
      PaperFidelity.Separates
        (nonseparableInteriorPairOperationalModel.composition
          |>.NonseparableCompositeAt
            nonseparableWithoutSignalOrBellViolation
            nonseparableWithoutSignalOrBellViolation
            nonseparableWithoutSignalOrBellViolation 0 1 .selected)
        (nonseparableInteriorPairOperationalModel.controlledSignalAt
          nonseparableWithoutSignalOrBellViolation 0 1 .selected)
  | .nonseparabilityNotBellViolation =>
      PaperFidelity.Separates
        (nonseparableInteriorPairOperationalModel.composition
          |>.NonseparableCompositeAt
            nonseparableWithoutSignalOrBellViolation
            nonseparableWithoutSignalOrBellViolation
            nonseparableWithoutSignalOrBellViolation 0 1 .selected)
        (nonseparableInteriorPairOperationalModel.bellViolationAt
          nonseparableWithoutSignalOrBellViolation 0 1 .selected)
  | .actualSmoothPairNotPageDecrease =>
      PaperFidelity.Separates
        (IsPure FiniteEntropy.smoothPairState /\
          IsPure (FiniteEntropy.lateInterior FiniteEntropy.smoothPairState) /\
          ¬Separable (FiniteEntropy.lateInterior FiniteEntropy.smoothPairState) /\
          (FiniteEntropy.readout FiniteEntropy.smoothPairState).LateModeIsThermal /\
          (FiniteEntropy.readout FiniteEntropy.smoothPairState).StrongSubadditivity)
        (FiniteEntropy.readout FiniteEntropy.smoothPairState).DecreasesAfterEmission
  | .actualPageDecreaseNotPureInteriorPair =>
      PaperFidelity.Separates
        (IsPure FiniteEntropy.pagePurifiedState /\
          (FiniteEntropy.readout FiniteEntropy.pagePurifiedState).DecreasesAfterEmission /\
          (FiniteEntropy.readout FiniteEntropy.pagePurifiedState).StrongSubadditivity /\
          Separable (FiniteEntropy.lateInterior FiniteEntropy.pagePurifiedState))
        (FiniteEntropy.readout FiniteEntropy.pagePurifiedState).InteriorPairIsPure

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | purePairNotIndependentFromEarlyRadiation =>
      rcases
          EntropyData.Countermodels.pair_purity_does_not_by_itself_separate_bc_from_early_radiation with
        ⟨decrease, pure, nonnegative, strongSubadditivity, notSeparated⟩
      exact ⟨⟨decrease, pure, nonnegative, strongSubadditivity⟩, notSeparated⟩
  | predictionNotProjection =>
      rcases
          Framework.ProjectionCountermodels.prediction_alone_does_not_supply_projection_or_fixed_number_state with
        ⟨prediction, notProjection, _notFixed⟩
      exact ⟨prediction, notProjection⟩
  | predictionNotFixedLateNumberState =>
      rcases
          Framework.ProjectionCountermodels.prediction_alone_does_not_supply_projection_or_fixed_number_state with
        ⟨prediction, _notProjection, notFixed⟩
      exact ⟨prediction, notFixed⟩
  | packetSeparationNotCausalHorizonDynamics =>
      rcases
          Framework.BackreactionCountermodels.separation_alone_does_not_close_observer_backreaction_loophole with
        ⟨separated, notCausal, _notIndependent⟩
      exact ⟨separated, notCausal⟩
  | packetSeparationNotObserverIndependence =>
      rcases
          Framework.BackreactionCountermodels.separation_alone_does_not_close_observer_backreaction_loophole with
        ⟨separated, _notCausal, notIndependent⟩
      exact ⟨separated, notIndependent⟩
  | classicalCorrelationNotInteriorPairEntanglement =>
      obtain ⟨setup, correlation, separable, notEntangled⟩ :=
        classical_correlation_does_not_imply_entanglement
      exact ⟨⟨setup, correlation, separable⟩, notEntangled⟩
  | positiveMixedMarginalNotPureInteriorPair =>
      obtain ⟨setup, positive, separable, notPure, _notEntangled⟩ :=
        mixed_joint_state_with_positive_marginal_can_be_separable
      exact ⟨⟨setup, positive, separable⟩, notPure⟩
  | purePositiveMarginalNotSeparabilityEntropyBridge =>
      obtain ⟨setup, pure, positive, separable, notBridge⟩ :=
        purity_and_positive_marginal_require_the_separability_entropy_bridge
      exact ⟨⟨setup, pure, positive, separable⟩, notBridge⟩
  | nonseparabilityNotControllableSignalling =>
      obtain ⟨nonseparable, notSignal, _notBell⟩ :=
        quantum_nonseparability_implies_neither_signalling_nor_bell_violation
      exact ⟨nonseparable, notSignal⟩
  | nonseparabilityNotBellViolation =>
      obtain ⟨nonseparable, _notSignal, notBell⟩ :=
        quantum_nonseparability_implies_neither_signalling_nor_bell_violation
      exact ⟨nonseparable, notBell⟩
  | actualSmoothPairNotPageDecrease =>
      obtain ⟨parent, pair, entangled, thermal, ssa, notDecrease⟩ :=
        FiniteEntropy.smooth_pair_preserves_thermality_and_ssa_but_not_page_decrease
      exact ⟨⟨parent, pair, entangled, thermal, ssa⟩, notDecrease⟩
  | actualPageDecreaseNotPureInteriorPair =>
      obtain ⟨parent, decrease, ssa, separable, notPure⟩ :=
        FiniteEntropy.page_decrease_preserves_ssa_but_not_no_drama_pair_purity
      exact ⟨⟨parent, decrease, ssa, separable⟩, notPure⟩

/-- Explicit certificates cover every core, conditional, expected, and open route. -/
theorem fidelity_certificate
    {Mode : Type u} {Observer : Type v}
    (context : SemanticContext Mode Observer)
    (setup :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complementaritySetup)
    (entropy :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyContradiction)
    (mode :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modeContradiction)
    (mining :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .miningExtension)
    (scrambling :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scramblingExtension)
    (resolutions :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .resolutions)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .horizonScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact
    context.route_semantic_realization_is_exhaustive
      setup entropy mode mining scrambling resolutions scope route.id

end Fidelity

end PhysicsLogic.Papers.AMPS2012
