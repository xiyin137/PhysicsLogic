import PhysicsLogic.Papers.CoffmanKunduWootters2000.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Distributed Entanglement

Hand-written ledgers distinguish the printed spin-flip formulas, pure-state
monogamy, mixed-state convex-roof extension, sharpness and alternative
measures, the permutation-invariant residual, explicit example states, and
the conjectural n-qubit generalization. Physical countermodels additionally
distinguish true bipartite nonseparability from classical correlation,
missing preparation or reduction, uncalibrated witnesses, and invalid
mixed-state marginal-entropy inferences.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CoffmanKunduWootters2000

open PhysicsLogic.Logic

namespace Fidelity

def pureThreeQubitSetupDependencySteps : List StepId :=
  [.establishPureSetup, .stateScope, .statePureState, .defineTangle]

def pairTraceBoundsDependencySteps : List StepId :=
  [.calculatePairTraceBounds, .stateSpinFlipTraceFormula]

def traceDeterminantIdentityDependencySteps : List StepId :=
  [.calculateTraceIdentity, .stateSpinFlipTraceFormula]

def pureMonogamyDependencySteps : List StepId :=
  [.derivePureMonogamy, .calculatePairTraceBounds,
    .stateSpinFlipTraceFormula, .calculateTraceIdentity,
    .identifyCompositeTangle]

def sharedConstraintDependencySteps : List StepId :=
  [.establishSharedConstraint, .establishPureSetup, .stateScope,
    .statePureState, .defineTangle, .derivePureMonogamy,
    .calculatePairTraceBounds, .stateSpinFlipTraceFormula,
    .calculateTraceIdentity, .identifyCompositeTangle]

def mixedMonogamyDependencySteps : List StepId :=
  [.deriveMixedMonogamy, .calculateMixedAverage]

def sharpnessDependencySteps : List StepId :=
  [.establishSharpness, .calculateSaturatingFamily]

def alternativeMeasureDependencySteps : List StepId :=
  [.assessAlternativeMeasures, .establishSharpness,
    .calculateSaturatingFamily, .stateAlternativeMeasureAssessment]

def residualDecompositionDependencySteps : List StepId :=
  [.deriveThreeWayDecomposition, .defineResidualTangle,
    .calculateResidualPolynomial]

def threeWayInterpretationDependencySteps : List StepId :=
  [.interpretThreeWayTangle, .deriveThreeWayDecomposition,
    .defineResidualTangle, .calculateResidualPolynomial,
    .stateThreeWayInterpretation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .tangleDefinition, expectedSteps := [.defineTangle] },
   { claim := .spinFlipFormula, expectedSteps := [.stateSpinFlipTraceFormula] },
   { claim := .pureSetup,
     expectedSteps := pureThreeQubitSetupDependencySteps },
   { claim := .pairTraceBounds,
     expectedSteps := pairTraceBoundsDependencySteps },
   { claim := .traceIdentity,
     expectedSteps := traceDeterminantIdentityDependencySteps },
   { claim := .pureMonogamy,
     expectedSteps := pureMonogamyDependencySteps },
   { claim := .sharedConstraint,
     expectedSteps := sharedConstraintDependencySteps },
   { claim := .mixedMonogamy,
     expectedSteps := mixedMonogamyDependencySteps },
   { claim := .sharpness, expectedSteps := sharpnessDependencySteps },
   { claim := .alternativeMeasure,
     expectedSteps := alternativeMeasureDependencySteps },
   { claim := .formationCounterexample,
     expectedSteps := [.calculateFormationCounterexample] },
   { claim := .threeWayDecomposition,
     expectedSteps := residualDecompositionDependencySteps },
   { claim := .threeWayInterpretation,
     expectedSteps := threeWayInterpretationDependencySteps },
   { claim := .ghz, expectedSteps := [.calculateGHZExample] },
   { claim := .wFamily, expectedSteps := [.calculateWFamilyExample] },
   { claim := .nQubitConjecture,
     expectedSteps := [.stateNQubitConjecture] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .tangleDefinition, expectedStatuses := [.paperDerivation] },
   { claim := .spinFlipFormula, expectedStatuses := [.paperDerivation] },
   { claim := .pureSetup, expectedStatuses := [.paperDerivation] },
   { claim := .pairTraceBounds, expectedStatuses := [.paperDerivation] },
   { claim := .traceIdentity, expectedStatuses := [.paperDerivation] },
   { claim := .pureMonogamy, expectedStatuses := [.paperDerivation] },
   { claim := .sharedConstraint, expectedStatuses := [.paperDerivation] },
   { claim := .mixedMonogamy, expectedStatuses := [.paperDerivation] },
   { claim := .sharpness, expectedStatuses := [.paperDerivation] },
   { claim := .alternativeMeasure,
     expectedStatuses := [.interpretiveInference, .paperDerivation] },
   { claim := .formationCounterexample,
     expectedStatuses := [.paperDerivation] },
   { claim := .threeWayDecomposition,
     expectedStatuses := [.paperDerivation] },
   { claim := .threeWayInterpretation,
     expectedStatuses := [.interpretiveInference, .paperDerivation] },
   { claim := .ghz, expectedStatuses := [.paperDerivation] },
   { claim := .wFamily, expectedStatuses := [.paperDerivation] },
   { claim := .nQubitConjecture,
     expectedStatuses := [.authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .pureMonogamy, expectedRoutes := [] },
   { route := .mixedExtension, expectedRoutes := [] },
   { route := .sharpnessAndMeasures, expectedRoutes := [] },
   { route := .residualThreeWayTangle, expectedRoutes := [] },
   { route := .examplesAndScope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedTangleNotPrintedSpinFlipFormula
  | namedTraceNotPrintedCoefficientFormula
  | pureThreeQubitSetupNotMonogamyCalculation
  | pairwiseEntanglementNotThreeWayResidual
  | provedThreeQubitBoundNotNQubitConjecture
  | classicalCorrelationNotEntanglement
  | positiveNumberNotCalibratedEntanglementWitness
  | positiveMixedMarginalNotPureStateEntanglement
  | distinctSubsystemLabelsNotPreparedState
  | preparedParentNotSelectedReduction
  | purePositiveMarginalNotSeparabilityEntropyBridge
  | namedResidualNotPrintedCoefficientPolynomial
  | fullDeterminantNotRestrictedSpectralProduct
  | planarSupportNotUncancelledResidual
  | signedPolynomialNotNegativeThreeTangle
  | namedRootsNotActualMatrixSpectrum
  | unitTraceNotPositiveDensityMatrix
  | ghzMixedMarginalNotPairEntanglement
deriving DecidableEq, Repr

open DistributedEntanglementFramework.Countermodels
open PhysicsLogic.Framework.BipartiteEntanglementContext.Countermodels
open PhysicsLogic.Framework.FiniteQuantumState

def correlatedSeparableModel :=
  (selectedReadoutContext classicallyCorrelatedSeparable).selectedModel

def uncalibratedWitnessModel :=
  (selectedReadoutContext uncalibratedSeparableWitness).selectedModel

def unpreparedPairModel :=
  (selectedReadoutContext labelsWithoutPreparation).selectedModel

def unreducedPairModel :=
  (selectedReadoutContext preparedWithoutReduction).selectedModel

def unsupportedPureMarginalModel :=
  (selectedReadoutContext unsupportedPureMarginalInference).selectedModel

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedTangleNotPrintedSpinFlipFormula =>
      PaperFidelity.Separates
        (wrongNamedTangleDefinitionReadout.tangleValue = 1)
        wrongNamedTangleDefinitionReadout.SourceFormulaAt
  | .namedTraceNotPrintedCoefficientFormula =>
      PaperFidelity.Separates
        (wrongNamedSpinFlipTraceReadout.tangleABValue = 1 /\
          wrongNamedSpinFlipTraceReadout.traceSpinFlipABValue = 0)
        wrongNamedSpinFlipTraceReadout.SourceFormulaAt
  | .pureThreeQubitSetupNotMonogamyCalculation =>
      PaperFidelity.Separates
        pureTripartiteWithoutMonogamy.PureTripartiteSetup
        pureTripartiteWithoutMonogamy.MonogamyBound
  | .pairwiseEntanglementNotThreeWayResidual =>
      PaperFidelity.Separates
        (pairwiseEntanglementWithoutResidualDecomposition
          |>.PairwiseEntanglementPresent)
        (pairwiseEntanglementWithoutResidualDecomposition
          |>.ThreeWayTangleDecomposition)
  | .provedThreeQubitBoundNotNQubitConjecture =>
      PaperFidelity.Separates
        threeQubitBoundWithoutNQubitExtension.ProvedThreeQubitBound
        threeQubitBoundWithoutNQubitExtension.ArbitraryNQubitExtension
  | .classicalCorrelationNotEntanglement =>
      PaperFidelity.Separates
        (correlatedSeparableModel.SelectedBipartiteSetupAt /\
          correlatedSeparableModel.ClassicallyCorrelatedAt /\
            correlatedSeparableModel.SeparableAt)
        correlatedSeparableModel.EntangledAt
  | .positiveNumberNotCalibratedEntanglementWitness =>
      PaperFidelity.Separates
        (uncalibratedWitnessModel.SelectedBipartiteSetupAt /\
          uncalibratedWitnessModel.PositiveEntanglementWitnessAt /\
            uncalibratedWitnessModel.SeparableAt)
        uncalibratedWitnessModel.SeparableWitnessUpperBoundAt
  | .positiveMixedMarginalNotPureStateEntanglement =>
      PaperFidelity.Separates
        (correlatedSeparableModel.SelectedBipartiteSetupAt /\
          correlatedSeparableModel.PositiveMarginalEntropyAt /\
            correlatedSeparableModel.SeparableAt)
        correlatedSeparableModel.PureJointStateAt
  | .distinctSubsystemLabelsNotPreparedState =>
      PaperFidelity.Separates
        (unpreparedPairModel.firstSubsystem ≠
            unpreparedPairModel.secondSubsystem /\
          unpreparedPairModel.PositiveEntanglementWitnessAt)
        unpreparedPairModel.SelectedBipartiteSetupAt
  | .preparedParentNotSelectedReduction =>
      PaperFidelity.Separates
        (unreducedPairModel.parentStatePreparedAt
            unreducedPairModel.parentState unreducedPairModel.description
              unreducedPairModel.regime /\
          unreducedPairModel.PositiveEntanglementWitnessAt)
        unreducedPairModel.SelectedBipartiteSetupAt
  | .purePositiveMarginalNotSeparabilityEntropyBridge =>
      PaperFidelity.Separates
        (unsupportedPureMarginalModel.SelectedBipartiteSetupAt /\
          unsupportedPureMarginalModel.PureJointStateAt /\
            unsupportedPureMarginalModel.PositiveMarginalEntropyAt /\
              unsupportedPureMarginalModel.SeparableAt)
        unsupportedPureMarginalModel.PureSeparableMarginalEntropyBridgeAt
  | .namedResidualNotPrintedCoefficientPolynomial =>
      PaperFidelity.Separates
        (namedResidualWithoutPrintedTetrahedron.residualTangleValue = 1)
        namedResidualWithoutPrintedTetrahedron.SourceFormulaAt
  | .fullDeterminantNotRestrictedSpectralProduct =>
      PaperFidelity.Separates
        (zeroFullDeterminantMistakenForRestrictedProduct.diagonalPolynomialValue =
            0 ∧
          zeroFullDeterminantMistakenForRestrictedProduct.tetrahedralPolynomialValue =
            1 / 16)
        zeroFullDeterminantMistakenForRestrictedProduct.SourceFormulaAt
  | .planarSupportNotUncancelledResidual =>
      PaperFidelity.Separates
        (planarCancellationErasedResidual.diagonalPolynomialValue = 1 / 8 ∧
          planarCancellationErasedResidual.planarPolynomialValue = 1 / 16 ∧
            planarCancellationErasedResidual.residualTangleValue = 1)
        planarCancellationErasedResidual.SourceFormulaAt
  | .signedPolynomialNotNegativeThreeTangle =>
      PaperFidelity.Separates
        (negativeSignedResidualWithoutAbsoluteValue.tetrahedralPolynomialValue =
            -(1 / 16) ∧
          negativeSignedResidualWithoutAbsoluteValue.residualTangleValue = -1)
        negativeSignedResidualWithoutAbsoluteValue.SourceFormulaAt
  | .namedRootsNotActualMatrixSpectrum =>
      PaperFidelity.Separates
        (IsDensity classicalPair /\ Separable classicalPair /\
          FiniteThreeQubit.tangleFromRoots FiniteThreeQubit.singletRoots = 1)
        (FiniteThreeQubit.tangleDefinitionReadout classicalPair
          FiniteThreeQubit.singletRoots).SourceFormulaAt
  | .unitTraceNotPositiveDensityMatrix =>
      PaperFidelity.Separates
        (Matrix.trace FiniteThreeQubit.traceOneNonpositivePair = 1)
        (FiniteThreeQubit.tangleDefinitionReadout
          FiniteThreeQubit.traceOneNonpositivePair FiniteThreeQubit.singletRoots).SourceFormulaAt
  | .ghzMixedMarginalNotPairEntanglement =>
      PaperFidelity.Separates
        (IsDensity FiniteThreeQubit.ghzDensity /\
          (FiniteThreeQubit.tangleDefinitionReadout
            (partialTraceRight FiniteThreeQubit.ghzDensity)
            FiniteThreeQubit.classicalPairRoots).SourceFormulaAt /\
          FiniteThreeQubit.tangleFromRoots FiniteThreeQubit.classicalPairRoots = 0 /\
          0 < vonNeumannEntropy
            (partialTraceRight (partialTraceRight FiniteThreeQubit.ghzDensity)))
        (¬Separable (partialTraceRight FiniteThreeQubit.ghzDensity))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedTangleNotPrintedSpinFlipFormula =>
      exact ⟨by rfl,
        named_spin_flip_and_tangle_predicates_do_not_supply_equations_one_and_two⟩
  | namedTraceNotPrintedCoefficientFormula =>
      exact ⟨⟨rfl, rfl⟩,
        named_spin_flip_trace_values_do_not_supply_equations_three_through_ten⟩
  | pureThreeQubitSetupNotMonogamyCalculation =>
      exact pure_tripartite_setup_does_not_supply_the_monogamy_calculation
  | pairwiseEntanglementNotThreeWayResidual =>
      exact pairwise_entanglement_does_not_by_itself_supply_three_way_tangle
  | provedThreeQubitBoundNotNQubitConjecture =>
      exact proved_three_qubit_bound_does_not_prove_arbitrary_n_qubit_extension
  | classicalCorrelationNotEntanglement =>
      obtain ⟨setup, correlation, separable, notEntangled⟩ :=
        classical_correlation_does_not_imply_entanglement
      exact ⟨⟨setup, correlation, separable⟩, notEntangled⟩
  | positiveNumberNotCalibratedEntanglementWitness =>
      obtain ⟨setup, positive, separable, notBound, _notEntangled⟩ :=
        positive_number_without_separable_bound_does_not_witness_entanglement
      exact ⟨⟨setup, positive, separable⟩, notBound⟩
  | positiveMixedMarginalNotPureStateEntanglement =>
      obtain ⟨setup, positive, separable, notPure, _notEntangled⟩ :=
        mixed_joint_state_with_positive_marginal_can_be_separable
      exact ⟨⟨setup, positive, separable⟩, notPure⟩
  | distinctSubsystemLabelsNotPreparedState =>
      obtain ⟨distinct, positive, notSetup, _notNonvacuous⟩ :=
        distinct_subsystem_labels_do_not_prepare_a_quantum_state
      exact ⟨⟨distinct, positive⟩, notSetup⟩
  | preparedParentNotSelectedReduction =>
      obtain ⟨prepared, positive, notSetup⟩ :=
        prepared_state_does_not_supply_its_selected_subsystem_reduction
      exact ⟨⟨prepared, positive⟩, notSetup⟩
  | purePositiveMarginalNotSeparabilityEntropyBridge =>
      obtain ⟨setup, pure, positive, separable, notBridge⟩ :=
        purity_and_positive_marginal_require_the_separability_entropy_bridge
      exact ⟨⟨setup, pure, positive, separable⟩, notBridge⟩
  | namedResidualNotPrintedCoefficientPolynomial =>
      exact
        named_unit_residual_does_not_supply_printed_tetrahedral_coefficient
  | fullDeterminantNotRestrictedSpectralProduct =>
      obtain ⟨diagonal, tetrahedral, notRestricted⟩ :=
        full_zero_determinant_does_not_supply_restricted_eigenvalue_product
      exact ⟨⟨diagonal, tetrahedral⟩, notRestricted⟩
  | planarSupportNotUncancelledResidual =>
      obtain ⟨diagonal, planar, residual, noCancellation⟩ :=
        planar_coefficient_support_does_not_remove_destructive_cancellation
      exact ⟨⟨diagonal, planar, residual⟩, noCancellation⟩
  | signedPolynomialNotNegativeThreeTangle =>
      obtain ⟨tetrahedral, residual, noAbsoluteValue⟩ :=
        negative_signed_polynomial_does_not_supply_a_negative_tangle
      exact ⟨⟨tetrahedral, residual⟩, noAbsoluteValue⟩
  | namedRootsNotActualMatrixSpectrum =>
      obtain ⟨density, separable, value, notSpectrum⟩ :=
        FiniteThreeQubit.named_positive_roots_do_not_supply_the_actual_matrix_spectrum
      exact ⟨⟨density, separable, value⟩, notSpectrum⟩
  | unitTraceNotPositiveDensityMatrix =>
      exact FiniteThreeQubit.unit_trace_does_not_supply_a_positive_density_matrix
  | ghzMixedMarginalNotPairEntanglement =>
      obtain ⟨density, _spectrum, formula, zeroTangle, separable⟩ :=
        FiniteThreeQubit.ghz_reduction_realizes_zero_two_qubit_tangle
      have entropy := FiniteThreeQubit.ghz_reduced_pair_is_separable_with_mixed_marginal.2.2.1
      exact ⟨⟨density, formula, zeroTangle,
        by rw [entropy]; exact Real.log_pos (by norm_num)⟩,
        fun notSeparable => notSeparable separable⟩

theorem fidelity_certificate
    {T : CKWTypes}
    (context : SemanticContext T)
    (pure :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pureMonogamy)
    (mixed :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mixedExtension)
    (sharpness :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sharpnessAndMeasures)
    (residual :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .residualThreeWayTangle)
    (examples :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .examplesAndScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
        countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact context.route_semantic_realization_is_exhaustive
    pure mixed sharpness residual examples route.id

end Fidelity

namespace SemanticContext

theorem certified_tangle_definition_retains_both_actual_matrix_spectra
    {T : CKWTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pureMonogamy) :
    context.framework.tangleDefinitionFormulaABReadout.MatrixDomainAt /\
      context.framework.tangleDefinitionFormulaACReadout.MatrixDomainAt := by
  have calculation : context.framework.TangleDefinitionCalculation :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .pureMonogamy .tangleDefinition (.atom .tangleDefinitionCalculation)
      certificate (by change ClaimId.tangleDefinition ∈ pureRoute.outputs; decide) (by rfl)
  exact context.framework.tangle_definition_calculation_retains_both_matrix_spectra calculation

end SemanticContext

end PhysicsLogic.Papers.CoffmanKunduWootters2000
