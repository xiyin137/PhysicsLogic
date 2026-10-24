import PhysicsLogic.Papers.KochenSpecker1967.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kochen and Specker's 1967 No-Go Argument

The independently reviewed ledgers separate finite projector coloring,
functional preservation, physical measurement realization, the unperformed
orthohelium experiment, the restricted positive spin-one-half model,
probability propagation, von Neumann's stronger additivity premise, and
the imported quantum-logic separation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KochenSpecker1967

open PhysicsLogic.Logic

namespace Fidelity

universe
  uState uObservable uHidden uProjector uContext uDirection uFormula

def statisticalInsufficiencyDependencySteps : List StepId :=
  [.rejectStatisticalCriterion, .supplyStatisticalCalculation,
    .exposeStatisticalAdequacy]

def partialAlgebraEmbeddingObstructionDependencySteps : List StepId :=
  [.deriveEmbeddingObstruction, .supplyFiniteCalculation,
    .stateEmbeddingColoringBridge]

def finiteContextIndependentValuationObstructionDependencySteps : List StepId :=
  [.excludeContextIndependentValues, .stateReferenceAvailability,
    .supplyFiniteCalculation]

def physicalSpinOneMeasurementNoGoDependencySteps : List StepId :=
  [.derivePhysicalNoGo, .supplyFiniteCalculation,
    .supplySpinRealization, .stateMeasurementBridge]

def qualifiedExperimentalStatusDependencySteps : List StepId :=
  [.retainExperimentalQualification, .supplyExperimentalStatus]

def observableSplittingObstructionDependencySteps : List StepId :=
  [.excludeObservableSplitting, .supplyHomomorphicReduction,
    .deriveCommutativeImageObstruction, .supplyFiniteCalculation,
    .stateHomomorphicImageColoringBridge]

def positiveRestrictedSpinHalfModelDependencySteps : List StepId :=
  [.establishPositiveSpinHalfModel, .supplySpinHalfCalculation]

def sequentialProbabilityPropagationDependencySteps : List StepId :=
  [.establishSequentialProbabilityAdequacy, .supplySpinHalfCalculation,
    .stateIndividualProbabilityBridge, .supplyFreeSpinStationarity,
    .stateProbabilityPropagationBridge]

def vonNeumannExtraPremiseDependencySteps : List StepId :=
  [.identifyVonNeumannPremise, .supplySpinHalfCalculation,
    .supplyVonNeumannCalculation]

def importedQuantumLogicSeparationDependencySteps : List StepId :=
  [.deriveQuantumLogicSeparation, .supplyFiniteCalculation,
    .supplyQuantumLogicBridge]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .statisticalInsufficiency,
     expectedSteps := statisticalInsufficiencyDependencySteps },
   { claim := .noEmbedding,
     expectedSteps := partialAlgebraEmbeddingObstructionDependencySteps },
   { claim := .noContextIndependentValues,
     expectedSteps := finiteContextIndependentValuationObstructionDependencySteps },
   { claim := .physicalNoGo,
     expectedSteps := physicalSpinOneMeasurementNoGoDependencySteps },
   { claim := .experimentalQualification,
     expectedSteps := qualifiedExperimentalStatusDependencySteps },
   { claim := .noObservableSplitting,
     expectedSteps := observableSplittingObstructionDependencySteps },
   { claim := .positiveSpinHalfModel,
     expectedSteps := positiveRestrictedSpinHalfModelDependencySteps },
   { claim := .sequentialProbabilityAdequacy,
     expectedSteps := sequentialProbabilityPropagationDependencySteps },
   { claim := .vonNeumannPremise,
     expectedSteps := vonNeumannExtraPremiseDependencySteps },
   { claim := .logicSeparation,
     expectedSteps := importedQuantumLogicSeparationDependencySteps },
   { claim := .noSpinOneReinterpretation,
     expectedSteps :=
       [.excludeSpinOneReinterpretation, .stateEmbeddingBridge, .deriveEmbeddingObstruction,
        .supplyFiniteCalculation, .stateEmbeddingColoringBridge] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .statisticalInsufficiency,
     expectedStatuses := [.paperDerivation] },
   { claim := .noEmbedding,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .noContextIndependentValues,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .physicalNoGo,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .experimentalQualification,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .noObservableSplitting,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .positiveSpinHalfModel,
     expectedStatuses := [.paperDerivation] },
   { claim := .sequentialProbabilityAdequacy,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .vonNeumannPremise,
     expectedStatuses := [.paperDerivation] },
   { claim := .logicSeparation,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .noSpinOneReinterpretation,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .statisticalCriterion, expectedRoutes := [] },
   { route := .finiteProjectorObstruction, expectedRoutes := [] },
   { route := .partialAlgebraEmbedding,
     expectedRoutes := [.finiteProjectorObstruction] },
   { route := .spinOnePhysicalRealization,
     expectedRoutes := [.finiteProjectorObstruction] },
   { route := .experimentalStatus, expectedRoutes := [] },
   { route := .homomorphicRelationObjection,
     expectedRoutes := [.finiteProjectorObstruction] },
   { route := .spinHalfClassicalModel, expectedRoutes := [] },
   { route := .vonNeumannCritique,
     expectedRoutes := [.spinHalfClassicalModel] },
   { route := .quantumLogic,
     expectedRoutes := [.finiteProjectorObstruction] }]

inductive BoundaryId where
  | statisticalAgreementNotFunctionalPreservation
  | compatibleRelationsNotUnrestrictedAdditivity
  | individualExperimentAgreementNotProbabilityPropagation
  | finiteColoringObstructionNotPhysicalMeasurementTest
  | reported117CountNotActualDirectionGeometry
  | spinOneSectorLabelsNotSquaredSpinOperatorAlgebra
  | nonzeroSquaredSpinNotZeroSpinProjector
  | distinctCoefficientsNotRhombicSpinHamiltonian
  | rhombicHamiltonianNotSpectroscopicOutcomes
  | degenerateRhombicBranchesNotDistinctMeasurements
  | squaredSpinRelationsNotSpinOneFrameCommutators
  | spinOperatorsAndSpectrumNotMeasurementBridge
  | fixedNickelFieldNotAdjustableOrthoheliumField
  | printedLongitudinalMatrixNotPhysicalSpinOneComponent
deriving DecidableEq, Repr

open Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .statisticalAgreementNotFunctionalPreservation =>
      PaperFidelity.Separates StatisticalAgreement FunctionalPreservation
  | .compatibleRelationsNotUnrestrictedAdditivity =>
      PaperFidelity.Separates CompatibleAdditivity UnrestrictedAdditivity
  | .individualExperimentAgreementNotProbabilityPropagation =>
      PaperFidelity.Separates ReproducesEveryIndividualExperiment
        ProbabilitiesRemainConstantBetweenExperiments
  | .finiteColoringObstructionNotPhysicalMeasurementTest =>
      PaperFidelity.Separates
        (∃ context, completeButUntestable context)
        (∀ context, completeButUntestable context → testable context)
  | .reported117CountNotActualDirectionGeometry =>
      PaperFidelity.Separates
        (physicalSpinOneAnalysis.finiteDirectionCount = 117 ∧
          physicalSpinOneAnalysis.sourceSpinOne.selectedDirections.card = 3)
        physicalSpinOneAnalysis.SourceFinite117DirectionGeometryAt
  | .spinOneSectorLabelsNotSquaredSpinOperatorAlgebra =>
      PaperFidelity.Separates
        incorrectSquaredSpinAnalysis.SourceOrthoheliumSpinOneSectorAt
        incorrectSquaredSpinAnalysis.SourceSpinOneProjectorAlgebraAt
  | .nonzeroSquaredSpinNotZeroSpinProjector =>
      PaperFidelity.Separates
        (incorrectZeroSpinAnalysis.SourceOrthoheliumSpinOneSectorAt ∧
          incorrectZeroSpinAnalysis.sourceSpinOne.zeroSpinMatrixAt 0 =
            incorrectZeroSpinAnalysis.sourceSpinOne.nonzeroSpinMatrixAt 0)
        incorrectZeroSpinAnalysis.SourceSpinOneProjectorAlgebraAt
  | .distinctCoefficientsNotRhombicSpinHamiltonian =>
      PaperFidelity.Separates
        (incorrectRhombicHamiltonianAnalysis.SourceRhombicCoefficientDomainAt ())
        (incorrectRhombicHamiltonianAnalysis.SourceRhombicSpinHamiltonianAt ())
  | .rhombicHamiltonianNotSpectroscopicOutcomes =>
      PaperFidelity.Separates
        (incorrectRhombicSpectroscopyAnalysis.SourceRhombicSpinHamiltonianAt ())
        (incorrectRhombicSpectroscopyAnalysis.SourceRhombicSpectroscopyReadoutAt ())
  | .degenerateRhombicBranchesNotDistinctMeasurements =>
      PaperFidelity.Separates
        (degenerateRhombicAnalysis.SourceRhombicSpectroscopyReadoutAt () ∧
          degenerateRhombicAnalysis.sourceSpinOne.rhombicEigenvalueAt () 0 =
            degenerateRhombicAnalysis.sourceSpinOne.rhombicEigenvalueAt () 1)
        (degenerateRhombicAnalysis.SourceRhombicCoefficientDomainAt ())
  | .squaredSpinRelationsNotSpinOneFrameCommutators =>
      PaperFidelity.Separates
        (reversedSpinFrameAnalysis.SourceOrthogonalSquaredSpinRelationsAt ∧
          reversedSpinFrameAnalysis.SourceRhombicCoefficientDomainAt ())
        (reversedSpinFrameAnalysis.SourceSpinOneFrameCommutationRelationsAt ())
  | .spinOperatorsAndSpectrumNotMeasurementBridge =>
      PaperFidelity.Separates
        (nonmeasuringSpinOneAnalysis.SourceSpinOneFrameCommutationRelationsAt () ∧
          nonmeasuringSpinOneAnalysis.SourceRhombicSpinHamiltonianAt () ∧
            nonmeasuringSpinOneAnalysis.SourceRhombicSpectroscopyReadoutAt ())
        nonmeasuringSpinOneAnalysis.RhombicFieldMeasurementBridge
  | .fixedNickelFieldNotAdjustableOrthoheliumField =>
      PaperFidelity.Separates
        physicalSpinOneAnalysis.SourceNickelCrystalComparisonAt
        (physicalSpinOneAnalysis.sourceSpinOne.nickelFieldSwitchable = true ∧
          physicalSpinOneAnalysis.sourceSpinOne.nickelFieldRotatable = true)
  | .printedLongitudinalMatrixNotPhysicalSpinOneComponent =>
      PaperFidelity.Separates
        ((HiddenVariableAnalysis.canonicalSpinOneZ *
          HiddenVariableAnalysis.canonicalSpinOneZ) (0 : Fin 3) (0 : Fin 3) = 1)
        (HiddenVariableAnalysis.sourcePrintedLongitudinalSpinMatrix
          (0 : Fin 3) (0 : Fin 3) = 1)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | statisticalAgreementNotFunctionalPreservation =>
      exact statistical_agreement_does_not_preserve_observable_functions
  | compatibleRelationsNotUnrestrictedAdditivity =>
      exact compatible_relations_do_not_imply_unrestricted_additivity
  | individualExperimentAgreementNotProbabilityPropagation =>
      exact individual_experiment_probabilities_do_not_determine_propagation
  | finiteColoringObstructionNotPhysicalMeasurementTest =>
      exact coloring_failure_without_measurement_bridge_is_not_a_test
  | reported117CountNotActualDirectionGeometry =>
      exact reported_117_count_does_not_supply_actual_117_direction_geometry
  | spinOneSectorLabelsNotSquaredSpinOperatorAlgebra =>
      exact spin_one_sector_labels_do_not_supply_squared_spin_operator_algebra
  | nonzeroSquaredSpinNotZeroSpinProjector =>
      exact nonzero_squared_spin_does_not_represent_the_zero_spin_projector
  | distinctCoefficientsNotRhombicSpinHamiltonian =>
      exact distinct_coefficients_do_not_supply_rhombic_spin_hamiltonian
  | rhombicHamiltonianNotSpectroscopicOutcomes =>
      exact rhombic_hamiltonian_does_not_supply_spectroscopic_outcomes
  | degenerateRhombicBranchesNotDistinctMeasurements =>
      exact degenerate_rhombic_branches_do_not_supply_distinct_measurements
  | squaredSpinRelationsNotSpinOneFrameCommutators =>
      exact squared_spin_relations_do_not_supply_spin_one_frame_commutators
  | spinOperatorsAndSpectrumNotMeasurementBridge =>
      exact spin_operators_and_spectrum_do_not_supply_measurement_bridge
  | fixedNickelFieldNotAdjustableOrthoheliumField =>
      exact fixed_nickel_field_is_not_an_adjustable_orthohelium_field
  | printedLongitudinalMatrixNotPhysicalSpinOneComponent =>
      exact printed_longitudinal_matrix_is_not_the_physical_spin_one_component

theorem fidelity_certificate
    {State : Type uState}
    {Observable : Type uObservable}
    {HiddenState : Type uHidden}
    {Projector : Type uProjector}
    {ProjectorContext : Type uContext}
    {Direction : Type uDirection}
    {Formula : Type uFormula}
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (statistical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalCriterion)
    (finite : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteProjectorObstruction)
    (embedding : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partialAlgebraEmbedding)
    (physical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinOnePhysicalRealization)
    (experimental : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalStatus)
    (splitting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homomorphicRelationObjection)
    (spinHalf : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinHalfClassicalModel)
    (vonNeumann : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vonNeumannCritique)
    (logic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumLogic) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | statisticalCriterion => exact statistical
  | partialAlgebraEmbedding => exact embedding
  | finiteProjectorObstruction => exact finite
  | spinOnePhysicalRealization => exact physical
  | experimentalStatus => exact experimental
  | homomorphicRelationObjection => exact splitting
  | spinHalfClassicalModel => exact spinHalf
  | vonNeumannCritique => exact vonNeumann
  | quantumLogic => exact logic

end Fidelity

end PhysicsLogic.Papers.KochenSpecker1967
