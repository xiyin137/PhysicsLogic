import PhysicsLogic.Papers.KochenSpecker1967
import PhysicsLogic.Papers.KochenSpecker1967.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kochen-Specker 1967

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KochenSpecker1967

open PhysicsLogic.Logic

universe
  uState uObservable uHidden uProjector uContext uDirection uFormula

structure SemanticContext
    (State : Type uState) (Observable : Type uObservable)
    (HiddenState : Type uHidden) (Projector : Type uProjector)
    (ProjectorContext : Type uContext) (Direction : Type uDirection)
    (Formula : Type uFormula) where
  analysis :
    HiddenVariableAnalysis State Observable HiddenState Projector
      ProjectorContext Direction Formula

namespace SemanticContext

variable
  {State : Type uState} {Observable : Type uObservable}
  {HiddenState : Type uHidden} {Projector : Type uProjector}
  {ProjectorContext : Type uContext} {Direction : Type uDirection}
  {Formula : Type uFormula}

def interpretAtom
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    Atom → Prop
  | .statisticalOnlyCalculation =>
      context.analysis.StatisticalOnlyConstructionCalculation
  | .statisticalAdequacy =>
      ∀ state, context.analysis.StatisticallyAdequateAt state
  | .statisticalInsufficiency =>
      (∀ state, context.analysis.StatisticallyAdequateAt state) ∧
        ¬context.analysis.SuccessfulClassicalReinterpretationAt
          context.analysis.selectedGeneralState
  | .functionalEmbeddingBridge =>
      context.analysis.FunctionalPreservationEmbeddingBridge
  | .embeddingProducesColoringBridge =>
      context.analysis.CommutativeEmbeddingProducesProjectorColoring
  | .finiteObstructionExcludesEmbedding =>
      context.analysis.FiniteObstructionExcludesCommutativeEmbedding
  | .spinOneReinterpretationExcluded =>
      ¬context.analysis.SuccessfulClassicalReinterpretationAt
        context.analysis.selectedSpinOneState
  | .referenceContextsAvailable =>
      context.analysis.ProjectorReferenceContextsAvailable
  | .finite117DirectionCalculation =>
      context.analysis.Finite117DirectionObstructionCalculation
  | .contextIndependentValuesExcluded =>
      ¬(context.analysis.toProjectorValuationScenario
        |>.HasContextIndependentModel)
  | .spinOneOperatorRealization =>
      context.analysis.SpinOneOperatorRealizationCalculation
  | .rhombicFieldMeasurementBridge =>
      context.analysis.RhombicFieldMeasurementBridge
  | .physicalPredictionNoGo =>
      context.analysis.orthoheliumPrepared
          context.analysis.selectedSpinOneState ∧
        context.analysis.spinOneSector
            context.analysis.selectedSpinOneState ∧
          (∀ direction,
            context.analysis.representsZeroSpinAt
              (context.analysis.zeroSpinProposition direction) direction
              context.analysis.selectedSpinOneState) ∧
            ∀ hiddenState,
              context.analysis.PredictionContradictedByTestableContext
                hiddenState
  | .experimentalQualificationCalculation =>
      context.analysis.ExperimentalQualificationCalculation
  | .experimentalQualification =>
      context.analysis.relatedRhombicExperimentAgreesAt
          context.analysis.selectedSpinOneState ∧
        ¬context.analysis.directOrthoheliumExperimentPerformedAt
          context.analysis.selectedSpinOneState ∧
            context.analysis.SourceNickelCrystalComparisonAt
  | .homomorphicRelationReduction =>
      context.analysis.HomomorphicRelationReductionCalculation
  | .homomorphicImageProducesColoringBridge =>
      context.analysis.CommutativeHomomorphicImageProducesProjectorColoring
  | .commutativeImageExcluded =>
      context.analysis
        |>.FiniteObstructionExcludesCommutativeHomomorphicImage
  | .observableSplittingExcluded =>
      ¬context.analysis.nontrivialHomomorphicRelationExistsAt
        context.analysis.selectedSpinOneState
  | .spinHalfModelCalculation =>
      context.analysis.SpinHalfClassicalModelCalculation
  | .positiveSpinHalfModel =>
      ∀ state,
        context.analysis.SuccessfulClassicalReinterpretationAt state
  | .individualExperimentProbabilityBridge =>
      context.analysis.StaticModelProducesIndividualExperimentProbabilities
  | .freeSpinStationarityCalculation =>
      context.analysis.FreeSpinStationarityCalculation
  | .stationarityProbabilityPropagationBridge =>
      context.analysis
        |>.StationarityPreservesProbabilitiesBetweenExperiments
  | .sequentialExperimentProbabilityAdequacy =>
      ∀ state,
        context.analysis.SequentialExperimentProbabilityAdequacyAt state
  | .vonNeumannNoGoCalculation =>
      context.analysis.VonNeumannNoGoCalculation
  | .vonNeumannExtraPremise =>
      context.analysis.PreservesCompatibleAlgebraAt
          context.analysis.selectedSpinHalfHiddenState ∧
        ¬context.analysis.PreservesUnrestrictedAdditivityAt
          context.analysis.selectedSpinHalfHiddenState
  | .quantumLogicBridge =>
      context.analysis.ColoringObstructionToQuantumLogicBridge
  | .quantumLogicSeparation =>
      context.analysis.QuantumLogicSeparation

def interpretFormula
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (formula : PhysicsLogic.Logic.Formula Atom) : Prop :=
  formula.eval context.interpretAtom

/-- The certified finite source atom carries the actual selected ray geometry. -/
theorem finite_coloring_atom_retains_actual_117_direction_geometry
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (finite : context.interpretAtom .finite117DirectionCalculation) :
    context.analysis.sourceSpinOne.selectedDirections.card = 117 ∧
      context.analysis.SourceFinite117DirectionGeometryAt :=
  context.analysis.finite_coloring_calculation_retains_actual_117_direction_geometry
    finite

/-- The spin source atom contains its sector, projector algebra, and Casimir. -/
theorem spin_realization_atom_retains_actual_spin_one_projector_algebra
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (realization : context.interpretAtom .spinOneOperatorRealization) :
    context.analysis.SourceOrthoheliumSpinOneSectorAt ∧
      context.analysis.SourceSpinOneProjectorAlgebraAt ∧
        context.analysis.SourceOrthogonalSquaredSpinRelationsAt :=
  context.analysis.spin_one_realization_retains_actual_sector_and_projector_algebra
    realization

/-- The paper's displayed nonzero proposition is dual to shared zero selection. -/
theorem spin_realization_atom_translates_source_nonzero_to_shared_zero_projector
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (realization : context.interpretAtom .spinOneOperatorRealization)
    (direction : Direction)
    (selected : direction ∈ context.analysis.sourceSpinOne.selectedDirections) :
    context.analysis.sourceSpinOne.zeroSpinMatrixAt direction +
        context.analysis.sourceSpinOne.nonzeroSpinMatrixAt direction =
      (1 : Matrix (Fin 3) (Fin 3) Complex) :=
  context.analysis
    |>.source_nonzero_proposition_and_shared_zero_projector_are_complements
      (context.spin_realization_atom_retains_actual_spin_one_projector_algebra
        realization).2.1 direction selected

/-- The measurement atom retains the actual Hamiltonian and spectral protocol. -/
theorem measurement_bridge_atom_retains_rhombic_hamiltonian_and_spectrum
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (bridge : context.interpretAtom .rhombicFieldMeasurementBridge)
    (measurement : ProjectorContext)
    (complete : context.analysis.completeProjectorContext measurement) :
    context.analysis.rhombicFieldMeasurement measurement ∧
      context.analysis.SourceRhombicCoefficientDomainAt measurement ∧
        context.analysis.SourceSpinOneFrameCommutationRelationsAt measurement ∧
          context.analysis.SourceRhombicSpinHamiltonianAt measurement ∧
            context.analysis.SourceRhombicPolynomialReconstructionAt measurement ∧
              context.analysis.SourceRhombicSpectroscopyReadoutAt measurement :=
  context.analysis
    |>.rhombic_measurement_bridge_retains_hamiltonian_polynomials_and_spectrum
      bridge measurement complete

/-- The experimental source atom distinguishes nickel evidence from the test. -/
theorem experimental_qualification_atom_retains_fixed_nickel_field
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (experimental :
      context.interpretAtom .experimentalQualificationCalculation) :
    context.analysis.relatedRhombicExperimentAgreesAt
          context.analysis.selectedSpinOneState ∧
      ¬context.analysis.directOrthoheliumExperimentPerformedAt
          context.analysis.selectedSpinOneState ∧
        context.analysis.sourceSpinOne.nickelComparisonFieldOrigin =
            .fixedNickelCrystal ∧
          context.analysis.sourceSpinOne.nickelFieldSwitchable = false ∧
            context.analysis.sourceSpinOne.nickelFieldRotatable = false ∧
              context.analysis.sourceSpinOne.orthoheliumFieldOrigin =
                  .externallyApplied ∧
                context.analysis.sourceSpinOne.orthoheliumFieldSwitchable =
                    true ∧
                  context.analysis.sourceSpinOne.orthoheliumFieldRotatable =
                    true :=
  context.analysis
    |>.nickel_evidence_retains_fixed_field_and_unperformed_adjustable_test
      experimental

def interpretedClaims
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

theorem statistical_criterion_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation :
      context.analysis.StatisticalOnlyConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalCriterion := by
  have calculationClaim :=
    atomClaim context .statisticalCalculation
      .statisticalOnlyCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        statisticalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStatisticalCalculation, .exposeStatisticalAdequacy,
        .rejectStatisticalCriterion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyStatisticalCalculation .statisticalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .exposeStatisticalAdequacy
        [.statisticalCalculation] .statisticalAdequacy (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .statisticalCalculation
          .statisticalOnlyCalculation (by simp) (by rfl)
      exact atomClaim context .statisticalAdequacy .statisticalAdequacy
        (by rfl) selectedCalculation.1
    · apply certifyPremiseAwareStep context .rejectStatisticalCriterion
        [.statisticalCalculation, .statisticalAdequacy]
          .statisticalInsufficiency (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .statisticalCalculation
          .statisticalOnlyCalculation (by simp) (by rfl)
      have selectedAdequacy :=
        atomOfPremise context premises .statisticalAdequacy
          .statisticalAdequacy (by simp) (by rfl)
      have insufficiency :=
        context.analysis
          |>.statistical_reproduction_alone_is_not_a_successful_reinterpretation
            selectedCalculation
      exact atomClaim context .statisticalInsufficiency
        .statisticalInsufficiency (by rfl)
          ⟨selectedAdequacy, insufficiency.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .statisticalCriterion statisticalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem partial_algebra_embedding_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds embeddingRoute))
    (bridge :
      context.analysis.FunctionalPreservationEmbeddingBridge)
    (embeddingProducesColoring :
      context.analysis.CommutativeEmbeddingProducesProjectorColoring) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partialAlgebraEmbedding := by
  have bridgeClaim :=
    atomClaim context .embeddingBridge
      .functionalEmbeddingBridge (by rfl) bridge
  have coloringBridgeClaim :=
    atomClaim context .embeddingColoringBridge
      .embeddingProducesColoringBridge (by rfl)
        embeddingProducesColoring
  have stepsSound :
      argument.StepsSound context.interpretAtom
        embeddingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEmbeddingBridge, .stateEmbeddingColoringBridge,
        .deriveEmbeddingObstruction,
        .excludeSpinOneReinterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEmbeddingBridge
        .embeddingBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .stateEmbeddingColoringBridge
        .embeddingColoringBridge (by decide) coloringBridgeClaim
    · apply certifyPremiseAwareStep context .deriveEmbeddingObstruction
        [.finiteCalculation, .embeddingColoringBridge]
          .noEmbedding (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .finiteCalculation
          .finite117DirectionCalculation (by simp) (by rfl)
      have selectedColoringBridge :=
        atomOfPremise context premises .embeddingColoringBridge
          .embeddingProducesColoringBridge (by simp) (by rfl)
      exact atomClaim context .noEmbedding
        .finiteObstructionExcludesEmbedding (by rfl)
          (context.analysis
            |>.finite_coloring_obstruction_excludes_commutative_embedding
              selectedCalculation selectedColoringBridge)
    · apply certifyPremiseAwareStep context
        .excludeSpinOneReinterpretation
        [.embeddingBridge, .noEmbedding]
          .noSpinOneReinterpretation (by decide)
      intro premises
      have selectedBridge :=
        atomOfPremise context premises .embeddingBridge
          .functionalEmbeddingBridge (by simp) (by rfl)
      have selectedNoEmbedding :=
        atomOfPremise context premises .noEmbedding
          .finiteObstructionExcludesEmbedding (by simp) (by rfl)
      exact atomClaim context .noSpinOneReinterpretation
        .spinOneReinterpretationExcluded (by rfl)
          (context.analysis
            |>.finite_obstruction_excludes_successful_spin_one_reinterpretation
              selectedBridge selectedNoEmbedding)
  exact
    certifyRoute context .partialAlgebraEmbedding embeddingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_projector_obstruction_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (referenceAvailable :
      context.analysis.ProjectorReferenceContextsAvailable)
    (calculation :
      context.analysis.Finite117DirectionObstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteProjectorObstruction := by
  have referenceClaim :=
    atomClaim context .referenceAvailability
      .referenceContextsAvailable (by rfl) referenceAvailable
  have calculationClaim :=
    atomClaim context .finiteCalculation
      .finite117DirectionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom finiteRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReferenceAvailability, .supplyFiniteCalculation,
        .excludeContextIndependentValues]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReferenceAvailability
        .referenceAvailability (by decide) referenceClaim
    · exact certifyPremiseFreeStep context .supplyFiniteCalculation
        .finiteCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .excludeContextIndependentValues
        [.referenceAvailability, .finiteCalculation]
          .noContextIndependentValues (by decide)
      intro premises
      have selectedReference :=
        atomOfPremise context premises .referenceAvailability
          .referenceContextsAvailable (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .finiteCalculation
          .finite117DirectionCalculation (by simp) (by rfl)
      exact atomClaim context .noContextIndependentValues
        .contextIndependentValuesExcluded (by rfl)
          (context.analysis
            |>.finite_coloring_calculation_excludes_context_independent_values
              selectedReference selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .finiteProjectorObstruction finiteRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem spin_one_physical_realization_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds physicalRoute))
    (spinRealization :
      context.analysis.SpinOneOperatorRealizationCalculation)
    (measurementBridge :
      context.analysis.RhombicFieldMeasurementBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinOnePhysicalRealization := by
  have spinClaim :=
    atomClaim context .spinRealization
      .spinOneOperatorRealization (by rfl) spinRealization
  have bridgeClaim :=
    atomClaim context .measurementBridge
      .rhombicFieldMeasurementBridge (by rfl) measurementBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom physicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySpinRealization, .stateMeasurementBridge,
        .derivePhysicalNoGo]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplySpinRealization
        .spinRealization (by decide) spinClaim
    · exact certifyPremiseFreeStep context .stateMeasurementBridge
        .measurementBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .derivePhysicalNoGo
        [.finiteCalculation, .spinRealization, .measurementBridge]
          .physicalNoGo (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .finiteCalculation
          .finite117DirectionCalculation (by simp) (by rfl)
      have selectedSpinRealization :=
        atomOfPremise context premises .spinRealization
          .spinOneOperatorRealization (by simp) (by rfl)
      have selectedMeasurementBridge :=
        atomOfPremise context premises .measurementBridge
          .rhombicFieldMeasurementBridge (by simp) (by rfl)
      exact atomClaim context .physicalNoGo .physicalPredictionNoGo
        (by rfl)
          (context.analysis
            |>.spin_one_realization_and_finite_obstruction_give_physical_no_go
              selectedSpinRealization selectedCalculation
                selectedMeasurementBridge)
  exact
    certifyRoute context .spinOnePhysicalRealization physicalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem experimental_status_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation :
      context.analysis.ExperimentalQualificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalStatus := by
  have calculationClaim :=
    atomClaim context .experimentalStatusCalculation
      .experimentalQualificationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        experimentalStatusRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyExperimentalStatus, .retainExperimentalQualification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyExperimentalStatus
        .experimentalStatusCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainExperimentalQualification
        [.experimentalStatusCalculation] .experimentalQualification
          (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .experimentalStatusCalculation
          .experimentalQualificationCalculation (by simp) (by rfl)
      exact atomClaim context .experimentalQualification
        .experimentalQualification (by rfl)
          (context.analysis
            |>.proposed_orthohelium_test_retains_experimental_qualification
              selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds experimentalStatusRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .experimentalStatus experimentalStatusRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem homomorphic_relation_objection_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds splittingRoute))
    (reduction :
      context.analysis.HomomorphicRelationReductionCalculation)
    (imageProducesColoring :
      context.analysis
        |>.CommutativeHomomorphicImageProducesProjectorColoring) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homomorphicRelationObjection := by
  have reductionClaim :=
    atomClaim context .homomorphicReduction
      .homomorphicRelationReduction (by rfl) reduction
  have coloringBridgeClaim :=
    atomClaim context .homomorphicImageColoringBridge
      .homomorphicImageProducesColoringBridge (by rfl)
        imageProducesColoring
  have stepsSound :
      argument.StepsSound context.interpretAtom
        splittingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyHomomorphicReduction,
        .stateHomomorphicImageColoringBridge,
        .deriveCommutativeImageObstruction, .excludeObservableSplitting]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyHomomorphicReduction
        .homomorphicReduction (by decide) reductionClaim
    · exact certifyPremiseFreeStep context
        .stateHomomorphicImageColoringBridge
        .homomorphicImageColoringBridge (by decide) coloringBridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveCommutativeImageObstruction
        [.finiteCalculation, .homomorphicImageColoringBridge]
          .noCommutativeImage (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .finiteCalculation
          .finite117DirectionCalculation (by simp) (by rfl)
      have selectedColoringBridge :=
        atomOfPremise context premises .homomorphicImageColoringBridge
          .homomorphicImageProducesColoringBridge (by simp) (by rfl)
      exact atomClaim context .noCommutativeImage
        .commutativeImageExcluded (by rfl)
          (context.analysis
            |>.finite_coloring_obstruction_excludes_commutative_homomorphic_image
              selectedCalculation selectedColoringBridge)
    · apply certifyPremiseAwareStep context .excludeObservableSplitting
        [.homomorphicReduction, .noCommutativeImage]
          .noObservableSplitting (by decide)
      intro premises
      have selectedReduction :=
        atomOfPremise context premises .homomorphicReduction
          .homomorphicRelationReduction (by simp) (by rfl)
      have selectedNoImage :=
        atomOfPremise context premises .noCommutativeImage
          .commutativeImageExcluded (by simp) (by rfl)
      exact atomClaim context .noObservableSplitting
        .observableSplittingExcluded (by rfl)
          (context.analysis
            |>.observable_splitting_does_not_evade_the_obstruction
              selectedReduction selectedNoImage)
  exact
    certifyRoute context .homomorphicRelationObjection splittingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem spin_half_classical_model_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (calculation :
      context.analysis.SpinHalfClassicalModelCalculation)
    (individualExperimentBridge :
      context.analysis.StaticModelProducesIndividualExperimentProbabilities)
    (stationarity :
      context.analysis.FreeSpinStationarityCalculation)
    (propagationBridge :
      context.analysis
        |>.StationarityPreservesProbabilitiesBetweenExperiments) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinHalfClassicalModel := by
  have calculationClaim :=
    atomClaim context .spinHalfCalculation
      .spinHalfModelCalculation (by rfl) calculation
  have individualBridgeClaim :=
    atomClaim context .individualProbabilityBridge
      .individualExperimentProbabilityBridge (by rfl)
        individualExperimentBridge
  have stationarityClaim :=
    atomClaim context .freeSpinStationarity
      .freeSpinStationarityCalculation (by rfl) stationarity
  have propagationBridgeClaim :=
    atomClaim context .probabilityPropagationBridge
      .stationarityProbabilityPropagationBridge (by rfl)
        propagationBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom spinHalfRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySpinHalfCalculation, .establishPositiveSpinHalfModel,
        .stateIndividualProbabilityBridge, .supplyFreeSpinStationarity,
        .stateProbabilityPropagationBridge,
        .establishSequentialProbabilityAdequacy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplySpinHalfCalculation
        .spinHalfCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .establishPositiveSpinHalfModel
        [.spinHalfCalculation] .positiveSpinHalfModel (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .spinHalfCalculation
          .spinHalfModelCalculation (by simp) (by rfl)
      exact atomClaim context .positiveSpinHalfModel
        .positiveSpinHalfModel (by rfl)
          (context.analysis
            |>.spin_half_model_is_a_positive_restricted_classical_case
              selectedCalculation)
    · exact certifyPremiseFreeStep context
        .stateIndividualProbabilityBridge .individualProbabilityBridge
          (by decide) individualBridgeClaim
    · exact certifyPremiseFreeStep context .supplyFreeSpinStationarity
        .freeSpinStationarity (by decide) stationarityClaim
    · exact certifyPremiseFreeStep context
        .stateProbabilityPropagationBridge .probabilityPropagationBridge
          (by decide) propagationBridgeClaim
    · apply certifyPremiseAwareStep context
        .establishSequentialProbabilityAdequacy
        [.spinHalfCalculation, .individualProbabilityBridge,
          .freeSpinStationarity, .probabilityPropagationBridge]
        .sequentialProbabilityAdequacy (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .spinHalfCalculation
          .spinHalfModelCalculation (by simp) (by rfl)
      have selectedIndividualBridge :=
        atomOfPremise context premises .individualProbabilityBridge
          .individualExperimentProbabilityBridge (by simp) (by rfl)
      have selectedStationarity :=
        atomOfPremise context premises .freeSpinStationarity
          .freeSpinStationarityCalculation (by simp) (by rfl)
      have selectedPropagationBridge :=
        atomOfPremise context premises .probabilityPropagationBridge
          .stationarityProbabilityPropagationBridge (by simp) (by rfl)
      exact atomClaim context .sequentialProbabilityAdequacy
        .sequentialExperimentProbabilityAdequacy (by rfl)
          (context.analysis
            |>.spin_half_model_covers_probabilities_at_and_between_experiments
              selectedCalculation selectedIndividualBridge
                selectedStationarity selectedPropagationBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spinHalfRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .spinHalfClassicalModel spinHalfRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem von_neumann_critique_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vonNeumannRoute))
    (noGo : context.analysis.VonNeumannNoGoCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vonNeumannCritique := by
  have noGoClaim :=
    atomClaim context .vonNeumannCalculation
      .vonNeumannNoGoCalculation (by rfl) noGo
  have stepsSound :
      argument.StepsSound context.interpretAtom
        vonNeumannRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyVonNeumannCalculation, .identifyVonNeumannPremise]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyVonNeumannCalculation
        .vonNeumannCalculation (by decide) noGoClaim
    · apply certifyPremiseAwareStep context .identifyVonNeumannPremise
        [.spinHalfCalculation, .vonNeumannCalculation]
          .vonNeumannPremise (by decide)
      intro premises
      have selectedModelCalculation :=
        atomOfPremise context premises .spinHalfCalculation
          .spinHalfModelCalculation (by simp) (by rfl)
      have selectedNoGo :=
        atomOfPremise context premises .vonNeumannCalculation
          .vonNeumannNoGoCalculation (by simp) (by rfl)
      exact atomClaim context .vonNeumannPremise
        .vonNeumannExtraPremise (by rfl)
          (context.analysis
            |>.spin_half_model_identifies_von_neumanns_extra_premise
              selectedModelCalculation selectedNoGo)
  exact
    certifyRoute context .vonNeumannCritique vonNeumannRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem quantum_logic_route_is_semantically_realized
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds logicRoute))
    (bridge :
      context.analysis.ColoringObstructionToQuantumLogicBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumLogic := by
  have bridgeClaim :=
    atomClaim context .logicBridge
      .quantumLogicBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom logicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyQuantumLogicBridge, .deriveQuantumLogicSeparation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyQuantumLogicBridge
        .logicBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveQuantumLogicSeparation
        [.finiteCalculation, .logicBridge] .logicSeparation
          (by decide)
      intro premises
      have selectedCalculation :=
        atomOfPremise context premises .finiteCalculation
          .finite117DirectionCalculation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .logicBridge
          .quantumLogicBridge (by simp) (by rfl)
      exact atomClaim context .logicSeparation
        .quantumLogicSeparation (by rfl)
          (context.analysis
            |>.finite_obstruction_yields_classical_quantum_logic_separation
              selectedCalculation selectedBridge)
  exact
    certifyRoute context .quantumLogic logicRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext State Observable HiddenState Projector
        ProjectorContext Direction Formula)
    (statisticalCalculation :
      context.analysis.StatisticalOnlyConstructionCalculation)
    (referenceAvailable :
      context.analysis.ProjectorReferenceContextsAvailable)
    (finiteCalculation :
      context.analysis.Finite117DirectionObstructionCalculation)
    (embeddingBridge :
      context.analysis.FunctionalPreservationEmbeddingBridge)
    (embeddingProducesColoring :
      context.analysis.CommutativeEmbeddingProducesProjectorColoring)
    (spinRealization :
      context.analysis.SpinOneOperatorRealizationCalculation)
    (measurementBridge :
      context.analysis.RhombicFieldMeasurementBridge)
    (experimentalCalculation :
      context.analysis.ExperimentalQualificationCalculation)
    (homomorphicReduction :
      context.analysis.HomomorphicRelationReductionCalculation)
    (homomorphicImageProducesColoring :
      context.analysis
        |>.CommutativeHomomorphicImageProducesProjectorColoring)
    (spinHalfCalculation :
      context.analysis.SpinHalfClassicalModelCalculation)
    (individualExperimentBridge :
      context.analysis.StaticModelProducesIndividualExperimentProbabilities)
    (freeSpinStationarity :
      context.analysis.FreeSpinStationarityCalculation)
    (probabilityPropagationBridge :
      context.analysis
        |>.StationarityPreservesProbabilitiesBetweenExperiments)
    (vonNeumannNoGo :
      context.analysis.VonNeumannNoGoCalculation)
    (quantumLogicBridge :
      context.analysis.ColoringObstructionToQuantumLogicBridge) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have statistical :=
    context.statistical_criterion_route_is_semantically_realized
      statisticalCalculation
  have finite :=
    context.finite_projector_obstruction_route_is_semantically_realized
      referenceAvailable finiteCalculation
  have embeddingDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds embeddingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteProjectorObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finite
  have embedding :=
    context.partial_algebra_embedding_route_is_semantically_realized
      embeddingDependencies embeddingBridge embeddingProducesColoring
  have physicalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds physicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteProjectorObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finite
  have physical :=
    context.spin_one_physical_realization_route_is_semantically_realized
      physicalDependencies spinRealization measurementBridge
  have experimental :=
    context.experimental_status_route_is_semantically_realized
      experimentalCalculation
  have splittingDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds splittingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteProjectorObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finite
  have splitting :=
    context.homomorphic_relation_objection_route_is_semantically_realized
      splittingDependencies homomorphicReduction homomorphicImageProducesColoring
  have spinHalf :=
    context.spin_half_classical_model_route_is_semantically_realized
      spinHalfCalculation individualExperimentBridge freeSpinStationarity
        probabilityPropagationBridge
  have vonNeumannDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vonNeumannRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.spinHalfClassicalModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact spinHalf
  have vonNeumann :=
    context.von_neumann_critique_route_is_semantically_realized
      vonNeumannDependencies vonNeumannNoGo
  have logicDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds logicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteProjectorObstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finite
  have logic :=
    context.quantum_logic_route_is_semantically_realized
      logicDependencies quantumLogicBridge
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.statisticalCriterion, .finiteProjectorObstruction,
      .partialAlgebraEmbedding, .spinOnePhysicalRealization,
      .experimentalStatus, .homomorphicRelationObjection,
      .spinHalfClassicalModel, .vonNeumannCritique, .quantumLogic]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact statistical
  · exact finite
  · exact embedding
  · exact physical
  · exact experimental
  · exact splitting
  · exact spinHalf
  · exact vonNeumann
  · exact logic

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.KochenSpecker1967
