import PhysicsLogic.Papers.AndersonBergmann1951.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Anderson-Bergmann 1951

The complete source ledgers separate generalized Bianchi identities,
singular Legendre maps, explicit canonical-Hamiltonian construction,
invariant-generator closure, iterative preservation of completed constraints,
the distinct electromagnetic and coordinate formula packages, the qualified
initial-value result, and the unresolved singular-region quantization issue.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonBergmann1951

open PhysicsLogic.Logic

namespace Fidelity
open PhysicsLogic.Framework.CanonicalConstraintAction.CanonicalPair
open PhysicsLogic.Framework.CanonicalConstraintAction.CanonicalPair.Countermodels

open CovariantConstraintFramework.Countermodels

universe uTheory uPhasePoint uConstraint uDescriptor uGenerator

def identityResultDependencySteps : List StepId :=
  [.deriveIdentityResult, .stateVariationalSetup, .supplyIdentityCalculation]

def generatorSetupDependencySteps : List StepId :=
  [.assembleGeneratorSetup, .stateVariationalSetup, .deriveIdentityResult,
    .supplyIdentityCalculation]

def generatorResultDependencySteps : List StepId :=
  [.deriveGeneratorResult, .assembleGeneratorSetup, .stateVariationalSetup,
    .deriveIdentityResult, .supplyIdentityCalculation,
    .supplyGeneratorCalculation]

def consistencySetupDependencySteps : List StepId :=
  [.assembleConsistencySetup, .deriveIdentityResult, .stateVariationalSetup,
    .supplyIdentityCalculation, .deriveGeneratorResult,
    .assembleGeneratorSetup, .supplyGeneratorCalculation,
    .stateNoncontradictionAssessment]

def consistencyResultDependencySteps : List StepId :=
  [.deriveConsistencyResult, .assembleConsistencySetup, .deriveIdentityResult,
    .stateVariationalSetup, .supplyIdentityCalculation, .deriveGeneratorResult,
    .assembleGeneratorSetup, .supplyGeneratorCalculation,
    .stateNoncontradictionAssessment, .supplyConsistencyCalculation]

def electromagneticResultDependencySteps : List StepId :=
  [.deriveElectromagneticResult, .stateElectromagneticSetup,
    .supplyElectromagneticCalculation]

def coordinateResultDependencySteps : List StepId :=
  [.deriveCoordinateResult, .stateCoordinateSetup,
    .supplyCoordinateCalculation]

def initialResultDependencySteps : List StepId :=
  [.deriveInitialResult, .stateInitialSetup, .deriveConsistencyResult,
    .assembleConsistencySetup, .deriveIdentityResult, .stateVariationalSetup,
    .supplyIdentityCalculation, .deriveGeneratorResult,
    .assembleGeneratorSetup, .supplyGeneratorCalculation,
    .stateNoncontradictionAssessment, .supplyConsistencyCalculation,
    .supplyInitialCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .variationalSetup, expectedSteps := [.stateVariationalSetup] },
   { claim := .identityCalculation, expectedSteps := [.supplyIdentityCalculation] },
   { claim := .identityResult, expectedSteps := identityResultDependencySteps },
   { claim := .generatorSetup, expectedSteps := generatorSetupDependencySteps },
   { claim := .generatorCalculation, expectedSteps := [.supplyGeneratorCalculation] },
   { claim := .generatorResult, expectedSteps := generatorResultDependencySteps },
   { claim := .noncontradictionAssessment, expectedSteps := [.stateNoncontradictionAssessment] },
   { claim := .consistencySetup, expectedSteps := consistencySetupDependencySteps },
   { claim := .consistencyCalculation, expectedSteps := [.supplyConsistencyCalculation] },
   { claim := .consistencyResult, expectedSteps := consistencyResultDependencySteps },
   { claim := .electromagneticSetup, expectedSteps := [.stateElectromagneticSetup] },
   { claim := .electromagneticCalculation, expectedSteps := [.supplyElectromagneticCalculation] },
   { claim := .electromagneticResult, expectedSteps := electromagneticResultDependencySteps },
   { claim := .coordinateSetup, expectedSteps := [.stateCoordinateSetup] },
   { claim := .coordinateCalculation, expectedSteps := [.supplyCoordinateCalculation] },
   { claim := .coordinateResult, expectedSteps := coordinateResultDependencySteps },
   { claim := .initialSetup, expectedSteps := [.stateInitialSetup] },
   { claim := .initialCalculation, expectedSteps := [.supplyInitialCalculation] },
   { claim := .initialResult, expectedSteps := initialResultDependencySteps },
   { claim := .quantizationScope, expectedSteps := [.stateQuantizationScope] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .variationalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .identityCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .identityResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .generatorSetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .generatorCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .generatorResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .noncontradictionAssessment,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .consistencySetup,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .consistencyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .consistencyResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .electromagneticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .electromagneticCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .electromagneticResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .coordinateSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .coordinateCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .coordinateResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .initialSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .initialCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .initialResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .quantizationScope,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .identityHamiltonian,
     expectedRoutes := [] },
   { route := .canonicalGenerators,
     expectedRoutes := [.identityHamiltonian] },
   { route := .consistencyCompletion,
     expectedRoutes := [.identityHamiltonian, .canonicalGenerators] },
   { route := .electromagneticApplication,
     expectedRoutes := [] },
   { route := .coordinateApplication,
     expectedRoutes := [] },
   { route := .initialValueConclusion,
     expectedRoutes := [.consistencyCompletion] },
   { route := .quantizationScope,
     expectedRoutes := [] }]

inductive BoundaryId where
  | weakPrimaryValueNotCanonicalActionEquality
  | quadraticPrimaryTermsNotGlobalGeneratorEquality
  | sameSurfaceActionNotArbitraryBracketSubstitution
  | variationalIdentitiesNotCanonicalHamiltonian
  | initialPrimaryConstraintNotPreservedFamily
  | generatorBracketClosureNotPreservedFamily
  | sharedFirstClassClosureNotPreservedConstraint
  | descriptorBoundNotExactElectromagneticCount
  | namedElectromagneticApplicationNotCanonicalFormulas
  | namedCoordinateApplicationNotCanonicalFormulas
  | initialValueConclusionNotQuantizationAssessment
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .weakPrimaryValueNotCanonicalActionEquality =>
      PaperFidelity.Separates
        (positionConstraint.SurfaceAt origin ∧ positionConstraint.WeakZeroAt position)
        (positionConstraint.FirstOrderEquivalentAt position 0)
  | .quadraticPrimaryTermsNotGlobalGeneratorEquality =>
      PaperFidelity.Separates
        (positionConstraint.SurfaceAt origin ∧
          positionConstraint.FirstOrderEquivalentAt (position * position) 0)
        (∀ point, evaluate (position * position) point = 0)
  | .sameSurfaceActionNotArbitraryBracketSubstitution =>
      PaperFidelity.Separates
        (positionConstraint.SurfaceAt origin ∧
          positionConstraint.FirstOrderEquivalentAt (position * position) 0)
        (positionConstraint.FirstOrderEquivalentAt
          (bracket (position * position) momentum) (bracket 0 momentum))
  | .variationalIdentitiesNotCanonicalHamiltonian =>
      PaperFidelity.Separates
        (invariantIdentitiesWithoutCanonicalHamiltonian.HasInvariantVariationalSetup ∧
          invariantIdentitiesWithoutCanonicalHamiltonian.HasGeneralizedBianchiIdentities ∧
          invariantIdentitiesWithoutCanonicalHamiltonian.HasSingularLegendreMap)
        invariantIdentitiesWithoutCanonicalHamiltonian.HasCanonicalHamiltonian
  | .initialPrimaryConstraintNotPreservedFamily =>
      PaperFidelity.Separates
        primaryConstraintLostDespiteGeneratorClosure.HasPrimaryConstraintOnInitialSurface
        primaryConstraintLostDespiteGeneratorClosure.HasPreservedCompletedFamily
  | .generatorBracketClosureNotPreservedFamily =>
      PaperFidelity.Separates
        (primaryConstraintLostDespiteGeneratorClosure.HasInvariantGeneratorFunctionGroup ∧
          primaryConstraintLostDespiteGeneratorClosure.HasHamiltonianBracketClosure)
        primaryConstraintLostDespiteGeneratorClosure.HasPreservedCompletedFamily
  | .sharedFirstClassClosureNotPreservedConstraint =>
      PaperFidelity.Separates
        covariantGeneratorWithoutPreservationBoundary.HasFirstClassGeneratorClosureAt
        covariantGeneratorWithoutPreservationBoundary.HasCompletedPreservedConstraintAt
  | .descriptorBoundNotExactElectromagneticCount =>
      PaperFidelity.Separates
        oneConstraintWithinTwoConstraintBound.RespectsDescriptorOrderBound
        (oneConstraintWithinTwoConstraintBound.completedConstraintCount = 2)
  | .namedElectromagneticApplicationNotCanonicalFormulas =>
      PaperFidelity.Separates
        namedElectromagneticApplicationWithoutCanonicalFormulas.HasNamedElectromagneticApplication
        namedElectromagneticApplicationWithoutCanonicalFormulas.RetainsCanonicalFormulaPackage
  | .namedCoordinateApplicationNotCanonicalFormulas =>
      PaperFidelity.Separates
        namedCoordinateApplicationWithoutCanonicalFormulas.HasNamedCoordinateApplication
        namedCoordinateApplicationWithoutCanonicalFormulas.RetainsCanonicalFormulaPackage
  | .initialValueConclusionNotQuantizationAssessment =>
      PaperFidelity.Separates
        (initialValueWithoutQuantizationAssessment.HasCompletedInitialValueSetup ∧
          initialValueWithoutQuantizationAssessment.HasQualifiedInitialValueConclusion)
        initialValueWithoutQuantizationAssessment.HasSingularRegionQuantizationAssessment

set_option maxRecDepth 450000 in
set_option maxHeartbeats 250000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | weakPrimaryValueNotCanonicalActionEquality =>
      exact weak_constraint_value_does_not_determine_canonical_action
  | quadraticPrimaryTermsNotGlobalGeneratorEquality =>
      exact quadratic_constraint_is_first_order_zero_not_global_zero
  | sameSurfaceActionNotArbitraryBracketSubstitution =>
      exact equal_surface_actions_do_not_allow_arbitrary_bracket_substitution
  | variationalIdentitiesNotCanonicalHamiltonian =>
      have witness := variational_identities_do_not_construct_a_hamiltonian
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | initialPrimaryConstraintNotPreservedFamily =>
      exact primary_constraints_on_one_surface_do_not_ensure_preservation
  | generatorBracketClosureNotPreservedFamily =>
      have witness := generator_function_group_does_not_by_itself_complete_constraints
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | sharedFirstClassClosureNotPreservedConstraint =>
      have witness := anderson_bergmann_realizes_shared_constraint_gauge_boundary
      exact ⟨witness.1, witness.2.2.2.1⟩
  | descriptorBoundNotExactElectromagneticCount =>
      have witness := a_finite_bound_does_not_fix_the_electromagnetic_constraint_count
      exact ⟨witness.1, witness.2.2.2⟩
  | namedElectromagneticApplicationNotCanonicalFormulas =>
      exact named_electromagnetic_counts_do_not_supply_canonical_formula_package
  | namedCoordinateApplicationNotCanonicalFormulas =>
      exact named_coordinate_counts_do_not_supply_canonical_formula_package
  | initialValueConclusionNotQuantizationAssessment =>
      have witness := initial_value_conclusion_does_not_supply_quantization_assessment
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {Theory : Type uTheory}
    {PhasePoint : Type uPhasePoint}
    {Constraint : Type uConstraint}
    {Descriptor : Type uDescriptor}
    {Generator : Type uGenerator}
    (context :
      SemanticContext Theory PhasePoint Constraint Descriptor Generator)
    (theory : Theory)
    (identities : routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .identityHamiltonian)
    (generators : routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .canonicalGenerators)
    (consistency : routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .consistencyCompletion)
    (electromagnetic : routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .electromagneticApplication)
    (coordinate : routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .coordinateApplication)
    (initial : routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .initialValueConclusion)
    (quantization : routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .quantizationScope) :
    PaperFidelity.Certificate routedArgument (context.interpretAtom theory)
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | identityHamiltonian => exact identities
  | canonicalGenerators => exact generators
  | consistencyCompletion => exact consistency
  | electromagneticApplication => exact electromagnetic
  | coordinateApplication => exact coordinate
  | initialValueConclusion => exact initial
  | quantizationScope => exact quantization

end Fidelity

end PhysicsLogic.Papers.AndersonBergmann1951
