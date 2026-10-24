import PhysicsLogic.Papers.AndersonBergmann1951
import PhysicsLogic.Papers.AndersonBergmann1951.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Anderson-Bergmann 1951

Every source-map atom has paper-local proposition-valued semantics. Dependent
routes consume certified outputs from predecessor routes rather than
restating those outputs as fresh assumptions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonBergmann1951

open PhysicsLogic.Logic

universe
  uTheory uPhasePoint uConstraint uDescriptor uGenerator

structure SemanticContext
    (Theory : Type uTheory)
    (PhasePoint : Type uPhasePoint)
    (Constraint : Type uConstraint)
    (Descriptor : Type uDescriptor)
    (Generator : Type uGenerator) where
  framework :
    CovariantConstraintFramework
      Theory PhasePoint Constraint Descriptor Generator

namespace SemanticContext

variable
  {Theory : Type uTheory}
  {PhasePoint : Type uPhasePoint}
  {Constraint : Type uConstraint}
  {Descriptor : Type uDescriptor}
  {Generator : Type uGenerator}
  (context :
    SemanticContext
      Theory PhasePoint Constraint Descriptor Generator)

def interpretAtom
    (theory : Theory) : Atom → Prop
  | .variationalSetup =>
      context.framework.InvariantVariationalSetup theory
  | .identityHamiltonianCalculation =>
      context.framework.IdentityHamiltonianCalculation theory
  | .identityHamiltonianResult =>
      context.framework.generalizedBianchiIdentitiesHold theory ∧
        context.framework.legendreMatrixSingular theory ∧
          (∃ constraint,
            context.framework.primaryConstraint theory constraint) ∧
            context.framework.canonicalHamiltonianConstructed theory
  | .generatorSetup =>
      context.framework.CanonicalGeneratorSetup theory
  | .generatorCalculation =>
      context.framework.InvariantGeneratorCalculation theory
  | .generatorResult =>
      (∃ generator descriptor,
        context.framework.invariantCanonicalGenerator theory generator ∧
          context.framework.generatorExtendsInvariantTransformation
            theory generator descriptor ∧
            context.framework.generatorAmbiguousByQuadraticPrimaryTerms
              theory generator) ∧
        context.framework.invariantGeneratorsFormFunctionGroup theory ∧
          context.framework.generatorBracketsWithHamiltonianClose theory
  | .noncontradictionAssessment =>
      context.framework.NoncontradictoryPreservationBranch theory
  | .consistencySetup =>
      context.framework.ConsistencyCompletionSetup theory
  | .consistencyCalculation =>
      context.framework.ConsistencyCompletionCalculation theory
  | .consistencyResult =>
      context.framework.PrimaryConstraintsIncluded theory ∧
        context.framework.CompletedConstraintFamilyPreserved theory ∧
          context.framework.completedConstraintFamilyFinite theory ∧
            context.framework.completedConstraintsFormFunctionGroup theory ∧
              context.framework.countBoundedByDescriptorOrder theory
  | .electromagneticSetup =>
      context.framework.ElectromagneticApplicationSetup theory
  | .electromagneticCalculation =>
      context.framework.ElectromagneticApplicationCalculation theory
  | .electromagneticResult =>
      context.framework.EstablishedElectromagneticApplication theory
  | .coordinateSetup =>
      context.framework.CoordinateApplicationSetup theory
  | .coordinateCalculation =>
      context.framework.CoordinateApplicationCalculation theory
  | .coordinateResult =>
      context.framework.EstablishedCoordinateApplication theory
  | .initialValueSetup =>
      context.framework.InitialValueSetup theory
  | .initialValueCalculation =>
      context.framework.InitialValueConclusionCalculation theory
  | .initialValueResult =>
      context.framework.canonicalSolutionUnique theory ∧
        PhysicsLogic.Papers.AndersonBergmann1951.CovariantConstraintFramework.coordinateChangeAwayFromInitialSurfaceChangesHamiltonian
          context.framework theory
  | .quantizationDeferred =>
      context.framework.SingularRegionQuantizationAssessment theory

def interpretFormula
    (theory : Theory)
    (formula : Formula Atom) : Prop :=
  formula.eval (context.interpretAtom theory)

def interpretedClaims
    (theory : Theory) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula theory claim.formula)

theorem every_source_claim_has_semantics
    (theory : Theory) :
    (context.interpretedClaims theory).length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (theory : Theory)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom theory atom) :
    argument.ClaimHolds (context.interpretAtom theory) id :=
  PaperArgument.claimHolds_of_formula
    argument (context.interpretAtom theory) id (.atom atom)
      lookup holds

private theorem certifyPremiseFreeStep
    (theory : Theory)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds
      (context.interpretAtom theory) conclusion) :
    argument.StepSound (context.interpretAtom theory) id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument (context.interpretAtom theory) id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (theory : Theory)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold
        (context.interpretAtom theory) premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom theory atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument (context.interpretAtom theory) id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (theory : Theory)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold
        (context.interpretAtom theory) premises →
          argument.ClaimHolds
            (context.interpretAtom theory) conclusion) :
    argument.StepSound (context.interpretAtom theory) id :=
  PaperArgument.stepSound_of_rule_lookup
    argument (context.interpretAtom theory) id premises conclusion
      (by decide) lookup rule

private theorem certifyIndependentRoute
    (theory : Theory)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound :
      argument.StepsSound
        (context.interpretAtom theory) route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route)
          route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio
        argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument (context.interpretAtom theory) id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyDependentRoute
    (theory : Theory)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified
        (context.interpretAtom theory)
          (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound
        (context.interpretAtom theory) route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route)
          route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio
        argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument (context.interpretAtom theory) id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem identity_hamiltonian_route_is_semantically_realized
    (theory : Theory)
    (setup :
      context.framework.InvariantVariationalSetup theory)
    (calculation :
      context.framework.IdentityHamiltonianCalculation theory) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .identityHamiltonian := by
  have setupClaim :=
    context.atomClaim theory .variationalSetup .variationalSetup
      (by rfl) setup
  have calculationClaim :=
    context.atomClaim theory .identityCalculation
      .identityHamiltonianCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound (context.interpretAtom theory)
        identityRoute.steps := by
    change argument.StepsSound (context.interpretAtom theory)
      [.stateVariationalSetup, .supplyIdentityCalculation,
        .deriveIdentityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact context.certifyPremiseFreeStep theory
        .stateVariationalSetup .variationalSetup (by decide) setupClaim
    · exact context.certifyPremiseFreeStep theory
        .supplyIdentityCalculation .identityCalculation
          (by decide) calculationClaim
    · apply context.certifyPremiseAwareStep theory .deriveIdentityResult
        [.variationalSetup, .identityCalculation] .identityResult
          (by decide)
      intro premises
      have setupFromPremises :=
        context.atomOfPremise theory
          [.variationalSetup, .identityCalculation] premises
          .variationalSetup .variationalSetup (by simp) (by rfl)
      have calculationFromPremises :=
        context.atomOfPremise theory
          [.variationalSetup, .identityCalculation] premises
          .identityCalculation .identityHamiltonianCalculation
            (by simp) (by rfl)
      exact
        context.atomClaim theory .identityResult
          .identityHamiltonianResult (by rfl)
          (context.framework
            |>.invariant_variational_identities_yield_primary_constraints
              setupFromPremises calculationFromPremises)
  exact
    context.certifyIndependentRoute theory .identityHamiltonian
      identityRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem canonical_generator_route_is_semantically_realized
    (theory : Theory)
    (identityCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .identityHamiltonian)
    (calculation :
      context.framework.InvariantGeneratorCalculation theory) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .canonicalGenerators := by
  have calculationClaim :=
    context.atomClaim theory .generatorCalculation
      .generatorCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound (context.interpretAtom theory)
        generatorRoute.steps := by
    change argument.StepsSound (context.interpretAtom theory)
      [.assembleGeneratorSetup, .supplyGeneratorCalculation,
        .deriveGeneratorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply context.certifyPremiseAwareStep theory
        .assembleGeneratorSetup
          [.variationalSetup, .identityResult] .generatorSetup
            (by decide)
      intro premises
      have variationalSetupFromPremises :=
        context.atomOfPremise theory
          [.variationalSetup, .identityResult] premises
          .variationalSetup .variationalSetup (by simp) (by rfl)
      have identityResultFromPremises :=
        context.atomOfPremise theory
          [.variationalSetup, .identityResult] premises
          .identityResult .identityHamiltonianResult
            (by simp) (by rfl)
      exact
        context.atomClaim theory .generatorSetup .generatorSetup
          (by rfl)
          (context.framework
            |>.identity_output_supplies_canonical_generator_setup
              variationalSetupFromPremises identityResultFromPremises)
    · exact context.certifyPremiseFreeStep theory
        .supplyGeneratorCalculation .generatorCalculation
          (by decide) calculationClaim
    · apply context.certifyPremiseAwareStep theory
        .deriveGeneratorResult
          [.generatorSetup, .generatorCalculation] .generatorResult
            (by decide)
      intro premises
      have setupFromPremises :=
        context.atomOfPremise theory
          [.generatorSetup, .generatorCalculation] premises
          .generatorSetup .generatorSetup (by simp) (by rfl)
      have calculationFromPremises :=
        context.atomOfPremise theory
          [.generatorSetup, .generatorCalculation] premises
          .generatorCalculation .generatorCalculation
            (by simp) (by rfl)
      exact
        context.atomClaim theory .generatorResult .generatorResult
          (by rfl)
          (context.framework
            |>.invariant_canonical_generators_form_a_function_group
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        (context.interpretAtom theory)
          (routedArgument.routeDependencyIds generatorRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        (context.interpretAtom theory) [.identityHamiltonian]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact identityCertificate
  exact
    context.certifyDependentRoute theory .canonicalGenerators
      generatorRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem consistency_completion_route_is_semantically_realized
    (theory : Theory)
    (identityCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .identityHamiltonian)
    (generatorCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .canonicalGenerators)
    (noContradiction :
      ¬context.framework.contradictoryConstraintGenerated theory)
    (calculation :
      context.framework.ConsistencyCompletionCalculation theory) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .consistencyCompletion := by
  have noncontradictionClaim :=
    context.atomClaim theory .noncontradictionAssessment
      .noncontradictionAssessment (by rfl) noContradiction
  have calculationClaim :=
    context.atomClaim theory .consistencyCalculation
      .consistencyCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound (context.interpretAtom theory)
        consistencyRoute.steps := by
    change argument.StepsSound (context.interpretAtom theory)
      [.stateNoncontradictionAssessment, .assembleConsistencySetup,
        .supplyConsistencyCalculation,
        .deriveConsistencyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact context.certifyPremiseFreeStep theory
        .stateNoncontradictionAssessment .noncontradictionAssessment
          (by decide) noncontradictionClaim
    · apply context.certifyPremiseAwareStep theory
        .assembleConsistencySetup
          [.identityResult, .generatorResult,
            .noncontradictionAssessment] .consistencySetup
              (by decide)
      intro premises
      have identityResultFromPremises :=
        context.atomOfPremise theory
          [.identityResult, .generatorResult,
            .noncontradictionAssessment] premises
          .identityResult .identityHamiltonianResult
            (by simp) (by rfl)
      have generatorResultFromPremises :=
        context.atomOfPremise theory
          [.identityResult, .generatorResult,
            .noncontradictionAssessment] premises
          .generatorResult .generatorResult (by simp) (by rfl)
      have noncontradictionFromPremises :=
        context.atomOfPremise theory
          [.identityResult, .generatorResult,
            .noncontradictionAssessment] premises
          .noncontradictionAssessment .noncontradictionAssessment
            (by simp) (by rfl)
      exact
        context.atomClaim theory .consistencySetup .consistencySetup
          (by rfl)
          (context.framework
            |>.identity_and_generator_outputs_supply_consistency_completion_setup
              identityResultFromPremises generatorResultFromPremises
                noncontradictionFromPremises)
    · exact context.certifyPremiseFreeStep theory
        .supplyConsistencyCalculation .consistencyCalculation
          (by decide) calculationClaim
    · apply context.certifyPremiseAwareStep theory
        .deriveConsistencyResult
          [.consistencySetup, .consistencyCalculation]
            .consistencyResult (by decide)
      intro premises
      have setupFromPremises :=
        context.atomOfPremise theory
          [.consistencySetup, .consistencyCalculation] premises
          .consistencySetup .consistencySetup (by simp) (by rfl)
      have calculationFromPremises :=
        context.atomOfPremise theory
          [.consistencySetup, .consistencyCalculation] premises
          .consistencyCalculation .consistencyCalculation
            (by simp) (by rfl)
      exact
        context.atomClaim theory .consistencyResult .consistencyResult
          (by rfl)
          (context.framework
            |>.preservation_completion_is_finite_and_closes
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        (context.interpretAtom theory)
          (routedArgument.routeDependencyIds consistencyRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        (context.interpretAtom theory)
          [.identityHamiltonian, .canonicalGenerators]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact identityCertificate
    · exact generatorCertificate
  exact
    context.certifyDependentRoute theory .consistencyCompletion
      consistencyRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem electromagnetic_route_is_semantically_realized
    (theory : Theory)
    (setup :
      context.framework.ElectromagneticApplicationSetup theory)
    (calculation :
      context.framework.ElectromagneticApplicationCalculation theory) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .electromagneticApplication := by
  have setupClaim :=
    context.atomClaim theory .electromagneticSetup
      .electromagneticSetup (by rfl) setup
  have calculationClaim :=
    context.atomClaim theory .electromagneticCalculation
      .electromagneticCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound (context.interpretAtom theory)
        electromagneticRoute.steps := by
    change argument.StepsSound (context.interpretAtom theory)
      [.stateElectromagneticSetup,
        .supplyElectromagneticCalculation,
        .deriveElectromagneticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact context.certifyPremiseFreeStep theory
        .stateElectromagneticSetup .electromagneticSetup
          (by decide) setupClaim
    · exact context.certifyPremiseFreeStep theory
        .supplyElectromagneticCalculation
          .electromagneticCalculation
            (by decide) calculationClaim
    · apply context.certifyPremiseAwareStep theory
        .deriveElectromagneticResult
          [.electromagneticSetup, .electromagneticCalculation]
            .electromagneticResult (by decide)
      intro premises
      have setupFromPremises :=
        context.atomOfPremise theory
          [.electromagneticSetup, .electromagneticCalculation] premises
          .electromagneticSetup .electromagneticSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        context.atomOfPremise theory
          [.electromagneticSetup, .electromagneticCalculation] premises
          .electromagneticCalculation .electromagneticCalculation
            (by simp) (by rfl)
      exact
        context.atomClaim theory .electromagneticResult
          .electromagneticResult (by rfl)
          (context.framework
            |>.gauge_invariance_yields_two_closing_constraints
              setupFromPremises calculationFromPremises)
  exact
    context.certifyIndependentRoute theory .electromagneticApplication
      electromagneticRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem coordinate_route_is_semantically_realized
    (theory : Theory)
    (setup :
      context.framework.CoordinateApplicationSetup theory)
    (calculation :
      context.framework.CoordinateApplicationCalculation theory) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .coordinateApplication := by
  have setupClaim :=
    context.atomClaim theory .coordinateSetup .coordinateSetup
      (by rfl) setup
  have calculationClaim :=
    context.atomClaim theory .coordinateCalculation
      .coordinateCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound (context.interpretAtom theory)
        coordinateRoute.steps := by
    change argument.StepsSound (context.interpretAtom theory)
      [.stateCoordinateSetup, .supplyCoordinateCalculation,
        .deriveCoordinateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact context.certifyPremiseFreeStep theory
        .stateCoordinateSetup .coordinateSetup (by decide) setupClaim
    · exact context.certifyPremiseFreeStep theory
        .supplyCoordinateCalculation .coordinateCalculation
          (by decide) calculationClaim
    · apply context.certifyPremiseAwareStep theory
        .deriveCoordinateResult
          [.coordinateSetup, .coordinateCalculation]
            .coordinateResult (by decide)
      intro premises
      have setupFromPremises :=
        context.atomOfPremise theory
          [.coordinateSetup, .coordinateCalculation] premises
          .coordinateSetup .coordinateSetup (by simp) (by rfl)
      have calculationFromPremises :=
        context.atomOfPremise theory
          [.coordinateSetup, .coordinateCalculation] premises
          .coordinateCalculation .coordinateCalculation
            (by simp) (by rfl)
      exact
        context.atomClaim theory .coordinateResult .coordinateResult
          (by rfl)
          (context.framework
            |>.coordinate_invariance_yields_eight_closing_constraints
              setupFromPremises calculationFromPremises)
  exact
    context.certifyIndependentRoute theory .coordinateApplication
      coordinateRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem initial_value_route_is_semantically_realized
    (theory : Theory)
    (identityCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .identityHamiltonian)
    (generatorCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .canonicalGenerators)
    (consistencyCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .consistencyCompletion)
    (setup :
      context.framework.InitialValueSetup theory)
    (calculation :
      context.framework.InitialValueConclusionCalculation theory) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .initialValueConclusion := by
  have setupClaim :=
    context.atomClaim theory .initialSetup .initialValueSetup
      (by rfl) setup
  have calculationClaim :=
    context.atomClaim theory .initialCalculation
      .initialValueCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound (context.interpretAtom theory)
        initialRoute.steps := by
    change argument.StepsSound (context.interpretAtom theory)
      [.stateInitialSetup, .supplyInitialCalculation,
        .deriveInitialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact context.certifyPremiseFreeStep theory
        .stateInitialSetup .initialSetup (by decide) setupClaim
    · exact context.certifyPremiseFreeStep theory
        .supplyInitialCalculation .initialCalculation
          (by decide) calculationClaim
    · apply context.certifyPremiseAwareStep theory .deriveInitialResult
        [.initialSetup, .consistencyResult, .initialCalculation]
          .initialResult (by decide)
      intro premises
      have setupFromPremises :=
        context.atomOfPremise theory
          [.initialSetup, .consistencyResult, .initialCalculation]
          premises .initialSetup .initialValueSetup
            (by simp) (by rfl)
      have consistencyResultFromPremises :=
        context.atomOfPremise theory
          [.initialSetup, .consistencyResult, .initialCalculation]
          premises .consistencyResult .consistencyResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        context.atomOfPremise theory
          [.initialSetup, .consistencyResult, .initialCalculation]
          premises .initialCalculation .initialValueCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.completed_initial_data_and_hamiltonian_determine_the_canonical_solution
            setupFromPremises consistencyResultFromPremises.2.1
              calculationFromPremises
      exact
        context.atomClaim theory .initialResult .initialValueResult
          (by rfl) result
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        (context.interpretAtom theory)
          (routedArgument.routeDependencyIds initialRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        (context.interpretAtom theory)
          [.consistencyCompletion, .identityHamiltonian,
            .canonicalGenerators]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact consistencyCertificate
    · exact identityCertificate
    · exact generatorCertificate
  exact
    context.certifyDependentRoute theory .initialValueConclusion
      initialRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem quantization_scope_route_is_semantically_realized
    (theory : Theory)
    (assessment :
      context.framework.SingularRegionQuantizationAssessment theory) :
    routedArgument.RouteSemanticallyCertified
      (context.interpretAtom theory) .quantizationScope := by
  have assessmentClaim :=
    context.atomClaim theory .quantizationScope .quantizationDeferred
      (by rfl)
      (context.framework
        |>.singular_region_scope_defers_covariant_quantization
          assessment)
  have stepsSound :
      argument.StepsSound (context.interpretAtom theory)
        quantizationRoute.steps := by
    change argument.StepsSound (context.interpretAtom theory)
      [.stateQuantizationScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact context.certifyPremiseFreeStep theory
      .stateQuantizationScope .quantizationScope
        (by decide) assessmentClaim
  exact
    context.certifyIndependentRoute theory .quantizationScope
      quantizationRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (theory : Theory)
    (identityCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .identityHamiltonian)
    (generatorCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .canonicalGenerators)
    (consistencyCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .consistencyCompletion)
    (electromagneticCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .electromagneticApplication)
    (coordinateCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .coordinateApplication)
    (initialCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .initialValueConclusion)
    (quantizationCertificate :
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) .quantizationScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        (context.interpretAtom theory) routeId := by
  intro routeId
  cases routeId with
  | identityHamiltonian => exact identityCertificate
  | canonicalGenerators => exact generatorCertificate
  | consistencyCompletion => exact consistencyCertificate
  | electromagneticApplication => exact electromagneticCertificate
  | coordinateApplication => exact coordinateCertificate
  | initialValueConclusion => exact initialCertificate
  | quantizationScope => exact quantizationCertificate

end SemanticContext

end PhysicsLogic.Papers.AndersonBergmann1951
