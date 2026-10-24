import PhysicsLogic.Framework.ConstraintConsistencyCompletion
import PhysicsLogic.Framework.CanonicalGeneratorBracketClosure
import Mathlib.Tactic

/-!
# Formal Logic of Anderson and Bergmann's 1951 Constraint Analysis

This file parses the original paper's logic without rebuilding the
calculus of variations, singular Legendre theory, functional Poisson
brackets, or canonical field theory. Those calculations occur as named
proposition-valued hypotheses with their exact outputs. Lean checks the
deductions from invariant variational identities to primary constraints,
canonical generators, consistency completion, the electromagnetic and
coordinate-covariant applications, and the qualified initial-value
conclusion.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonBergmann1951

open PhysicsLogic.Framework

universe
  uTheory uPhasePoint uConstraint uDescriptor uGenerator

inductive AndersonBergmannConstraintTheory where
  | invariantCovariantHamiltonianTheory

inductive AndersonBergmannConstraintWorld where
  | selectedInvariantVariationalFieldSystem

/-- Anderson and Bergmann's paper-local Hamiltonian-bracket derivation. -/
inductive AndersonBergmannConstraintConsistencyDerivation where
  | invariantGeneratorBracketCompletion

/-- Typed identity of the invariant-generator function-group derivation. -/
inductive AndersonBergmannCanonicalGeneratorBracketDerivation where
  | invariantTransformationCommutatorCanonicalExpansionAndEquationFiveSix
deriving DecidableEq, Repr

/-- Typed source identity of the generator-first Hamiltonian-bracket handoff. -/
inductive AndersonBergmannConstraintGeneratorHandoffDerivation where
  | invariantGeneratorFunctionGroupHamiltonianBracketThenConstraintCompletion
deriving DecidableEq, Repr

structure CovariantConstraintFramework
    (Theory : Type uTheory)
    (PhasePoint : Type uPhasePoint)
    (Constraint : Type uConstraint)
    (Descriptor : Type uDescriptor)
    (Generator : Type uGenerator) where
  FieldPoint : Type
  FieldComponent : Type
  CanonicalFunction : Type
  fieldComponentFintype : Fintype FieldComponent
  fieldComponentDecidableEq : DecidableEq FieldComponent
  variationalFieldTheory : Theory → Prop
  quadraticFirstDerivativeLagrangian : Theory → Prop
  invariantDescriptorTransformationGroup : Theory → Prop
  lagrangianChangesOnlyByDivergence : Theory → Prop
  generalizedBianchiIdentitiesHold : Theory → Prop
  legendreMatrixSingular : Theory → Prop

  phasePointForTheory : Theory → PhasePoint → Prop
  lagrangianPhasePointForTheory : Theory → PhasePoint → Prop
  canonicalEvolution :
    Theory → PhasePoint → PhasePoint → Prop
  constraintSatisfiedAt :
    Theory → PhasePoint → Constraint → Prop
  primaryConstraint : Theory → Constraint → Prop
  completedConstraint : Theory → Constraint → Prop
  contradictoryConstraintGenerated : Theory → Prop

  canonicalHamiltonianConstructed : Theory → Prop
  primaryConstraintCount : Theory → Nat
  completedConstraintCount : Theory → Nat
  descriptorCount : Theory → Nat
  descriptorTimeDerivativeOrder : Theory → Nat

  invariantCanonicalGenerator :
    Theory → Generator → Prop
  generatorExtendsInvariantTransformation :
    Theory → Generator → Descriptor → Prop
  generatorAmbiguousByQuadraticPrimaryTerms :
    Theory → Generator → Prop
  generatorPoissonBracketResult :
    Theory → Generator → Generator → Generator → Prop
  generatorBracketsWithHamiltonianClose : Theory → Prop

  completedConstraintFamilyFinite : Theory → Prop
  completedConstraintsFormFunctionGroup : Theory → Prop
  countBoundedByDescriptorOrder : Theory → Prop

  gaugeInvariantElectromagneticTheory : Theory → Prop
  electromagneticConstraintAlgebraCalculated : Theory → Prop
  electromagneticMetricValueAt : Theory → Fin 4 → Fin 4 → ℝ
  electromagneticPotentialDerivativeValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → Fin 4 → ℝ
  electromagneticMomentumComponentValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → ℝ
  electromagneticSpatialMomentumDivergenceValueAt :
    Theory → PhasePoint → FieldPoint → ℝ
  electromagneticDescriptorValueAt : Descriptor → FieldPoint → ℝ
  electromagneticDescriptorTimeDerivativeValueAt :
    Descriptor → FieldPoint → ℝ
  electromagneticGeneratorDensityValueAt :
    Theory → Generator → Descriptor → PhasePoint → FieldPoint → ℝ
  electromagneticPrimarySecondaryBracketValueAt :
    Theory → PhasePoint → FieldPoint → ℝ
  electromagneticPrimaryHamiltonianBracketValueAt :
    Theory → PhasePoint → FieldPoint → ℝ
  electromagneticSecondaryHamiltonianBracketValueAt :
    Theory → PhasePoint → FieldPoint → ℝ
  electromagneticPrimaryConstraint : Theory → Constraint
  electromagneticSecondaryConstraint : Theory → Constraint
  electromagneticGenerator : Theory → Generator
  coordinateInvariantTheory : Theory → Prop
  coordinateGeneratorRequiresVelocityTerms : Theory → Prop
  coordinateConstraintAlgebraCalculated : Theory → Prop
  coordinateFieldValueAt :
    Theory → PhasePoint → FieldPoint → FieldComponent → ℝ
  coordinateMomentumValueAt :
    Theory → PhasePoint → FieldPoint → FieldComponent → ℝ
  coordinateLegendreTimeTimeValueAt :
    Theory → FieldPoint → FieldComponent → FieldComponent → ℝ
  coordinateTransformationTimeCoefficientValueAt :
    Theory → FieldPoint → FieldComponent → Fin 4 → FieldComponent → ℝ
  coordinateQuasiInverseValueAt :
    Theory → FieldPoint → FieldComponent → FieldComponent → ℝ
  coordinateLegendreMixedValueAt :
    Theory → FieldPoint →
      FieldComponent → FieldComponent → FieldComponent → ℝ
  coordinateNuValueAt :
    Theory → FieldPoint → FieldComponent → Fin 4 → ℝ
  coordinateFieldComponentDeltaValueAt :
    FieldComponent → FieldComponent → ℝ
  coordinateSecondaryConstraintValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → ℝ
  coordinatePrimaryHamiltonianBracketValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → ℝ
  coordinatePrimaryConstraint : Theory → Fin 4 → Constraint
  coordinateSecondaryConstraint : Theory → Fin 4 → Constraint
  coordinateGenerator : Theory → Generator
  coordinateDescriptorComponentValueAt :
    Descriptor → FieldPoint → Fin 4 → ℝ
  coordinateDescriptorTimeDerivativeComponentValueAt :
    Descriptor → FieldPoint → Fin 4 → ℝ
  coordinateGeneratorDensityValueAt :
    Theory → Generator → Descriptor → PhasePoint → FieldPoint → ℝ
  coordinateGeneratorBraceValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → ℝ
  coordinateGeneratorDescriptorCoefficientValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → ℝ
  coordinateVelocityFreeGeneratorCoefficientValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → ℝ
  coordinateVelocityContributionValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → ℝ
  coordinateVelocityPrimaryCoefficientValueAt :
    Theory → PhasePoint → FieldPoint → Fin 4 → Fin 4 → ℝ
  coordinateVelocityBracketValueAt :
    Theory → PhasePoint → FieldPoint → FieldComponent → CanonicalFunction → ℝ
  coordinateVelocityBracketTimeDerivativeValueAt :
    Theory → PhasePoint → FieldPoint → FieldComponent → CanonicalFunction → ℝ
  coordinatePrimaryPrimaryBracketValueAt :
    Theory → PhasePoint → FieldPoint → FieldPoint → Fin 4 → Fin 4 → ℝ
  coordinateSecondarySecondaryBracketValueAt :
    Theory → PhasePoint → FieldPoint → FieldPoint → Fin 4 → Fin 4 → ℝ
  coordinateSecondaryPrimaryBracketValueAt :
    Theory → PhasePoint → FieldPoint → FieldPoint → Fin 4 → Fin 4 → ℝ
  coordinateDeltaDistributionValueAt :
    FieldPoint → FieldPoint → ℝ
  coordinateDeltaSpatialDerivativeValueAt :
    FieldPoint → FieldPoint → Fin 3 → ℝ

  selectedInitialPoint : Theory → PhasePoint
  hamiltonianChosenForAllSpacetime : Theory → Prop
  canonicalSolutionUnique : Theory → Prop
  coordinateChangeAwayFromInitialSurfaceChangesHamiltonian :
    Theory → Prop
  singularRegionFormulationAvailable : Theory → Prop
  covariantQuantizationReady : Theory → Prop

  theoryUsesSharedConstraintConsistencyModel :
    AndersonBergmannConstraintTheory →
      ConstraintConsistencyCalculationModel
        Theory PhasePoint Unit Constraint → Prop
  sharedConstraintConsistencyModelRepresentsWorld :
    ConstraintConsistencyCalculationModel
        Theory PhasePoint Unit Constraint →
      AndersonBergmannConstraintWorld → Prop
  theoryAcceptsSharedConstraintConsistencyClaim :
    AndersonBergmannConstraintTheory →
      ConstraintConsistencyCalculationModel
        Theory PhasePoint Unit Constraint →
      ConstraintConsistencyClaim → Prop
  worldRealizesSharedConstraintConsistencyClaim :
    AndersonBergmannConstraintWorld →
      ConstraintConsistencyCalculationModel
        Theory PhasePoint Unit Constraint →
      ConstraintConsistencyClaim → Prop

namespace CovariantConstraintFramework

variable
  {Theory : Type uTheory}
  {PhasePoint : Type uPhasePoint}
  {Constraint : Type uConstraint}
  {Descriptor : Type uDescriptor}
  {Generator : Type uGenerator}
  (framework :
    CovariantConstraintFramework
      Theory PhasePoint Constraint Descriptor Generator)

/--
The generators of infinitesimal invariant canonical transformations form a
Lie function group: the Poisson bracket of two such generators is represented
by another generator in the same family.
-/
def invariantGeneratorsFormFunctionGroup
    (theory : Theory) : Prop :=
  ∀ left right,
    framework.invariantCanonicalGenerator theory left →
      framework.invariantCanonicalGenerator theory right →
        ∃ result,
          framework.generatorPoissonBracketResult
              theory left right result ∧
            framework.invariantCanonicalGenerator theory result

def ConstraintPreservedByCanonicalEvolution
    (theory : Theory) (constraint : Constraint) : Prop :=
  ∀ initial final,
    framework.phasePointForTheory theory initial →
      framework.phasePointForTheory theory final →
        framework.canonicalEvolution theory initial final →
          framework.constraintSatisfiedAt theory initial constraint →
            framework.constraintSatisfiedAt theory final constraint

def PrimaryConstraintsIncluded
    (theory : Theory) : Prop :=
  ∀ constraint,
    framework.primaryConstraint theory constraint →
      framework.completedConstraint theory constraint

def CompletedConstraintFamilyPreserved
    (theory : Theory) : Prop :=
  ∀ constraint,
    framework.completedConstraint theory constraint →
      framework.ConstraintPreservedByCanonicalEvolution
        theory constraint

def InvariantVariationalSetup
    (theory : Theory) : Prop :=
  framework.variationalFieldTheory theory ∧
    framework.quadraticFirstDerivativeLagrangian theory ∧
      framework.invariantDescriptorTransformationGroup theory ∧
        framework.lagrangianChangesOnlyByDivergence theory

def IdentityHamiltonianCalculation
    (theory : Theory) : Prop :=
  framework.InvariantVariationalSetup theory →
    framework.generalizedBianchiIdentitiesHold theory ∧
      framework.legendreMatrixSingular theory ∧
        (∃ constraint,
          framework.primaryConstraint theory constraint) ∧
          framework.canonicalHamiltonianConstructed theory

theorem invariant_variational_identities_yield_primary_constraints
    {theory : Theory}
    (setup : framework.InvariantVariationalSetup theory)
    (calculation :
      framework.IdentityHamiltonianCalculation theory) :
    framework.generalizedBianchiIdentitiesHold theory ∧
      framework.legendreMatrixSingular theory ∧
        (∃ constraint,
          framework.primaryConstraint theory constraint) ∧
          framework.canonicalHamiltonianConstructed theory :=
  calculation setup

def CanonicalGeneratorSetup
    (theory : Theory) : Prop :=
  framework.invariantDescriptorTransformationGroup theory ∧
    framework.canonicalHamiltonianConstructed theory ∧
      ∃ constraint, framework.primaryConstraint theory constraint

/--
Journal pp. 1021-1022: the canonical-generator section does not introduce a
fresh Hamiltonian or primary family.  It reuses the descriptor group from the
variational setup and the Hamiltonian/primary output of sections III-IV.
-/
theorem identity_output_supplies_canonical_generator_setup
    {theory : Theory}
    (variationalSetup : framework.InvariantVariationalSetup theory)
    (identityResult :
      framework.generalizedBianchiIdentitiesHold theory ∧
        framework.legendreMatrixSingular theory ∧
          (∃ constraint,
            framework.primaryConstraint theory constraint) ∧
            framework.canonicalHamiltonianConstructed theory) :
    framework.CanonicalGeneratorSetup theory :=
  ⟨variationalSetup.2.2.1, identityResult.2.2.2,
    identityResult.2.2.1⟩

def InvariantGeneratorCalculation
    (theory : Theory) : Prop :=
  framework.CanonicalGeneratorSetup theory →
    (∃ generator descriptor,
      framework.invariantCanonicalGenerator theory generator ∧
        framework.generatorExtendsInvariantTransformation
          theory generator descriptor ∧
          framework.generatorAmbiguousByQuadraticPrimaryTerms
            theory generator) ∧
      framework.invariantGeneratorsFormFunctionGroup theory ∧
        framework.generatorBracketsWithHamiltonianClose theory

/--
Journal p. 1022 through equation (5.6): the commutator of invariant
transformations, its canonical expansion modulo quadratic primary terms, and
the generator Poisson-bracket calculation yield the invariant-generator
function group. Hamiltonian-bracket closure on p. 1023 is excluded.
-/
def InvariantGeneratorFunctionGroupCalculation
    (theory : Theory) : Prop :=
  framework.CanonicalGeneratorSetup theory →
    (∃ generator descriptor,
      framework.invariantCanonicalGenerator theory generator ∧
        framework.generatorExtendsInvariantTransformation
          theory generator descriptor ∧
          framework.generatorAmbiguousByQuadraticPrimaryTerms
            theory generator) ∧
      framework.invariantGeneratorsFormFunctionGroup theory

/-- The broader section-5 calculation contains the p. 1022 function group. -/
theorem invariant_generator_calculation_supplies_function_group_calculation
    {theory : Theory}
    (calculation : framework.InvariantGeneratorCalculation theory) :
    framework.InvariantGeneratorFunctionGroupCalculation theory :=
  fun setup =>
    ⟨(calculation setup).1, (calculation setup).2.1⟩

/--
Raw source premises for Anderson-Bergmann 1951 journal p. 1022. The canonical
generator setup and commutator/canonical-expansion/(5.6) calculation remain
separate; no shared route, established closure, Hamiltonian closure,
constraint completion, or application result is stored.
-/
def AndersonBergmannCanonicalGeneratorBracketDerivationObtains
    (theory : Theory) :
    AndersonBergmannCanonicalGeneratorBracketDerivation → Prop
  | .invariantTransformationCommutatorCanonicalExpansionAndEquationFiveSix =>
      framework.CanonicalGeneratorSetup theory ∧
        framework.InvariantGeneratorFunctionGroupCalculation theory

theorem invariant_canonical_generators_form_a_function_group
    {theory : Theory}
    (setup : framework.CanonicalGeneratorSetup theory)
    (calculation :
      framework.InvariantGeneratorCalculation theory) :
    (∃ generator descriptor,
      framework.invariantCanonicalGenerator theory generator ∧
        framework.generatorExtendsInvariantTransformation
          theory generator descriptor ∧
          framework.generatorAmbiguousByQuadraticPrimaryTerms
            theory generator) ∧
      framework.invariantGeneratorsFormFunctionGroup theory ∧
        framework.generatorBracketsWithHamiltonianClose theory :=
  calculation setup

/--
Shared view of the generator function-group result.  Closure with the
Hamiltonian, descriptor-derivative structure, completion of constraints, and
the two field-theory applications remain paper-local.
-/
def toCanonicalGeneratorBracketClosureContext
    (theory : Theory) :
    CanonicalGeneratorBracketClosureContext Theory Generator where
  selectedSystem := theory
  selectedGeneratorFamily := framework.invariantCanonicalGenerator theory
  selectedBracketResult := framework.generatorPoissonBracketResult theory
  selectedCanonicalSystem := framework.CanonicalGeneratorSetup
  selectedAdmissibleGeneratorFamilyAt := fun theory family =>
    family = framework.invariantCanonicalGenerator theory
  selectedBracketResultAt := fun theory bracket =>
    bracket = framework.generatorPoissonBracketResult theory

def canonicalGeneratorBracketCalculationModel
    (theory : Theory) :
    CanonicalGeneratorBracketCalculationModel Theory Generator :=
  (framework.toCanonicalGeneratorBracketClosureContext theory).selectedModel

theorem canonical_generator_bracket_model_retains_paper_semantics
    (theory : Theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.SelectedCanonicalGeneratorBracketSemanticsAt
        (framework.canonicalGeneratorBracketCalculationModel theory) :=
  rfl

theorem invariant_generator_calculation_realizes_shared_bracket_closure
    {theory : Theory}
    (calculation : framework.InvariantGeneratorCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.BracketClosureCalculationAt
        (framework.canonicalGeneratorBracketCalculationModel theory) := by
  intro sharedSetup
  have outputs := calculation sharedSetup.2.1
  obtain ⟨generator, descriptor, invariant, extension, ambiguous⟩ :=
    outputs.1
  exact ⟨⟨generator, invariant⟩, outputs.2.1⟩

/-- The p. 1022 function-group calculation realizes only shared closure data. -/
theorem invariant_function_group_calculation_realizes_shared_bracket_closure
    {theory : Theory}
    (calculation :
      framework.InvariantGeneratorFunctionGroupCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.BracketClosureCalculationAt
        (framework.canonicalGeneratorBracketCalculationModel theory) := by
  intro sharedSetup
  obtain ⟨generator, descriptor, invariant, extension, ambiguous⟩ :=
    (calculation sharedSetup.2.1).1
  exact ⟨⟨generator, invariant⟩, (calculation sharedSetup.2.1).2⟩

theorem invariant_generator_inputs_make_shared_bracket_route_applicable
    {theory : Theory}
    (setup : framework.CanonicalGeneratorSetup theory)
    (calculation : framework.InvariantGeneratorCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.CanonicalGeneratorBracketRouteApplicableAt
        (framework.canonicalGeneratorBracketCalculationModel theory) := by
  have sharedSetup :
      framework.toCanonicalGeneratorBracketClosureContext theory
        |>.CanonicalGeneratorSetupAt
          (framework.canonicalGeneratorBracketCalculationModel theory) :=
    ⟨framework.canonical_generator_bracket_model_retains_paper_semantics
        theory,
      setup, rfl, rfl⟩
  exact
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.setup_and_calculation_make_bracket_route_applicable
        sharedSetup
        (framework
          |>.invariant_generator_calculation_realizes_shared_bracket_closure
            calculation)

/--
The p. 1022 invariant-transformation commutator and equation-(5.6)
calculation execute directly into the common applicable bracket route without
the later Hamiltonian-bracket output.
-/
theorem
    invariant_transformation_commutator_inputs_make_shared_bracket_route_applicable
    {theory : Theory}
    (setup : framework.CanonicalGeneratorSetup theory)
    (calculation :
      framework.InvariantGeneratorFunctionGroupCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.CanonicalGeneratorBracketRouteApplicableAt
        (framework.canonicalGeneratorBracketCalculationModel theory) := by
  have sharedSetup :
      framework.toCanonicalGeneratorBracketClosureContext theory
        |>.CanonicalGeneratorSetupAt
          (framework.canonicalGeneratorBracketCalculationModel theory) :=
    ⟨framework.canonical_generator_bracket_model_retains_paper_semantics
        theory,
      setup, rfl, rfl⟩
  exact
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.setup_and_calculation_make_bracket_route_applicable
        sharedSetup
        (framework
          |>.invariant_function_group_calculation_realizes_shared_bracket_closure
            calculation)

theorem invariant_generators_realize_shared_bracket_closure
    {theory : Theory}
    (setup : framework.CanonicalGeneratorSetup theory)
    (calculation : framework.InvariantGeneratorCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.EstablishedCanonicalGeneratorBracketClosureAt
        (framework.canonicalGeneratorBracketCalculationModel theory) :=
  framework.toCanonicalGeneratorBracketClosureContext theory
    |>.applicable_route_establishes_canonical_generator_bracket_closure
      (framework
        |>.invariant_generator_inputs_make_shared_bracket_route_applicable
          setup calculation)

/--
On journal p. 1022 after equation (5.6), Anderson and Bergmann conclude that
Poisson brackets of invariant canonical generators are again generators of
infinitesimal invariant canonical transformations. This direct projection
exposes that inhabited pairwise function-group closure at the exact retained
model. It does not import the separate Hamiltonian-bracket calculation that
continues through equation (5.13) on p. 1023.
-/
theorem
    invariant_generators_exhibit_nonvacuous_shared_bracket_closure
    {theory : Theory}
    (setup : framework.CanonicalGeneratorSetup theory)
    (calculation : framework.InvariantGeneratorCalculation theory) :
    framework.canonicalGeneratorBracketCalculationModel theory
      |>.NonvacuousCanonicalGeneratorBracketClosureAt :=
  framework.toCanonicalGeneratorBracketClosureContext theory
    |>.established_bracket_closure_exhibits_nonvacuous_canonical_generator_bracket_closure
      (framework.invariant_generators_realize_shared_bracket_closure
        setup calculation)

/--
The selected invariant-generator setup and post-(5.6) bracket calculation
realize the shared structural explanation of nonempty pairwise closure. The
separate Hamiltonian-bracket calculation and integrability remain local.
-/
theorem invariant_generators_realize_structural_bracket_closure_explanation
    {theory : Theory}
    (setup : framework.CanonicalGeneratorSetup theory)
    (calculation : framework.InvariantGeneratorCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
        (framework.canonicalGeneratorBracketCalculationModel theory) :=
  framework.toCanonicalGeneratorBracketClosureContext theory
    |>.applicable_route_realizes_structural_canonical_generator_bracket_closure
      (framework.invariant_generator_inputs_make_shared_bracket_route_applicable
        setup calculation)

/--
The exact p. 1022 commutator/canonical-expansion derivation realizes a
source-sensitive explanation of invariant-generator bracket closure. This
construction consumes neither Hamiltonian closure nor an established shared
endpoint.
-/
theorem
    invariant_transformation_commutator_inputs_realize_source_structural_bracket_closure_explanation
    {theory : Theory}
    (setup : framework.CanonicalGeneratorSetup theory)
    (calculation :
      framework.InvariantGeneratorFunctionGroupCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
        (framework.canonicalGeneratorBracketCalculationModel theory)
        .invariantTransformationCommutatorCanonicalExpansionAndEquationFiveSix
        (framework.AndersonBergmannCanonicalGeneratorBracketDerivationObtains
          theory) := by
  have sourceRealized :
      framework.AndersonBergmannCanonicalGeneratorBracketDerivationObtains
        theory
        .invariantTransformationCommutatorCanonicalExpansionAndEquationFiveSix :=
    ⟨setup, calculation⟩
  exact
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.source_derivation_and_applicable_route_realize_source_structural_canonical_generator_bracket_closure
        .invariantTransformationCommutatorCanonicalExpansionAndEquationFiveSix
        (framework.AndersonBergmannCanonicalGeneratorBracketDerivationObtains
          theory)
        sourceRealized
        (framework
          |>.invariant_transformation_commutator_inputs_make_shared_bracket_route_applicable
            setup calculation)

/--
The invariant variational setup supplies the interpretation of the selected
canonical-generator calculation as part of the covariant Hamiltonian theory.
-/
def toCanonicalGeneratorBracketInterpretation
    (theory : Theory) :
    CanonicalGeneratorBracketInterpretation
      AndersonBergmannConstraintTheory AndersonBergmannConstraintWorld
        Theory Generator where
  theoryUsesBracketModel := fun selectedTheory model =>
    selectedTheory = .invariantCovariantHamiltonianTheory ∧
      (framework.toCanonicalGeneratorBracketClosureContext theory
        |>.CanonicalGeneratorSetupAt model)
  bracketModelRepresentsWorld := fun model world =>
    world = .selectedInvariantVariationalFieldSystem ∧
      framework.variationalFieldTheory model.system ∧
        (framework.toCanonicalGeneratorBracketClosureContext theory
          |>.CanonicalGeneratorSetupAt model)
  theoryClaim := fun _ model claim =>
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.BracketClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.BracketClaimHoldsAt model claim

theorem invariant_generator_model_inputs_establish_theory_model_grounding
    {theory : Theory}
    (variationalSetup : framework.InvariantVariationalSetup theory)
    (generatorSetup : framework.CanonicalGeneratorSetup theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.TheoryModelGroundingAt
        (framework.toCanonicalGeneratorBracketInterpretation theory)
        .invariantCovariantHamiltonianTheory
        .selectedInvariantVariationalFieldSystem
        (framework.canonicalGeneratorBracketCalculationModel theory) := by
  apply
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.theory_model_inputs_establish_grounding
        (framework.toCanonicalGeneratorBracketInterpretation theory)
  · exact
      ⟨framework.canonical_generator_bracket_model_retains_paper_semantics
          theory,
        generatorSetup, rfl, rfl⟩
  · exact
      ⟨rfl,
        framework.canonical_generator_bracket_model_retains_paper_semantics
          theory,
        generatorSetup, rfl, rfl⟩
  · exact
      ⟨rfl, variationalSetup.1,
        framework.canonical_generator_bracket_model_retains_paper_semantics
          theory,
        generatorSetup, rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem invariant_generator_route_establishes_grounded_shared_closure
    {theory : Theory}
    (variationalSetup : framework.InvariantVariationalSetup theory)
    (identityCalculation : framework.IdentityHamiltonianCalculation theory)
    (generatorCalculation :
      framework.InvariantGeneratorCalculation theory) :
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
        (framework.toCanonicalGeneratorBracketInterpretation theory)
        .invariantCovariantHamiltonianTheory
        .selectedInvariantVariationalFieldSystem
        (framework.canonicalGeneratorBracketCalculationModel theory) := by
  have identity := identityCalculation variationalSetup
  have generatorSetup : framework.CanonicalGeneratorSetup theory :=
    ⟨variationalSetup.2.2.1, identity.2.2.2, identity.2.2.1⟩
  exact
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.established_bracket_closure_and_grounding_establish_grounded_closure
        (framework.invariant_generators_realize_shared_bracket_closure
          generatorSetup generatorCalculation)
        (framework
          |>.invariant_generator_model_inputs_establish_theory_model_grounding
            variationalSetup generatorSetup)

theorem grounded_invariant_generator_closure_transfers_every_shared_claim
    {theory : Theory}
    (grounded :
      framework.toCanonicalGeneratorBracketClosureContext theory
        |>.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
          (framework.toCanonicalGeneratorBracketInterpretation theory)
          .invariantCovariantHamiltonianTheory
          .selectedInvariantVariationalFieldSystem
          (framework.canonicalGeneratorBracketCalculationModel theory)) :
    ∀ claim,
      (framework.toCanonicalGeneratorBracketClosureContext theory
        |>.toTheoryModelContext
          (framework.toCanonicalGeneratorBracketInterpretation theory)
        |>.theoryEntails
          (CanonicalGeneratorBracketClosureContext.bracketTheoryAt
            AndersonBergmannConstraintTheory.invariantCovariantHamiltonianTheory
            (framework.canonicalGeneratorBracketCalculationModel theory))
          claim ()) ∧
        (framework.toCanonicalGeneratorBracketClosureContext theory
          |>.toTheoryModelContext
            (framework.toCanonicalGeneratorBracketInterpretation theory)
          |>.trueIn
            (CanonicalGeneratorBracketClosureContext.bracketWorldAt
              AndersonBergmannConstraintWorld.selectedInvariantVariationalFieldSystem
              (framework.canonicalGeneratorBracketCalculationModel theory))
            claim ()) :=
  framework.toCanonicalGeneratorBracketClosureContext theory
    |>.grounded_bracket_closure_transfers_all_claims grounded

def NoncontradictoryPreservationBranch
    (theory : Theory) : Prop :=
  ¬framework.contradictoryConstraintGenerated theory

def ConsistencyCompletionSetup
    (theory : Theory) : Prop :=
  framework.canonicalHamiltonianConstructed theory ∧
    (∃ constraint, framework.primaryConstraint theory constraint) ∧
      framework.invariantGeneratorsFormFunctionGroup theory ∧
        framework.generatorBracketsWithHamiltonianClose theory ∧
          framework.NoncontradictoryPreservationBranch theory

/--
Journal p. 1023 after equation (5.13): the preservation iteration starts only
after the already constructed Hamiltonian, an actual primary family, both
generator closure facts, and the selected noncontradictory branch have been
put together.  This bridge exposes that assembly instead of treating the
completion setup as a fresh source assumption.
-/
theorem identity_and_generator_outputs_supply_consistency_completion_setup
    {theory : Theory}
    (identityResult :
      framework.generalizedBianchiIdentitiesHold theory ∧
        framework.legendreMatrixSingular theory ∧
          (∃ constraint,
            framework.primaryConstraint theory constraint) ∧
            framework.canonicalHamiltonianConstructed theory)
    (generatorResult :
      (∃ generator descriptor,
        framework.invariantCanonicalGenerator theory generator ∧
          framework.generatorExtendsInvariantTransformation
            theory generator descriptor ∧
            framework.generatorAmbiguousByQuadraticPrimaryTerms
              theory generator) ∧
        framework.invariantGeneratorsFormFunctionGroup theory ∧
          framework.generatorBracketsWithHamiltonianClose theory)
    (noncontradiction :
      framework.NoncontradictoryPreservationBranch theory) :
    framework.ConsistencyCompletionSetup theory :=
  ⟨identityResult.2.2.2, identityResult.2.2.1,
    generatorResult.2.1, generatorResult.2.2,
    noncontradiction⟩

def ConsistencyCompletionCalculation
    (theory : Theory) : Prop :=
  framework.ConsistencyCompletionSetup theory →
    framework.PrimaryConstraintsIncluded theory ∧
      framework.CompletedConstraintFamilyPreserved theory ∧
        framework.completedConstraintFamilyFinite theory ∧
          framework.completedConstraintsFormFunctionGroup theory ∧
            framework.countBoundedByDescriptorOrder theory

theorem preservation_completion_is_finite_and_closes
    {theory : Theory}
    (setup : framework.ConsistencyCompletionSetup theory)
    (calculation :
      framework.ConsistencyCompletionCalculation theory) :
    framework.PrimaryConstraintsIncluded theory ∧
      framework.CompletedConstraintFamilyPreserved theory ∧
        framework.completedConstraintFamilyFinite theory ∧
          framework.completedConstraintsFormFunctionGroup theory ∧
            framework.countBoundedByDescriptorOrder theory :=
  calculation setup

def sharedConstraintDynamics
    (theory : Theory) :
    PhysicsLogic.Paradigm.Dynamics.Dynamics PhasePoint Unit where
  evolves := fun _ initial final =>
    framework.canonicalEvolution theory initial final

def toConstraintConsistencyCompletionContext
    (theory : Theory) (primaryConstraint : Constraint) :
    ConstraintConsistencyCompletionContext
      Theory PhasePoint Unit Constraint where
  selectedSystem := theory
  selectedHamiltonianDynamics := framework.sharedConstraintDynamics theory
  selectedPrimaryConstraint := primaryConstraint
  selectedPrimaryConstraintFamily := framework.primaryConstraint theory
  selectedCompletedConstraintFamily := framework.completedConstraint theory
  selectedHamiltonianDynamicsAt := fun theory dynamics =>
    dynamics = framework.sharedConstraintDynamics theory ∧
      framework.canonicalHamiltonianConstructed theory
  selectedPrimaryConstraintFamilyAt := fun theory family =>
    family = framework.primaryConstraint theory
  selectedCompletedConstraintFamilyAt := fun theory family =>
    family = framework.completedConstraint theory
  stateForSystem := framework.phasePointForTheory
  constraintSatisfiedAt := framework.constraintSatisfiedAt
  contradictoryConsistencyConditionAt := fun theory _ _ =>
    framework.contradictoryConstraintGenerated theory

def sharedConstraintConsistencyModel
    (theory : Theory) (primaryConstraint : Constraint) :
    ConstraintConsistencyCalculationModel
      Theory PhasePoint Unit Constraint :=
  (framework.toConstraintConsistencyCompletionContext theory primaryConstraint
    |>.calculationModel)

theorem constraint_consistency_model_retains_paper_semantics
    (theory : Theory) (primaryConstraint : Constraint) :
    (framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.SelectedConstraintConsistencySemanticsAt
        (framework.sharedConstraintConsistencyModel theory primaryConstraint)) :=
  rfl

/--
The canonical Hamiltonian, an indexed primary constraint, and exclusion of a
contradictory generated condition realize the pre-completion shared setup. No
constraint inclusion or preservation output is assumed.
-/
theorem covariant_inputs_realize_shared_selected_consistency_setup
    {theory : Theory} (primaryConstraint : Constraint)
    (hamiltonian :
      framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.SelectedConstraintConsistencySetupAt
        (framework.sharedConstraintConsistencyModel theory primaryConstraint) :=
  ⟨⟨rfl,
      ⟨⟨⟨rfl, hamiltonian⟩, rfl, rfl⟩, primary⟩⟩,
    noContradiction⟩

/--
Anderson and Bergmann's interpretation distinguishes the shared completion
calculation, the invariant covariant Hamiltonian theory using it, and the
selected variational field system represented by the canonical construction.

Primary-source anchors: sections II-III for variational identities, singular
Legendre structure, and canonical generators; section IV for iterative
constraint preservation and closure.
-/
def toConstraintConsistencyInterpretation :
    ConstraintConsistencyInterpretation
      AndersonBergmannConstraintTheory AndersonBergmannConstraintWorld
        Theory PhasePoint Unit Constraint where
  theoryUsesConstraintModel := fun selectedTheory model =>
    framework.theoryUsesSharedConstraintConsistencyModel selectedTheory model
  constraintModelRepresentsWorld := fun model world =>
    framework.sharedConstraintConsistencyModelRepresentsWorld model world
  theoryClaim := framework.theoryAcceptsSharedConstraintConsistencyClaim
  physicalClaim := framework.worldRealizesSharedConstraintConsistencyClaim

theorem consistency_calculation_realizes_shared_completion
    {theory : Theory} (primaryConstraint : Constraint)
    (generatorGroup :
      framework.invariantGeneratorsFormFunctionGroup theory)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (calculation :
      framework.ConsistencyCompletionCalculation theory) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.ConsistencyCompletionCalculationAt
        (framework.sharedConstraintConsistencyModel theory primaryConstraint) := by
  intro setup noContradiction
  have localSetup : framework.ConsistencyCompletionSetup theory :=
    ⟨setup.1.1.2, ⟨primaryConstraint, setup.2⟩,
      generatorGroup, hamiltonianClosure,
      noContradiction⟩
  have outputs := calculation localSetup
  refine ⟨outputs.1, ?_⟩
  intro constraint completed time initial final initialState finalState
      evolution initialSatisfaction
  exact
    outputs.2.1 constraint completed initial final
      initialState finalState evolution initialSatisfaction

theorem covariant_inputs_make_shared_consistency_route_applicable
    {theory : Theory} (primaryConstraint : Constraint)
    (hamiltonian :
      framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (generatorGroup :
      framework.invariantGeneratorsFormFunctionGroup theory)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (calculation :
      framework.ConsistencyCompletionCalculation theory) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.ConstraintConsistencyRouteApplicableAt
        (framework.sharedConstraintConsistencyModel theory primaryConstraint) := by
  let shared :=
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
  have selectedSetup :=
    framework.covariant_inputs_realize_shared_selected_consistency_setup
      primaryConstraint hamiltonian primary noContradiction
  have sharedCalculation :=
    framework.consistency_calculation_realizes_shared_completion
      primaryConstraint generatorGroup hamiltonianClosure calculation
  exact
    shared.setup_and_calculation_make_consistency_route_applicable
      selectedSetup.1 selectedSetup.2 sharedCalculation

/--
Anderson and Bergmann's typed source derivation retains the canonical
Hamiltonian, an actual primary constraint, the noncontradictory branch, and
the invariant-generator/Hamiltonian-bracket completion calculation.
-/
def andersonBergmannConstraintConsistencyDerivationObtains
    (theory : Theory) (primaryConstraint : Constraint) :
    AndersonBergmannConstraintConsistencyDerivation -> Prop
  | .invariantGeneratorBracketCompletion =>
      framework.canonicalHamiltonianConstructed theory /\
        framework.primaryConstraint theory primaryConstraint /\
          ¬framework.contradictoryConstraintGenerated theory /\
            framework.invariantGeneratorsFormFunctionGroup theory /\
              framework.generatorBracketsWithHamiltonianClose theory /\
                framework.ConsistencyCompletionCalculation theory

/--
Original p. 1020 equation (4.8) and p. 1023 following equation (5.13): the
canonical primary constraints and iterative Hamiltonian-bracket calculation
realize the ordinary structural explanation of why the completed family
contains every primary constraint and remains preserved. Function-group
closure and finite bounds remain paper-local consequences.
-/
theorem
    covariant_source_inputs_realize_structural_constraint_consistency_completion
    {theory : Theory} (primaryConstraint : Constraint)
    (hamiltonian : framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (generatorGroup :
      framework.invariantGeneratorsFormFunctionGroup theory)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (calculation :
      framework.ConsistencyCompletionCalculation theory) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.DirectStructuralConstraintConsistencyCompletionExplanationAt
        (framework.sharedConstraintConsistencyModel theory primaryConstraint) := by
  exact
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.applicable_route_realizes_structural_constraint_consistency_completion
        (framework.sharedConstraintConsistencyModel theory primaryConstraint)
        (framework.covariant_inputs_make_shared_consistency_route_applicable
          primaryConstraint hamiltonian primary noContradiction generatorGroup
            hamiltonianClosure calculation)

/--
Anderson-Bergmann's typed invariant-generator completion refines the ordinary
explanation without identifying it with Dirac's weak-constraint route.
-/
theorem
    covariant_source_inputs_realize_source_structural_constraint_consistency_completion
    {theory : Theory} (primaryConstraint : Constraint)
    (hamiltonian : framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (generatorGroup :
      framework.invariantGeneratorsFormFunctionGroup theory)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (calculation :
      framework.ConsistencyCompletionCalculation theory) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
        (framework.sharedConstraintConsistencyModel theory primaryConstraint)
        .invariantGeneratorBracketCompletion
        (framework.andersonBergmannConstraintConsistencyDerivationObtains
          theory primaryConstraint) := by
  exact
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.source_derivation_and_applicable_route_realize_source_structural_constraint_consistency_completion
        (framework.sharedConstraintConsistencyModel theory primaryConstraint)
        .invariantGeneratorBracketCompletion
        (framework.andersonBergmannConstraintConsistencyDerivationObtains
          theory primaryConstraint)
        ⟨hamiltonian, primary, noContradiction, generatorGroup,
          hamiltonianClosure, calculation⟩
        (framework.covariant_inputs_make_shared_consistency_route_applicable
          primaryConstraint hamiltonian primary noContradiction generatorGroup
            hamiltonianClosure calculation)

theorem completed_covariant_constraints_realize_shared_consistency
    {theory : Theory} (primaryConstraint : Constraint)
    (hamiltonian :
      framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (generatorGroup :
      framework.invariantGeneratorsFormFunctionGroup theory)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (calculation :
      framework.ConsistencyCompletionCalculation theory) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.EstablishedConstraintConsistencyAt
        (framework.sharedConstraintConsistencyModel theory primaryConstraint) :=
  framework.toConstraintConsistencyCompletionContext theory primaryConstraint
    |>.applicable_route_establishes_constraint_consistency
      (framework.covariant_inputs_make_shared_consistency_route_applicable
        primaryConstraint hamiltonian primary noContradiction generatorGroup
          hamiltonianClosure calculation)

/--
Original p. 1020 equation (4.8) and p. 1023 after equation (5.13) reach the
direct shared stopping point: the selected canonical evolution and primary
family produce a noncontradictory completed family that includes and preserves
every primary constraint. Generator interpretation remains paper-local.
-/
theorem completed_covariant_constraints_exhibit_nonvacuous_shared_consistency
    {theory : Theory} (primaryConstraint : Constraint)
    (hamiltonian :
      framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (generatorGroup :
      framework.invariantGeneratorsFormFunctionGroup theory)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (calculation :
      framework.ConsistencyCompletionCalculation theory) :
    framework.sharedConstraintConsistencyModel theory primaryConstraint
      |>.NonvacuousConstraintConsistencyCompletionAt :=
  framework.toConstraintConsistencyCompletionContext theory primaryConstraint
    |>.established_consistency_exhibits_nonvacuous_constraint_consistency_completion
      (framework.completed_covariant_constraints_realize_shared_consistency
        primaryConstraint hamiltonian primary noContradiction generatorGroup
          hamiltonianClosure calculation)

/--
Journal p. 1022 first derives the invariant canonical-generator function
group through equation (5.6). The separate Hamiltonian-bracket calculation
through equation (5.13) on p. 1023 then feeds the actual constraint
preservation iteration. The selected generator retains its descriptor
extension and ambiguity by quadratic primary terms.
-/
def invariantGeneratorConstraintCompletionHandoff
    (theory : Theory)
    (primaryConstraint : Constraint)
    (selectedGenerator : Generator)
    (selectedDescriptor : Descriptor) :
    CompletedConstraintGeneratorHandoff
      Theory PhasePoint Unit Constraint Generator where
  consistencyModel :=
    framework.sharedConstraintConsistencyModel theory primaryConstraint
  generatorModel := framework.canonicalGeneratorBracketCalculationModel theory
  selectedGenerator := selectedGenerator
  completedConstraintSupportsGeneratorAt := fun constraint generator =>
    framework.completedConstraint theory constraint /\
      framework.generatorExtendsInvariantTransformation
          theory generator selectedDescriptor /\
        framework.generatorAmbiguousByQuadraticPrimaryTerms
          theory generator
  derivationOrder := .invariantGeneratorClosureThenCompletion
  paperLocalConsistencyDerivationAt := fun candidate =>
    candidate = theory /\
      framework.ConsistencyCompletionCalculation theory /\
        ¬framework.contradictoryConstraintGenerated theory
  paperLocalGeneratorClosureDerivationAt := fun generator =>
    generator = selectedGenerator /\
      framework.CanonicalGeneratorSetup theory /\
        framework.InvariantGeneratorFunctionGroupCalculation theory /\
          framework.invariantCanonicalGenerator theory selectedGenerator /\
            framework.generatorExtendsInvariantTransformation
                theory selectedGenerator selectedDescriptor /\
              framework.generatorAmbiguousByQuadraticPrimaryTerms
                theory selectedGenerator
  paperLocalHamiltonianBracketDerivationAt := fun candidate generator =>
    candidate = theory /\ generator = selectedGenerator /\
      framework.generatorBracketsWithHamiltonianClose theory

/--
The generator-first handoff retains the function-group derivation, the
selected descriptor extension and quadratic-primary ambiguity, the separate
Hamiltonian bracket, and only then the consistency-completion calculation.
-/
def andersonBergmannConstraintGeneratorHandoffDerivationObtains
    (theory : Theory)
    (primaryConstraint : Constraint)
    (selectedGenerator : Generator)
    (selectedDescriptor : Descriptor) :
    AndersonBergmannConstraintGeneratorHandoffDerivation -> Prop
  | .invariantGeneratorFunctionGroupHamiltonianBracketThenConstraintCompletion =>
      framework.canonicalHamiltonianConstructed theory /\
        framework.primaryConstraint theory primaryConstraint /\
          ¬framework.contradictoryConstraintGenerated theory /\
            framework.CanonicalGeneratorSetup theory /\
              framework.InvariantGeneratorFunctionGroupCalculation theory /\
                framework.invariantCanonicalGenerator
                    theory selectedGenerator /\
                  framework.generatorExtendsInvariantTransformation
                      theory selectedGenerator selectedDescriptor /\
                    framework.generatorAmbiguousByQuadraticPrimaryTerms
                        theory selectedGenerator /\
                      framework.generatorBracketsWithHamiltonianClose
                          theory /\
                        framework.ConsistencyCompletionCalculation theory

/--
The original commutator/function-group derivation, independent Hamiltonian
bracket compatibility, and subsequent preservation iteration realize the
covariant paper's generator-first composition without reversing its logic.
-/
theorem invariant_generators_and_hamiltonian_brackets_realize_composed_completion
    {theory : Theory}
    (primaryConstraint : Constraint)
    (selectedGenerator : Generator)
    (selectedDescriptor : Descriptor)
    (hamiltonian : framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (generatorSetup : framework.CanonicalGeneratorSetup theory)
    (generatorCalculation :
      framework.InvariantGeneratorFunctionGroupCalculation theory)
    (selectedInvariant :
      framework.invariantCanonicalGenerator theory selectedGenerator)
    (selectedExtension :
      framework.generatorExtendsInvariantTransformation
        theory selectedGenerator selectedDescriptor)
    (selectedAmbiguity :
      framework.generatorAmbiguousByQuadraticPrimaryTerms
        theory selectedGenerator)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (completionCalculation :
      framework.ConsistencyCompletionCalculation theory) :
    (framework.invariantGeneratorConstraintCompletionHandoff
      theory primaryConstraint selectedGenerator selectedDescriptor)
        |>.NonvacuousCompletedConstraintGeneratorClosureAt := by
  have generatorGroup := (generatorCalculation generatorSetup).2
  have completion :=
    framework.completed_covariant_constraints_exhibit_nonvacuous_shared_consistency
      primaryConstraint hamiltonian primary noContradiction generatorGroup
        hamiltonianClosure completionCalculation
  have generatorRoute :=
    framework.invariant_transformation_commutator_inputs_make_shared_bracket_route_applicable
      generatorSetup generatorCalculation
  have generatorClosure :=
    framework.toCanonicalGeneratorBracketClosureContext theory
      |>.established_bracket_closure_exhibits_nonvacuous_canonical_generator_bracket_closure
        (framework.toCanonicalGeneratorBracketClosureContext theory
          |>.applicable_route_establishes_canonical_generator_bracket_closure
            generatorRoute)
  have completedPrimary :
      framework.completedConstraint theory primaryConstraint :=
    completion.2.2.2.2.2.1 primaryConstraint primary
  refine
    CompletedConstraintGeneratorHandoff.completion_handoff_and_generator_closure_realize_composition
      (framework.invariantGeneratorConstraintCompletionHandoff
        theory primaryConstraint selectedGenerator selectedDescriptor)
      completion ?_ generatorClosure
  exact ⟨⟨rfl, completedPrimary, selectedInvariant, completedPrimary,
      selectedExtension, selectedAmbiguity⟩,
        ⟨rfl, generatorSetup, generatorCalculation, selectedInvariant,
          selectedExtension, selectedAmbiguity⟩,
            ⟨rfl, rfl, hamiltonianClosure⟩,
              rfl, completionCalculation, noContradiction⟩

/--
The covariant paper's independent function-group, consistency, and
descriptor-sensitive generator-first handoff derivations remain distinct;
Hamiltonian-bracket compatibility is an explicit sourced input.
-/
theorem
    invariant_generators_and_hamiltonian_brackets_realize_source_sensitive_composed_completion
    {theory : Theory}
    (primaryConstraint : Constraint)
    (selectedGenerator : Generator)
    (selectedDescriptor : Descriptor)
    (hamiltonian : framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (generatorSetup : framework.CanonicalGeneratorSetup theory)
    (generatorCalculation :
      framework.InvariantGeneratorFunctionGroupCalculation theory)
    (selectedInvariant :
      framework.invariantCanonicalGenerator theory selectedGenerator)
    (selectedExtension :
      framework.generatorExtendsInvariantTransformation
        theory selectedGenerator selectedDescriptor)
    (selectedAmbiguity :
      framework.generatorAmbiguousByQuadraticPrimaryTerms
        theory selectedGenerator)
    (hamiltonianClosure :
      framework.generatorBracketsWithHamiltonianClose theory)
    (completionCalculation :
      framework.ConsistencyCompletionCalculation theory) :
    (framework.invariantGeneratorConstraintCompletionHandoff
      theory primaryConstraint selectedGenerator selectedDescriptor)
        |>.SourceSensitiveCompletedConstraintGeneratorClosureAt
          (framework.toConstraintConsistencyCompletionContext
            theory primaryConstraint)
          (framework.toCanonicalGeneratorBracketClosureContext theory)
          .invariantGeneratorBracketCompletion
          (framework.andersonBergmannConstraintConsistencyDerivationObtains
            theory primaryConstraint)
          .invariantTransformationCommutatorCanonicalExpansionAndEquationFiveSix
          (framework.AndersonBergmannCanonicalGeneratorBracketDerivationObtains
            theory)
          .invariantGeneratorFunctionGroupHamiltonianBracketThenConstraintCompletion
          (framework.andersonBergmannConstraintGeneratorHandoffDerivationObtains
            theory primaryConstraint selectedGenerator selectedDescriptor) := by
  have generatorGroup := (generatorCalculation generatorSetup).2
  have composed :=
    framework
      |>.invariant_generators_and_hamiltonian_brackets_realize_composed_completion
        primaryConstraint selectedGenerator selectedDescriptor hamiltonian
          primary noContradiction generatorSetup generatorCalculation
            selectedInvariant selectedExtension selectedAmbiguity
              hamiltonianClosure completionCalculation
  exact
    (framework.invariantGeneratorConstraintCompletionHandoff
      theory primaryConstraint selectedGenerator selectedDescriptor)
        |>.source_explanations_and_handoff_derivation_realize_source_sensitive_constraint_generator_composition
          (framework.toConstraintConsistencyCompletionContext
            theory primaryConstraint)
          (framework.toCanonicalGeneratorBracketClosureContext theory)
          AndersonBergmannConstraintConsistencyDerivation.invariantGeneratorBracketCompletion
          (framework.andersonBergmannConstraintConsistencyDerivationObtains
            theory primaryConstraint)
          AndersonBergmannCanonicalGeneratorBracketDerivation.invariantTransformationCommutatorCanonicalExpansionAndEquationFiveSix
          (framework.AndersonBergmannCanonicalGeneratorBracketDerivationObtains
            theory)
          AndersonBergmannConstraintGeneratorHandoffDerivation.invariantGeneratorFunctionGroupHamiltonianBracketThenConstraintCompletion
          (framework.andersonBergmannConstraintGeneratorHandoffDerivationObtains
            theory primaryConstraint selectedGenerator selectedDescriptor)
          composed
          (framework.constraint_consistency_model_retains_paper_semantics
            theory primaryConstraint)
          (framework.canonical_generator_bracket_model_retains_paper_semantics
            theory)
          (framework
            |>.covariant_source_inputs_realize_source_structural_constraint_consistency_completion
              primaryConstraint hamiltonian primary noContradiction
                generatorGroup hamiltonianClosure completionCalculation)
          (framework
            |>.invariant_transformation_commutator_inputs_realize_source_structural_bracket_closure_explanation
              generatorSetup generatorCalculation)
          ⟨hamiltonian, primary, noContradiction, generatorSetup,
            generatorCalculation, selectedInvariant, selectedExtension,
              selectedAmbiguity, hamiltonianClosure, completionCalculation⟩

/--
The selected indexed primary constraint `g_i` is retained in the completed
family and preserved by the canonical Hamiltonian evolution.

Primary-source anchors: equation (4.8) on p. 1020 and the completion argument
on p. 1023 following equation (5.13).
-/
theorem selected_covariant_primary_constraint_is_completed_and_preserved
    {theory : Theory} (primaryConstraint : Constraint)
    (established :
      framework.toConstraintConsistencyCompletionContext
          theory primaryConstraint
        |>.EstablishedConstraintConsistencyAt
          (framework.sharedConstraintConsistencyModel
            theory primaryConstraint)) :
    framework.primaryConstraint theory primaryConstraint /\
      framework.completedConstraint theory primaryConstraint /\
        framework.ConstraintPreservedByCanonicalEvolution
          theory primaryConstraint := by
  have retained :=
    framework.toConstraintConsistencyCompletionContext
        theory primaryConstraint
      |>.established_consistency_completes_and_preserves_selected_primary_constraint
        established
  rcases retained with ⟨primary, completed, preserved⟩
  refine ⟨primary, completed, ?_⟩
  intro initial final initialState finalState evolution initialSatisfaction
  exact preserved () initial final initialState finalState evolution
    initialSatisfaction

/--
The paper-local interpretation grounds the exact shared model through the
inhabited, noncontradictory canonical setup, independently of the completion
calculation and all completion outputs.
-/
theorem covariant_constraint_consistency_model_inputs_establish_theory_model_grounding
    {theory : Theory} (primaryConstraint : Constraint)
    (hamiltonian :
      framework.canonicalHamiltonianConstructed theory)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (theoryUse :
      framework.theoryUsesSharedConstraintConsistencyModel
        .invariantCovariantHamiltonianTheory
          (framework.sharedConstraintConsistencyModel
            theory primaryConstraint))
    (worldRepresentation :
      framework.sharedConstraintConsistencyModelRepresentsWorld
        (framework.sharedConstraintConsistencyModel theory primaryConstraint)
          .selectedInvariantVariationalFieldSystem)
    (theoryTransfer :
      forall claim,
        (framework.toConstraintConsistencyCompletionContext
            theory primaryConstraint
          |>.ConstraintConsistencyClaimHoldsAt
            (framework.sharedConstraintConsistencyModel
              theory primaryConstraint) claim) ->
          framework.theoryAcceptsSharedConstraintConsistencyClaim
            .invariantCovariantHamiltonianTheory
              (framework.sharedConstraintConsistencyModel
                theory primaryConstraint) claim)
    (worldTransfer :
      forall claim,
        (framework.toConstraintConsistencyCompletionContext
            theory primaryConstraint
          |>.ConstraintConsistencyClaimHoldsAt
            (framework.sharedConstraintConsistencyModel
              theory primaryConstraint) claim) ->
          framework.worldRealizesSharedConstraintConsistencyClaim
            .selectedInvariantVariationalFieldSystem
              (framework.sharedConstraintConsistencyModel
                theory primaryConstraint) claim) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.TheoryModelGroundingAt
        framework.toConstraintConsistencyInterpretation
        .invariantCovariantHamiltonianTheory
        .selectedInvariantVariationalFieldSystem
        (framework.sharedConstraintConsistencyModel theory primaryConstraint) :=
  framework.toConstraintConsistencyCompletionContext theory primaryConstraint
    |>.theory_model_inputs_establish_grounding
      framework.toConstraintConsistencyInterpretation
        (framework.covariant_inputs_realize_shared_selected_consistency_setup
          primaryConstraint hamiltonian primary noContradiction)
          theoryUse worldRepresentation theoryTransfer worldTransfer

theorem covariant_constraint_route_establishes_theory_model_grounded_completion
    {theory : Theory} (primaryConstraint : Constraint)
    (primary : framework.primaryConstraint theory primaryConstraint)
    (variationalSetup : framework.InvariantVariationalSetup theory)
    (identityCalculation :
      framework.IdentityHamiltonianCalculation theory)
    (generatorCalculation :
      framework.InvariantGeneratorCalculation theory)
    (noContradiction :
      ¬framework.contradictoryConstraintGenerated theory)
    (completionCalculation :
      framework.ConsistencyCompletionCalculation theory)
    (grounding :
      framework.toConstraintConsistencyCompletionContext
          theory primaryConstraint
        |>.TheoryModelGroundingAt
          framework.toConstraintConsistencyInterpretation
            .invariantCovariantHamiltonianTheory
              .selectedInvariantVariationalFieldSystem
                (framework.sharedConstraintConsistencyModel
                  theory primaryConstraint)) :
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.TheoryModelGroundedConstraintConsistencyAt
        framework.toConstraintConsistencyInterpretation
        .invariantCovariantHamiltonianTheory
        .selectedInvariantVariationalFieldSystem
        (framework.sharedConstraintConsistencyModel theory primaryConstraint) := by
  have identity := identityCalculation variationalSetup
  have generatorSetup : framework.CanonicalGeneratorSetup theory :=
    ⟨variationalSetup.2.2.1, identity.2.2.2, identity.2.2.1⟩
  have generators := generatorCalculation generatorSetup
  have established :=
    framework.completed_covariant_constraints_realize_shared_consistency
      primaryConstraint identity.2.2.2 primary noContradiction
        generators.2.1 generators.2.2 completionCalculation
  exact
    framework.toConstraintConsistencyCompletionContext theory primaryConstraint
      |>.established_consistency_and_grounding_establish_theory_model_grounded_consistency
        framework.toConstraintConsistencyInterpretation
        established
        grounding

theorem grounded_covariant_consistency_transfers_every_shared_claim
    {theory : Theory} (primaryConstraint : Constraint)
    (grounded :
      framework.toConstraintConsistencyCompletionContext
          theory primaryConstraint
        |>.TheoryModelGroundedConstraintConsistencyAt
          framework.toConstraintConsistencyInterpretation
          .invariantCovariantHamiltonianTheory
          .selectedInvariantVariationalFieldSystem
          (framework.sharedConstraintConsistencyModel
            theory primaryConstraint)) :
    ∀ claim : ConstraintConsistencyClaim,
      ((framework.toConstraintConsistencyCompletionContext
          theory primaryConstraint
          |>.toTheoryModelContext
            framework.toConstraintConsistencyInterpretation)
          |>.theoryEntails
            (constraintConsistencyTheoryAt
              AndersonBergmannConstraintTheory.invariantCovariantHamiltonianTheory
              (framework.sharedConstraintConsistencyModel
                theory primaryConstraint))
            claim ()) ∧
        ((framework.toConstraintConsistencyCompletionContext
          theory primaryConstraint
          |>.toTheoryModelContext
            framework.toConstraintConsistencyInterpretation)
          |>.trueIn
            (constraintConsistencyWorldAt
              AndersonBergmannConstraintWorld.selectedInvariantVariationalFieldSystem
              (framework.sharedConstraintConsistencyModel
                theory primaryConstraint))
            claim ()) :=
  framework.toConstraintConsistencyCompletionContext theory primaryConstraint
    |>.grounded_consistency_transfers_complete_route_to_theory_and_world
      grounded

def ElectromagneticApplicationSetup
    (theory : Theory) : Prop :=
  framework.gaugeInvariantElectromagneticTheory theory ∧
    framework.descriptorCount theory = 1 ∧
      framework.descriptorTimeDerivativeOrder theory = 1 ∧
        Nonempty framework.FieldPoint ∧
          ∀ point,
            framework.lagrangianPhasePointForTheory theory point →
              framework.phasePointForTheory theory point

/-- The paper numbers the time component by `4`; `Fin 4` numbers it by `3`. -/
def electromagneticTimeIndex : Fin 4 :=
  ⟨3, by decide⟩

/--
Journal p. 1023, equation (6.6): the Legendre relation defining the
electromagnetic canonical momentum from the potential derivatives.
-/
noncomputable def electromagneticMomentumFromLagrangianValueAt
    (theory : Theory) (point : PhasePoint)
    (fieldPoint : framework.FieldPoint) (μ : Fin 4) : ℝ :=
  (1 / (4 * Real.pi)) *
    Finset.sum Finset.univ (fun ν =>
      Finset.sum Finset.univ (fun σ =>
        ((framework.electromagneticMetricValueAt theory μ σ *
            framework.electromagneticMetricValueAt theory ν
              electromagneticTimeIndex) -
          (framework.electromagneticMetricValueAt theory μ ν *
            framework.electromagneticMetricValueAt theory
              electromagneticTimeIndex σ)) *
          framework.electromagneticPotentialDerivativeValueAt
            theory point fieldPoint ν σ))

/--
Journal p. 1023, equation (6.6): on the Lagrangian subspace, each canonical
momentum component equals the value obtained from the electromagnetic
Lagrangian.
-/
def ElectromagneticEquationSixSixMomentumFormulaAt
    (theory : Theory) : Prop :=
  ∀ point,
    framework.lagrangianPhasePointForTheory theory point →
      ∀ fieldPoint μ,
        framework.electromagneticMomentumComponentValueAt
            theory point fieldPoint μ =
          framework.electromagneticMomentumFromLagrangianValueAt
            theory point fieldPoint μ

/-- The symmetric Minkowski metric used in the electromagnetic specialization. -/
def ElectromagneticMetricSymmetryAt
    (theory : Theory) : Prop :=
  ∀ μ ν,
    framework.electromagneticMetricValueAt theory μ ν =
      framework.electromagneticMetricValueAt theory ν μ

/--
Journal p. 1023, equation (6.7): `pi^4 = 0` is the selected primary
constraint, not an identity on every point of the unrestricted canonical
phase space.
-/
def ElectromagneticEquationSixSevenPrimaryConstraintFormulaAt
    (theory : Theory) : Prop :=
  framework.primaryConstraint theory
      (framework.electromagneticPrimaryConstraint theory) ∧
    ∀ point,
      framework.phasePointForTheory theory point →
        (framework.constraintSatisfiedAt theory point
            (framework.electromagneticPrimaryConstraint theory) ↔
          ∀ fieldPoint,
            framework.electromagneticMomentumComponentValueAt
              theory point fieldPoint electromagneticTimeIndex = 0)

/--
Journal pp. 1023-1024 after equation (6.8): the second selected
electromagnetic constraint is the spatial divergence `pi^s_,s = 0`.
-/
def ElectromagneticSecondaryConstraintFormulaAt
    (theory : Theory) : Prop :=
  framework.completedConstraint theory
      (framework.electromagneticSecondaryConstraint theory) ∧
    ∀ point,
      framework.phasePointForTheory theory point →
        (framework.constraintSatisfiedAt theory point
            (framework.electromagneticSecondaryConstraint theory) ↔
          ∀ fieldPoint,
            framework.electromagneticSpatialMomentumDivergenceValueAt
              theory point fieldPoint = 0)

/--
Journal p. 1023, equation (6.8): the gauge generator contains the spatial
momentum divergence times the descriptor and `pi^4` times its time derivative.
-/
def ElectromagneticEquationSixEightGeneratorFormulaAt
    (theory : Theory) : Prop :=
  framework.invariantCanonicalGenerator theory
      (framework.electromagneticGenerator theory) ∧
    ∀ descriptor point fieldPoint,
      framework.phasePointForTheory theory point →
        framework.electromagneticGeneratorDensityValueAt theory
            (framework.electromagneticGenerator theory) descriptor point
              fieldPoint =
          framework.electromagneticSpatialMomentumDivergenceValueAt
              theory point fieldPoint *
              framework.electromagneticDescriptorValueAt descriptor
                fieldPoint +
            framework.electromagneticMomentumComponentValueAt
                theory point fieldPoint electromagneticTimeIndex *
              framework.electromagneticDescriptorTimeDerivativeValueAt
                descriptor fieldPoint

/--
Journal p. 1024, equation (6.9): the primary and secondary expressions commute,
the Hamiltonian takes `pi^4` to `pi^s_,s`, and the secondary expression
then commutes with the Hamiltonian.
-/
def ElectromagneticEquationSixNineBracketChainFormulaAt
    (theory : Theory) : Prop :=
  ∀ point fieldPoint,
    framework.phasePointForTheory theory point →
      framework.electromagneticPrimarySecondaryBracketValueAt
          theory point fieldPoint = 0 ∧
        framework.electromagneticPrimaryHamiltonianBracketValueAt
            theory point fieldPoint =
          framework.electromagneticSpatialMomentumDivergenceValueAt
            theory point fieldPoint ∧
          framework.electromagneticSecondaryHamiltonianBracketValueAt
              theory point fieldPoint = 0

def ElectromagneticCanonicalFormulaPackageAt
    (theory : Theory) : Prop :=
  framework.ElectromagneticEquationSixSixMomentumFormulaAt theory ∧
    framework.ElectromagneticMetricSymmetryAt theory ∧
      framework.ElectromagneticEquationSixSevenPrimaryConstraintFormulaAt
          theory ∧
        framework.ElectromagneticSecondaryConstraintFormulaAt theory ∧
          framework.ElectromagneticEquationSixEightGeneratorFormulaAt
              theory ∧
            framework.ElectromagneticEquationSixNineBracketChainFormulaAt
              theory

/--
Equation (6.6), together with symmetry of the electromagnetic metric, really
does force the selected Lagrangian points onto the `pi^4 = 0` primary surface.
-/
theorem equation_six_six_puts_lagrangian_points_on_primary_surface
    {theory : Theory} {point : PhasePoint}
    (setup : framework.ElectromagneticApplicationSetup theory)
    (momentum :
      framework.ElectromagneticEquationSixSixMomentumFormulaAt theory)
    (symmetry : framework.ElectromagneticMetricSymmetryAt theory)
    (primary :
      framework.ElectromagneticEquationSixSevenPrimaryConstraintFormulaAt
        theory)
    (lagrangianPoint :
      framework.lagrangianPhasePointForTheory theory point) :
    framework.constraintSatisfiedAt theory point
      (framework.electromagneticPrimaryConstraint theory) := by
  apply (primary.2 point (setup.2.2.2.2 point lagrangianPoint)).2
  intro fieldPoint
  rw [momentum point lagrangianPoint fieldPoint electromagneticTimeIndex]
  unfold electromagneticMomentumFromLagrangianValueAt
  apply mul_eq_zero.2
  right
  apply Finset.sum_eq_zero
  intro ν _
  apply Finset.sum_eq_zero
  intro σ _
  rw [symmetry ν electromagneticTimeIndex]
  ring

def EstablishedElectromagneticApplication
    (theory : Theory) : Prop :=
  framework.primaryConstraintCount theory = 1 ∧
    framework.completedConstraintCount theory = 2 ∧
      framework.electromagneticConstraintAlgebraCalculated theory ∧
        framework.completedConstraintsFormFunctionGroup theory ∧
          framework.ElectromagneticCanonicalFormulaPackageAt theory

def ElectromagneticApplicationCalculation
    (theory : Theory) : Prop :=
  framework.ElectromagneticApplicationSetup theory →
    framework.ElectromagneticCanonicalFormulaPackageAt theory ∧
      (framework.ElectromagneticCanonicalFormulaPackageAt theory →
        framework.EstablishedElectromagneticApplication theory)

theorem gauge_invariance_yields_two_closing_constraints
    {theory : Theory}
    (setup : framework.ElectromagneticApplicationSetup theory)
    (calculation :
      framework.ElectromagneticApplicationCalculation theory) :
    framework.EstablishedElectromagneticApplication theory := by
  rcases calculation setup with ⟨formulas, usesFormulas⟩
  exact usesFormulas formulas

theorem electromagnetic_application_retains_equations_six_six_to_six_nine
    {theory : Theory}
    (established :
      framework.EstablishedElectromagneticApplication theory) :
    framework.ElectromagneticCanonicalFormulaPackageAt theory :=
  established.2.2.2.2

def CoordinateApplicationSetup
    (theory : Theory) : Prop :=
  framework.coordinateInvariantTheory theory ∧
    framework.quadraticFirstDerivativeLagrangian theory ∧
      framework.descriptorCount theory = 4 ∧
        framework.descriptorTimeDerivativeOrder theory = 1 ∧
          Nonempty framework.FieldPoint ∧
            Nonempty framework.FieldComponent ∧
              Nonempty framework.CanonicalFunction

/--
Journal p. 1024, equation (7.2): the value whose vanishing defines the
coordinate primary constraint `g_mu`.
-/
def coordinatePrimaryExpressionValueAt
    (theory : Theory) (point : PhasePoint)
    (fieldPoint : framework.FieldPoint) (μ : Fin 4) : ℝ :=
  letI := framework.fieldComponentFintype
  Finset.sum Finset.univ (fun A =>
    Finset.sum Finset.univ (fun B =>
      framework.coordinateTransformationTimeCoefficientValueAt
          theory fieldPoint A μ B *
        framework.coordinateFieldValueAt theory point fieldPoint B *
          framework.coordinateMomentumValueAt theory point fieldPoint A))

/--
Journal p. 1024, equation (7.1): the coordinate-covariant Legendre
degeneracy identity holds pointwise for each descriptor index.
-/
def CoordinateEquationSevenOneDegeneracyFormulaAt
    (theory : Theory) : Prop :=
  letI := framework.fieldComponentFintype
  ∀ point,
    framework.phasePointForTheory theory point →
      ∀ fieldPoint μ,
        Finset.sum Finset.univ (fun A =>
          Finset.sum Finset.univ (fun B =>
            framework.coordinateLegendreTimeTimeValueAt
                theory fieldPoint A B *
              framework.coordinateTransformationTimeCoefficientValueAt
                theory fieldPoint A μ B *
                framework.coordinateFieldValueAt
                  theory point fieldPoint B)) = 0

/--
Journal p. 1024, equation (7.2): the four selected primary constraints are
the pointwise surfaces `g_mu = 0`.
-/
def CoordinateEquationSevenTwoPrimaryConstraintFormulaAt
    (theory : Theory) : Prop :=
  ∀ μ,
    framework.primaryConstraint theory
        (framework.coordinatePrimaryConstraint theory μ) ∧
      ∀ point,
        framework.phasePointForTheory theory point →
          (framework.constraintSatisfiedAt theory point
              (framework.coordinatePrimaryConstraint theory μ) ↔
            ∀ fieldPoint,
              framework.coordinatePrimaryExpressionValueAt
                theory point fieldPoint μ = 0)

/--
Journal p. 1024, equation (7.3): the generator is linear in the descriptor,
and every explicitly velocity-dependent contribution is a linear combination
of primary-constraint values. The long tensor coefficients remain paper-local
data rather than being silently recomputed.
-/
def CoordinateEquationSevenThreeGeneratorShapeFormulaAt
    (theory : Theory) : Prop :=
  framework.invariantCanonicalGenerator theory
      (framework.coordinateGenerator theory) ∧
    (∀ descriptor point fieldPoint,
      framework.phasePointForTheory theory point →
        framework.coordinateGeneratorDensityValueAt theory
            (framework.coordinateGenerator theory) descriptor point
              fieldPoint =
          Finset.sum Finset.univ (fun μ =>
            framework.coordinatePrimaryExpressionValueAt
                theory point fieldPoint μ *
              framework.coordinateDescriptorTimeDerivativeComponentValueAt
                descriptor fieldPoint μ) -
            Finset.sum Finset.univ (fun μ =>
              framework.coordinateGeneratorBraceValueAt
                  theory point fieldPoint μ *
                framework.coordinateDescriptorComponentValueAt
                  descriptor fieldPoint μ)) ∧
      (∀ point fieldPoint μ,
        framework.phasePointForTheory theory point →
          framework.coordinateGeneratorDescriptorCoefficientValueAt
              theory point fieldPoint μ =
            -framework.coordinateGeneratorBraceValueAt
              theory point fieldPoint μ) ∧
        (∀ point fieldPoint μ,
          framework.phasePointForTheory theory point →
            framework.coordinateGeneratorBraceValueAt
                theory point fieldPoint μ =
              framework.coordinateVelocityFreeGeneratorCoefficientValueAt
                theory point fieldPoint μ +
              framework.coordinateVelocityContributionValueAt
                theory point fieldPoint μ) ∧
          ∀ point fieldPoint μ,
            framework.phasePointForTheory theory point →
              framework.coordinateVelocityContributionValueAt
                  theory point fieldPoint μ =
                Finset.sum Finset.univ (fun ν =>
                  framework.coordinatePrimaryExpressionValueAt
                      theory point fieldPoint ν *
                    framework.coordinateVelocityPrimaryCoefficientValueAt
                      theory point fieldPoint μ ν)

/--
Journal p. 1024, equation (7.4): `L_mu` is the Hamiltonian bracket of the
primary value and defines the selected secondary constraint surface. The
paper's long displayed tensor evaluation remains the explicit imported
calculation represented by `coordinateConstraintAlgebraCalculated`.
-/
def CoordinateEquationSevenFourSecondaryDefinitionFormulaAt
    (theory : Theory) : Prop :=
  ∀ μ,
    framework.completedConstraint theory
        (framework.coordinateSecondaryConstraint theory μ) ∧
      ∀ point,
        framework.phasePointForTheory theory point →
          (∀ fieldPoint,
            framework.coordinateSecondaryConstraintValueAt
                theory point fieldPoint μ =
              framework.coordinatePrimaryHamiltonianBracketValueAt
                theory point fieldPoint μ) ∧
            (framework.constraintSatisfiedAt theory point
                (framework.coordinateSecondaryConstraint theory μ) ↔
              ∀ fieldPoint,
                framework.coordinateSecondaryConstraintValueAt
                  theory point fieldPoint μ = 0)

/--
Journal p. 1024, equation (7.5): the quasi-inverse data satisfy the displayed
identity that resolves the singular Legendre relation modulo coordinate
directions.
-/
def CoordinateEquationSevenFiveQuasiInverseFormulaAt
    (theory : Theory) : Prop :=
  letI := framework.fieldComponentFintype
  letI := framework.fieldComponentDecidableEq
  (∀ A C,
    framework.coordinateFieldComponentDeltaValueAt A C =
      if A = C then 1 else 0) ∧
    ∀ point,
      framework.phasePointForTheory theory point →
        ∀ fieldPoint A C,
          Finset.sum Finset.univ (fun B =>
            framework.coordinateQuasiInverseValueAt theory fieldPoint A B *
              framework.coordinateLegendreMixedValueAt
                theory fieldPoint B A C) +
            Finset.sum Finset.univ (fun μ =>
              Finset.sum Finset.univ (fun B =>
                framework.coordinateNuValueAt theory fieldPoint C μ *
                  framework.coordinateTransformationTimeCoefficientValueAt
                    theory fieldPoint A μ B *
                    framework.coordinateFieldValueAt
                      theory point fieldPoint B)) =
            framework.coordinateFieldComponentDeltaValueAt A C

/--
Journal p. 1024, equation (7.6): the Poisson bracket with a velocity is the
time derivative of the bracket with the corresponding field component.
-/
def CoordinateEquationSevenSixVelocityBracketRuleAt
    (theory : Theory) : Prop :=
  ∀ point fieldPoint A canonicalFunction,
    framework.phasePointForTheory theory point →
      framework.coordinateVelocityBracketValueAt
          theory point fieldPoint A canonicalFunction =
        framework.coordinateVelocityBracketTimeDerivativeValueAt
          theory point fieldPoint A canonicalFunction

/-- Kronecker delta on the four coordinate-descriptor indices. -/
def coordinateKroneckerValueAt (left right : Fin 4) : ℝ :=
  if left = right then 1 else 0

/-- The three spatial derivative directions inside the four-index notation. -/
def coordinateSpatialIndex (r : Fin 3) : Fin 4 :=
  Fin.castSucc r

/--
Journal p. 1024, equation (7.7): the displayed distributional bracket
relations for `g_mu` and the generator coefficient `Lbar_mu`.
-/
def CoordinateEquationSevenSevenFunctionGroupFormulaAt
    (theory : Theory) : Prop :=
  ∀ point fieldPoint otherFieldPoint μ ν,
    framework.phasePointForTheory theory point →
      framework.coordinatePrimaryPrimaryBracketValueAt
          theory point fieldPoint otherFieldPoint μ ν =
        Finset.sum Finset.univ (fun σ =>
          ((coordinateKroneckerValueAt ν electromagneticTimeIndex *
              coordinateKroneckerValueAt μ σ) -
            (coordinateKroneckerValueAt μ electromagneticTimeIndex *
              coordinateKroneckerValueAt ν σ)) *
            framework.coordinatePrimaryExpressionValueAt
              theory point fieldPoint σ *
              framework.coordinateDeltaDistributionValueAt
                fieldPoint otherFieldPoint) ∧
        framework.coordinateSecondarySecondaryBracketValueAt
            theory point fieldPoint otherFieldPoint μ ν =
          Finset.sum Finset.univ (fun r : Fin 3 =>
            Finset.sum Finset.univ (fun σ =>
              ((coordinateKroneckerValueAt ν (coordinateSpatialIndex r) *
                  coordinateKroneckerValueAt μ σ) -
                (coordinateKroneckerValueAt μ (coordinateSpatialIndex r) *
                  coordinateKroneckerValueAt ν σ)) *
                framework.coordinateGeneratorDescriptorCoefficientValueAt
                  theory point fieldPoint σ *
                  framework.coordinateDeltaSpatialDerivativeValueAt
                    fieldPoint otherFieldPoint r)) ∧
          framework.coordinateSecondaryPrimaryBracketValueAt
              theory point fieldPoint otherFieldPoint μ ν =
            -(coordinateKroneckerValueAt μ electromagneticTimeIndex *
                framework.coordinateGeneratorDescriptorCoefficientValueAt
                  theory point fieldPoint ν *
                  framework.coordinateDeltaDistributionValueAt
                    fieldPoint otherFieldPoint) +
              Finset.sum Finset.univ (fun r : Fin 3 =>
                Finset.sum Finset.univ (fun σ =>
                  ((coordinateKroneckerValueAt ν (coordinateSpatialIndex r) *
                      coordinateKroneckerValueAt μ σ) -
                    (coordinateKroneckerValueAt μ (coordinateSpatialIndex r) *
                      coordinateKroneckerValueAt ν σ)) *
                    framework.coordinatePrimaryExpressionValueAt
                      theory point fieldPoint σ *
                      framework.coordinateDeltaSpatialDerivativeValueAt
                        fieldPoint otherFieldPoint r))

def CoordinateCanonicalFormulaPackageAt
    (theory : Theory) : Prop :=
  framework.CoordinateEquationSevenOneDegeneracyFormulaAt theory ∧
    framework.CoordinateEquationSevenTwoPrimaryConstraintFormulaAt theory ∧
      framework.CoordinateEquationSevenThreeGeneratorShapeFormulaAt theory ∧
        framework.CoordinateEquationSevenFourSecondaryDefinitionFormulaAt
            theory ∧
          framework.CoordinateEquationSevenFiveQuasiInverseFormulaAt theory ∧
            framework.CoordinateEquationSevenSixVelocityBracketRuleAt
                theory ∧
              framework.CoordinateEquationSevenSevenFunctionGroupFormulaAt
                theory

def EstablishedCoordinateApplication
    (theory : Theory) : Prop :=
  framework.primaryConstraintCount theory = 4 ∧
    framework.completedConstraintCount theory = 8 ∧
      framework.coordinateGeneratorRequiresVelocityTerms theory ∧
        framework.coordinateConstraintAlgebraCalculated theory ∧
          framework.completedConstraintsFormFunctionGroup theory ∧
            Function.Injective
                (framework.coordinatePrimaryConstraint theory) ∧
              Function.Injective
                  (framework.coordinateSecondaryConstraint theory) ∧
                (∀ μ ν,
                  framework.coordinatePrimaryConstraint theory μ ≠
                    framework.coordinateSecondaryConstraint theory ν) ∧
                  framework.CoordinateCanonicalFormulaPackageAt theory

def CoordinateApplicationCalculation
    (theory : Theory) : Prop :=
  framework.CoordinateApplicationSetup theory →
    framework.CoordinateCanonicalFormulaPackageAt theory ∧
      (framework.CoordinateCanonicalFormulaPackageAt theory →
        framework.EstablishedCoordinateApplication theory)

theorem coordinate_invariance_yields_eight_closing_constraints
    {theory : Theory}
    (setup : framework.CoordinateApplicationSetup theory)
    (calculation :
      framework.CoordinateApplicationCalculation theory) :
    framework.EstablishedCoordinateApplication theory := by
  rcases calculation setup with ⟨formulas, usesFormulas⟩
  exact usesFormulas formulas

theorem coordinate_application_retains_equations_seven_one_to_seven_seven
    {theory : Theory}
    (established :
      framework.EstablishedCoordinateApplication theory) :
    framework.CoordinateCanonicalFormulaPackageAt theory :=
  established.2.2.2.2.2.2.2.2

/--
The velocity-dependent part of equation (7.3) vanishes once every selected
primary coordinate constraint is satisfied, exactly as the paper argues for
the Lagrangian subspace.
-/
theorem coordinate_velocity_terms_vanish_on_primary_surface
    {theory : Theory} {point : PhasePoint}
    {fieldPoint : framework.FieldPoint} {μ : Fin 4}
    (phasePoint : framework.phasePointForTheory theory point)
    (primary :
      framework.CoordinateEquationSevenTwoPrimaryConstraintFormulaAt theory)
    (generator :
      framework.CoordinateEquationSevenThreeGeneratorShapeFormulaAt theory)
    (primarySatisfied :
      ∀ ν,
        framework.constraintSatisfiedAt theory point
          (framework.coordinatePrimaryConstraint theory ν)) :
    framework.coordinateVelocityContributionValueAt
        theory point fieldPoint μ = 0 := by
  rw [generator.2.2.2.2 point fieldPoint μ phasePoint]
  apply Finset.sum_eq_zero
  intro ν _
  have primaryZero :=
    ((primary ν).2 point phasePoint).1 (primarySatisfied ν) fieldPoint
  rw [primaryZero]
  ring

def InitialValueSetup
    (theory : Theory) : Prop :=
  (∀ constraint,
    framework.completedConstraint theory constraint →
      framework.constraintSatisfiedAt theory
        (framework.selectedInitialPoint theory) constraint) ∧
    framework.hamiltonianChosenForAllSpacetime theory

def InitialValueConclusionCalculation
    (theory : Theory) : Prop :=
  framework.InitialValueSetup theory →
    framework.CompletedConstraintFamilyPreserved theory →
      framework.canonicalSolutionUnique theory ∧
        framework.coordinateChangeAwayFromInitialSurfaceChangesHamiltonian
          theory

/--
Journal p. 1025, final paragraph: the quantization warning is a separate
scope assessment about singular regions.  It is not derived from a choice of
initial data or from completed constraint preservation.
-/
def SingularRegionQuantizationAssessment
    (theory : Theory) : Prop :=
  ¬framework.singularRegionFormulationAvailable theory →
    ¬framework.covariantQuantizationReady theory

theorem completed_initial_data_and_hamiltonian_determine_the_canonical_solution
    {theory : Theory}
    (setup : framework.InitialValueSetup theory)
    (preserved :
      framework.CompletedConstraintFamilyPreserved theory)
    (calculation :
      framework.InitialValueConclusionCalculation theory) :
    framework.canonicalSolutionUnique theory ∧
      framework.coordinateChangeAwayFromInitialSurfaceChangesHamiltonian
        theory :=
  calculation setup preserved

theorem singular_region_scope_defers_covariant_quantization
    {theory : Theory}
    (assessment :
      framework.SingularRegionQuantizationAssessment theory) :
    ¬framework.singularRegionFormulationAvailable theory →
      ¬framework.covariantQuantizationReady theory :=
  assessment

namespace Countermodels

structure ReducedInvariantVariationalReadout where
  variationalFieldCount : Nat
  descriptorCount : Nat
  descriptorTimeDerivativeOrder : Nat
  generalizedBianchiIdentityCount : Nat
  legendreNullDirectionCount : Nat
  primaryConstraintCount : Nat
  constructedCanonicalHamiltonianCount : Nat

def ReducedInvariantVariationalReadout.HasInvariantVariationalSetup
    (readout : ReducedInvariantVariationalReadout) : Prop :=
  0 < readout.variationalFieldCount ∧
    0 < readout.descriptorCount ∧
      0 < readout.descriptorTimeDerivativeOrder

def ReducedInvariantVariationalReadout.HasGeneralizedBianchiIdentities
    (readout : ReducedInvariantVariationalReadout) : Prop :=
  readout.generalizedBianchiIdentityCount = readout.descriptorCount

def ReducedInvariantVariationalReadout.HasSingularLegendreMap
    (readout : ReducedInvariantVariationalReadout) : Prop :=
  0 < readout.legendreNullDirectionCount ∧
    readout.primaryConstraintCount = readout.legendreNullDirectionCount

def ReducedInvariantVariationalReadout.HasCanonicalHamiltonian
    (readout : ReducedInvariantVariationalReadout) : Prop :=
  0 < readout.constructedCanonicalHamiltonianCount

def invariantIdentitiesWithoutCanonicalHamiltonian :
    ReducedInvariantVariationalReadout where
  variationalFieldCount := 4
  descriptorCount := 1
  descriptorTimeDerivativeOrder := 1
  generalizedBianchiIdentityCount := 1
  legendreNullDirectionCount := 1
  primaryConstraintCount := 1
  constructedCanonicalHamiltonianCount := 0

theorem variational_identities_do_not_construct_a_hamiltonian :
    invariantIdentitiesWithoutCanonicalHamiltonian.HasInvariantVariationalSetup ∧
      invariantIdentitiesWithoutCanonicalHamiltonian.HasGeneralizedBianchiIdentities ∧
        invariantIdentitiesWithoutCanonicalHamiltonian.HasSingularLegendreMap ∧
          ¬invariantIdentitiesWithoutCanonicalHamiltonian.HasCanonicalHamiltonian := by
  norm_num [ReducedInvariantVariationalReadout.HasInvariantVariationalSetup,
    ReducedInvariantVariationalReadout.HasGeneralizedBianchiIdentities,
    ReducedInvariantVariationalReadout.HasSingularLegendreMap,
    ReducedInvariantVariationalReadout.HasCanonicalHamiltonian,
    invariantIdentitiesWithoutCanonicalHamiltonian]

structure ReducedConstraintEvolutionReadout where
  primaryConstraintCount : Nat
  completedConstraintCount : Nat
  invariantGeneratorCount : Nat
  generatorBracketRepresentativeCount : Nat
  hamiltonianBracketClosureCount : Nat
  initialConstraintValue : Int
  finalConstraintValue : Int
  canonicalEvolutionStepCount : Nat

def ReducedConstraintEvolutionReadout.HasPrimaryConstraintOnInitialSurface
    (readout : ReducedConstraintEvolutionReadout) : Prop :=
  0 < readout.primaryConstraintCount ∧
    readout.initialConstraintValue = 0 ∧
      0 < readout.canonicalEvolutionStepCount

def ReducedConstraintEvolutionReadout.HasPreservedCompletedFamily
    (readout : ReducedConstraintEvolutionReadout) : Prop :=
  0 < readout.completedConstraintCount ∧
    readout.finalConstraintValue = 0

def ReducedConstraintEvolutionReadout.HasInvariantGeneratorFunctionGroup
    (readout : ReducedConstraintEvolutionReadout) : Prop :=
  0 < readout.invariantGeneratorCount ∧
    readout.invariantGeneratorCount ≤
      readout.generatorBracketRepresentativeCount

def ReducedConstraintEvolutionReadout.HasHamiltonianBracketClosure
    (readout : ReducedConstraintEvolutionReadout) : Prop :=
  0 < readout.hamiltonianBracketClosureCount

def primaryConstraintLostDespiteGeneratorClosure :
    ReducedConstraintEvolutionReadout where
  primaryConstraintCount := 1
  completedConstraintCount := 1
  invariantGeneratorCount := 1
  generatorBracketRepresentativeCount := 1
  hamiltonianBracketClosureCount := 1
  initialConstraintValue := 0
  finalConstraintValue := 1
  canonicalEvolutionStepCount := 1

theorem primary_constraints_on_one_surface_do_not_ensure_preservation :
    primaryConstraintLostDespiteGeneratorClosure.HasPrimaryConstraintOnInitialSurface ∧
      ¬primaryConstraintLostDespiteGeneratorClosure.HasPreservedCompletedFamily := by
  norm_num [ReducedConstraintEvolutionReadout.HasPrimaryConstraintOnInitialSurface,
    ReducedConstraintEvolutionReadout.HasPreservedCompletedFamily,
    primaryConstraintLostDespiteGeneratorClosure]

theorem generator_function_group_does_not_by_itself_complete_constraints :
    primaryConstraintLostDespiteGeneratorClosure.HasInvariantGeneratorFunctionGroup ∧
      primaryConstraintLostDespiteGeneratorClosure.HasHamiltonianBracketClosure ∧
        ¬primaryConstraintLostDespiteGeneratorClosure.HasPreservedCompletedFamily := by
  norm_num [ReducedConstraintEvolutionReadout.HasInvariantGeneratorFunctionGroup,
    ReducedConstraintEvolutionReadout.HasHamiltonianBracketClosure,
    ReducedConstraintEvolutionReadout.HasPreservedCompletedFamily,
    primaryConstraintLostDespiteGeneratorClosure]

def covariantGeneratorWithoutPreservationBoundary :
    PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout Unit Unit Unit Unit where
  system := ()
  selectedConstraint := ()
  initialState := ()
  finalState := ()
  preservationTime := ()
  firstGaugeRelatedState := ()
  secondGaugeRelatedState := ()
  initialConstraintValue :=
    primaryConstraintLostDespiteGeneratorClosure.initialConstraintValue
  finalConstraintValue :=
    primaryConstraintLostDespiteGeneratorClosure.finalConstraintValue
  firstGaugeConstraintValue := 0
  secondGaugeConstraintValue := 1
  completedConstraintCount :=
    primaryConstraintLostDespiteGeneratorClosure.completedConstraintCount
  preservationStepCount :=
    primaryConstraintLostDespiteGeneratorClosure.canonicalEvolutionStepCount
  constraintBracketResidual := 0
  independentGaugeGeneratorCount :=
    primaryConstraintLostDespiteGeneratorClosure.invariantGeneratorCount
  gaugeOrbitDimension := 0
  physicalIdentificationResidual := 1

/--
Anderson-Bergmann's invariant-generator function group and Hamiltonian
bracket closure do not replace the separate iteration that preserves every
completed constraint under canonical evolution.
-/
theorem anderson_bergmann_realizes_shared_constraint_gauge_boundary :
    covariantGeneratorWithoutPreservationBoundary.HasFirstClassGeneratorClosureAt /\
      primaryConstraintLostDespiteGeneratorClosure.HasInvariantGeneratorFunctionGroup /\
        primaryConstraintLostDespiteGeneratorClosure.HasHamiltonianBracketClosure /\
          ¬covariantGeneratorWithoutPreservationBoundary.HasCompletedPreservedConstraintAt /\
            ¬primaryConstraintLostDespiteGeneratorClosure.HasPreservedCompletedFamily := by
  refine ⟨?_,
    generator_function_group_does_not_by_itself_complete_constraints.1,
    generator_function_group_does_not_by_itself_complete_constraints.2.1,
    ?_,
    generator_function_group_does_not_by_itself_complete_constraints.2.2⟩
  · norm_num [PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout.HasFirstClassGeneratorClosureAt,
      covariantGeneratorWithoutPreservationBoundary,
      primaryConstraintLostDespiteGeneratorClosure]
  · norm_num [PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout.HasCompletedPreservedConstraintAt,
      covariantGeneratorWithoutPreservationBoundary,
      primaryConstraintLostDespiteGeneratorClosure]

structure ReducedConstraintCountReadout where
  descriptorCount : Nat
  descriptorTimeDerivativeOrder : Nat
  primaryConstraintCount : Nat
  completedConstraintCount : Nat

def ReducedConstraintCountReadout.RespectsDescriptorOrderBound
    (readout : ReducedConstraintCountReadout) : Prop :=
  0 < readout.descriptorCount ∧
    readout.completedConstraintCount ≤
      readout.descriptorCount * (readout.descriptorTimeDerivativeOrder + 1)

def oneConstraintWithinTwoConstraintBound : ReducedConstraintCountReadout where
  descriptorCount := 1
  descriptorTimeDerivativeOrder := 1
  primaryConstraintCount := 1
  completedConstraintCount := 1

theorem a_finite_bound_does_not_fix_the_electromagnetic_constraint_count :
    oneConstraintWithinTwoConstraintBound.RespectsDescriptorOrderBound ∧
      oneConstraintWithinTwoConstraintBound.primaryConstraintCount = 1 ∧
        oneConstraintWithinTwoConstraintBound.completedConstraintCount = 1 ∧
          oneConstraintWithinTwoConstraintBound.completedConstraintCount ≠ 2 := by
  norm_num [ReducedConstraintCountReadout.RespectsDescriptorOrderBound,
    oneConstraintWithinTwoConstraintBound]

structure ReducedElectromagneticApplicationReadout where
  descriptorCount : Nat
  primaryConstraintCount : Nat
  completedConstraintCount : Nat
  algebraCalculationCount : Nat
  closingBracketRelationCount : Nat
  lagrangianTimeMomentumValue : Int
  canonicalTimeMomentumValue : Int
  primarySecondaryBracketValue : Int
  primaryHamiltonianBracketValue : Int
  secondaryHamiltonianBracketValue : Int

def ReducedElectromagneticApplicationReadout.HasNamedElectromagneticApplication
    (readout : ReducedElectromagneticApplicationReadout) : Prop :=
  readout.descriptorCount = 1 ∧
    readout.primaryConstraintCount = 1 ∧
      readout.completedConstraintCount = 2 ∧
        0 < readout.algebraCalculationCount ∧
          readout.closingBracketRelationCount = 3

def ReducedElectromagneticApplicationReadout.RetainsCanonicalFormulaPackage
    (readout : ReducedElectromagneticApplicationReadout) : Prop :=
  readout.canonicalTimeMomentumValue =
      readout.lagrangianTimeMomentumValue ∧
    readout.canonicalTimeMomentumValue = 0 ∧
      readout.primarySecondaryBracketValue = 0 ∧
        readout.primaryHamiltonianBracketValue = 0 ∧
          readout.secondaryHamiltonianBracketValue = 0

def namedElectromagneticApplicationWithoutCanonicalFormulas :
    ReducedElectromagneticApplicationReadout where
  descriptorCount := 1
  primaryConstraintCount := 1
  completedConstraintCount := 2
  algebraCalculationCount := 1
  closingBracketRelationCount := 3
  lagrangianTimeMomentumValue := 0
  canonicalTimeMomentumValue := 1
  primarySecondaryBracketValue := 0
  primaryHamiltonianBracketValue := 0
  secondaryHamiltonianBracketValue := 0

/--
Counts and a named electromagnetic-algebra flag do not recover equations
(6.6)-(6.9).  The value-level canonical package is an additional source
obligation.
-/
theorem
    named_electromagnetic_counts_do_not_supply_canonical_formula_package :
    namedElectromagneticApplicationWithoutCanonicalFormulas.HasNamedElectromagneticApplication ∧
      ¬namedElectromagneticApplicationWithoutCanonicalFormulas.RetainsCanonicalFormulaPackage := by
  norm_num [ReducedElectromagneticApplicationReadout.HasNamedElectromagneticApplication,
    ReducedElectromagneticApplicationReadout.RetainsCanonicalFormulaPackage,
    namedElectromagneticApplicationWithoutCanonicalFormulas]

structure ReducedCoordinateApplicationReadout where
  descriptorCount : Nat
  primaryConstraintCount : Nat
  completedConstraintCount : Nat
  velocityDependentGeneratorCount : Nat
  algebraCalculationCount : Nat
  closingBracketRelationCount : Nat
  primaryConstraintValue : Int
  velocityValue : Int
  velocityFreeGeneratorValue : Int
  velocityContributionValue : Int
  generatorDensityValue : Int

def ReducedCoordinateApplicationReadout.HasNamedCoordinateApplication
    (readout : ReducedCoordinateApplicationReadout) : Prop :=
  readout.descriptorCount = 4 ∧
    readout.primaryConstraintCount = 4 ∧
      readout.completedConstraintCount = 8 ∧
        0 < readout.velocityDependentGeneratorCount ∧
          0 < readout.algebraCalculationCount ∧
            readout.closingBracketRelationCount = 3

def ReducedCoordinateApplicationReadout.RetainsCanonicalFormulaPackage
    (readout : ReducedCoordinateApplicationReadout) : Prop :=
  readout.primaryConstraintValue = 0 ∧
    readout.velocityContributionValue =
      readout.primaryConstraintValue * readout.velocityValue ∧
    readout.generatorDensityValue =
      readout.velocityFreeGeneratorValue +
        readout.velocityContributionValue

def namedCoordinateApplicationWithoutCanonicalFormulas :
    ReducedCoordinateApplicationReadout where
  descriptorCount := 4
  primaryConstraintCount := 4
  completedConstraintCount := 8
  velocityDependentGeneratorCount := 1
  algebraCalculationCount := 1
  closingBracketRelationCount := 3
  primaryConstraintValue := 0
  velocityValue := 1
  velocityFreeGeneratorValue := 0
  velocityContributionValue := 0
  generatorDensityValue := 1

/--
The coordinate count, velocity label, and named algebra flag do not recover
the section-VII canonical formulas or their pointwise generator content.
-/
theorem
    named_coordinate_counts_do_not_supply_canonical_formula_package :
    namedCoordinateApplicationWithoutCanonicalFormulas.HasNamedCoordinateApplication ∧
      ¬namedCoordinateApplicationWithoutCanonicalFormulas.RetainsCanonicalFormulaPackage := by
  norm_num [ReducedCoordinateApplicationReadout.HasNamedCoordinateApplication,
    ReducedCoordinateApplicationReadout.RetainsCanonicalFormulaPackage,
    namedCoordinateApplicationWithoutCanonicalFormulas]

structure ReducedInitialValueReadout where
  completedConstraintCount : Nat
  initiallySatisfiedConstraintCount : Nat
  preservedConstraintCount : Nat
  canonicalEvolutionStepCount : Nat
  chosenHamiltonianRegionCount : Nat
  canonicalSolutionCount : Nat
  coordinateChangedHamiltonianCount : Nat
  singularRegionFormulationCount : Nat
  covariantQuantizationReadyCount : Nat

def ReducedInitialValueReadout.HasCompletedInitialValueSetup
    (readout : ReducedInitialValueReadout) : Prop :=
  0 < readout.completedConstraintCount ∧
    readout.initiallySatisfiedConstraintCount =
      readout.completedConstraintCount ∧
    readout.preservedConstraintCount = readout.completedConstraintCount ∧
      0 < readout.canonicalEvolutionStepCount

def ReducedInitialValueReadout.HasQualifiedInitialValueConclusion
    (readout : ReducedInitialValueReadout) : Prop :=
  0 < readout.chosenHamiltonianRegionCount ∧
    readout.canonicalSolutionCount = 1 ∧
      0 < readout.coordinateChangedHamiltonianCount

def ReducedInitialValueReadout.HasSingularRegionQuantizationAssessment
    (readout : ReducedInitialValueReadout) : Prop :=
  readout.singularRegionFormulationCount = 0 →
    readout.covariantQuantizationReadyCount = 0

def initialValueWithoutQuantizationAssessment :
    ReducedInitialValueReadout where
  completedConstraintCount := 8
  initiallySatisfiedConstraintCount := 8
  preservedConstraintCount := 8
  canonicalEvolutionStepCount := 1
  chosenHamiltonianRegionCount := 1
  canonicalSolutionCount := 1
  coordinateChangedHamiltonianCount := 1
  singularRegionFormulationCount := 0
  covariantQuantizationReadyCount := 1

theorem
    initial_value_conclusion_does_not_supply_quantization_assessment :
    initialValueWithoutQuantizationAssessment.HasCompletedInitialValueSetup ∧
      initialValueWithoutQuantizationAssessment.HasQualifiedInitialValueConclusion ∧
        ¬initialValueWithoutQuantizationAssessment.HasSingularRegionQuantizationAssessment := by
  norm_num [ReducedInitialValueReadout.HasCompletedInitialValueSetup,
    ReducedInitialValueReadout.HasQualifiedInitialValueConclusion,
    ReducedInitialValueReadout.HasSingularRegionQuantizationAssessment,
    initialValueWithoutQuantizationAssessment]

theorem completed_canonical_logic_does_not_remove_the_quantization_caveat
    (framework :
      CovariantConstraintFramework
        Theory PhasePoint Constraint Descriptor Generator)
    {theory : Theory}
    (unique : framework.canonicalSolutionUnique theory)
    (noSingularTheory :
      ¬framework.singularRegionFormulationAvailable theory)
    (deferred :
      framework.SingularRegionQuantizationAssessment theory) :
    framework.canonicalSolutionUnique theory ∧
      ¬framework.covariantQuantizationReady theory :=
  ⟨unique, deferred noSingularTheory⟩

end Countermodels

section CanonicalRealization

variable [CommRing Generator]
  (theory : Theory)
  (data : PhysicsLogic.Framework.CanonicalConstraintAction.Data PhasePoint Generator)
  (constraintFunction : Constraint -> Generator)
  (invariantAction : (Generator -> { point // data.SurfaceAt point } -> Real) -> Prop)

/-- The source primary surface and generator interpretation select this same algebra. -/
def CanonicalGeneratorActionRealizationAt : Prop :=
  (∀ point, framework.phasePointForTheory theory point ↔ point ∈ data.domain) ∧
    (∀ point, framework.lagrangianPhasePointForTheory theory point ↔ data.SurfaceAt point) ∧
    (∀ function, data.constraint function ↔
      ∃ constraint, framework.primaryConstraint theory constraint ∧ constraintFunction constraint = function) ∧
    (∀ point constraint, framework.constraintSatisfiedAt theory point constraint ↔
      data.evaluate (constraintFunction constraint) point = 0) ∧
    (∀ generator, framework.invariantCanonicalGenerator theory generator ↔
      invariantAction (data.action generator)) ∧
    (∀ first second result, framework.generatorPoissonBracketResult theory first second result ↔
      result = data.bracket first second) ∧
    (∀ generator, framework.generatorAmbiguousByQuadraticPrimaryTerms theory generator ↔
      ∀ alternative, data.QuadraticConstraintDifferenceAt alternative generator ->
        data.FirstOrderEquivalentAt alternative generator)

/-- Section V's transformation-group input precedes the generator bracket result. -/
def CanonicalGeneratorActionSourceInputAt : Prop :=
  framework.CanonicalGeneratorSetup theory ->
    data.BracketLawsAt ∧ data.InvariantCommutatorInputAt invariantAction ∧
      ∃ generator descriptor, invariantAction (data.action generator) ∧
        framework.generatorExtendsInvariantTransformation theory generator descriptor

theorem canonical_realization_retains_the_primary_constraint_surface
    (realized : framework.CanonicalGeneratorActionRealizationAt theory data constraintFunction invariantAction)
    (point : PhasePoint) :
    data.SurfaceAt point ↔
      framework.phasePointForTheory theory point ∧
        ∀ constraint, framework.primaryConstraint theory constraint ->
          framework.constraintSatisfiedAt theory point constraint := by
  rcases realized with ⟨domain, _, primary, satisfied, _, _, _⟩
  constructor
  · rintro ⟨inDomain, vanishing⟩
    refine ⟨(domain point).2 inDomain, ?_⟩
    intro constraint selected
    exact (satisfied point constraint).2
      (vanishing (constraintFunction constraint) ((primary _).2 ⟨constraint, selected, rfl⟩))
  · rintro ⟨physical, constraints⟩
    refine ⟨(domain point).1 physical, ?_⟩
    intro function selected
    obtain ⟨constraint, member, rfl⟩ := (primary function).1 selected
    exact (satisfied point constraint).1 (constraints constraint member)

/-- Equations (5.5)-(5.6) follow from the commutator action and Poisson identity. -/
theorem canonical_source_actions_derive_function_group_calculation
    (realized : framework.CanonicalGeneratorActionRealizationAt theory data constraintFunction invariantAction)
    (sourceInput : framework.CanonicalGeneratorActionSourceInputAt theory data invariantAction) :
    framework.InvariantGeneratorFunctionGroupCalculation theory := by
  rcases realized with ⟨_, _, _, _, invariant, bracket, ambiguity⟩
  intro setup
  rcases sourceInput setup with ⟨laws, groupInput, generator, descriptor, selected, extension⟩
  refine ⟨⟨generator, descriptor, (invariant generator).2 selected, extension,
    (ambiguity generator).2 (fun _ difference =>
      data.quadratic_constraint_terms_preserve_first_order_action laws difference)⟩, ?_⟩
  intro first second firstInvariant secondInvariant
  refine ⟨data.bracket first second, (bracket _ _ _).2 rfl, (invariant _).2 ?_⟩
  exact data.invariant_action_commutators_close_generator_brackets laws invariantAction groupInput
    ((invariant first).1 firstInvariant) ((invariant second).1 secondInvariant)

theorem canonical_source_actions_realize_shared_function_group
    (realized : framework.CanonicalGeneratorActionRealizationAt theory data constraintFunction invariantAction)
    (sourceInput : framework.CanonicalGeneratorActionSourceInputAt theory data invariantAction)
    (setup : framework.CanonicalGeneratorSetup theory) :
    (framework.canonicalGeneratorBracketCalculationModel theory).NonvacuousCanonicalGeneratorBracketClosureAt := by
  apply (framework.toCanonicalGeneratorBracketClosureContext theory
    |>.established_bracket_closure_exhibits_nonvacuous_canonical_generator_bracket_closure)
  apply (framework.toCanonicalGeneratorBracketClosureContext theory
    |>.applicable_route_establishes_canonical_generator_bracket_closure)
  exact framework.invariant_transformation_commutator_inputs_make_shared_bracket_route_applicable setup
    (framework.canonical_source_actions_derive_function_group_calculation
      theory data constraintFunction invariantAction realized sourceInput)

theorem canonical_source_actions_retain_an_actual_nonzero_generator_action
    (realized : framework.CanonicalGeneratorActionRealizationAt theory data constraintFunction invariantAction)
    (sourceInput : framework.CanonicalGeneratorActionSourceInputAt theory data invariantAction)
    (setup : framework.CanonicalGeneratorSetup theory)
    {point : PhasePoint} {generator probe : Generator}
    (lagrangianPoint : framework.lagrangianPhasePointForTheory theory point)
    (selected : framework.invariantCanonicalGenerator theory generator)
    (active : data.evaluate (data.bracket probe generator) point ≠ 0) :
    data.NonvacuousCanonicalActionClosureAt (fun generator => invariantAction (data.action generator))
        point generator probe ∧
      (framework.canonicalGeneratorBracketCalculationModel theory).NonvacuousCanonicalGeneratorBracketClosureAt := by
  have source := sourceInput setup
  refine ⟨data.invariant_actions_realize_physical_closure source.1 invariantAction source.2.1
    ((realized.2.1 point).1 lagrangianPoint) ((realized.2.2.2.2.1 generator).1 selected) active, ?_⟩
  exact framework.canonical_source_actions_realize_shared_function_group
    theory data constraintFunction invariantAction realized sourceInput setup

theorem canonical_source_quadratic_ambiguity_preserves_the_same_primary_surface_action
    (realized : framework.CanonicalGeneratorActionRealizationAt theory data constraintFunction invariantAction)
    (sourceInput : framework.CanonicalGeneratorActionSourceInputAt theory data invariantAction)
    (setup : framework.CanonicalGeneratorSetup theory)
    {first second : Generator} (difference : data.QuadraticConstraintDifferenceAt first second)
    {point : PhasePoint} (lagrangianPoint : framework.lagrangianPhasePointForTheory theory point) :
    data.FirstOrderEqualAt first second point :=
  data.quadratic_constraint_terms_preserve_first_order_action (sourceInput setup).1 difference
    point ((realized.2.1 point).1 lagrangianPoint)

end CanonicalRealization

end CovariantConstraintFramework

end PhysicsLogic.Papers.AndersonBergmann1951
