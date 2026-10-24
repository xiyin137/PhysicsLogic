import PhysicsLogic.Philosophy.SymmetryAndGauge
import PhysicsLogic.Framework.CanonicalGeneratorBracketClosure
import PhysicsLogic.Framework.ConstraintConsistencyCompletion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Dirac's 1950 Generalized Hamiltonian Dynamics

This file parses the original paper's logic without rebuilding symplectic
geometry, constrained variational calculus, or operator theory. Those
calculations occur as named proposition-valued hypotheses with their exact
outputs. Lean checks the deductions from singular Legendre data to constrained
Hamilton equations, consistency closure, first- and second-class separation,
modified-bracket reduction, relativistic freedom counting, and the qualified
quantization rules.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1950

open PhysicsLogic.Philosophy
open scoped BigOperators

universe
  uSystem uPhasePoint uConstraint uMultiplier uObservable uValue
  uPhysicalState uQuantumState uOperator

inductive FreedomCount where
  | finite (count : Nat)
  | infinite
deriving DecidableEq, Repr

inductive RelativisticForm where
  | instant
  | point
  | front
  | spacelikeSurface
deriving DecidableEq, Repr

inductive DiracConstraintTheory where
  | generalizedHamiltonianTheory

inductive DiracConstraintWorld where
  | selectedSingularLagrangianSystem

inductive DiracGeneratorTheory where
  | generalizedFirstClassHamiltonianTheory

inductive DiracGeneratorWorld where
  | selectedFirstClassHamiltonianSystem

/--
Finite-indexed scalar readout of Canadian Journal of Mathematics pp. 131-132,
equations (5)-(11). Dirac's variational construction distinguishes a weak
constraint-surface equality from a strong first-order-shell equality; the
readout keeps both snapshots instead of collapsing them into one unnamed
Hamiltonian predicate.

The coordinate derivatives, variations, and finite sums are imported
paper-local mathematics. The propositions below retain only the exact
printed algebraic relations and their weak/strong domains.
-/
structure HamiltonianConstructionFormulaReadout
    (System : Type uSystem) where
  selectedSystem : System
  coordinateCount : Nat
  primaryConstraintCount : Nat
  weakConstraintSurfaceAt : System -> Prop
  firstOrderShellAt : System -> Prop
  weakHamiltonianValue : Real
  shellHamiltonianValue : Real
  weakCanonicalHamiltonianValue : Real
  shellCanonicalHamiltonianValue : Real
  lagrangianValue : Real
  velocityValueAt : Fin coordinateCount -> Real
  momentumValueAt : Fin coordinateCount -> Real
  coordinateVariationValueAt : Fin coordinateCount -> Real
  momentumVariationValueAt : Fin coordinateCount -> Real
  hamiltonianVariationValue : Real
  canonicalHamiltonianVariationValue : Real
  lagrangianCoordinateDerivativeValueAt : Fin coordinateCount -> Real
  primaryConstraintValueAt : Fin primaryConstraintCount -> Real
  primaryConstraintVariationValueAt : Fin primaryConstraintCount -> Real
  multiplierValueAt : Fin primaryConstraintCount -> Real
  canonicalMomentumDerivativeValueAt : Fin coordinateCount -> Real
  primaryConstraintMomentumDerivativeValueAt :
    Fin primaryConstraintCount -> Fin coordinateCount -> Real
  canonicalCoordinateDerivativeValueAt : Fin coordinateCount -> Real
  primaryConstraintCoordinateDerivativeValueAt :
    Fin primaryConstraintCount -> Fin coordinateCount -> Real

namespace HamiltonianConstructionFormulaReadout

variable {System : Type uSystem}

/--
The source construction starts with at least one coordinate and, in the
singular case being parsed, at least one independent primary constraint. The
two scope witnesses retain Dirac's distinction between the weak surface
`R` and the first-order shell `R_epsilon`.
-/
def FormulaDomainAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  0 < readout.coordinateCount /\
    0 < readout.primaryConstraintCount /\
      readout.weakConstraintSurfaceAt readout.selectedSystem /\
        readout.firstOrderShellAt readout.selectedSystem

/-- Equation (5): `H = p_n qdot_n - L`, with the repeated index summed. -/
def EquationFiveAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  readout.weakHamiltonianValue =
    (∑ coordinate : Fin readout.coordinateCount,
        readout.momentumValueAt coordinate *
          readout.velocityValueAt coordinate) -
      readout.lagrangianValue

/--
Equation (6): after using `p_n = partial L / partial qdot_n`, the first
variation of `H` has no velocity-variation term.
-/
def EquationSixAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  readout.hamiltonianVariationValue =
    ∑ coordinate : Fin readout.coordinateCount,
      (readout.velocityValueAt coordinate *
          readout.momentumVariationValueAt coordinate -
        readout.lagrangianCoordinateDerivativeValueAt coordinate *
          readout.coordinateVariationValueAt coordinate)

/--
Equation (7): on the weak constraint surface, `H` equals the canonical
Hamiltonian function of `q,p`.
-/
def EquationSevenWeakAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  readout.weakHamiltonianValue =
    readout.weakCanonicalHamiltonianValue

/--
Equation (8): the variation of `H - canonicalHamiltonian` is a
multiplier-weighted variation of the complete primary-constraint family.
-/
def EquationEightAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  readout.hamiltonianVariationValue -
      readout.canonicalHamiltonianVariationValue =
    ∑ constraint : Fin readout.primaryConstraintCount,
      readout.multiplierValueAt constraint *
        readout.primaryConstraintVariationValueAt constraint

/--
Equation (9): in the first-order shell, the strong Hamiltonian equality is
the canonical part plus the multiplier-weighted primary constraints.
-/
def EquationNineStrongAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  readout.shellHamiltonianValue =
    readout.shellCanonicalHamiltonianValue +
      ∑ constraint : Fin readout.primaryConstraintCount,
        readout.multiplierValueAt constraint *
          readout.primaryConstraintValueAt constraint

/--
Equation (10): each generalized velocity is the canonical momentum
derivative plus the primary-constraint momentum derivatives.
-/
def EquationTenAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  ∀ coordinate : Fin readout.coordinateCount,
    readout.velocityValueAt coordinate =
      readout.canonicalMomentumDerivativeValueAt coordinate +
        ∑ constraint : Fin readout.primaryConstraintCount,
          readout.multiplierValueAt constraint *
            readout.primaryConstraintMomentumDerivativeValueAt
              constraint coordinate

/--
Equation (11): each coordinate derivative of the Lagrangian has the printed
negative canonical and primary-constraint derivative contributions.
-/
def EquationElevenAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  ∀ coordinate : Fin readout.coordinateCount,
    readout.lagrangianCoordinateDerivativeValueAt coordinate =
      -(readout.canonicalCoordinateDerivativeValueAt coordinate +
        ∑ constraint : Fin readout.primaryConstraintCount,
          readout.multiplierValueAt constraint *
            readout.primaryConstraintCoordinateDerivativeValueAt
              constraint coordinate)

def SourceFormulaAt
    (readout : HamiltonianConstructionFormulaReadout System) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFiveAt /\
      readout.EquationSixAt /\
        readout.EquationSevenWeakAt /\
          readout.EquationEightAt /\
            readout.EquationNineStrongAt /\
              readout.EquationTenAt /\
                readout.EquationElevenAt

/-- The source package retains the full equations-(5)-(11) construction. -/
theorem source_formula_retains_equations_five_through_eleven
    (readout : HamiltonianConstructionFormulaReadout System)
    (formula : readout.SourceFormulaAt) :
    readout.EquationFiveAt /\
      readout.EquationSixAt /\
        readout.EquationSevenWeakAt /\
          readout.EquationEightAt /\
            readout.EquationNineStrongAt /\
              readout.EquationTenAt /\
                readout.EquationElevenAt :=
  formula.2

/--
The strong equation (9) reduces to its canonical value when every selected
primary constraint vanishes on the constraint surface.
-/
theorem equation_nine_reduces_to_canonical_hamiltonian_on_constraint_surface
    (readout : HamiltonianConstructionFormulaReadout System)
    (formula : readout.EquationNineStrongAt)
    (constraintsVanish :
      ∀ constraint : Fin readout.primaryConstraintCount,
        readout.primaryConstraintValueAt constraint = 0) :
    readout.shellHamiltonianValue =
      readout.shellCanonicalHamiltonianValue := by
  rw [formula]
  simp [constraintsVanish]

namespace Countermodels

inductive FormulaTestSystem where
  | selected
  | unselected
deriving DecidableEq, Repr

noncomputable def wrongNamedHamiltonianConstruction :
    HamiltonianConstructionFormulaReadout FormulaTestSystem where
  selectedSystem := .selected
  coordinateCount := 1
  primaryConstraintCount := 1
  weakConstraintSurfaceAt := fun system => system = .selected
  firstOrderShellAt := fun system => system = .selected
  weakHamiltonianValue := 1
  shellHamiltonianValue := 0
  weakCanonicalHamiltonianValue := 0
  shellCanonicalHamiltonianValue := 0
  lagrangianValue := 0
  velocityValueAt := fun _ => 0
  momentumValueAt := fun _ => 0
  coordinateVariationValueAt := fun _ => 0
  momentumVariationValueAt := fun _ => 0
  hamiltonianVariationValue := 0
  canonicalHamiltonianVariationValue := 0
  lagrangianCoordinateDerivativeValueAt := fun _ => 0
  primaryConstraintValueAt := fun _ => 0
  primaryConstraintVariationValueAt := fun _ => 0
  multiplierValueAt := fun _ => 0
  canonicalMomentumDerivativeValueAt := fun _ => 0
  primaryConstraintMomentumDerivativeValueAt := fun _ _ => 0
  canonicalCoordinateDerivativeValueAt := fun _ => 0
  primaryConstraintCoordinateDerivativeValueAt := fun _ _ => 0

def NamedGeneralizedHamiltonianAt
    (readout : HamiltonianConstructionFormulaReadout FormulaTestSystem) :
    Prop :=
  0 < readout.coordinateCount ∧
    0 < readout.primaryConstraintCount ∧
      readout.weakConstraintSurfaceAt readout.selectedSystem ∧
        readout.firstOrderShellAt readout.selectedSystem

/--
A named generalized-Hamiltonian output does not supply Dirac's printed
equations (5)-(11); this readout falsifies equation (5) while retaining the
name.
-/
theorem named_generalized_hamiltonian_does_not_supply_equations_five_through_eleven :
    NamedGeneralizedHamiltonianAt wrongNamedHamiltonianConstruction /\
      Not wrongNamedHamiltonianConstruction.SourceFormulaAt := by
  constructor
  · norm_num [NamedGeneralizedHamiltonianAt,
      wrongNamedHamiltonianConstruction]
  · intro formula
    have equationFive := formula.2.1
    have zeroSum :
        (∑ coordinate :
            Fin wrongNamedHamiltonianConstruction.coordinateCount,
          wrongNamedHamiltonianConstruction.momentumValueAt coordinate *
            wrongNamedHamiltonianConstruction.velocityValueAt coordinate) = 0 := by
      apply Finset.sum_eq_zero
      intro coordinate _membership
      simp [wrongNamedHamiltonianConstruction]
    unfold EquationFiveAt at equationFive
    rw [zeroSum] at equationFive
    norm_num [wrongNamedHamiltonianConstruction] at equationFive

end Countermodels

end HamiltonianConstructionFormulaReadout

/-- Dirac's paper-local iterative consistency derivation. -/
inductive DiracConstraintConsistencyDerivation where
  | iterativeWeakConstraintCompletion

/-- Typed identity of Dirac's first-class Poisson-identity derivation. -/
inductive DiracCanonicalGeneratorBracketDerivation where
  | poissonIdentityAndWeakConstraintRepresentative
deriving DecidableEq, Repr

/-- Typed source identity of Dirac's completion-first generator handoff. -/
inductive DiracConstraintGeneratorHandoffDerivation where
  | iterativeWeakConstraintCompletionThenPoissonIdentityFirstClassClosure
deriving DecidableEq, Repr

def requiredFirstClassFreedomCount : RelativisticForm → FreedomCount
  | .instant => .finite 4
  | .point => .finite 4
  | .front => .finite 3
  | .spacelikeSurface => .infinite

structure ConstrainedHamiltonianFramework
    (System : Type uSystem)
    (PhasePoint : Type uPhasePoint)
    (Constraint : Type uConstraint)
    (Multiplier : Type uMultiplier)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (PhysicalState : Type uPhysicalState)
    (QuantumState : Type uQuantumState)
    (Operator : Type uOperator) where
  lagrangianDescription : System → Prop
  momentaIndependentFunctionsOfVelocities : System → Prop
  primaryConstraint : System → Constraint → Prop
  secondaryConstraint : System → Constraint → Prop
  completePrimaryConstraintSet : System → Prop
  weakConstraintEquation : System → Constraint → Prop
  constraintPreserved : System → Constraint → Prop
  consistencyTypeFourOccurs : System → Prop
  phasePointForSystem : System → PhasePoint → Prop
  hamiltonianEvolution :
    System → PhasePoint → PhasePoint → Prop
  constraintSatisfiedAt :
    System → PhasePoint → Constraint → Prop

  hamiltonianDecomposesIntoCanonicalPlusPrimaryTerms : System → Prop
  generalHamiltonEquationHolds : System → Prop
  hamiltonianConstructionFormulaReadout :
    HamiltonianConstructionFormulaReadout System
  firstDegreeHomogeneousInVelocities : System → Prop
  canonicalHamiltonianWeaklyZero : System → Prop
  totalHamiltonianLinearInConstraints : System → Prop
  independentParameterArbitrary : System → Prop

  firstClass : System → Constraint → Prop
  secondClass : System → Constraint → Prop
  multiplierFor : Constraint → Multiplier
  multiplierArbitrary : System → Multiplier → Prop
  multiplierVanishes : System → Multiplier → Prop
  completeConstraintSetClassified : System → Prop
  consistencyConditionsSatisfied : System → Prop
  supplementaryConditionsImposed : System → Prop
  firstClassSetReducedBySupplementaryConditions : System → Prop
  motionFreedomReducedBySupplementaryConditions : System → Prop

  selectedSecondClassFamilyEven : System → Prop
  selectedConstraintBracketMatrixInvertible : System → Prop
  modifiedBracketObeysPoissonLaws : System → Prop
  selectedConstraintsBracketStronglyZero : System → Prop
  modifiedBracketPreservesHamiltonEquations : System → Prop
  effectiveDegreesOfFreedomReduced : System → Prop

  abstractPoissonRelationsSpecified : System → Prop
  poissonBracketResult :
    System → Constraint → Constraint → Constraint → Prop
  arbitraryFirstClassMotionsIntegrable : System → Prop
  solutionOrbitDimensionMatchesFirstClassCount : System → Prop
  regularLagrangianRecoveryAvailable : System → Prop
  generalizedLagrangianRecoveryAvailable : System → Prop

  firstClassFreedomCount : System → FreedomCount
  stateSpecifiedRelativeToForm : System → RelativisticForm → Prop
  formDeformationsGeneratedByFirstClassConstraints :
    System → RelativisticForm → Prop
  additionalGaugeFreedomPresent : System → Prop
  additionalFirstClassConstraintsPresent : System → Prop

  firstClassRelated : System → PhasePoint → PhasePoint → Prop
  represents : PhasePoint → PhysicalState → Prop
  observableValue : Observable → PhasePoint → Value

  poissonBracketsMapToCommutators : System → Prop
  weakConstraintsMapToStateConditions : System → Prop
  operatorOrderingUnambiguous : System → Prop
  quantumConstraintAlgebraConsistent : System → Prop
  allQuantumConstraintsFirstClass : System → Prop
  secondClassConstraintsEliminatedBeforeQuantization : System → Prop
  schrodingerEquationCountMatchesClassicalFreedoms : System → Prop
  commutingTimeVariablesSelected : System → Prop
  normalizedConstraintTimeBrackets : System → Prop
  generalizedHeisenbergEquationsRecovered : System → Prop

  theoryUsesSharedConstraintConsistencyModel :
    DiracConstraintTheory →
      PhysicsLogic.Framework.ConstraintConsistencyCalculationModel
        System PhasePoint Unit Constraint → Prop
  sharedConstraintConsistencyModelRepresentsWorld :
    PhysicsLogic.Framework.ConstraintConsistencyCalculationModel
        System PhasePoint Unit Constraint →
      DiracConstraintWorld → Prop
  theoryAcceptsSharedConstraintConsistencyClaim :
    DiracConstraintTheory →
      PhysicsLogic.Framework.ConstraintConsistencyCalculationModel
        System PhasePoint Unit Constraint →
      PhysicsLogic.Framework.ConstraintConsistencyClaim → Prop
  worldRealizesSharedConstraintConsistencyClaim :
    DiracConstraintWorld →
      PhysicsLogic.Framework.ConstraintConsistencyCalculationModel
        System PhasePoint Unit Constraint →
      PhysicsLogic.Framework.ConstraintConsistencyClaim → Prop

namespace ConstrainedHamiltonianFramework

variable
  {System : Type uSystem}
  {PhasePoint : Type uPhasePoint}
  {Constraint : Type uConstraint}
  {Multiplier : Type uMultiplier}
  {Observable : Type uObservable}
  {Value : Type uValue}
  {PhysicalState : Type uPhysicalState}
  {QuantumState : Type uQuantumState}
  {Operator : Type uOperator}

/--
The paper's statement that the Poisson bracket of two first-class constraints
is again a first-class constraint.  The result relation permits the bracket
to be represented by a linear combination rather than a distinguished
syntactic constraint.
-/
def firstClassBracketsClose
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  ∀ left right,
    framework.firstClass system left →
      framework.firstClass system right →
        ∃ result,
          framework.poissonBracketResult system left right result ∧
            framework.firstClass system result

def atLeastOneFirstClassConstraint
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  ∃ constraint, framework.firstClass system constraint

/-- Sections 2-3: failure of the ordinary Legendre inversion. -/
def SingularLegendreSetup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.lagrangianDescription system ∧
    ¬framework.momentaIndependentFunctionsOfVelocities system ∧
    framework.completePrimaryConstraintSet system

/--
The selected equations-(5)-(11) readout belongs to this singular system and
retains the source formulas rather than only their named Hamiltonian output.
-/
def HamiltonianConstructionSourceFormulaAt
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.hamiltonianConstructionFormulaReadout.selectedSystem = system /\
    framework.hamiltonianConstructionFormulaReadout.SourceFormulaAt

/-- Equations (7)-(11), retained as an explicit variational calculation. -/
def HamiltonianConstructionCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.SingularLegendreSetup system →
    framework.hamiltonianDecomposesIntoCanonicalPlusPrimaryTerms system ∧
      framework.generalHamiltonEquationHolds system ∧
        framework.HamiltonianConstructionSourceFormulaAt system

theorem singular_legendre_data_yield_generalized_hamiltonian_equations
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.SingularLegendreSetup system)
    (calculation : framework.HamiltonianConstructionCalculation system) :
    framework.hamiltonianDecomposesIntoCanonicalPlusPrimaryTerms system ∧
      framework.generalHamiltonEquationHolds system :=
  by
    have outputs := calculation setup
    exact ⟨outputs.1, outputs.2.1⟩

/--
The generalized-Hamiltonian calculation retains the selected equations
(5)-(11) readout, including Dirac's weak/strong distinction.
-/
theorem hamiltonian_construction_retains_equations_five_through_eleven
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.SingularLegendreSetup system)
    (calculation : framework.HamiltonianConstructionCalculation system) :
    framework.HamiltonianConstructionSourceFormulaAt system :=
  (calculation setup).2.2

/-- Section 5: the first-degree homogeneous formulation. -/
def HomogeneousVelocitySetup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.lagrangianDescription system ∧
    framework.firstDegreeHomogeneousInVelocities system

/-- Equations (18)-(21) and the reparameterization argument. -/
def HomogeneousVelocityCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.HomogeneousVelocitySetup system →
    (framework.hamiltonianDecomposesIntoCanonicalPlusPrimaryTerms system →
      framework.canonicalHamiltonianWeaklyZero system ∧
        framework.totalHamiltonianLinearInConstraints system) ∧
    (framework.generalHamiltonEquationHolds system →
      framework.independentParameterArbitrary system)

theorem homogeneous_velocities_make_the_independent_parameter_arbitrary
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HomogeneousVelocitySetup system)
    (decomposition :
      framework.hamiltonianDecomposesIntoCanonicalPlusPrimaryTerms system)
    (hamiltonEquation : framework.generalHamiltonEquationHolds system)
    (calculation : framework.HomogeneousVelocityCalculation system) :
    framework.canonicalHamiltonianWeaklyZero system ∧
      framework.totalHamiltonianLinearInConstraints system ∧
      framework.independentParameterArbitrary system := by
  have outputs := calculation setup
  exact ⟨(outputs.1 decomposition).1, (outputs.1 decomposition).2,
    outputs.2 hamiltonEquation⟩

/-- The noncontradictory branch of the consistency algorithm in section 6. -/
def ConsistencySetup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.completePrimaryConstraintSet system ∧
    (∀ constraint,
      framework.primaryConstraint system constraint →
        framework.constraintPreserved system constraint) ∧
    ¬framework.consistencyTypeFourOccurs system

def FirstClassMultipliersRemainArbitrary
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  ∀ constraint,
    framework.firstClass system constraint →
      framework.multiplierArbitrary system
        (framework.multiplierFor constraint)

def SecondClassMultipliersVanish
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  ∀ constraint,
    framework.secondClass system constraint →
      framework.multiplierVanishes system
        (framework.multiplierFor constraint)

def ConstraintPreservedByHamiltonianEvolution
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (constraint : Constraint) : Prop :=
  ∀ initial final,
    framework.phasePointForSystem system initial →
      framework.phasePointForSystem system final →
        framework.hamiltonianEvolution system initial final →
          framework.constraintSatisfiedAt system initial constraint →
            framework.constraintSatisfiedAt system final constraint

/--
Equations (22)-(33), including the rank argument, as the staged calculation
Dirac actually uses.  The first stage classifies the completed family from the
constraint-linear Hamiltonian and the noncontradictory consistency setup.  The
classification then separates fixed second-class multipliers from arbitrary
first-class ones, and those two results close the consistency conditions.
-/
def ConsistencyClassificationCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  (framework.totalHamiltonianLinearInConstraints system →
      framework.ConsistencySetup system →
        framework.completeConstraintSetClassified system) ∧
    (framework.completeConstraintSetClassified system →
      framework.ConsistencySetup system →
        framework.SecondClassMultipliersVanish system) ∧
    (framework.completeConstraintSetClassified system →
      framework.ConsistencySetup system →
        framework.FirstClassMultipliersRemainArbitrary system) ∧
    (framework.SecondClassMultipliersVanish system →
      framework.FirstClassMultipliersRemainArbitrary system →
        framework.ConsistencySetup system →
          framework.consistencyConditionsSatisfied system)

theorem consistency_separates_fixed_and_arbitrary_multipliers
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system) :
    framework.completeConstraintSetClassified system ∧
      framework.SecondClassMultipliersVanish system ∧
      framework.FirstClassMultipliersRemainArbitrary system ∧
      framework.consistencyConditionsSatisfied system := by
  have classified := calculation.1 constraintLinear setup
  have secondClass := calculation.2.1 classified setup
  have firstClass := calculation.2.2.1 classified setup
  exact
    ⟨classified, secondClass, firstClass,
      calculation.2.2.2 secondClass firstClass setup⟩

def ConstraintCompletionRealizationCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.consistencyConditionsSatisfied system →
    (∀ constraint,
      framework.primaryConstraint system constraint →
        framework.weakConstraintEquation system constraint) ∧
      ∀ constraint,
        framework.weakConstraintEquation system constraint →
          framework.ConstraintPreservedByHamiltonianEvolution
            system constraint

def sharedConstraintDynamics
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) :
    PhysicsLogic.Paradigm.Dynamics.Dynamics PhasePoint Unit where
  evolves := fun _ initial final =>
    framework.hamiltonianEvolution system initial final

def toConstraintConsistencyCompletionContext
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint) :
    PhysicsLogic.Framework.ConstraintConsistencyCompletionContext
      System PhasePoint Unit Constraint where
  selectedSystem := system
  selectedHamiltonianDynamics := framework.sharedConstraintDynamics system
  selectedPrimaryConstraint := primaryConstraint
  selectedPrimaryConstraintFamily := framework.primaryConstraint system
  selectedCompletedConstraintFamily := framework.weakConstraintEquation system
  selectedHamiltonianDynamicsAt := fun system dynamics =>
    dynamics = framework.sharedConstraintDynamics system ∧
      framework.totalHamiltonianLinearInConstraints system
  selectedPrimaryConstraintFamilyAt := fun system family =>
    family = framework.primaryConstraint system
  selectedCompletedConstraintFamilyAt := fun system family =>
    family = framework.weakConstraintEquation system
  stateForSystem := framework.phasePointForSystem
  constraintSatisfiedAt := framework.constraintSatisfiedAt
  contradictoryConsistencyConditionAt := fun system _ _ =>
    framework.consistencyTypeFourOccurs system

def sharedConstraintConsistencyModel
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint) :
    PhysicsLogic.Framework.ConstraintConsistencyCalculationModel
      System PhasePoint Unit Constraint :=
  (framework.toConstraintConsistencyCompletionContext system primaryConstraint
    |>.calculationModel)

theorem constraint_consistency_model_retains_paper_semantics
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint) :
    (framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.SelectedConstraintConsistencySemanticsAt
        (framework.sharedConstraintConsistencyModel system primaryConstraint)) :=
  rfl

/--
Dirac's constraint-linear Hamiltonian, an indexed primary constraint, and the
non-type-IV branch realize exactly the pre-completion shared setup. No weak
completion or preservation result is used here.
-/
theorem dirac_inputs_realize_shared_selected_consistency_setup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.SelectedConstraintConsistencySetupAt
        (framework.sharedConstraintConsistencyModel system primaryConstraint) :=
  ⟨⟨rfl,
      ⟨⟨⟨rfl, constraintLinear⟩, rfl, rfl⟩, primary⟩⟩,
    setup.2.2⟩

/--
Dirac's interpretation distinguishes the shared consistency calculation, his
generalized Hamiltonian theory, and the selected singular Lagrangian system.

Primary-source anchors: sections 2-3 for singular Legendre data and sections
5-6 for the constraint-linear Hamiltonian, consistency classification, weak
constraint completion, and preservation.
-/
def toConstraintConsistencyInterpretation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator) :
    PhysicsLogic.Framework.ConstraintConsistencyInterpretation
      DiracConstraintTheory DiracConstraintWorld
        System PhasePoint Unit Constraint where
  theoryUsesConstraintModel := fun theory model =>
    framework.theoryUsesSharedConstraintConsistencyModel theory model
  constraintModelRepresentsWorld := fun model world =>
    framework.sharedConstraintConsistencyModelRepresentsWorld model world
  theoryClaim :=
    framework.theoryAcceptsSharedConstraintConsistencyClaim
  physicalClaim :=
    framework.worldRealizesSharedConstraintConsistencyClaim

theorem consistency_classification_realizes_shared_completion
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system)
    (realization :
      framework.ConstraintCompletionRealizationCalculation system) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.ConsistencyCompletionCalculationAt
        (framework.sharedConstraintConsistencyModel system primaryConstraint) := by
  intro sharedSetup noContradiction
  have classified :=
    framework.consistency_separates_fixed_and_arbitrary_multipliers
      system sharedSetup.1.1.2 setup calculation
  have realized := realization classified.2.2.2
  refine ⟨realized.1, ?_⟩
  intro constraint completed time initial final initialState finalState
      evolution initialSatisfaction
  exact
    realized.2 constraint completed initial final initialState
      finalState evolution initialSatisfaction

theorem dirac_inputs_make_shared_consistency_route_applicable
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system)
    (realization :
      framework.ConstraintCompletionRealizationCalculation system) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.ConstraintConsistencyRouteApplicableAt
        (framework.sharedConstraintConsistencyModel system primaryConstraint) := by
  let shared :=
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
  have selectedSetup :=
    framework.dirac_inputs_realize_shared_selected_consistency_setup
      system primaryConstraint constraintLinear primary setup
  have sharedCalculation :=
    framework.consistency_classification_realizes_shared_completion
      system primaryConstraint setup calculation realization
  exact
    shared.setup_and_calculation_make_consistency_route_applicable
      selectedSetup.1 selectedSetup.2 sharedCalculation

/--
Dirac's typed source derivation retains the constraint-linear Hamiltonian, an
actual primary constraint, the non-type-IV setup, and the iterative
classification-and-completion calculation.
-/
def diracConstraintConsistencyDerivationObtains
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint) :
    DiracConstraintConsistencyDerivation -> Prop
  | .iterativeWeakConstraintCompletion =>
      framework.totalHamiltonianLinearInConstraints system /\
        framework.primaryConstraint system primaryConstraint /\
          framework.ConsistencySetup system /\
            framework.ConsistencyClassificationCalculation system /\
              framework.ConstraintCompletionRealizationCalculation system

/--
Original pp. 133, 135-136, especially equations (22)-(25): Dirac's
constraint-linear Hamiltonian and iterative consistency calculation
realize the ordinary structural explanation of why the complete weak family
contains every primary constraint and remains preserved. Classification and
gauge interpretation are not part of the shared explanation.
-/
theorem dirac_source_inputs_realize_structural_constraint_consistency_completion
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system)
    (realization :
      framework.ConstraintCompletionRealizationCalculation system) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.DirectStructuralConstraintConsistencyCompletionExplanationAt
        (framework.sharedConstraintConsistencyModel system primaryConstraint) := by
  exact
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.applicable_route_realizes_structural_constraint_consistency_completion
        (framework.sharedConstraintConsistencyModel system primaryConstraint)
        (framework.dirac_inputs_make_shared_consistency_route_applicable
          system primaryConstraint constraintLinear primary setup calculation
            realization)

/--
Dirac's typed iterative weak-constraint derivation refines the ordinary
explanation without identifying it with Anderson-Bergmann's covariant route.
-/
theorem
    dirac_source_inputs_realize_source_structural_constraint_consistency_completion
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system)
    (realization :
      framework.ConstraintCompletionRealizationCalculation system) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
        (framework.sharedConstraintConsistencyModel system primaryConstraint)
        .iterativeWeakConstraintCompletion
        (framework.diracConstraintConsistencyDerivationObtains
          system primaryConstraint) := by
  exact
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.source_derivation_and_applicable_route_realize_source_structural_constraint_consistency_completion
        (framework.sharedConstraintConsistencyModel system primaryConstraint)
        DiracConstraintConsistencyDerivation.iterativeWeakConstraintCompletion
        (framework.diracConstraintConsistencyDerivationObtains
          system primaryConstraint)
        ⟨constraintLinear, primary, setup, calculation, realization⟩
        (framework.dirac_inputs_make_shared_consistency_route_applicable
          system primaryConstraint constraintLinear primary setup calculation
            realization)

theorem dirac_consistency_route_realizes_shared_constraint_completion
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system)
    (realization :
      framework.ConstraintCompletionRealizationCalculation system) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.EstablishedConstraintConsistencyAt
        (framework.sharedConstraintConsistencyModel system primaryConstraint) :=
  framework.toConstraintConsistencyCompletionContext system primaryConstraint
    |>.applicable_route_establishes_constraint_consistency
      (framework.dirac_inputs_make_shared_consistency_route_applicable
        system primaryConstraint constraintLinear primary setup calculation
          realization)

/--
Original pp. 133, 135-136, especially equations (22)-(25), reach the direct
shared stopping point: the selected Hamiltonian dynamics and primary family
produce a noncontradictory completed family that includes and preserves every
primary constraint. Gauge classification remains paper-local.
-/
theorem dirac_consistency_route_exhibits_nonvacuous_shared_constraint_completion
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system)
    (realization :
      framework.ConstraintCompletionRealizationCalculation system) :
    framework.sharedConstraintConsistencyModel system primaryConstraint
      |>.NonvacuousConstraintConsistencyCompletionAt :=
  framework.toConstraintConsistencyCompletionContext system primaryConstraint
    |>.established_consistency_exhibits_nonvacuous_constraint_consistency_completion
      (framework.dirac_consistency_route_realizes_shared_constraint_completion
        system primaryConstraint constraintLinear primary setup calculation
          realization)

/--
Dirac's indexed primary constraint `phi_m` is not merely a witness that the
family is nonempty: the selected member enters the complete weak constraint
family and remains satisfied under the Hamiltonian evolution.

Primary-source anchors: pp. 133, 135-136, especially equations (22)-(25).
-/
theorem selected_dirac_primary_constraint_is_completed_and_preserved
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (established :
      framework.toConstraintConsistencyCompletionContext
          system primaryConstraint
        |>.EstablishedConstraintConsistencyAt
          (framework.sharedConstraintConsistencyModel
            system primaryConstraint)) :
    framework.primaryConstraint system primaryConstraint /\
      framework.weakConstraintEquation system primaryConstraint /\
        framework.ConstraintPreservedByHamiltonianEvolution
          system primaryConstraint := by
  have retained :=
    framework.toConstraintConsistencyCompletionContext
        system primaryConstraint
      |>.established_consistency_completes_and_preserves_selected_primary_constraint
        established
  rcases retained with ⟨primary, completed, preserved⟩
  refine ⟨primary, completed, ?_⟩
  intro initial final initialState finalState evolution initialSatisfaction
  exact preserved () initial final initialState finalState evolution
    initialSatisfaction

/--
The paper-local interpretation grounds the exact shared model through Dirac's
inhabited, non-type-IV primary setup, independently of the consistency
calculation and all completion outputs.
-/
theorem dirac_constraint_consistency_model_inputs_establish_theory_model_grounding
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system)
    (theoryUse :
      framework.theoryUsesSharedConstraintConsistencyModel
        .generalizedHamiltonianTheory
          (framework.sharedConstraintConsistencyModel system primaryConstraint))
    (worldRepresentation :
      framework.sharedConstraintConsistencyModelRepresentsWorld
        (framework.sharedConstraintConsistencyModel system primaryConstraint)
          .selectedSingularLagrangianSystem)
    (theoryTransfer :
      forall claim,
        (framework.toConstraintConsistencyCompletionContext
            system primaryConstraint
          |>.ConstraintConsistencyClaimHoldsAt
            (framework.sharedConstraintConsistencyModel
              system primaryConstraint) claim) ->
          framework.theoryAcceptsSharedConstraintConsistencyClaim
            .generalizedHamiltonianTheory
              (framework.sharedConstraintConsistencyModel
                system primaryConstraint) claim)
    (worldTransfer :
      forall claim,
        (framework.toConstraintConsistencyCompletionContext
            system primaryConstraint
          |>.ConstraintConsistencyClaimHoldsAt
            (framework.sharedConstraintConsistencyModel
              system primaryConstraint) claim) ->
          framework.worldRealizesSharedConstraintConsistencyClaim
            .selectedSingularLagrangianSystem
              (framework.sharedConstraintConsistencyModel
                system primaryConstraint) claim) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.TheoryModelGroundingAt
        framework.toConstraintConsistencyInterpretation
        .generalizedHamiltonianTheory
        .selectedSingularLagrangianSystem
        (framework.sharedConstraintConsistencyModel system primaryConstraint) :=
  framework.toConstraintConsistencyCompletionContext system primaryConstraint
    |>.theory_model_inputs_establish_grounding
      framework.toConstraintConsistencyInterpretation
        (framework.dirac_inputs_realize_shared_selected_consistency_setup
          system primaryConstraint constraintLinear primary setup)
          theoryUse worldRepresentation theoryTransfer worldTransfer

theorem dirac_consistency_route_establishes_theory_model_grounded_completion
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (setup : framework.ConsistencySetup system)
    (calculation :
      framework.ConsistencyClassificationCalculation system)
    (realization :
      framework.ConstraintCompletionRealizationCalculation system)
    (grounding :
      framework.toConstraintConsistencyCompletionContext
          system primaryConstraint
        |>.TheoryModelGroundingAt
          framework.toConstraintConsistencyInterpretation
            .generalizedHamiltonianTheory
              .selectedSingularLagrangianSystem
                (framework.sharedConstraintConsistencyModel
                  system primaryConstraint)) :
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.TheoryModelGroundedConstraintConsistencyAt
        framework.toConstraintConsistencyInterpretation
        .generalizedHamiltonianTheory
        .selectedSingularLagrangianSystem
        (framework.sharedConstraintConsistencyModel system primaryConstraint) := by
  have established :=
    framework.dirac_consistency_route_realizes_shared_constraint_completion
      system primaryConstraint constraintLinear primary setup calculation
        realization
  exact
    framework.toConstraintConsistencyCompletionContext system primaryConstraint
      |>.established_consistency_and_grounding_establish_theory_model_grounded_consistency
        framework.toConstraintConsistencyInterpretation
        established
        grounding

theorem grounded_dirac_consistency_transfers_every_shared_claim
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (primaryConstraint : Constraint)
    (grounded :
      framework.toConstraintConsistencyCompletionContext
          system primaryConstraint
        |>.TheoryModelGroundedConstraintConsistencyAt
          framework.toConstraintConsistencyInterpretation
          .generalizedHamiltonianTheory
          .selectedSingularLagrangianSystem
          (framework.sharedConstraintConsistencyModel
            system primaryConstraint)) :
    ∀ claim : PhysicsLogic.Framework.ConstraintConsistencyClaim,
      ((framework.toConstraintConsistencyCompletionContext
          system primaryConstraint
          |>.toTheoryModelContext
            framework.toConstraintConsistencyInterpretation)
          |>.theoryEntails
            (PhysicsLogic.Framework.constraintConsistencyTheoryAt
              DiracConstraintTheory.generalizedHamiltonianTheory
              (framework.sharedConstraintConsistencyModel
                system primaryConstraint))
            claim ()) ∧
        ((framework.toConstraintConsistencyCompletionContext
          system primaryConstraint
          |>.toTheoryModelContext
            framework.toConstraintConsistencyInterpretation)
          |>.trueIn
            (PhysicsLogic.Framework.constraintConsistencyWorldAt
              DiracConstraintWorld.selectedSingularLagrangianSystem
              (framework.sharedConstraintConsistencyModel
                system primaryConstraint))
            claim ()) :=
  framework.toConstraintConsistencyCompletionContext system primaryConstraint
    |>.grounded_consistency_transfers_complete_route_to_theory_and_world
      grounded

/-- Section 7: added conditions can reduce the arbitrary motions. -/
def SupplementaryConditionCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.supplementaryConditionsImposed system →
    (framework.completeConstraintSetClassified system →
      framework.firstClassSetReducedBySupplementaryConditions system) ∧
    (framework.FirstClassMultipliersRemainArbitrary system →
      framework.motionFreedomReducedBySupplementaryConditions system)

theorem supplementary_conditions_can_reduce_first_class_freedoms
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (supplementary : framework.supplementaryConditionsImposed system)
    (classified : framework.completeConstraintSetClassified system)
    (firstClassFree :
      framework.FirstClassMultipliersRemainArbitrary system)
    (calculation : framework.SupplementaryConditionCalculation system) :
    framework.firstClassSetReducedBySupplementaryConditions system ∧
      framework.motionFreedomReducedBySupplementaryConditions system := by
  have outputs := calculation supplementary
  exact ⟨outputs.1 classified, outputs.2 firstClassFree⟩

/-- The invertibility and parity data required by equation (36). -/
def ModifiedBracketSetup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.selectedSecondClassFamilyEven system ∧
    framework.selectedConstraintBracketMatrixInvertible system

/-- Section 8 and the Appendix: the modified-bracket calculation. -/
def ModifiedBracketCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.ModifiedBracketSetup system →
    (framework.completeConstraintSetClassified system →
      framework.modifiedBracketObeysPoissonLaws system ∧
        framework.selectedConstraintsBracketStronglyZero system ∧
        framework.effectiveDegreesOfFreedomReduced system) ∧
    (framework.generalHamiltonEquationHolds system →
      framework.modifiedBracketPreservesHamiltonEquations system)

theorem modified_bracket_eliminates_selected_second_class_constraints
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.ModifiedBracketSetup system)
    (classified : framework.completeConstraintSetClassified system)
    (hamiltonEquation : framework.generalHamiltonEquationHolds system)
    (calculation : framework.ModifiedBracketCalculation system) :
    framework.modifiedBracketObeysPoissonLaws system ∧
      framework.selectedConstraintsBracketStronglyZero system ∧
      framework.modifiedBracketPreservesHamiltonEquations system ∧
      framework.effectiveDegreesOfFreedomReduced system := by
  have outputs := calculation setup
  exact ⟨(outputs.1 classified).1, (outputs.1 classified).2.1,
    outputs.2 hamiltonEquation, (outputs.1 classified).2.2⟩

/-- Section 9 starts directly from brackets, constraints, and a Hamiltonian. -/
def HamiltonianStartingSetup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.abstractPoissonRelationsSpecified system ∧
    framework.completePrimaryConstraintSet system ∧
    framework.atLeastOneFirstClassConstraint system ∧
    framework.totalHamiltonianLinearInConstraints system

/--
Journal p. 141, equation (43): weak equality, representation by the selected
constraint family, and Poisson's identity close the first-class family. This
contract stops before the p. 142 integrability and orbit-dimension argument.
-/
def FirstClassPoissonIdentityClosureCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.HamiltonianStartingSetup system →
    framework.firstClassBracketsClose system

/--
Section 9's broader calculation, split at the paper's logical boundaries:
equation (43) closes the first-class brackets, closure gives integrable
arbitrary motions, and integrability gives the solution-orbit count.
-/
def HamiltonianStartingCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  (framework.HamiltonianStartingSetup system →
      framework.firstClassBracketsClose system) ∧
    (framework.HamiltonianStartingSetup system →
      framework.firstClassBracketsClose system →
        framework.arbitraryFirstClassMotionsIntegrable system) ∧
    (framework.HamiltonianStartingSetup system →
      framework.arbitraryFirstClassMotionsIntegrable system →
        framework.solutionOrbitDimensionMatchesFirstClassCount system)

/-- The broader section-9 calculation contains the p. 141 closure step. -/
theorem hamiltonian_starting_calculation_supplies_poisson_identity_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.FirstClassPoissonIdentityClosureCalculation system :=
  fun setup => calculation.1 setup

/--
Raw source premises for Dirac 1950 journal p. 141. The section-9 canonical
setup and equation-(43) closure calculation remain separate; no shared route,
established closure, integrability, orbit result, or gauge interpretation is
stored.
-/
def DiracCanonicalGeneratorBracketDerivationObtains
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) :
    DiracCanonicalGeneratorBracketDerivation → Prop
  | .poissonIdentityAndWeakConstraintRepresentative =>
      framework.HamiltonianStartingSetup system ∧
        framework.FirstClassPoissonIdentityClosureCalculation system

theorem first_class_constraint_flows_form_integrable_solution_orbits
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.firstClassBracketsClose system ∧
      framework.arbitraryFirstClassMotionsIntegrable system ∧
      framework.solutionOrbitDimensionMatchesFirstClassCount system := by
  have closure := calculation.1 setup
  have integrable := calculation.2.1 setup closure
  exact ⟨closure, integrable, calculation.2.2 setup integrable⟩

/--
Shared view of section 9's first-class bracket calculation.  The later
integrability, orbit-dimension, relativistic-form, and gauge claims remain
paper-local.
-/
def toCanonicalGeneratorBracketClosureContext
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) :
    PhysicsLogic.Framework.CanonicalGeneratorBracketClosureContext
      System Constraint where
  selectedSystem := system
  selectedGeneratorFamily := framework.firstClass system
  selectedBracketResult := framework.poissonBracketResult system
  selectedCanonicalSystem := framework.HamiltonianStartingSetup
  selectedAdmissibleGeneratorFamilyAt := fun system family =>
    family = framework.firstClass system
  selectedBracketResultAt := fun system bracket =>
    bracket = framework.poissonBracketResult system

def diracBracketCalculationModel
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) :
    PhysicsLogic.Framework.CanonicalGeneratorBracketCalculationModel
      System Constraint :=
  (framework.toCanonicalGeneratorBracketClosureContext system).selectedModel

theorem dirac_bracket_model_retains_paper_semantics
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.SelectedCanonicalGeneratorBracketSemanticsAt
        (framework.diracBracketCalculationModel system) :=
  rfl

theorem hamiltonian_starting_calculation_realizes_shared_bracket_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.BracketClosureCalculationAt
        (framework.diracBracketCalculationModel system) := by
  intro sharedSetup
  exact
    ⟨sharedSetup.2.1.2.2.1,
      calculation.1 sharedSetup.2.1⟩

/-- Dirac's equation-(43) calculation realizes only the shared closure data. -/
theorem poisson_identity_calculation_realizes_shared_bracket_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (calculation :
      framework.FirstClassPoissonIdentityClosureCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.BracketClosureCalculationAt
        (framework.diracBracketCalculationModel system) := by
  intro sharedSetup
  exact
    ⟨sharedSetup.2.1.2.2.1, calculation sharedSetup.2.1⟩

theorem dirac_inputs_make_shared_bracket_route_applicable
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.CanonicalGeneratorBracketRouteApplicableAt
        (framework.diracBracketCalculationModel system) := by
  have sharedSetup :
      framework.toCanonicalGeneratorBracketClosureContext system
        |>.CanonicalGeneratorSetupAt
          (framework.diracBracketCalculationModel system) :=
    ⟨framework.dirac_bracket_model_retains_paper_semantics system,
      setup, rfl, rfl⟩
  exact
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.setup_and_calculation_make_bracket_route_applicable
        sharedSetup
        (framework
          |>.hamiltonian_starting_calculation_realizes_shared_bracket_closure
            system calculation)

/--
The p. 141 canonical setup and Poisson-identity calculation execute directly
into the common applicable bracket route without the later integrability and
orbit-dimension outputs.
-/
theorem poisson_identity_first_class_inputs_make_shared_bracket_route_applicable
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation :
      framework.FirstClassPoissonIdentityClosureCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.CanonicalGeneratorBracketRouteApplicableAt
        (framework.diracBracketCalculationModel system) := by
  have sharedSetup :
      framework.toCanonicalGeneratorBracketClosureContext system
        |>.CanonicalGeneratorSetupAt
          (framework.diracBracketCalculationModel system) :=
    ⟨framework.dirac_bracket_model_retains_paper_semantics system,
      setup, rfl, rfl⟩
  exact
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.setup_and_calculation_make_bracket_route_applicable
        sharedSetup
        (framework.poisson_identity_calculation_realizes_shared_bracket_closure
          system calculation)

theorem first_class_constraints_realize_shared_bracket_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.EstablishedCanonicalGeneratorBracketClosureAt
        (framework.diracBracketCalculationModel system) :=
  framework.toCanonicalGeneratorBracketClosureContext system
    |>.applicable_route_establishes_canonical_generator_bracket_closure
      (framework.dirac_inputs_make_shared_bracket_route_applicable
        system setup calculation)

/--
Dirac's section 9 argument on journal p. 141, around equation (43), begins
with at least one first-class constraint and proves that the Poisson bracket
of two first-class constraints has a first-class representative. This direct
projection exposes that inhabited pairwise closure at Dirac's exact retained
model. It stops before the p. 142 integrability argument, orbit-dimension
count, and any gauge interpretation.
-/
theorem
    first_class_constraints_exhibit_nonvacuous_shared_bracket_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.diracBracketCalculationModel system
      |>.NonvacuousCanonicalGeneratorBracketClosureAt :=
  framework.toCanonicalGeneratorBracketClosureContext system
    |>.established_bracket_closure_exhibits_nonvacuous_canonical_generator_bracket_closure
      (framework.first_class_constraints_realize_shared_bracket_closure
        system setup calculation)

/--
Journal pp. 135-136 complete the weak constraint family, while p. 141,
equation (43), separately closes its first-class Poisson representatives.
The selected generator belongs to the completed family, but no gauge-state
identification, modified bracket, orbit integrability, or quantization rule
is silently promoted into the shared composition.
-/
def completedConstraintFirstClassGeneratorHandoff
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (primaryConstraint selectedGenerator : Constraint) :
    PhysicsLogic.Framework.CompletedConstraintGeneratorHandoff
      System PhasePoint Unit Constraint Constraint where
  consistencyModel :=
    framework.sharedConstraintConsistencyModel system primaryConstraint
  generatorModel := framework.diracBracketCalculationModel system
  selectedGenerator := selectedGenerator
  completedConstraintSupportsGeneratorAt := fun constraint generator =>
    framework.weakConstraintEquation system constraint /\
      framework.weakConstraintEquation system generator /\
        framework.firstClass system generator
  derivationOrder := .completedConstraintsThenFirstClassClosure
  paperLocalConsistencyDerivationAt := fun candidate =>
    candidate = system /\
      framework.ConsistencySetup system /\
        framework.ConsistencyClassificationCalculation system /\
          framework.ConstraintCompletionRealizationCalculation system
  paperLocalGeneratorClosureDerivationAt := fun generator =>
    generator = selectedGenerator /\
      framework.HamiltonianStartingSetup system /\
        framework.FirstClassPoissonIdentityClosureCalculation system
  paperLocalHamiltonianBracketDerivationAt := fun _ _ => False

/--
The completion-first handoff retains the selected weak representative and
equation-(43) Poisson-identity calculation, without requiring the unrelated
Hamiltonian-bracket compatibility used by Anderson and Bergmann.
-/
def diracConstraintGeneratorHandoffDerivationObtains
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (primaryConstraint selectedGenerator : Constraint) :
    DiracConstraintGeneratorHandoffDerivation -> Prop
  | .iterativeWeakConstraintCompletionThenPoissonIdentityFirstClassClosure =>
      framework.totalHamiltonianLinearInConstraints system /\
        framework.primaryConstraint system primaryConstraint /\
          framework.ConsistencySetup system /\
            framework.ConsistencyClassificationCalculation system /\
              framework.ConstraintCompletionRealizationCalculation system /\
                framework.HamiltonianStartingSetup system /\
                  framework.FirstClassPoissonIdentityClosureCalculation
                      system /\
                    framework.weakConstraintEquation
                        system selectedGenerator /\
                      framework.firstClass system selectedGenerator

/--
The completed weak family and the independently executed equation-(43)
calculation realize Dirac's actual completion-first constrained-generator
composition. The source-specific calculation stops before integrability and
does not reinterpret first-class motion as physical gauge identification.
-/
theorem completed_weak_constraints_and_poisson_identity_realize_composed_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (primaryConstraint selectedGenerator : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (consistencySetup : framework.ConsistencySetup system)
    (consistencyCalculation :
      framework.ConsistencyClassificationCalculation system)
    (completionCalculation :
      framework.ConstraintCompletionRealizationCalculation system)
    (generatorSetup : framework.HamiltonianStartingSetup system)
    (poissonIdentityCalculation :
      framework.FirstClassPoissonIdentityClosureCalculation system)
    (selectedGeneratorCompleted :
      framework.weakConstraintEquation system selectedGenerator)
    (selectedGeneratorFirstClass :
      framework.firstClass system selectedGenerator) :
    (framework.completedConstraintFirstClassGeneratorHandoff
      system primaryConstraint selectedGenerator)
        |>.NonvacuousCompletedConstraintGeneratorClosureAt := by
  have completion :=
    framework.dirac_consistency_route_exhibits_nonvacuous_shared_constraint_completion
      system primaryConstraint constraintLinear primary consistencySetup
        consistencyCalculation completionCalculation
  have generatorRoute :=
    framework.poisson_identity_first_class_inputs_make_shared_bracket_route_applicable
      system generatorSetup poissonIdentityCalculation
  have generatorClosure :=
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.established_bracket_closure_exhibits_nonvacuous_canonical_generator_bracket_closure
        (framework.toCanonicalGeneratorBracketClosureContext system
          |>.applicable_route_establishes_canonical_generator_bracket_closure
            generatorRoute)
  have completedPrimary :
      framework.weakConstraintEquation system primaryConstraint :=
    completion.2.2.2.2.2.1 primaryConstraint primary
  refine
    PhysicsLogic.Framework.CompletedConstraintGeneratorHandoff.completion_handoff_and_generator_closure_realize_composition
      (framework.completedConstraintFirstClassGeneratorHandoff
        system primaryConstraint selectedGenerator)
      completion ?_ generatorClosure
  exact ⟨⟨rfl, completedPrimary, selectedGeneratorFirstClass,
      completedPrimary, selectedGeneratorCompleted, selectedGeneratorFirstClass⟩,
        ⟨rfl, consistencySetup, consistencyCalculation, completionCalculation⟩,
          rfl, generatorSetup, poissonIdentityCalculation⟩

/--
Dirac's selected section-9 setup and first-class bracket calculation realize
the shared structural explanation of nonempty pairwise closure. The theorem
adds no gauge interpretation, Hamiltonian closure, or integrability claim.
-/
theorem first_class_constraints_realize_structural_bracket_closure_explanation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
        (framework.diracBracketCalculationModel system) :=
  framework.toCanonicalGeneratorBracketClosureContext system
    |>.applicable_route_realizes_structural_canonical_generator_bracket_closure
      (framework.dirac_inputs_make_shared_bracket_route_applicable
        system setup calculation)

/--
Dirac's exact equation-(43) derivation realizes a source-sensitive explanation
of first-class bracket closure. The theorem consumes neither the broader
integrability calculation nor an established shared endpoint.
-/
theorem
    poisson_identity_first_class_inputs_realize_source_structural_bracket_closure_explanation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation :
      framework.FirstClassPoissonIdentityClosureCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
        (framework.diracBracketCalculationModel system)
        .poissonIdentityAndWeakConstraintRepresentative
        (framework.DiracCanonicalGeneratorBracketDerivationObtains system) := by
  have sourceRealized :
      framework.DiracCanonicalGeneratorBracketDerivationObtains system
        .poissonIdentityAndWeakConstraintRepresentative :=
    ⟨setup, calculation⟩
  exact
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.source_derivation_and_applicable_route_realize_source_structural_canonical_generator_bracket_closure
        .poissonIdentityAndWeakConstraintRepresentative
        (framework.DiracCanonicalGeneratorBracketDerivationObtains system)
        sourceRealized
        (framework
          |>.poisson_identity_first_class_inputs_make_shared_bracket_route_applicable
            system setup calculation)

/--
Dirac's actual source-local consistency, Poisson-identity, and
completion-first handoff derivations remain independent in the composed
framework; no Hamiltonian-bracket compatibility is assumed or concluded.
-/
theorem
    completed_weak_constraints_and_poisson_identity_realize_source_sensitive_composed_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (primaryConstraint selectedGenerator : Constraint)
    (constraintLinear :
      framework.totalHamiltonianLinearInConstraints system)
    (primary : framework.primaryConstraint system primaryConstraint)
    (consistencySetup : framework.ConsistencySetup system)
    (consistencyCalculation :
      framework.ConsistencyClassificationCalculation system)
    (completionCalculation :
      framework.ConstraintCompletionRealizationCalculation system)
    (generatorSetup : framework.HamiltonianStartingSetup system)
    (poissonIdentityCalculation :
      framework.FirstClassPoissonIdentityClosureCalculation system)
    (selectedGeneratorCompleted :
      framework.weakConstraintEquation system selectedGenerator)
    (selectedGeneratorFirstClass :
      framework.firstClass system selectedGenerator) :
    (framework.completedConstraintFirstClassGeneratorHandoff
      system primaryConstraint selectedGenerator)
        |>.SourceSensitiveCompletedConstraintGeneratorClosureAt
          (framework.toConstraintConsistencyCompletionContext
            system primaryConstraint)
          (framework.toCanonicalGeneratorBracketClosureContext system)
          .iterativeWeakConstraintCompletion
          (framework.diracConstraintConsistencyDerivationObtains
            system primaryConstraint)
          .poissonIdentityAndWeakConstraintRepresentative
          (framework.DiracCanonicalGeneratorBracketDerivationObtains system)
          .iterativeWeakConstraintCompletionThenPoissonIdentityFirstClassClosure
          (framework.diracConstraintGeneratorHandoffDerivationObtains
            system primaryConstraint selectedGenerator) := by
  have composed :=
    framework
      |>.completed_weak_constraints_and_poisson_identity_realize_composed_closure
        system primaryConstraint selectedGenerator constraintLinear primary
          consistencySetup consistencyCalculation completionCalculation
            generatorSetup poissonIdentityCalculation
              selectedGeneratorCompleted selectedGeneratorFirstClass
  exact
    (framework.completedConstraintFirstClassGeneratorHandoff
      system primaryConstraint selectedGenerator)
        |>.source_explanations_and_handoff_derivation_realize_source_sensitive_constraint_generator_composition
          (framework.toConstraintConsistencyCompletionContext
            system primaryConstraint)
          (framework.toCanonicalGeneratorBracketClosureContext system)
          DiracConstraintConsistencyDerivation.iterativeWeakConstraintCompletion
          (framework.diracConstraintConsistencyDerivationObtains
            system primaryConstraint)
          DiracCanonicalGeneratorBracketDerivation.poissonIdentityAndWeakConstraintRepresentative
          (framework.DiracCanonicalGeneratorBracketDerivationObtains system)
          DiracConstraintGeneratorHandoffDerivation.iterativeWeakConstraintCompletionThenPoissonIdentityFirstClassClosure
          (framework.diracConstraintGeneratorHandoffDerivationObtains
            system primaryConstraint selectedGenerator)
          composed
          (framework.constraint_consistency_model_retains_paper_semantics
            system primaryConstraint)
          (framework.dirac_bracket_model_retains_paper_semantics system)
          (framework
            |>.dirac_source_inputs_realize_source_structural_constraint_consistency_completion
              system primaryConstraint constraintLinear primary
                consistencySetup consistencyCalculation completionCalculation)
          (framework
            |>.poisson_identity_first_class_inputs_realize_source_structural_bracket_closure_explanation
              system generatorSetup poissonIdentityCalculation)
          ⟨constraintLinear, primary, consistencySetup,
            consistencyCalculation, completionCalculation, generatorSetup,
              poissonIdentityCalculation, selectedGeneratorCompleted,
                selectedGeneratorFirstClass⟩

/--
Section 9's abstract Hamiltonian setup supplies the theory/model and
model/world bridges for the selected first-class bracket calculation.
-/
def toCanonicalGeneratorBracketInterpretation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) :
    PhysicsLogic.Framework.CanonicalGeneratorBracketInterpretation
      DiracGeneratorTheory DiracGeneratorWorld System Constraint where
  theoryUsesBracketModel := fun theory model =>
    theory = .generalizedFirstClassHamiltonianTheory ∧
      (framework.toCanonicalGeneratorBracketClosureContext system
        |>.CanonicalGeneratorSetupAt model)
  bracketModelRepresentsWorld := fun model world =>
    world = .selectedFirstClassHamiltonianSystem ∧
      (framework.toCanonicalGeneratorBracketClosureContext system
        |>.CanonicalGeneratorSetupAt model)
  theoryClaim := fun _ model claim =>
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.BracketClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.BracketClaimHoldsAt model claim

theorem dirac_bracket_model_inputs_establish_theory_model_grounding
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.TheoryModelGroundingAt
        (framework.toCanonicalGeneratorBracketInterpretation system)
        .generalizedFirstClassHamiltonianTheory
        .selectedFirstClassHamiltonianSystem
        (framework.diracBracketCalculationModel system) := by
  apply
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.theory_model_inputs_establish_grounding
        (framework.toCanonicalGeneratorBracketInterpretation system)
  · exact
      ⟨framework.dirac_bracket_model_retains_paper_semantics system,
        setup, rfl, rfl⟩
  · exact
      ⟨rfl, framework.dirac_bracket_model_retains_paper_semantics system,
        setup, rfl, rfl⟩
  · exact
      ⟨rfl, framework.dirac_bracket_model_retains_paper_semantics system,
        setup, rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem dirac_first_class_brackets_establish_grounded_shared_closure
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation : framework.HamiltonianStartingCalculation system) :
    framework.toCanonicalGeneratorBracketClosureContext system
      |>.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
        (framework.toCanonicalGeneratorBracketInterpretation system)
        .generalizedFirstClassHamiltonianTheory
        .selectedFirstClassHamiltonianSystem
        (framework.diracBracketCalculationModel system) :=
  framework.toCanonicalGeneratorBracketClosureContext system
    |>.established_bracket_closure_and_grounding_establish_grounded_closure
      (framework.first_class_constraints_realize_shared_bracket_closure
        system setup calculation)
      (framework
        |>.dirac_bracket_model_inputs_establish_theory_model_grounding
          system setup)

theorem grounded_dirac_bracket_closure_transfers_every_shared_claim
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (grounded :
      framework.toCanonicalGeneratorBracketClosureContext system
        |>.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
          (framework.toCanonicalGeneratorBracketInterpretation system)
          .generalizedFirstClassHamiltonianTheory
          .selectedFirstClassHamiltonianSystem
          (framework.diracBracketCalculationModel system)) :
    ∀ claim,
      (framework.toCanonicalGeneratorBracketClosureContext system
        |>.toTheoryModelContext
          (framework.toCanonicalGeneratorBracketInterpretation system)
        |>.theoryEntails
          (PhysicsLogic.Framework.CanonicalGeneratorBracketClosureContext.bracketTheoryAt
            DiracGeneratorTheory.generalizedFirstClassHamiltonianTheory
            (framework.diracBracketCalculationModel system))
          claim ()) ∧
        (framework.toCanonicalGeneratorBracketClosureContext system
          |>.toTheoryModelContext
            (framework.toCanonicalGeneratorBracketInterpretation system)
          |>.trueIn
            (PhysicsLogic.Framework.CanonicalGeneratorBracketClosureContext.bracketWorldAt
              DiracGeneratorWorld.selectedFirstClassHamiltonianSystem
              (framework.diracBracketCalculationModel system))
            claim ()) :=
  framework.toCanonicalGeneratorBracketClosureContext system
    |>.grounded_bracket_closure_transfers_all_claims grounded

/-- Equations (49)-(54), with the singular alternative retained. -/
def LagrangianRecoveryCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.HamiltonianStartingSetup system →
    framework.regularLagrangianRecoveryAvailable system ∨
      framework.generalizedLagrangianRecoveryAvailable system

theorem hamiltonian_starting_point_has_qualified_lagrangian_recovery
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (setup : framework.HamiltonianStartingSetup system)
    (calculation : framework.LagrangianRecoveryCalculation system) :
    framework.regularLagrangianRecoveryAvailable system ∨
      framework.generalizedLagrangianRecoveryAvailable system :=
  calculation setup

def RelativisticFormSetup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (form : RelativisticForm) : Prop :=
  framework.stateSpecifiedRelativeToForm system form ∧
    framework.formDeformationsGeneratedByFirstClassConstraints system form

def RelativisticFreedomCountMatches
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (form : RelativisticForm) : Prop :=
  framework.firstClassFreedomCount system =
    requiredFirstClassFreedomCount form

/-- Section 10's form-dependent counting argument. -/
def RelativisticFreedomCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (form : RelativisticForm) : Prop :=
  framework.solutionOrbitDimensionMatchesFirstClassCount system →
    framework.RelativisticFormSetup system form →
      framework.RelativisticFreedomCountMatches system form

theorem relativistic_form_fixes_the_required_first_class_freedom_count
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (form : RelativisticForm)
    (orbitDimension :
      framework.solutionOrbitDimensionMatchesFirstClassCount system)
    (setup : framework.RelativisticFormSetup system form)
    (calculation : framework.RelativisticFreedomCalculation system form) :
    framework.RelativisticFreedomCountMatches system form :=
  calculation orbitDimension setup

def GaugeExtensionCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.firstClassBracketsClose system →
    framework.additionalGaugeFreedomPresent system →
      framework.additionalFirstClassConstraintsPresent system

theorem additional_gauge_freedom_requires_additional_first_class_constraints
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (firstClassClosure : framework.firstClassBracketsClose system)
    (gauge : framework.additionalGaugeFreedomPresent system)
    (calculation : framework.GaugeExtensionCalculation system) :
    framework.additionalFirstClassConstraintsPresent system :=
  calculation firstClassClosure gauge

def firstClassRepresentationContext
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) :
    SymmetryAndGauge.RepresentationContext
      PhasePoint PhysicalState Observable Value where
  represents := framework.represents
  relatedByRedundancy := framework.firstClassRelated system
  valueAt := framework.observableValue

theorem first_class_invariance_becomes_physical_only_through_orbit_bridge
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) (observable : Observable)
    (represented :
      (framework.firstClassRepresentationContext system).HasRepresentation)
    (invariant :
      (framework.firstClassRepresentationContext system).InvariantQuantity
        observable)
    (oneOrbit :
      SymmetryAndGauge.RepresentationContext.RepresentativesShareRedundancyOrbit
        (framework.firstClassRepresentationContext system)) :
    (framework.firstClassRepresentationContext system).ValueIsPhysical
      observable :=
  SymmetryAndGauge.invariant_quantity_is_representation_independent
    (framework.firstClassRepresentationContext system)
      observable represented invariant oneOrbit

def QuantizationSetup
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.poissonBracketsMapToCommutators system ∧
    framework.weakConstraintsMapToStateConditions system

def DirectQuantizationConsistencyCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.firstClassBracketsClose system →
    framework.QuantizationSetup system →
      framework.quantumConstraintAlgebraConsistent system →
        framework.allQuantumConstraintsFirstClass system

/-- Section 11: direct weak-constraint quantization forces first class. -/
theorem consistent_direct_quantization_requires_first_class_constraints
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (firstClassClosure : framework.firstClassBracketsClose system)
    (setup : framework.QuantizationSetup system)
    (consistent : framework.quantumConstraintAlgebraConsistent system)
    (calculation :
      framework.DirectQuantizationConsistencyCalculation system) :
    framework.allQuantumConstraintsFirstClass system :=
  calculation firstClassClosure setup consistent

def SecondClassQuantizationCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  framework.modifiedBracketObeysPoissonLaws system →
    framework.selectedConstraintsBracketStronglyZero system →
      framework.secondClassConstraintsEliminatedBeforeQuantization system

theorem second_class_constraints_are_removed_before_quantization
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (poissonLaws : framework.modifiedBracketObeysPoissonLaws system)
    (strongConstraints :
      framework.selectedConstraintsBracketStronglyZero system)
    (calculation : framework.SecondClassQuantizationCalculation system) :
    framework.secondClassConstraintsEliminatedBeforeQuantization system :=
  calculation poissonLaws strongConstraints

/--
Section 11's qualified evolution argument.  The Schroedinger multiplicity uses
the classical orbit count, while the generalized Heisenberg equations use the
chosen first-class quantum constraints directly; both retain Dirac's ordering
caveat and the selected commuting, normalized time variables.
-/
def QuantumEvolutionCalculation
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System) : Prop :=
  (framework.allQuantumConstraintsFirstClass system →
      framework.solutionOrbitDimensionMatchesFirstClassCount system →
        ¬framework.operatorOrderingUnambiguous system →
          framework.commutingTimeVariablesSelected system →
            framework.normalizedConstraintTimeBrackets system →
              framework.schrodingerEquationCountMatchesClassicalFreedoms
                system) ∧
    (framework.allQuantumConstraintsFirstClass system →
      ¬framework.operatorOrderingUnambiguous system →
        framework.commutingTimeVariablesSelected system →
          framework.normalizedConstraintTimeBrackets system →
            framework.generalizedHeisenbergEquationsRecovered system)

theorem first_class_quantization_yields_the_generalized_quantum_evolution_rules
    (framework :
      ConstrainedHamiltonianFramework
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (system : System)
    (firstClass : framework.allQuantumConstraintsFirstClass system)
    (orbitDimension :
      framework.solutionOrbitDimensionMatchesFirstClassCount system)
    (orderingAmbiguous :
      ¬framework.operatorOrderingUnambiguous system)
    (commutingTimes : framework.commutingTimeVariablesSelected system)
    (normalized : framework.normalizedConstraintTimeBrackets system)
    (calculation : framework.QuantumEvolutionCalculation system) :
    framework.schrodingerEquationCountMatchesClassicalFreedoms system ∧
      framework.generalizedHeisenbergEquationsRecovered system := by
  exact
    ⟨calculation.1 firstClass orbitDimension orderingAmbiguous commutingTimes
        normalized,
      calculation.2 firstClass orderingAmbiguous commutingTimes normalized⟩

namespace Countermodels

def weakConstraintValue : Int := 0
def bracketAfterWeakSubstitution : Int := 1

def WeakConstraintHolds : Prop :=
  weakConstraintValue = 0

def BracketVanishesAfterSubstitution : Prop :=
  bracketAfterWeakSubstitution = 0

theorem weak_constraint_does_not_support_strong_poisson_substitution :
    WeakConstraintHolds ∧ ¬BracketVanishesAfterSubstitution := by
  norm_num [WeakConstraintHolds, BracketVanishesAfterSubstitution,
    weakConstraintValue, bracketAfterWeakSubstitution]

structure ReducedConstraintPreservationReadout where
  primaryConstraintCount : Nat
  initialConstraintValue : Int
  finalConstraintValue : Int
  canonicalEvolutionStepCount : Nat

def ReducedConstraintPreservationReadout.HasPrimaryConstraintOnInitialSurface
    (readout : ReducedConstraintPreservationReadout) : Prop :=
  0 < readout.primaryConstraintCount ∧
    readout.initialConstraintValue = 0 ∧
      0 < readout.canonicalEvolutionStepCount

def ReducedConstraintPreservationReadout.HasPreservedPrimaryConstraint
    (readout : ReducedConstraintPreservationReadout) : Prop :=
  readout.finalConstraintValue = 0

def primaryConstraintLostUnderCanonicalEvolution :
    ReducedConstraintPreservationReadout where
  primaryConstraintCount := 1
  initialConstraintValue := 0
  finalConstraintValue := 1
  canonicalEvolutionStepCount := 1

theorem primary_constraints_do_not_by_themselves_guarantee_consistency :
    primaryConstraintLostUnderCanonicalEvolution.HasPrimaryConstraintOnInitialSurface ∧
      ¬primaryConstraintLostUnderCanonicalEvolution.HasPreservedPrimaryConstraint := by
  norm_num [ReducedConstraintPreservationReadout.HasPrimaryConstraintOnInitialSurface,
    ReducedConstraintPreservationReadout.HasPreservedPrimaryConstraint,
    primaryConstraintLostUnderCanonicalEvolution]

inductive TestPhasePoint where
  | first
  | second
deriving DecidableEq

inductive TestPhysicalState where
  | first
  | second
deriving DecidableEq

def firstClassRelated : TestPhasePoint → TestPhasePoint → Prop :=
  fun firstPoint secondPoint =>
    firstPoint = secondPoint ∨
      firstPoint = .first ∧ secondPoint = .second

def represents :
    TestPhasePoint → TestPhysicalState → Prop :=
  fun point physical =>
    point = .first ∧ physical = .first ∨
      point = .second ∧ physical = .second

def firstClassMotionContext :
    SymmetryAndGauge.RepresentationContext
      TestPhasePoint TestPhysicalState Bool Bool where
  represents := represents
  relatedByRedundancy := firstClassRelated
  valueAt := fun observable point =>
    match observable, point with
    | false, .first => false
    | true, .first => true
    | false, .second => true
    | true, .second => false

theorem first_class_motion_does_not_by_itself_identify_physical_states :
    firstClassMotionContext.relatedByRedundancy .first .second ∧
      ¬firstClassMotionContext.RedundancyIdentifiesPhysicalState := by
  constructor
  · simp [firstClassMotionContext, firstClassRelated]
  · intro identifies
    have secondRepresentsFirst :=
      identifies .first .second .first
        (by simp [firstClassMotionContext, firstClassRelated])
        (by simp [firstClassMotionContext, represents])
    simp [firstClassMotionContext, represents] at secondRepresentsFirst

def diracFirstClassOrbitWithoutIdentificationBoundary :
    PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout
      Unit TestPhasePoint Unit Unit where
  system := ()
  selectedConstraint := ()
  initialState := .first
  finalState := .second
  preservationTime := ()
  firstGaugeRelatedState := .first
  secondGaugeRelatedState := .second
  initialConstraintValue := 0
  finalConstraintValue := 0
  firstGaugeConstraintValue := 0
  secondGaugeConstraintValue := 0
  completedConstraintCount := 1
  preservationStepCount := 1
  constraintBracketResidual := 0
  independentGaugeGeneratorCount := 1
  gaugeOrbitDimension := 1
  physicalIdentificationResidual := 1

/--
Dirac's first-class closure and integrable motion can retain a completed
constraint and two distinct points on one solution orbit without identifying
those points as the same physical state.
-/
theorem dirac_realizes_shared_constraint_gauge_boundary :
    diracFirstClassOrbitWithoutIdentificationBoundary.HasCompletedPreservedConstraintAt /\
      diracFirstClassOrbitWithoutIdentificationBoundary.HasConstraintSurfaceGaugeOrbitAt /\
        firstClassMotionContext.relatedByRedundancy .first .second /\
          ¬diracFirstClassOrbitWithoutIdentificationBoundary.HasPhysicalGaugeIdentificationAt /\
            ¬firstClassMotionContext.RedundancyIdentifiesPhysicalState := by
  refine ⟨?_, ?_, first_class_motion_does_not_by_itself_identify_physical_states.1,
    ?_, first_class_motion_does_not_by_itself_identify_physical_states.2⟩
  · norm_num [PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout.HasCompletedPreservedConstraintAt,
      diracFirstClassOrbitWithoutIdentificationBoundary]
  · norm_num [PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout.HasConstraintSurfaceGaugeOrbitAt,
      PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout.HasFirstClassGeneratorClosureAt,
      diracFirstClassOrbitWithoutIdentificationBoundary]
    decide
  · norm_num [PhysicsLogic.Framework.ConstraintGaugeBoundaryReadout.HasPhysicalGaugeIdentificationAt,
      diracFirstClassOrbitWithoutIdentificationBoundary]

def singularConstraintMatrixDeterminant : Int := 0

def ConstraintMatrixInvertible : Prop :=
  ∃ inverse : Int,
    singularConstraintMatrixDeterminant * inverse = 1

theorem second_class_reduction_requires_an_invertible_constraint_matrix :
    ¬ConstraintMatrixInvertible := by
  intro invertible
  obtain ⟨inverse, equation⟩ := invertible
  norm_num [singularConstraintMatrixDeterminant] at equation

inductive OperatorFactor where
  | coordinate
  | momentum
deriving DecidableEq

structure ClassicalMonomial where
  coordinatePower : Nat
  momentumPower : Nat

def selectedClassicalProduct : ClassicalMonomial where
  coordinatePower := 1
  momentumPower := 1

def coordinateThenMomentumOrdering
    (monomial : ClassicalMonomial) : List OperatorFactor :=
  List.replicate monomial.coordinatePower .coordinate ++
    List.replicate monomial.momentumPower .momentum

def momentumThenCoordinateOrdering
    (monomial : ClassicalMonomial) : List OperatorFactor :=
  List.replicate monomial.momentumPower .momentum ++
    List.replicate monomial.coordinatePower .coordinate

theorem classical_product_data_do_not_select_operator_ordering :
    selectedClassicalProduct.coordinatePower = 1 ∧
      selectedClassicalProduct.momentumPower = 1 ∧
        coordinateThenMomentumOrdering selectedClassicalProduct ≠
          momentumThenCoordinateOrdering selectedClassicalProduct := by
  decide

theorem freedom_count_alone_does_not_select_a_unique_relativistic_form :
    requiredFirstClassFreedomCount .instant =
        requiredFirstClassFreedomCount .point ∧
      RelativisticForm.instant ≠ RelativisticForm.point := by
  exact ⟨rfl, by intro equality; cases equality⟩

end Countermodels

section CanonicalRealization

variable [CommRing Constraint]
  (framework :
    ConstrainedHamiltonianFramework
      System PhasePoint Constraint Multiplier Observable Value PhysicalState QuantumState Operator)
  (system : System)
  (data : PhysicsLogic.Framework.CanonicalConstraintAction.Data PhasePoint Constraint)

/-- The section-9 constraints and brackets are the selected functions, not labels. -/
def CanonicalConstraintRealizationAt : Prop :=
  (∀ point, framework.phasePointForSystem system point ↔ point ∈ data.domain) ∧
    (∀ constraint, framework.primaryConstraint system constraint ↔ data.constraint constraint) ∧
    (∀ point constraint, framework.constraintSatisfiedAt system point constraint ↔
      data.evaluate constraint point = 0) ∧
    (∀ constraint, framework.weakConstraintEquation system constraint ↔ data.WeakZeroAt constraint) ∧
    (∀ generator, framework.firstClass system generator ↔ data.FirstClassAt generator) ∧
    (framework.abstractPoissonRelationsSpecified system ↔ data.BracketLawsAt) ∧
    (framework.completePrimaryConstraintSet system ↔ data.ConstraintCompletenessAt) ∧
    (∀ first second result, framework.poissonBracketResult system first second result ↔
      result = data.bracket first second)

theorem canonical_realization_retains_the_selected_constraint_surface
    (realized : framework.CanonicalConstraintRealizationAt system data) (point : PhasePoint) :
    data.SurfaceAt point ↔
      framework.phasePointForSystem system point ∧
        ∀ constraint, framework.primaryConstraint system constraint ->
          framework.constraintSatisfiedAt system point constraint := by
  rcases realized with ⟨domain, selected, satisfied, _, _, _, _, _⟩
  constructor
  · rintro ⟨inDomain, vanishing⟩
    exact ⟨(domain point).2 inDomain,
      fun constraint primary => (satisfied point constraint).2
        (vanishing constraint ((selected constraint).1 primary))⟩
  · rintro ⟨physical, constraints⟩
    exact ⟨(domain point).1 physical,
      fun constraint member => (satisfied point constraint).1
        (constraints constraint ((selected constraint).2 member))⟩

/-- Dirac pp. 130, 136, and 141: completeness and the actual Poisson laws derive (43). -/
theorem canonical_source_inputs_derive_poisson_identity_closure_calculation
    (realized : framework.CanonicalConstraintRealizationAt system data) :
    framework.FirstClassPoissonIdentityClosureCalculation system := by
  rcases realized with ⟨_, _, _, _, firstClass, poisson, complete, bracket⟩
  intro setup left right leftClass rightClass
  refine ⟨data.bracket left right, (bracket _ _ _).2 rfl, (firstClass _).2 ?_⟩
  exact data.complete_constraints_close_first_class_brackets
    (poisson.1 setup.1) (complete.1 setup.2.1)
    ((firstClass left).1 leftClass) ((firstClass right).1 rightClass)

theorem canonical_source_inputs_realize_shared_bracket_closure
    (realized : framework.CanonicalConstraintRealizationAt system data)
    (setup : framework.HamiltonianStartingSetup system) :
    (framework.diracBracketCalculationModel system).NonvacuousCanonicalGeneratorBracketClosureAt := by
  apply (framework.toCanonicalGeneratorBracketClosureContext system
    |>.established_bracket_closure_exhibits_nonvacuous_canonical_generator_bracket_closure)
  apply (framework.toCanonicalGeneratorBracketClosureContext system
    |>.applicable_route_establishes_canonical_generator_bracket_closure)
  exact framework.poisson_identity_first_class_inputs_make_shared_bracket_route_applicable
    system setup (framework.canonical_source_inputs_derive_poisson_identity_closure_calculation
      system data realized)

theorem canonical_source_inputs_retain_an_actual_nonzero_generator_action
    (realized : framework.CanonicalConstraintRealizationAt system data)
    (setup : framework.HamiltonianStartingSetup system)
    {point : PhasePoint} {generator probe : Constraint}
    (physical : framework.phasePointForSystem system point)
    (constraints : ∀ constraint, framework.primaryConstraint system constraint ->
      framework.constraintSatisfiedAt system point constraint)
    (selected : framework.firstClass system generator)
    (active : data.evaluate (data.bracket probe generator) point ≠ 0) :
    data.NonvacuousCanonicalActionClosureAt data.FirstClassAt point generator probe ∧
      (framework.diracBracketCalculationModel system).NonvacuousCanonicalGeneratorBracketClosureAt := by
  have surface := (framework.canonical_realization_retains_the_selected_constraint_surface
    system data realized point).2 ⟨physical, constraints⟩
  rcases realized with ⟨domain, primary, satisfied, weak, firstClass, poisson, complete, bracket⟩
  refine ⟨data.complete_first_class_constraints_realize_physical_closure
    (poisson.1 setup.1) (complete.1 setup.2.1) surface
    ((firstClass generator).1 selected) active, ?_⟩
  exact framework.canonical_source_inputs_realize_shared_bracket_closure system data
    ⟨domain, primary, satisfied, weak, firstClass, poisson, complete, bracket⟩ setup

/-- The later integrability and dimension calculations remain separate inputs. -/
theorem canonical_source_closure_and_orbit_inputs_supply_hamiltonian_starting_calculation
    (realized : framework.CanonicalConstraintRealizationAt system data)
    (integrability : framework.HamiltonianStartingSetup system ->
      framework.firstClassBracketsClose system ->
        framework.arbitraryFirstClassMotionsIntegrable system)
    (dimension : framework.HamiltonianStartingSetup system ->
      framework.arbitraryFirstClassMotionsIntegrable system ->
        framework.solutionOrbitDimensionMatchesFirstClassCount system) :
    framework.HamiltonianStartingCalculation system :=
  ⟨framework.canonical_source_inputs_derive_poisson_identity_closure_calculation system data realized,
    integrability, dimension⟩

end CanonicalRealization

end ConstrainedHamiltonianFramework

end PhysicsLogic.Papers.Dirac1950
