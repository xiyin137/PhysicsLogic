import PhysicsLogic.Philosophy.Symmetry
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Framework.Conservation
import PhysicsLogic.Papers.Noether1918.FiniteCurrents
import PhysicsLogic.Papers.Noether1918.ArbitraryFunctions
import PhysicsLogic.Papers.Noether1918.EulerDependence
import PhysicsLogic.Papers.Noether1918.FirstIntegrals
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Noether's 1918 Invariant Variational Problems

This file formalizes the logical architecture of the original paper. The
calculus-of-variations manipulations, integration by parts, and Lie-group
integration are represented by exact proposition-valued calculation
interfaces. Lean checks the forward theorems, their converses, the distinct
on-shell consequences of finite and arbitrary-function groups, the mixed
case, and Noether's group-theoretic formulation of Hilbert's energy claim.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918

universe uProblem uGroup uHistory

/-- Typed name for Noether's on-shell multidimensional divergence-law route. -/
inductive NoetherBalanceConservationDerivation where
  | onShellMultidimensionalDivergenceLaws
deriving DecidableEq, Repr

/--
Paper-local physical data and proposition-valued variational predicates.
None carries a proof of a desired paper conclusion.
-/
structure VariationalFramework
    (Problem : Type uProblem) (Group : Type uGroup)
    (History : Type uHistory) where
  analyticOrRegularEnough : Problem → Prop
  firstVariationIdentity : Problem → Prop

  invariantIntegralUnder : Problem → Group → Prop
  infinitesimalInvarianceEquation : Problem → Group → Prop
  dependentVariableCount : Problem → Nat
  independentVariableCount : Problem → Nat
  selectedVariationalSystem : (problem : Problem) → History →
    FiniteCurrents.System (independentVariableCount problem) (dependentVariableCount problem)
  finiteGenerator : (problem : Problem) → Group → History → Nat →
    FiniteCurrents.Generator (independentVariableCount problem) (dependentVariableCount problem)
  materialSource : (problem : Problem) → History → Fin (dependentVariableCount problem) →
    FiniteCurrents.Point (independentVariableCount problem) → Real
  arbitraryFunctionFamily : (problem : Problem) → Group → History → (functionCount : Nat) →
    ArbitraryFunctions.Family (independentVariableCount problem) (dependentVariableCount problem) functionCount

  finiteContinuousGroup : Group → Nat → Prop
  essentialFiniteGenerators : Group → Nat → Prop
  infiniteParameterContinuousGroup : Group → Prop
  excludesArbitraryFunctionDependence : Group → Prop
  infiniteContinuousGroup : Group → Nat → Nat → Prop
  arbitraryFunctionGeneratorsUpTo : Group → Nat → Nat → Prop
  mixedContinuousGroup : Group → Nat → Nat → Nat → Prop

  integrationByPartsAdmissible : Problem → Group → Prop
  fundamentalVariationalLemmaAdmissible : Problem → Group → Prop

  hasIndependentDivergenceRelations : Problem → Group → Nat → Prop
  hasInfiniteIndependentDivergenceRelationFamily :
    Problem → Group → Prop
  mixedDivergenceRelationsIndependentOfIdentities :
    Problem → Group → Nat → Nat → Nat → Prop

  finiteRelationsIntegrateToGroup : Problem → Group → Nat → Prop
  infiniteParameterRelationsIntegrateToGroup : Problem → Group → Prop
  infiniteIdentitiesIntegrateToGroup :
    Problem → Group → Nat → Nat → Prop
  finiteReconstructionAdmissible : Problem → Group → Prop
  infiniteParameterReconstructionAdmissible : Problem → Group → Prop
  infiniteReconstructionAdmissible : Problem → Group → Prop

  dependentEquationRecovery : (problem : Problem) → Group → History → (functionCount : Nat) →
    EulerDependence.Recovery (independentVariableCount problem) (dependentVariableCount problem) functionCount

  subgroupOf : Group → Group → Prop
  divergenceCurrentBuiltFromEulerExpressionsAndDerivatives :
    Problem → Group → Nat → Prop
  divergenceCurrentHasIdenticallyDivergenceFreeRemainder :
    Problem → Group → Nat → Prop
  translationGroup : Group → Prop
  energyRelations : Problem → Group → Nat → Prop

namespace VariationalFramework

variable
  {Problem : Type uProblem} {Group : Type uGroup}
  {History : Type uHistory}

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ExplanationModes

def oneDimensional (framework : VariationalFramework Problem Group History) (problem : Problem) : Prop :=
  framework.independentVariableCount problem = 1

def multidimensional (framework : VariationalFramework Problem Group History) (problem : Problem) : Prop :=
  1 < framework.independentVariableCount problem

def onShell (framework : VariationalFramework Problem Group History)
    (problem : Problem) (history : History) : Prop :=
  (framework.selectedVariationalSystem problem history).OnShell

def remainingEulerLagrangeEquationsHold (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History) (functionCount : Nat) : Prop :=
  (framework.dependentEquationRecovery problem group history functionCount).RemainingEquations
    (framework.selectedVariationalSystem problem history)

def dependentEulerLagrangeEquationsHold (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History) (functionCount : Nat) : Prop :=
  (framework.dependentEquationRecovery problem group history functionCount).SelectedEquations
    (framework.selectedVariationalSystem problem history)

def eulerExpressionsIdentifiedWithFieldEquations (framework : VariationalFramework Problem Group History)
    (problem : Problem) (history : History) : Prop :=
  (framework.selectedVariationalSystem problem history).FieldEquations (framework.materialSource problem history)

def divergenceEquationsHold (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History) (parameterCount : Nat) : Prop :=
  0 < parameterCount ∧ ∀ relation, relation < parameterCount →
    (framework.selectedVariationalSystem problem history).LocalConservation
      ((framework.finiteGenerator problem group history relation).current
        (framework.selectedVariationalSystem problem history))

def fieldEquationCurrentBalanceHolds (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History) (parameterCount : Nat) : Prop :=
  0 < parameterCount ∧ ∀ relation, relation < parameterCount →
    (framework.selectedVariationalSystem problem history).SourceBalance
      ((framework.finiteGenerator problem group history relation).current
        (framework.selectedVariationalSystem problem history))
      ((framework.finiteGenerator problem group history relation).pairing
        (framework.selectedVariationalSystem problem history) (framework.materialSource problem history))

/-- Noether's multidimensional conservation terminology refers to these
local divergence equations, not to a boundary-independent global charge. -/
def conservationLawsHold (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History) (parameterCount : Nat) : Prop :=
  framework.multidimensional problem ∧ framework.divergenceEquationsHold problem group history parameterCount

/--
Noether calls a finite-group family of divergence relations improper when
every associated current is assembled from Euler-Lagrange expressions and
their derivatives, up to a current whose divergence vanishes identically.
The relation count remains explicit because the criterion concerns the
currents belonging to a finite group with that many essential parameters.
-/
def ImproperDivergenceRelations
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (relationCount : Nat) : Prop :=
  framework.hasIndependentDivergenceRelations
      problem group relationCount ∧
    ∀ relationIndex,
      relationIndex < relationCount →
        framework.divergenceCurrentBuiltFromEulerExpressionsAndDerivatives
            problem group relationIndex ∧
          framework.divergenceCurrentHasIdenticallyDivergenceFreeRemainder
            problem group relationIndex

def ProperDivergenceRelations
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (relationCount : Nat) : Prop :=
  framework.hasIndependentDivergenceRelations
      problem group relationCount ∧
    ¬framework.ImproperDivergenceRelations
      problem group relationCount

def ImproperEnergyRelations
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (relationCount : Nat) : Prop :=
  framework.energyRelations problem group relationCount ∧
    framework.ImproperDivergenceRelations problem group relationCount

def ProperEnergyRelations
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (relationCount : Nat) : Prop :=
  framework.energyRelations problem group relationCount ∧
    ¬framework.ImproperEnergyRelations problem group relationCount

def FiniteForwardConditions
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  framework.analyticOrRegularEnough problem ∧
    framework.firstVariationIdentity problem ∧
    framework.finiteContinuousGroup group parameterCount ∧
    framework.essentialFiniteGenerators group parameterCount ∧
    framework.invariantIntegralUnder problem group

def InfiniteForwardConditions
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat) : Prop :=
  framework.analyticOrRegularEnough problem ∧
    framework.firstVariationIdentity problem ∧
    framework.infiniteContinuousGroup
      group functionCount derivativeOrder ∧
    framework.arbitraryFunctionGeneratorsUpTo
      group functionCount derivativeOrder ∧
    framework.invariantIntegralUnder problem group ∧
    framework.integrationByPartsAdmissible problem group ∧
    framework.fundamentalVariationalLemmaAdmissible problem group

/--
Noether places between finite groups and arbitrary-function groups the
limiting case of a group depending on infinitely many parameters, but not on
arbitrary functions.
-/
def InfiniteParameterForwardConditions
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) : Prop :=
  framework.analyticOrRegularEnough problem ∧
    framework.firstVariationIdentity problem ∧
    framework.infiniteParameterContinuousGroup group ∧
    framework.excludesArbitraryFunctionDependence group ∧
    framework.invariantIntegralUnder problem group

/--
Exact output of passing from invariance of the integral to Noether's
infinitesimal identity (equations (7)-(12)).
-/
def InvarianceVariationCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) : Prop :=
  framework.analyticOrRegularEnough problem →
    framework.firstVariationIdentity problem →
      framework.invariantIntegralUnder problem group →
        framework.infinitesimalInvarianceEquation problem group

/--
Journal p. 242, equation (13), evaluated on the selected finite generator
family. For every essential parameter, the Euler-expression pairing with its
infinitesimal field variation equals the divergence of the corresponding
current. Coefficient extraction remains supplied; this proposition retains
the source formula rather than only the name of a divergence relation.
-/
def EquationThirteenFiniteDivergenceFormulaAt
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  ∀ history, (framework.selectedVariationalSystem problem history).RegularDomain →
    ∀ relationIndex, relationIndex < parameterCount →
      (framework.finiteGenerator problem group history relationIndex).EquationThirteen
        (framework.selectedVariationalSystem problem history)

/--
Exact coefficient-extraction output for a finite group, equation (13).
-/
def FiniteCoefficientCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  framework.finiteContinuousGroup group parameterCount →
    framework.essentialFiniteGenerators group parameterCount →
      framework.infinitesimalInvarianceEquation problem group →
        framework.hasIndependentDivergenceRelations
            problem group parameterCount ∧
          framework.EquationThirteenFiniteDivergenceFormulaAt
            problem group parameterCount

/--
The coefficient-extraction output in theorem I's limiting case of infinitely
many parameters. This case still produces divergence relations rather than
the differential identities associated with arbitrary functions.
-/
def InfiniteParameterCoefficientCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) : Prop :=
  framework.infiniteParameterContinuousGroup group →
    framework.excludesArbitraryFunctionDependence group →
      framework.infinitesimalInvarianceEquation problem group →
        framework.hasInfiniteIndependentDivergenceRelationFamily
          problem group

/-- Exact output of theorem I's converse in the infinite-parameter limit. -/
def InfiniteParameterConverseCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) : Prop :=
  framework.hasInfiniteIndependentDivergenceRelationFamily problem group →
    framework.infiniteParameterRelationsIntegrateToGroup problem group →
      framework.infiniteParameterReconstructionAdmissible problem group →
        framework.infiniteParameterContinuousGroup group ∧
          framework.excludesArbitraryFunctionDependence group ∧
          framework.invariantIntegralUnder problem group

/-- The formal adjoint differentiates coefficient times Euler expression
on the same history; these are not independent imported scalar values. -/
noncomputable def EquationSixteenAlternatingCoefficientValueAt
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History)
    (functionCount : Nat) (functionIndex : Fin functionCount)
    (point : FiniteCurrents.Point (framework.independentVariableCount problem)) : Real :=
  (framework.arbitraryFunctionFamily problem group history functionCount).variation.adjoint
    (framework.selectedVariationalSystem problem history).euler functionIndex point

/--
Journal p. 243, equation (15), after integration by parts and combination
with equation (12). The alternating coefficient of each arbitrary function is
multiplied by that function, and their sum is the divergence of B - Gamma.
This holds for every compactly supported smooth test family on every
regular selected history. The differential order is explicitly bounded.
-/
def EquationFifteenIntegratedByPartsFormulaAt
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat) : Prop :=
  ∀ history, (framework.selectedVariationalSystem problem history).RegularDomain →
    (framework.arbitraryFunctionFamily problem group history functionCount).variation.AtMostOrder derivativeOrder ∧
    (framework.arbitraryFunctionFamily problem group history functionCount).EquationFifteen
      (framework.selectedVariationalSystem problem history)

/--
Journal p. 243, equation (16). For every arbitrary function generator, the
sum over Euler expressions of the alternating integration-by-parts derivative
terms vanishes pointwise. The fundamental-lemma step is now checked using
Mathlib, following the boundary and integration-by-parts argument.
-/
def EquationSixteenEulerIdentityFormulaAt
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat) : Prop :=
  ∀ history, (framework.selectedVariationalSystem problem history).RegularDomain →
    (framework.arbitraryFunctionFamily problem group history functionCount).variation.AtMostOrder derivativeOrder ∧
    (framework.arbitraryFunctionFamily problem group history functionCount).EquationSixteen
      (framework.selectedVariationalSystem problem history)

/-- Nonempty operator family and history domain, with identities off shell.
Independence is explicitly the constant-coefficient operator condition;
functional irreducibility and group reconstruction remain separate issues. -/
def hasEulerLagrangeIdentities
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (functionCount derivativeOrder : Nat) : Prop :=
  0 < functionCount ∧
    (∃ history, (framework.selectedVariationalSystem problem history).RegularDomain) ∧
    (∀ history, (framework.selectedVariationalSystem problem history).RegularDomain →
      (framework.arbitraryFunctionFamily problem group history functionCount).variation.Independent
        (framework.selectedVariationalSystem problem history).domain) ∧
    framework.EquationSixteenEulerIdentityFormulaAt problem group functionCount derivativeOrder

def InfiniteArbitraryFunctionCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat) : Prop :=
  framework.infiniteContinuousGroup
      group functionCount derivativeOrder →
    framework.arbitraryFunctionGeneratorsUpTo
        group functionCount derivativeOrder →
      framework.infinitesimalInvarianceEquation problem group →
        framework.integrationByPartsAdmissible problem group →
          framework.fundamentalVariationalLemmaAdmissible problem group →
            0 < functionCount ∧
              (∃ history, (framework.selectedVariationalSystem problem history).RegularDomain) ∧
              ∀ history, (framework.selectedVariationalSystem problem history).RegularDomain →
                (framework.arbitraryFunctionFamily problem group history functionCount).variation.Independent
                  (framework.selectedVariationalSystem problem history).domain ∧
                (framework.arbitraryFunctionFamily problem group history functionCount).DerivationInputs
                  (framework.selectedVariationalSystem problem history) derivativeOrder

/-- Exact output of the finite-group converse in section 3. -/
def FiniteConverseCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  framework.hasIndependentDivergenceRelations
      problem group parameterCount →
    framework.finiteRelationsIntegrateToGroup
        problem group parameterCount →
      framework.finiteReconstructionAdmissible problem group →
        framework.finiteContinuousGroup group parameterCount ∧
          framework.essentialFiniteGenerators group parameterCount ∧
          framework.invariantIntegralUnder problem group

/-- Exact output of the arbitrary-function converse in section 4. -/
def InfiniteConverseCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat) : Prop :=
  framework.hasEulerLagrangeIdentities
      problem group functionCount derivativeOrder →
    framework.infiniteIdentitiesIntegrateToGroup
        problem group functionCount derivativeOrder →
      framework.infiniteReconstructionAdmissible problem group →
        framework.infiniteContinuousGroup
            group functionCount derivativeOrder ∧
          framework.arbitraryFunctionGeneratorsUpTo
            group functionCount derivativeOrder ∧
          framework.invariantIntegralUnder problem group

/--
The regularity needed to put a nonempty finite current family on shell.
The divergence cancellation itself is proved from equation (13), not supplied here.
-/
def FiniteOnShellReduction
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  framework.hasIndependentDivergenceRelations
      problem group parameterCount →
    ∀ history,
      framework.onShell problem history →
        0 < parameterCount ∧ ∀ relationIndex, relationIndex < parameterCount →
          (framework.finiteGenerator problem group history relationIndex).RegularOn
            (framework.selectedVariationalSystem problem history)

/--
Journal p. 245, footnote 1: before setting the Euler expressions to zero,
Noether also identifies them with field equations `T_i`. Equation (13) then
becomes the sourceful current balance `Div B = Σ T_i δu_i`, not the on-shell
equation `Div B = 0`.
-/
def FiniteFieldEquationBalanceReduction
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  framework.hasIndependentDivergenceRelations
      problem group parameterCount →
    ∀ history,
      framework.eulerExpressionsIdentifiedWithFieldEquations
          problem history →
        0 < parameterCount ∧ ∀ relationIndex, relationIndex < parameterCount →
          (framework.finiteGenerator problem group history relationIndex).RegularOn
            (framework.selectedVariationalSystem problem history)

/--
In several independent variables, Noether interprets the equations
`Div B = 0` as conservation laws.
-/
def MultidimensionalConservationInterpretation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  framework.multidimensional problem →
    ∀ history,
      framework.divergenceEquationsHold
          problem group history parameterCount →
        framework.conservationLawsHold
          problem group history parameterCount

/-- The selected invariant variational system as a theory-level object. -/
structure VariationalConservationTheory
    (Problem : Type uProblem) (Group : Type uGroup) where
  problem : Problem
  group : Group
  parameterCount : Nat

/-- A physical history of the selected invariant variational system. -/
structure VariationalConservationWorld
    (Problem : Type uProblem) (Group : Type uGroup)
    (History : Type uHistory) where
  problem : Problem
  group : Group
  history : History
  parameterCount : Nat

/-- The finite current family selected by the shared conservation route. -/
structure VariationalCurrentFamily
    (Problem : Type uProblem) (Group : Type uGroup) where
  problem : Problem
  group : Group
  parameterCount : Nat

def selectedVariationalConservationTheory
    (problem : Problem) (group : Group) (parameterCount : Nat) :
    VariationalConservationTheory Problem Group :=
  ⟨problem, group, parameterCount⟩

def selectedVariationalConservationWorld
    (problem : Problem) (group : Group) (history : History)
    (parameterCount : Nat) :
    VariationalConservationWorld Problem Group History :=
  ⟨problem, group, history, parameterCount⟩

def selectedVariationalCurrentFamily
    (problem : Problem) (group : Group) (parameterCount : Nat) :
    VariationalCurrentFamily Problem Group :=
  ⟨problem, group, parameterCount⟩

/--
The selected current family viewed through the shared distinction between a
balance equation, its physical conservation scope, and the resulting
conservation law.
-/
def selectedConservationContext
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History) :
    ConservationContext
      (VariationalCurrentFamily Problem Group) History Unit where
  selectedQuantity :=
    selectedVariationalCurrentFamily problem group parameterCount
  selectedSystem := history
  selectedRegime := ()
  balanceEquation := fun currentFamily selectedHistory _ =>
    currentFamily =
        selectedVariationalCurrentFamily problem group parameterCount ∧
      framework.divergenceEquationsHold
        currentFamily.problem currentFamily.group selectedHistory
          currentFamily.parameterCount
  conservationScope := fun currentFamily _ _ =>
    currentFamily =
        selectedVariationalCurrentFamily problem group parameterCount ∧
      framework.multidimensional currentFamily.problem
  conservedAt := fun currentFamily selectedHistory _ =>
    currentFamily =
        selectedVariationalCurrentFamily problem group parameterCount ∧
      framework.conservationLawsHold
        currentFamily.problem currentFamily.group selectedHistory
          currentFamily.parameterCount

/--
The exact shared balance model selected by Noether's multidimensional route
for one physical history.
-/
def selectedConservationModel
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History) :
    BalanceModel
      (VariationalCurrentFamily Problem Group) History Unit :=
  (framework.selectedConservationContext
    problem group parameterCount history).selectedModel

theorem conservation_model_retains_paper_semantics
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History) :
    (framework.selectedConservationContext
      problem group parameterCount history)
      |>.SelectedConservationSemanticsAt
        (framework.selectedConservationModel
          problem group parameterCount history) :=
  rfl

theorem selected_conservation_model_retains_problem_group_count_and_history
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History) :
    (framework.selectedConservationModel
        problem group parameterCount history).quantity.problem = problem ∧
      (framework.selectedConservationModel
          problem group parameterCount history).quantity.group = group ∧
      (framework.selectedConservationModel
          problem group parameterCount history).quantity.parameterCount =
            parameterCount ∧
      (framework.selectedConservationModel
          problem group parameterCount history).system = history :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem multidimensional_balance_realizes_shared_selected_conservation_setup
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history)
        |>.SelectedConservationSetupAt
          (framework.selectedConservationModel
            problem group parameterCount history) :=
  ⟨framework.conservation_model_retains_paper_semantics
      problem group parameterCount history,
    ⟨rfl, divergenceEquations⟩,
    ⟨rfl, multidimensional⟩⟩

/--
Paper-local identification of the selected balance model with Noether's
invariant variational system and one represented physical history.
-/
def selectedConservationInterpretation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History) :
    ConservationInterpretation
      (VariationalConservationTheory Problem Group)
      (VariationalConservationWorld Problem Group History)
      (VariationalCurrentFamily Problem Group) History Unit where
  theoryUsesBalanceModel := fun theory model =>
    theory =
        selectedVariationalConservationTheory
          problem group parameterCount ∧
      model.quantity =
          selectedVariationalCurrentFamily problem group parameterCount ∧
        model.system = history
  balanceModelRepresentsWorld := fun model world =>
    model.quantity =
        selectedVariationalCurrentFamily problem group parameterCount ∧
      model.system = history ∧
        world =
            selectedVariationalConservationWorld
              problem group history parameterCount ∧
          framework.multidimensional problem
  theoryConservationClaim := fun theory model claim =>
    theory =
        selectedVariationalConservationTheory
          problem group parameterCount ∧
      (framework.selectedConservationContext
        problem group parameterCount history
          |>.ClaimHoldsAt model claim)
  physicalConservationClaim := fun world model claim =>
    world =
        selectedVariationalConservationWorld
          problem group history parameterCount ∧
      (framework.selectedConservationContext
        problem group parameterCount history
          |>.ClaimHoldsAt model claim)

theorem multidimensional_interpretation_realizes_conservation_bridge
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (selectedHistory : History)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount selectedHistory)
        |>.BalanceToConservationBridge := by
  intro currentFamily history _ divergence multidimensional
  change
    currentFamily =
        selectedVariationalCurrentFamily problem group parameterCount ∧
      framework.divergenceEquationsHold
        currentFamily.problem currentFamily.group history
          currentFamily.parameterCount at divergence
  change
    currentFamily =
        selectedVariationalCurrentFamily problem group parameterCount ∧
      framework.multidimensional currentFamily.problem at multidimensional
  change
    currentFamily =
        selectedVariationalCurrentFamily problem group parameterCount ∧
      framework.conservationLawsHold
        currentFamily.problem currentFamily.group history
          currentFamily.parameterCount
  rcases divergence with ⟨rfl, divergence⟩
  exact ⟨rfl, interpretation multidimensional.2 history divergence⟩

theorem multidimensional_balance_and_interpretation_make_conservation_route_applicable
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history).ConservationRouteApplicableAt
        (framework.selectedConservationModel
          problem group parameterCount history) :=
  ConservationContext.balance_scope_and_bridge_make_conservation_route_applicable
    (framework.selectedConservationContext
      problem group parameterCount history)
    (framework.conservation_model_retains_paper_semantics
      problem group parameterCount history)
    ⟨rfl, divergenceEquations⟩
    ⟨rfl, multidimensional⟩
    (framework.multidimensional_interpretation_realizes_conservation_bridge
      problem group parameterCount history interpretation
        (selectedVariationalCurrentFamily problem group parameterCount)
        history ())

/--
Journal pp. 239 and 245: the multidimensional scope, on-shell divergence
equations, and their conservation-law interpretation directly realize the
shared structural balance explanation. This source-input route does not pass
through an already-established conservation endpoint and remains weaker than
Noether's full variational-symmetry explanation.
-/
theorem noether_source_inputs_realize_structural_balance_conservation_explanation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history)
      |>.DirectStructuralBalanceConservationExplanationAt
        (framework.selectedConservationModel
          problem group parameterCount history) :=
  (framework.selectedConservationContext
    problem group parameterCount history)
    |>.applicable_route_realizes_structural_balance_conservation_explanation
      (framework
        |>.multidimensional_balance_and_interpretation_make_conservation_route_applicable
        problem group parameterCount multidimensional history
          divergenceEquations interpretation)

/-!
Noether's source-sensitive relation preserves the route actually used on
journal pp. 239 and 245: the multidimensional variational scope, the on-shell
divergence equations, and their conservation-law interpretation.
-/
def noetherBalanceConservationDerivationObtains
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History) :
    NoetherBalanceConservationDerivation -> Prop
  | .onShellMultidimensionalDivergenceLaws =>
      framework.multidimensional problem ∧
        framework.divergenceEquationsHold
            problem group history parameterCount ∧
          framework.MultidimensionalConservationInterpretation
            problem group parameterCount

/-!
The on-shell multidimensional divergence equations realize Noether's
source-sensitive balance explanation. This theorem consumes neither an
established shared conservation endpoint nor the ordinary explanation, and
it does not identify the route with Einstein's absent-exchange reduction.
-/
theorem
    on_shell_multidimensional_divergence_laws_realize_source_structural_balance_conservation_explanation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history)
      |>.DirectSourceStructuralBalanceConservationExplanationAt
        (framework.selectedConservationModel
          problem group parameterCount history)
        .onShellMultidimensionalDivergenceLaws
        (framework.noetherBalanceConservationDerivationObtains
          problem group parameterCount history) := by
  let shared :=
    framework.selectedConservationContext
      problem group parameterCount history
  have route :=
    framework
      |>.multidimensional_balance_and_interpretation_make_conservation_route_applicable
        problem group parameterCount multidimensional history
          divergenceEquations interpretation
  have source :
      framework.noetherBalanceConservationDerivationObtains
        problem group parameterCount history
          .onShellMultidimensionalDivergenceLaws :=
    ⟨multidimensional, divergenceEquations, interpretation⟩
  exact
    shared
      |>.source_derivation_and_applicable_route_realize_source_structural_balance_conservation_explanation
        .onShellMultidimensionalDivergenceLaws
          (framework.noetherBalanceConservationDerivationObtains
            problem group parameterCount history)
          source route

theorem multidimensional_balance_realizes_shared_conservation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history).ConservationEstablishedAt
        (framework.selectedConservationModel
          problem group parameterCount history) :=
  ConservationContext.applicable_route_establishes_conservation
    (framework.selectedConservationContext
      problem group parameterCount history)
    (framework
      |>.multidimensional_balance_and_interpretation_make_conservation_route_applicable
      problem group parameterCount multidimensional history
        divergenceEquations interpretation)

/--
Journal pp. 239 and 245: after the Euler expressions vanish, the selected
multidimensional equations `Div B = 0` are interpreted as conservation laws.
Thus the shared balance, scope, bridge, and conclusion are all active for the
selected current family and history.
-/
theorem multidimensional_balance_exhibits_nonvacuous_conservation_route
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationModel
      problem group parameterCount history)
        |>.NonvacuousBalanceConservationAt :=
  ConservationContext.established_conservation_exhibits_nonvacuous_balance_conservation
    (framework.selectedConservationContext
      problem group parameterCount history)
    (framework.multidimensional_balance_realizes_shared_conservation
      problem group parameterCount multidimensional history
        divergenceEquations interpretation)

/--
Noether's terminal multidimensional balance result realizes the shared
structural explanation in which the on-shell divergence equation and
multidimensional scope
jointly constrain the selected conserved-current phenomenon. This is weaker
than, and does not replace, the later paper-local explanation from the full
variational-symmetry derivation.
-/
theorem multidimensional_balance_realizes_structural_balance_explanation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history)
      |>.DirectStructuralBalanceConservationExplanationAt
        (framework.selectedConservationModel
          problem group parameterCount history) :=
  (framework.selectedConservationContext
    problem group parameterCount history)
    |>.established_conservation_realizes_structural_balance_explanation
      (framework.multidimensional_balance_realizes_shared_conservation
        problem group parameterCount multidimensional history
          divergenceEquations interpretation)

theorem noether_balance_model_inputs_establish_theory_model_grounding
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History)
    (multidimensional : framework.multidimensional problem)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history).TheoryModelGroundingAt
        (framework.selectedConservationInterpretation
          problem group parameterCount history)
        (selectedVariationalConservationTheory
          problem group parameterCount)
        (selectedVariationalConservationWorld
          problem group history parameterCount)
        (framework.selectedConservationModel
          problem group parameterCount history) := by
  let shared :=
    framework.selectedConservationContext
      problem group parameterCount history
  let interpretation :=
    framework.selectedConservationInterpretation
      problem group parameterCount history
  let model :=
    framework.selectedConservationModel
      problem group parameterCount history
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation
      (selectedVariationalConservationTheory
        problem group parameterCount)
      (selectedVariationalConservationWorld
        problem group history parameterCount)
      model
  · exact
      framework
        |>.multidimensional_balance_realizes_shared_selected_conservation_setup
          problem group parameterCount multidimensional history
            divergenceEquations
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, multidimensional⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem multidimensional_balance_realizes_theory_model_grounded_conservation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedConservationContext
      problem group parameterCount history).TheoryModelGroundedConservationAt
        (framework.selectedConservationInterpretation
          problem group parameterCount history)
        (selectedVariationalConservationTheory
          problem group parameterCount)
        (selectedVariationalConservationWorld
          problem group history parameterCount)
        (framework.selectedConservationModel
          problem group parameterCount history) := by
  let shared :=
    framework.selectedConservationContext
      problem group parameterCount history
  have established :=
    framework.multidimensional_balance_realizes_shared_conservation
      problem group parameterCount multidimensional history
        divergenceEquations interpretation
  exact
    shared
      |>.established_conservation_and_grounding_establish_theory_model_grounded_conservation
        (framework.selectedConservationInterpretation
          problem group parameterCount history)
        established
        (framework
          |>.noether_balance_model_inputs_establish_theory_model_grounding
            problem group parameterCount history multidimensional
              divergenceEquations)

/--
Noether's complete multidimensional route transfers every shared conservation
claim to the invariant variational theory and represented physical history.
-/
theorem multidimensional_balance_transfers_every_shared_conservation_claim
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount)
    (claim : ConservationClaim) :
    ((framework.selectedConservationContext
      problem group parameterCount history)
        |>.toTheoryModelContext
          (framework.selectedConservationInterpretation
            problem group parameterCount history)
        |>.theoryEntails
          (ConservationContext.conservationTheoryAt
            (selectedVariationalConservationTheory
              problem group parameterCount)
            (framework.selectedConservationModel
              problem group parameterCount history))
          claim ()) ∧
      ((framework.selectedConservationContext
        problem group parameterCount history)
          |>.toTheoryModelContext
            (framework.selectedConservationInterpretation
              problem group parameterCount history)
          |>.trueIn
            (ConservationContext.conservationWorldAt
              (selectedVariationalConservationWorld
                problem group history parameterCount)
              (framework.selectedConservationModel
                problem group parameterCount history))
            claim ()) := by
  have grounded :=
    framework.multidimensional_balance_realizes_theory_model_grounded_conservation
      problem group parameterCount multidimensional history
        divergenceEquations interpretation
  exact
    (framework.selectedConservationContext
      problem group parameterCount history)
      |>.grounded_conservation_transfers_every_shared_claim grounded claim

noncomputable def selectedFirstIntegralCurrents
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History) (parameterCount : Nat) :
    Fin parameterCount → FiniteCurrents.Current (framework.independentVariableCount problem) :=
  fun relation => (framework.finiteGenerator problem group history relation.val).current
    (framework.selectedVariationalSystem problem history)

/-- The actual Noether currents are constant on the selected regular
one-dimensional history domain. No functional-independence requirement is
imposed: the free-particle family in `FirstIntegrals` realizes nonlinear
dependence. Nor is such dependence required of every system. -/
def OneDimensionalFirstIntegralResult
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (history : History)
    (parameterCount : Nat) : Prop :=
  FirstIntegrals.FamilyResult (framework.selectedVariationalSystem problem history)
    (framework.selectedFirstIntegralCurrents problem group history parameterCount)

/--
Connected open history domains justify passage from zero derivative to a
single constant on each selected domain. This supplies no integral values;
the actual current constancy is derived by the imported mean value theorem.
-/
def OneDimensionalReduction
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) : Prop :=
  framework.oneDimensional problem →
    ∀ history,
      framework.divergenceEquationsHold
          problem group history parameterCount →
        FirstIntegrals.DomainInputs (framework.selectedVariationalSystem problem history).domain

/--
Equation elimination requires a reconstruction identity on arbitrary
smooth trial Euler fields and any initial or boundary constraints needed
to remove its kernel. Differential dependence alone does not supply these
data or allow an arbitrary subset of equations to be discarded.
-/
def InfiniteDependentEquationReduction
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat) : Prop :=
    framework.hasEulerLagrangeIdentities
      problem group functionCount derivativeOrder →
    ∀ history,
      framework.remainingEulerLagrangeEquationsHold
          problem group history functionCount →
        (framework.dependentEquationRecovery problem group history functionCount).Inputs
          (framework.selectedVariationalSystem problem history)
          (framework.arbitraryFunctionFamily problem group history functionCount).variation

/-- Exact separation of parameter and arbitrary-function parts of a mixed group. -/
def MixedGroupSeparationCalculation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (parameterCount functionCount derivativeOrder : Nat) : Prop :=
  framework.mixedContinuousGroup
      group parameterCount functionCount derivativeOrder →
    framework.invariantIntegralUnder problem group →
      framework.hasIndependentDivergenceRelations
          problem group parameterCount ∧
        framework.hasEulerLagrangeIdentities
            problem group functionCount derivativeOrder ∧
          framework.mixedDivergenceRelationsIndependentOfIdentities
            problem group parameterCount functionCount derivativeOrder

def HasInfiniteInvariantExtension
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (finiteGroup : Group) : Prop :=
  ∃ infiniteGroup functionCount derivativeOrder,
    framework.infiniteContinuousGroup
        infiniteGroup functionCount derivativeOrder ∧
      framework.subgroupOf finiteGroup infiniteGroup ∧
      framework.invariantIntegralUnder problem infiniteGroup

/-- Forward half of the improper-relation criterion in section 6. -/
def InfiniteExtensionMakesRelationsImproper
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (finiteGroup : Group)
    (parameterCount : Nat) : Prop :=
  framework.finiteContinuousGroup finiteGroup parameterCount →
    framework.invariantIntegralUnder problem finiteGroup →
      framework.HasInfiniteInvariantExtension problem finiteGroup →
        framework.ImproperDivergenceRelations
          problem finiteGroup parameterCount

/-- Converse half of the improper-relation criterion in section 6. -/
def ImproperRelationsReconstructInfiniteExtension
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (finiteGroup : Group)
    (parameterCount : Nat) : Prop :=
  framework.finiteContinuousGroup finiteGroup parameterCount →
    framework.invariantIntegralUnder problem finiteGroup →
      framework.ImproperDivergenceRelations
          problem finiteGroup parameterCount →
        framework.HasInfiniteInvariantExtension problem finiteGroup

/--
For translations, Noether identifies the corresponding divergence relations
with energy relations and preserves the same notion of impropriety.
-/
def TranslationEnergyIdentification
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (translationGroup : Group)
    (parameterCount : Nat) : Prop :=
  framework.translationGroup translationGroup →
    framework.finiteContinuousGroup translationGroup parameterCount →
      framework.invariantIntegralUnder problem translationGroup →
        framework.energyRelations
            problem translationGroup parameterCount ∧
          (framework.ImproperEnergyRelations
              problem translationGroup parameterCount ↔
            framework.ImproperDivergenceRelations
              problem translationGroup parameterCount)

theorem invariance_yields_infinitesimal_invariance_equation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (regular : framework.analyticOrRegularEnough problem)
    (firstVariation : framework.firstVariationIdentity problem)
    (invariant : framework.invariantIntegralUnder problem group)
    (calculation :
      framework.InvarianceVariationCalculation problem group) :
    framework.infinitesimalInvarianceEquation problem group :=
  calculation regular firstVariation invariant

/-- Noether's first theorem, forward direction. -/
theorem finite_symmetry_yields_independent_divergence_relations
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (conditions :
      framework.FiniteForwardConditions problem group parameterCount)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (coefficientCalculation :
      framework.FiniteCoefficientCalculation problem group parameterCount) :
    framework.hasIndependentDivergenceRelations
        problem group parameterCount ∧
      framework.EquationThirteenFiniteDivergenceFormulaAt
        problem group parameterCount := by
  have infinitesimal :=
    variationCalculation conditions.1 conditions.2.1 conditions.2.2.2.2
  exact
    coefficientCalculation conditions.2.2.1 conditions.2.2.2.1
      infinitesimal

/-- The finite-symmetry route retains Noether's actual equation (13), not
only a predicate saying that independent divergence relations exist. -/
theorem finite_symmetry_retains_equation_thirteen_divergence_formula
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (conditions :
      framework.FiniteForwardConditions problem group parameterCount)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (coefficientCalculation :
      framework.FiniteCoefficientCalculation problem group parameterCount) :
    framework.EquationThirteenFiniteDivergenceFormulaAt
      problem group parameterCount := by
  exact
    (framework.finite_symmetry_yields_independent_divergence_relations
      problem group parameterCount conditions variationCalculation
        coefficientCalculation).2

/--
The limiting clause of theorem I: infinitely many independent parameters,
still excluding arbitrary-function dependence, yield an infinite independent
family of divergence relations.
-/
theorem infinite_parameter_symmetry_yields_independent_divergence_relations
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (conditions :
      framework.InfiniteParameterForwardConditions problem group)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (coefficientCalculation :
      framework.InfiniteParameterCoefficientCalculation problem group) :
    framework.hasInfiniteIndependentDivergenceRelationFamily
      problem group := by
  have infinitesimal :=
    variationCalculation
      conditions.1 conditions.2.1 conditions.2.2.2.2
  exact
    coefficientCalculation
      conditions.2.2.1 conditions.2.2.2.1 infinitesimal

/-- The converse clause of theorem I in the infinite-parameter limit. -/
theorem infinite_parameter_relations_reconstruct_invariant_group
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (relations :
      framework.hasInfiniteIndependentDivergenceRelationFamily
        problem group)
    (integrate :
      framework.infiniteParameterRelationsIntegrateToGroup problem group)
    (admissible :
      framework.infiniteParameterReconstructionAdmissible problem group)
    (calculation :
      framework.InfiniteParameterConverseCalculation problem group) :
    framework.infiniteParameterContinuousGroup group ∧
      framework.excludesArbitraryFunctionDependence group ∧
      framework.invariantIntegralUnder problem group :=
  calculation relations integrate admissible

/-- Noether's first theorem, converse direction. -/
theorem finite_divergence_relations_reconstruct_invariant_group
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (relations :
      framework.hasIndependentDivergenceRelations
        problem group parameterCount)
    (integrate :
      framework.finiteRelationsIntegrateToGroup
        problem group parameterCount)
    (admissible :
      framework.finiteReconstructionAdmissible problem group)
    (calculation :
      framework.FiniteConverseCalculation
        problem group parameterCount) :
    framework.finiteContinuousGroup group parameterCount ∧
      framework.essentialFiniteGenerators group parameterCount ∧
      framework.invariantIntegralUnder problem group :=
  calculation relations integrate admissible

/-- Noether's second theorem, forward direction. -/
theorem infinite_symmetry_yields_euler_lagrange_identities
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat)
    (conditions :
      framework.InfiniteForwardConditions
        problem group functionCount derivativeOrder)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (arbitraryFunctionCalculation :
      framework.InfiniteArbitraryFunctionCalculation
        problem group functionCount derivativeOrder) :
    framework.hasEulerLagrangeIdentities
        problem group functionCount derivativeOrder ∧
      framework.EquationSixteenEulerIdentityFormulaAt
        problem group functionCount derivativeOrder := by
  have infinitesimal :=
    variationCalculation
      conditions.1 conditions.2.1 conditions.2.2.2.2.1
  have output :=
    arbitraryFunctionCalculation
      conditions.2.2.1 conditions.2.2.2.1 infinitesimal
        conditions.2.2.2.2.2.1 conditions.2.2.2.2.2.2
  have identities : framework.EquationSixteenEulerIdentityFormulaAt
      problem group functionCount derivativeOrder := by
    intro history regular
    have inputs := (output.2.2 history regular).2
    exact ⟨inputs.2.1, ArbitraryFunctions.Family.equation_sixteen_from_arbitrary_tests
      _ _ derivativeOrder inputs⟩
  exact ⟨⟨output.1, output.2.1, fun history regular => (output.2.2 history regular).1,
    identities⟩, identities⟩

/-- The theorem-II calculation retains equation (15)'s arbitrary-function
weighted integration-by-parts relation before the fundamental lemma extracts
the identities. -/
theorem infinite_symmetry_retains_equation_fifteen_integrated_by_parts_formula
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat)
    (conditions :
      framework.InfiniteForwardConditions
        problem group functionCount derivativeOrder)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (arbitraryFunctionCalculation :
      framework.InfiniteArbitraryFunctionCalculation
        problem group functionCount derivativeOrder) :
    framework.EquationFifteenIntegratedByPartsFormulaAt
      problem group functionCount derivativeOrder := by
  have infinitesimal :=
    variationCalculation
      conditions.1 conditions.2.1 conditions.2.2.2.2.1
  have output :=
    (arbitraryFunctionCalculation
      conditions.2.2.1 conditions.2.2.2.1 infinitesimal
        conditions.2.2.2.2.2.1 conditions.2.2.2.2.2.2)
  intro history regular
  have inputs := (output.2.2 history regular).2
  exact ⟨inputs.2.1, ArbitraryFunctions.Family.equation_fifteen_from_variation _ _ derivativeOrder inputs⟩

/-- The theorem-II route retains Noether's displayed equation (16), not only
a predicate saying that Euler-Lagrange identities exist. -/
theorem infinite_symmetry_retains_equation_sixteen_euler_identity_formula
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat)
    (conditions :
      framework.InfiniteForwardConditions
        problem group functionCount derivativeOrder)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (arbitraryFunctionCalculation :
      framework.InfiniteArbitraryFunctionCalculation
        problem group functionCount derivativeOrder) :
    framework.EquationSixteenEulerIdentityFormulaAt
      problem group functionCount derivativeOrder :=
  (framework.infinite_symmetry_yields_euler_lagrange_identities
    problem group functionCount derivativeOrder conditions
      variationCalculation arbitraryFunctionCalculation).2

/-- Noether's second theorem, converse direction. -/
theorem infinite_identities_reconstruct_invariant_group
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat)
    (identities :
      framework.hasEulerLagrangeIdentities
        problem group functionCount derivativeOrder)
    (integrate :
      framework.infiniteIdentitiesIntegrateToGroup
        problem group functionCount derivativeOrder)
    (admissible :
      framework.infiniteReconstructionAdmissible problem group)
    (calculation :
      framework.InfiniteConverseCalculation
        problem group functionCount derivativeOrder) :
    framework.infiniteContinuousGroup
        group functionCount derivativeOrder ∧
      framework.arbitraryFunctionGeneratorsUpTo
        group functionCount derivativeOrder ∧
      framework.invariantIntegralUnder problem group :=
  calculation identities integrate admissible

theorem finite_relations_yield_on_shell_divergence_equations
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (relations :
      framework.hasIndependentDivergenceRelations
        problem group parameterCount ∧
      framework.EquationThirteenFiniteDivergenceFormulaAt problem group parameterCount)
    (reduction :
      framework.FiniteOnShellReduction problem group parameterCount)
    (history : History)
    (onShell : framework.onShell problem history) :
    framework.divergenceEquationsHold
      problem group history parameterCount := by
  have regular := reduction relations.1 history onShell
  refine ⟨regular.1, fun relation selected => ?_⟩
  exact (framework.finiteGenerator problem group history relation)
    |>.on_shell_equation_thirteen_gives_local_conservation
      (framework.selectedVariationalSystem problem history)
      (relations.2 history onShell.1 relation selected) (regular.2 relation selected) onShell

/-- The selected finite generator realizes the shared coordinate-current law. -/
theorem finite_relations_realize_nonvacuous_coordinate_balance
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (relations : framework.hasIndependentDivergenceRelations problem group parameterCount ∧
      framework.EquationThirteenFiniteDivergenceFormulaAt problem group parameterCount)
    (reduction : framework.FiniteOnShellReduction problem group parameterCount)
    (history : History) (onShell : framework.onShell problem history)
    (relation : Nat) (selected : relation < parameterCount) :
    PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance
      ((framework.finiteGenerator problem group history relation).current
        (framework.selectedVariationalSystem problem history))
      (framework.selectedVariationalSystem problem history).domain := by
  have balance := (framework.finite_relations_yield_on_shell_divergence_equations
    problem group parameterCount relations reduction history onShell).2 relation selected
  exact PhysicsLogic.Framework.CoordinateCurrent.nonvacuous_balance_of_local_balance _ _
    balance.1.1 balance.1.2.2.1 balance.2

theorem finite_relations_yield_field_equation_current_balance
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (relations :
      framework.hasIndependentDivergenceRelations
        problem group parameterCount ∧
      framework.EquationThirteenFiniteDivergenceFormulaAt problem group parameterCount)
    (reduction :
      framework.FiniteFieldEquationBalanceReduction
        problem group parameterCount)
    (history : History)
    (fieldEquations :
      framework.eulerExpressionsIdentifiedWithFieldEquations
        problem history) :
    framework.fieldEquationCurrentBalanceHolds
      problem group history parameterCount := by
  have regular := reduction relations.1 history fieldEquations
  refine ⟨regular.1, fun relation selected => ?_⟩
  exact (framework.finiteGenerator problem group history relation)
    |>.identified_field_equations_give_source_balance
      (framework.selectedVariationalSystem problem history) (framework.materialSource problem history)
      (relations.2 history fieldEquations.1 relation selected) (regular.2 relation selected) fieldEquations

theorem multidimensional_divergence_equations_are_conservation_laws
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (multidimensional : framework.multidimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    framework.conservationLawsHold
      problem group history parameterCount := by
  have selected :=
    ConservationContext.conservation_conclusion_from_established_route
      (framework.selectedConservationContext
        problem group parameterCount history)
      (framework.multidimensional_balance_realizes_shared_conservation
        problem group parameterCount multidimensional history
          divergenceEquations interpretation)
  exact selected.2

theorem one_dimensional_divergence_equations_yield_first_integrals
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (oneDimensional : framework.oneDimensional problem)
    (history : History)
    (divergenceEquations :
      framework.divergenceEquationsHold
        problem group history parameterCount)
    (reduction :
      framework.OneDimensionalReduction problem group parameterCount) :
    framework.OneDimensionalFirstIntegralResult
      problem group history parameterCount := by
  exact FirstIntegrals.local_conservation_gives_first_integrals
    (framework.selectedVariationalSystem problem history)
    (framework.selectedFirstIntegralCurrents problem group history parameterCount)
    oneDimensional divergenceEquations.1
    (reduction oneDimensional history divergenceEquations)
    (fun relation => divergenceEquations.2 relation.val relation.isLt)

theorem infinite_identities_make_euler_lagrange_equations_dependent
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (functionCount derivativeOrder : Nat)
    (identities :
      framework.hasEulerLagrangeIdentities
        problem group functionCount derivativeOrder)
    (reduction :
      framework.InfiniteDependentEquationReduction
        problem group functionCount derivativeOrder)
    (history : History)
    (remaining :
      framework.remainingEulerLagrangeEquationsHold
        problem group history functionCount) :
    framework.dependentEulerLagrangeEquationsHold
      problem group history functionCount := by
  exact EulerDependence.Recovery.identities_and_recovery_give_selected_equations
    (framework.dependentEquationRecovery problem group history functionCount)
    (framework.selectedVariationalSystem problem history)
    (framework.arbitraryFunctionFamily problem group history functionCount)
    identities.1 (identities.2.2.2 history remaining.1).2 remaining
    (reduction identities history remaining)

theorem mixed_group_yields_relations_and_identities
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group)
    (parameterCount functionCount derivativeOrder : Nat)
    (mixed :
      framework.mixedContinuousGroup
        group parameterCount functionCount derivativeOrder)
    (invariant : framework.invariantIntegralUnder problem group)
    (calculation :
      framework.MixedGroupSeparationCalculation
        problem group parameterCount functionCount derivativeOrder) :
    framework.hasIndependentDivergenceRelations
        problem group parameterCount ∧
      framework.hasEulerLagrangeIdentities
          problem group functionCount derivativeOrder ∧
        framework.mixedDivergenceRelationsIndependentOfIdentities
          problem group parameterCount functionCount derivativeOrder :=
  calculation mixed invariant

/-- Noether's generalized group-theoretic formulation of Hilbert's claim. -/
theorem divergence_relations_are_improper_iff_infinite_extension_exists
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (finiteGroup : Group) (parameterCount : Nat)
    (finite :
      framework.finiteContinuousGroup finiteGroup parameterCount)
    (invariant :
      framework.invariantIntegralUnder problem finiteGroup)
    (forward :
      framework.InfiniteExtensionMakesRelationsImproper
        problem finiteGroup parameterCount)
    (converse :
      framework.ImproperRelationsReconstructInfiniteExtension
        problem finiteGroup parameterCount) :
    framework.ImproperDivergenceRelations
        problem finiteGroup parameterCount ↔
      framework.HasInfiniteInvariantExtension problem finiteGroup :=
  ⟨converse finite invariant, forward finite invariant⟩

theorem translation_energy_relations_are_improper_iff_infinite_extension_exists
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (translationGroup : Group) (parameterCount : Nat)
    (translation : framework.translationGroup translationGroup)
    (finite :
      framework.finiteContinuousGroup translationGroup parameterCount)
    (invariant :
      framework.invariantIntegralUnder problem translationGroup)
    (identification :
      framework.TranslationEnergyIdentification
        problem translationGroup parameterCount)
    (forward :
      framework.InfiniteExtensionMakesRelationsImproper
        problem translationGroup parameterCount)
    (converse :
      framework.ImproperRelationsReconstructInfiniteExtension
        problem translationGroup parameterCount) :
    framework.energyRelations
        problem translationGroup parameterCount ∧
      (framework.ImproperEnergyRelations
          problem translationGroup parameterCount ↔
        framework.HasInfiniteInvariantExtension problem translationGroup) := by
  have identified := identification translation finite invariant
  refine ⟨identified.1, ?_⟩
  exact
    identified.2.trans
      (framework.divergence_relations_are_improper_iff_infinite_extension_exists
        problem translationGroup parameterCount finite invariant
          forward converse)

theorem no_infinite_extension_makes_translation_energy_relations_proper
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (translationGroup : Group) (parameterCount : Nat)
    (energy :
      framework.energyRelations problem translationGroup parameterCount)
    (criterion :
      framework.ImproperEnergyRelations
          problem translationGroup parameterCount ↔
        framework.HasInfiniteInvariantExtension problem translationGroup)
    (noExtension :
      ¬framework.HasInfiniteInvariantExtension problem translationGroup) :
    framework.ProperEnergyRelations
      problem translationGroup parameterCount :=
  ⟨energy, fun improper => noExtension (criterion.mp improper)⟩

/-!
## Structural-explanation adapter

The adapter does not identify observed conservation with its explanation.
Its constraint is the calculated finite family of divergence relations,
together with multidimensional and on-shell scope. The paper's reduction and
interpretation bridges establish that every history satisfying that selected
constraint exhibits the corresponding conservation law.
-/

def toStructuralConservationExplanationContext
    (framework : VariationalFramework Problem Group History) :
    StructuralExplanationContext
      History (Group × Nat) (Group × Nat) Problem where
  satisfies := fun history constraint problem =>
    framework.onShell problem history ∧
      framework.multidimensional problem ∧
        framework.hasIndependentDivergenceRelations
          problem constraint.1 constraint.2
  phenomenonObtains := fun history phenomenon problem =>
    framework.conservationLawsHold
      problem phenomenon.1 history phenomenon.2

theorem finite_variational_route_realizes_structural_conservation_explanation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (history : History)
    (conditions :
      framework.FiniteForwardConditions problem group parameterCount)
    (multidimensional : framework.multidimensional problem)
    (onShell : framework.onShell problem history)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (coefficientCalculation :
      framework.FiniteCoefficientCalculation problem group parameterCount)
    (reduction :
      framework.FiniteOnShellReduction problem group parameterCount)
    (interpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    framework.toStructuralConservationExplanationContext
      |>.StructurallyExplains history (group, parameterCount) problem := by
  have relations :=
    framework.finite_symmetry_yields_independent_divergence_relations
      problem group parameterCount conditions
        variationCalculation coefficientCalculation
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      framework.toStructuralConservationExplanationContext
      history (group, parameterCount) (group, parameterCount) problem
  · exact ⟨onShell, multidimensional, relations.1⟩
  · intro candidate satisfies
    have divergence :=
      framework.finite_relations_yield_on_shell_divergence_equations
        problem group parameterCount ⟨satisfies.2.2, relations.2⟩ reduction candidate satisfies.1
    exact interpretation satisfies.2.1 candidate divergence

/--
Projection of one selected variational problem and group into variational
symmetry and conservation, without supplying a physical state action or
classifying the transformation as physical or descriptive.
-/
def selectedPhilosophyContext
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat) :
    PhysicsLogic.Philosophy.Symmetry.VariationalSymmetryContext Unit Unit where
  variationalSymmetry := fun _ _ =>
    framework.invariantIntegralUnder problem group
  conservationLaw := fun _ _ =>
    ∀ history,
      framework.onShell problem history →
        framework.conservationLawsHold
          problem group history parameterCount

theorem selected_finite_noether_route_realizes_philosophy_bridge
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (relations :
      framework.hasIndependentDivergenceRelations
        problem group parameterCount ∧
      framework.EquationThirteenFiniteDivergenceFormulaAt problem group parameterCount)
    (multidimensional : framework.multidimensional problem)
    (onShellReduction :
      framework.FiniteOnShellReduction problem group parameterCount)
    (conservationInterpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedPhilosophyContext
      problem group parameterCount).NoetherBridge := by
  intro _law _transformation _ history onShell
  have divergenceEquations :=
    framework.finite_relations_yield_on_shell_divergence_equations
      problem group parameterCount relations onShellReduction history onShell
  exact
    framework.multidimensional_divergence_equations_are_conservation_laws
      problem group parameterCount multidimensional history divergenceEquations
        conservationInterpretation

theorem selected_finite_variational_symmetry_yields_shared_conservation
    (framework : VariationalFramework Problem Group History)
    (problem : Problem) (group : Group) (parameterCount : Nat)
    (regular : framework.analyticOrRegularEnough problem)
    (firstVariation : framework.firstVariationIdentity problem)
    (finite : framework.finiteContinuousGroup group parameterCount)
    (essential : framework.essentialFiniteGenerators group parameterCount)
    (multidimensional : framework.multidimensional problem)
    (invariant : framework.invariantIntegralUnder problem group)
    (variationCalculation :
      framework.InvarianceVariationCalculation problem group)
    (coefficientCalculation :
      framework.FiniteCoefficientCalculation problem group parameterCount)
    (onShellReduction :
      framework.FiniteOnShellReduction problem group parameterCount)
    (conservationInterpretation :
      framework.MultidimensionalConservationInterpretation
        problem group parameterCount) :
    (framework.selectedPhilosophyContext
      problem group parameterCount).conservationLaw
      () () := by
  have conditions :
      framework.FiniteForwardConditions problem group parameterCount :=
    ⟨regular, firstVariation, finite, essential, invariant⟩
  have relations :=
    framework.finite_symmetry_yields_independent_divergence_relations
      problem group parameterCount conditions variationCalculation
        coefficientCalculation
  exact
    PhysicsLogic.Philosophy.Symmetry.variational_symmetry_yields_conservation_only_through_bridge
      (framework.selectedPhilosophyContext problem group parameterCount)
        () () invariant
        (framework.selected_finite_noether_route_realizes_philosophy_bridge
          problem group parameterCount relations multidimensional
            onShellReduction conservationInterpretation)

namespace Countermodels

/-!
The countermodels below use finite value-level readouts. The selected Euler
expressions, generator variations, current divergences, derivative
coefficients, histories, and current decompositions remain visible, so the
invalid converses do not depend on proposition labels being assigned fixed
truth values.
-/

structure FiniteDivergenceReadout where
  dependentVariableCount : Nat
  essentialParameterCount : Nat
  declaredRelationCount : Nat
  invariantIntegralResidualValue : Real
  eulerExpressionValue : Nat → Real
  generatorVariationValue : Nat → Nat → Real
  currentDivergenceValue : Nat → Real

namespace FiniteDivergenceReadout

def HasFiniteInvariantGroup (readout : FiniteDivergenceReadout) : Prop :=
  0 < readout.essentialParameterCount ∧
    readout.invariantIntegralResidualValue = 0

/-- A one-generator family is independent when its variation is nonzero. -/
def HasIndependentDivergenceRelations
    (readout : FiniteDivergenceReadout) : Prop :=
  readout.essentialParameterCount = 1 ∧
    readout.declaredRelationCount = readout.essentialParameterCount ∧
      0 < (Finset.range readout.dependentVariableCount).sum
        (fun fieldIndex =>
          readout.generatorVariationValue fieldIndex 0 ^ 2)

/-- The finite readout of Noether's p. 242 equation (13). -/
def RetainsEquationThirteenFormula
    (readout : FiniteDivergenceReadout) : Prop :=
  ∀ relationIndex,
    relationIndex < readout.essentialParameterCount →
      (Finset.range readout.dependentVariableCount).sum
          (fun fieldIndex =>
            readout.eulerExpressionValue fieldIndex *
              readout.generatorVariationValue fieldIndex relationIndex) =
        readout.currentDivergenceValue relationIndex

end FiniteDivergenceReadout

inductive CandidateFiniteDivergenceEncoding where
  | namedRelationsOnly
  | equationThirteenRetained
deriving DecidableEq, Repr

def candidateFiniteDivergenceReadout :
    CandidateFiniteDivergenceEncoding → FiniteDivergenceReadout
  | .namedRelationsOnly =>
      { dependentVariableCount := 2
        essentialParameterCount := 1
        declaredRelationCount := 1
        invariantIntegralResidualValue := 0
        eulerExpressionValue := fun fieldIndex =>
          if fieldIndex = 0 then 1 else 2
        generatorVariationValue := fun fieldIndex _ =>
          if fieldIndex = 0 then 1 else 0
        currentDivergenceValue := fun _ => 0 }
  | .equationThirteenRetained =>
      { dependentVariableCount := 2
        essentialParameterCount := 1
        declaredRelationCount := 1
        invariantIntegralResidualValue := 0
        eulerExpressionValue := fun fieldIndex =>
          if fieldIndex = 0 then 1 else 2
        generatorVariationValue := fun fieldIndex _ =>
          if fieldIndex = 0 then 1 else 0
        currentDivergenceValue := fun _ => 1 }

def candidateHasIndependentDivergenceRelations :
    CandidateFiniteDivergenceEncoding → Prop
  | encoding =>
      (candidateFiniteDivergenceReadout encoding)
        |>.HasIndependentDivergenceRelations

def candidateRetainsEquationThirteenFormula :
    CandidateFiniteDivergenceEncoding → Prop
  | encoding =>
      (candidateFiniteDivergenceReadout encoding)
        |>.RetainsEquationThirteenFormula

theorem
    named_divergence_relations_do_not_supply_equation_thirteen_formula :
    candidateHasIndependentDivergenceRelations .namedRelationsOnly ∧
      ¬candidateRetainsEquationThirteenFormula .namedRelationsOnly := by
  constructor
  · norm_num [candidateHasIndependentDivergenceRelations,
      FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      candidateFiniteDivergenceReadout, Finset.sum_range_succ]
  · intro equationThirteen
    have firstRelation := equationThirteen 0 (by
      norm_num [candidateRetainsEquationThirteenFormula,
        candidateFiniteDivergenceReadout])
    norm_num [candidateRetainsEquationThirteenFormula,
      FiniteDivergenceReadout.RetainsEquationThirteenFormula,
      candidateFiniteDivergenceReadout,
      Finset.sum_range_succ] at firstRelation

structure EulerIdentityReadout where
  dependentVariableCount : Nat
  arbitraryFunctionCount : Nat
  declaredIdentityCount : Nat
  derivativeOrder : Nat
  integratedDerivativeTermValue : Nat → Nat → Nat → Real
  arbitraryFunctionValue : Nat → Real
  remainderDivergenceValue : Real

namespace EulerIdentityReadout

def AlternatingCoefficientValue
    (readout : EulerIdentityReadout) (functionIndex : Nat) : Real :=
  (Finset.range readout.dependentVariableCount).sum
    (fun fieldIndex =>
      (Finset.range (readout.derivativeOrder + 1)).sum
        (fun order =>
          (-1 : Real) ^ order *
            readout.integratedDerivativeTermValue
              functionIndex fieldIndex order))

def HasEulerLagrangeIdentities
    (readout : EulerIdentityReadout) : Prop :=
  0 < readout.arbitraryFunctionCount ∧
    readout.declaredIdentityCount = readout.arbitraryFunctionCount

/-- The arbitrary-function-weighted equality on p. 243, equation (15). -/
def RetainsEquationFifteenFormula
    (readout : EulerIdentityReadout) : Prop :=
  (Finset.range readout.arbitraryFunctionCount).sum
      (fun functionIndex =>
        readout.AlternatingCoefficientValue functionIndex *
          readout.arbitraryFunctionValue functionIndex) =
    readout.remainderDivergenceValue

/-- Each alternating coefficient vanishes in p. 243, equation (16). -/
def RetainsEquationSixteenFormula
    (readout : EulerIdentityReadout) : Prop :=
  ∀ functionIndex,
    functionIndex < readout.arbitraryFunctionCount →
      readout.AlternatingCoefficientValue functionIndex = 0

end EulerIdentityReadout

inductive CandidateEulerIdentityEncoding where
  | namedIdentitiesOnly
  | equationSixteenRetained
deriving DecidableEq, Repr

def candidateEulerIdentityReadout :
    CandidateEulerIdentityEncoding → EulerIdentityReadout
  | .namedIdentitiesOnly =>
      { dependentVariableCount := 1
        arbitraryFunctionCount := 1
        declaredIdentityCount := 1
        derivativeOrder := 1
        integratedDerivativeTermValue := fun _ _ order =>
          if order = 0 then 1 else 0
        arbitraryFunctionValue := fun _ => 1
        remainderDivergenceValue := 1 }
  | .equationSixteenRetained =>
      { dependentVariableCount := 1
        arbitraryFunctionCount := 1
        declaredIdentityCount := 1
        derivativeOrder := 1
        integratedDerivativeTermValue := fun _ _ _ => 1
        arbitraryFunctionValue := fun _ => 1
        remainderDivergenceValue := 0 }

def candidateHasEulerLagrangeIdentities :
    CandidateEulerIdentityEncoding → Prop
  | encoding =>
      (candidateEulerIdentityReadout encoding).HasEulerLagrangeIdentities

def candidateRetainsEquationFifteenFormula :
    CandidateEulerIdentityEncoding → Prop
  | encoding =>
      (candidateEulerIdentityReadout encoding).RetainsEquationFifteenFormula

def candidateRetainsEquationSixteenFormula :
    CandidateEulerIdentityEncoding → Prop
  | encoding =>
      (candidateEulerIdentityReadout encoding).RetainsEquationSixteenFormula

theorem
    named_euler_lagrange_identities_do_not_supply_equation_sixteen_formula :
    candidateHasEulerLagrangeIdentities .namedIdentitiesOnly ∧
      candidateRetainsEquationFifteenFormula .namedIdentitiesOnly ∧
        ¬candidateRetainsEquationSixteenFormula .namedIdentitiesOnly := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [candidateHasEulerLagrangeIdentities,
      EulerIdentityReadout.HasEulerLagrangeIdentities,
      candidateEulerIdentityReadout]
  · norm_num [candidateRetainsEquationFifteenFormula,
      EulerIdentityReadout.RetainsEquationFifteenFormula,
      EulerIdentityReadout.AlternatingCoefficientValue,
      candidateEulerIdentityReadout, Finset.sum_range_succ]
    rfl
  · intro equationSixteen
    have firstIdentity := equationSixteen 0 (by
      norm_num [candidateRetainsEquationSixteenFormula,
        candidateEulerIdentityReadout])
    norm_num [candidateRetainsEquationSixteenFormula,
      EulerIdentityReadout.RetainsEquationSixteenFormula,
      EulerIdentityReadout.AlternatingCoefficientValue,
      candidateEulerIdentityReadout,
      Finset.sum_range_succ] at firstIdentity
    exact (by norm_num : (1 : Real) ≠ 0) firstIdentity

structure VariationalGroupScopeReadout where
  finite : FiniteDivergenceReadout
  infiniteParameterModeValue : Nat → Nat
  infiniteRelationModeValue : Nat → Nat
  arbitraryFunctionCount : Nat
  declaredIdentityCount : Nat
  identityZeroDerivativeValue : Real
  identityFirstDerivativeValue : Real
  finiteSignatureEulerCoefficient : Real
  finiteSignatureDerivativeCoefficient : Real
  identitySignatureEulerCoefficient : Real
  identitySignatureDerivativeCoefficient : Real

namespace VariationalGroupScopeReadout

def HasInfiniteIndependentDivergenceRelationFamily
    (readout : VariationalGroupScopeReadout) : Prop :=
  Function.Injective readout.infiniteParameterModeValue ∧
    Function.Injective readout.infiniteRelationModeValue ∧
      ∀ mode,
        0 < readout.infiniteParameterModeValue mode ∧
          readout.infiniteRelationModeValue mode =
            readout.infiniteParameterModeValue mode

def HasArbitraryFunctionIdentities
    (readout : VariationalGroupScopeReadout) : Prop :=
  0 < readout.arbitraryFunctionCount ∧
    readout.declaredIdentityCount = readout.arbitraryFunctionCount ∧
      readout.identityZeroDerivativeValue -
          readout.identityFirstDerivativeValue = 0

def MixedRelationsAndIdentitiesAreIndependent
    (readout : VariationalGroupScopeReadout) : Prop :=
  readout.finiteSignatureEulerCoefficient *
      readout.identitySignatureDerivativeCoefficient -
    readout.finiteSignatureDerivativeCoefficient *
      readout.identitySignatureEulerCoefficient ≠ 0

end VariationalGroupScopeReadout

def finiteOnlyReadout : VariationalGroupScopeReadout where
  finite := candidateFiniteDivergenceReadout .equationThirteenRetained
  infiniteParameterModeValue := fun _ => 0
  infiniteRelationModeValue := fun _ => 0
  arbitraryFunctionCount := 0
  declaredIdentityCount := 0
  identityZeroDerivativeValue := 1
  identityFirstDerivativeValue := 0
  finiteSignatureEulerCoefficient := 1
  finiteSignatureDerivativeCoefficient := 0
  identitySignatureEulerCoefficient := 0
  identitySignatureDerivativeCoefficient := 0

theorem finite_invariance_does_not_imply_arbitrary_function_identities :
    finiteOnlyReadout.finite.HasFiniteInvariantGroup ∧
      finiteOnlyReadout.finite.HasIndependentDivergenceRelations ∧
        finiteOnlyReadout.finite.RetainsEquationThirteenFormula ∧
          finiteOnlyReadout.arbitraryFunctionCount = 0 ∧
            ¬finiteOnlyReadout.HasArbitraryFunctionIdentities := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · norm_num [FiniteDivergenceReadout.HasFiniteInvariantGroup,
      finiteOnlyReadout, candidateFiniteDivergenceReadout]
  · norm_num [FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      finiteOnlyReadout, candidateFiniteDivergenceReadout,
      Finset.sum_range_succ]
  · intro relationIndex relationIndexBound
    have relationIndexBoundOne : relationIndex < 1 := by
      simpa [finiteOnlyReadout, candidateFiniteDivergenceReadout] using
        relationIndexBound
    have relationIndexZero : relationIndex = 0 := by omega
    subst relationIndex
    norm_num [FiniteDivergenceReadout.RetainsEquationThirteenFormula,
      finiteOnlyReadout, candidateFiniteDivergenceReadout,
      Finset.sum_range_succ]
  · norm_num [VariationalGroupScopeReadout.HasArbitraryFunctionIdentities,
      finiteOnlyReadout]

def infiniteParameterOnlyReadout : VariationalGroupScopeReadout :=
  { finiteOnlyReadout with
    infiniteParameterModeValue := fun mode => mode + 1
    infiniteRelationModeValue := fun mode => mode + 1 }

theorem infinitely_many_parameters_need_not_be_arbitrary_function_dependence :
    VariationalGroupScopeReadout.HasInfiniteIndependentDivergenceRelationFamily
        infiniteParameterOnlyReadout ∧
      infiniteParameterOnlyReadout.arbitraryFunctionCount = 0 ∧
        ¬infiniteParameterOnlyReadout.HasArbitraryFunctionIdentities := by
  refine ⟨?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro first second equalModes
      exact Nat.add_right_cancel equalModes
    · intro first second equalModes
      exact Nat.add_right_cancel equalModes
    · intro mode
      simp [infiniteParameterOnlyReadout, finiteOnlyReadout]
  · norm_num [VariationalGroupScopeReadout.HasArbitraryFunctionIdentities,
      infiniteParameterOnlyReadout, finiteOnlyReadout]

def mixedWithoutIndependenceReadout : VariationalGroupScopeReadout :=
  { finiteOnlyReadout with
    arbitraryFunctionCount := 1
    declaredIdentityCount := 1
    identityZeroDerivativeValue := 1
    identityFirstDerivativeValue := 1
    finiteSignatureEulerCoefficient := 1
    finiteSignatureDerivativeCoefficient := 0
    identitySignatureEulerCoefficient := 1
    identitySignatureDerivativeCoefficient := 0 }

theorem mixed_relations_and_identities_do_not_establish_their_independence :
    FiniteDivergenceReadout.HasIndependentDivergenceRelations
        mixedWithoutIndependenceReadout.finite ∧
      FiniteDivergenceReadout.RetainsEquationThirteenFormula
          mixedWithoutIndependenceReadout.finite ∧
        mixedWithoutIndependenceReadout.HasArbitraryFunctionIdentities ∧
          ¬VariationalGroupScopeReadout.MixedRelationsAndIdentitiesAreIndependent
            mixedWithoutIndependenceReadout := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      mixedWithoutIndependenceReadout, finiteOnlyReadout,
      candidateFiniteDivergenceReadout, Finset.sum_range_succ]
  · intro relationIndex relationIndexBound
    have relationIndexBoundOne : relationIndex < 1 := by
      simpa [mixedWithoutIndependenceReadout, finiteOnlyReadout,
        candidateFiniteDivergenceReadout] using relationIndexBound
    have relationIndexZero : relationIndex = 0 := by omega
    subst relationIndex
    norm_num [FiniteDivergenceReadout.RetainsEquationThirteenFormula,
      mixedWithoutIndependenceReadout, finiteOnlyReadout,
      candidateFiniteDivergenceReadout, Finset.sum_range_succ]
  · norm_num [VariationalGroupScopeReadout.HasArbitraryFunctionIdentities,
      mixedWithoutIndependenceReadout, finiteOnlyReadout]
  · norm_num [VariationalGroupScopeReadout.MixedRelationsAndIdentitiesAreIndependent,
      mixedWithoutIndependenceReadout, finiteOnlyReadout]

structure EquationHistoryReadout where
  finite : FiniteDivergenceReadout
  independentVariableCount : Nat
  historyLabel : Nat
  fieldEquationValue : Nat → Real

namespace EquationHistoryReadout

def IsOnShell (readout : EquationHistoryReadout) : Prop :=
  ∀ fieldIndex,
    fieldIndex < readout.finite.dependentVariableCount →
      readout.finite.eulerExpressionValue fieldIndex = 0

def EulerExpressionsAreFieldEquations
    (readout : EquationHistoryReadout) : Prop :=
  ∀ fieldIndex,
    fieldIndex < readout.finite.dependentVariableCount →
      readout.fieldEquationValue fieldIndex =
        readout.finite.eulerExpressionValue fieldIndex

def HasSourcefulFieldEquationBalance
    (readout : EquationHistoryReadout) : Prop :=
  ∀ relationIndex,
    relationIndex < readout.finite.essentialParameterCount →
      (Finset.range readout.finite.dependentVariableCount).sum
          (fun fieldIndex =>
            readout.fieldEquationValue fieldIndex *
              readout.finite.generatorVariationValue
                fieldIndex relationIndex) =
        readout.finite.currentDivergenceValue relationIndex

def HasOnShellDivergenceEquations
    (readout : EquationHistoryReadout) : Prop :=
  ∀ relationIndex,
    relationIndex < readout.finite.essentialParameterCount →
      readout.finite.currentDivergenceValue relationIndex = 0

def IsMultidimensional (readout : EquationHistoryReadout) : Prop :=
  1 < readout.independentVariableCount

end EquationHistoryReadout

def offShellBalanceReadout : EquationHistoryReadout where
  finite := candidateFiniteDivergenceReadout .equationThirteenRetained
  independentVariableCount := 2
  historyLabel := 0
  fieldEquationValue := fun fieldIndex =>
    if fieldIndex = 0 then 1 else 2

theorem divergence_relation_is_not_an_off_shell_divergence_equation :
    FiniteDivergenceReadout.HasIndependentDivergenceRelations
        offShellBalanceReadout.finite ∧
      FiniteDivergenceReadout.RetainsEquationThirteenFormula
          offShellBalanceReadout.finite ∧
        ¬EquationHistoryReadout.IsOnShell offShellBalanceReadout ∧
          ¬EquationHistoryReadout.HasOnShellDivergenceEquations
            offShellBalanceReadout := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      offShellBalanceReadout, candidateFiniteDivergenceReadout,
      Finset.sum_range_succ]
  · intro relationIndex relationIndexBound
    have relationIndexBoundOne : relationIndex < 1 := by
      simpa [offShellBalanceReadout, candidateFiniteDivergenceReadout] using
        relationIndexBound
    have relationIndexZero : relationIndex = 0 := by omega
    subst relationIndex
    norm_num [FiniteDivergenceReadout.RetainsEquationThirteenFormula,
      offShellBalanceReadout, candidateFiniteDivergenceReadout,
      Finset.sum_range_succ]
  · intro onShell
    have firstEuler := onShell 0 (by
      norm_num [EquationHistoryReadout.IsOnShell, offShellBalanceReadout,
        candidateFiniteDivergenceReadout])
    norm_num [EquationHistoryReadout.IsOnShell, offShellBalanceReadout,
      candidateFiniteDivergenceReadout] at firstEuler
  · intro divergence
    have firstDivergence := divergence 0 (by
      norm_num [EquationHistoryReadout.HasOnShellDivergenceEquations,
        offShellBalanceReadout, candidateFiniteDivergenceReadout])
    norm_num [EquationHistoryReadout.HasOnShellDivergenceEquations,
      offShellBalanceReadout,
      candidateFiniteDivergenceReadout] at firstDivergence

theorem field_equation_balance_is_not_on_shell_divergence_equation :
    EquationHistoryReadout.EulerExpressionsAreFieldEquations
        offShellBalanceReadout ∧
      EquationHistoryReadout.HasSourcefulFieldEquationBalance
          offShellBalanceReadout ∧
        ¬EquationHistoryReadout.HasOnShellDivergenceEquations
          offShellBalanceReadout := by
  refine ⟨?_, ?_, ?_⟩
  · intro fieldIndex fieldIndexBound
    simp [offShellBalanceReadout, candidateFiniteDivergenceReadout]
  · intro relationIndex relationIndexBound
    have relationIndexBoundOne : relationIndex < 1 := by
      simpa [offShellBalanceReadout, candidateFiniteDivergenceReadout] using
        relationIndexBound
    have relationIndexZero : relationIndex = 0 := by omega
    subst relationIndex
    norm_num [EquationHistoryReadout.HasSourcefulFieldEquationBalance,
      offShellBalanceReadout, candidateFiniteDivergenceReadout,
      Finset.sum_range_succ]
  · intro divergence
    have firstDivergence := divergence 0 (by
      norm_num [EquationHistoryReadout.HasOnShellDivergenceEquations,
        offShellBalanceReadout, candidateFiniteDivergenceReadout])
    norm_num [EquationHistoryReadout.HasOnShellDivergenceEquations,
      offShellBalanceReadout,
      candidateFiniteDivergenceReadout] at firstDivergence

def onShellWithoutFiniteRelationsReadout : EquationHistoryReadout where
  finite :=
    { dependentVariableCount := 2
      essentialParameterCount := 1
      declaredRelationCount := 0
      invariantIntegralResidualValue := 0
      eulerExpressionValue := fun _ => 0
      generatorVariationValue := fun fieldIndex _ =>
        if fieldIndex = 0 then 1 else 0
      currentDivergenceValue := fun _ => 1 }
  independentVariableCount := 2
  historyLabel := 0
  fieldEquationValue := fun _ => 0

def noRelationSymmetryContext :
    PhysicsLogic.Philosophy.Symmetry.VariationalSymmetryContext Nat Nat where
  variationalSymmetry := fun law transformation =>
    law = onShellWithoutFiniteRelationsReadout.finite.essentialParameterCount ∧
      transformation = law ∧
        onShellWithoutFiniteRelationsReadout.finite.invariantIntegralResidualValue = 0
  conservationLaw := fun law transformation =>
    law = onShellWithoutFiniteRelationsReadout.finite.essentialParameterCount ∧
      transformation = law ∧
        FiniteDivergenceReadout.HasIndependentDivergenceRelations
            onShellWithoutFiniteRelationsReadout.finite ∧
          FiniteDivergenceReadout.RetainsEquationThirteenFormula
              onShellWithoutFiniteRelationsReadout.finite ∧
            EquationHistoryReadout.IsOnShell
                onShellWithoutFiniteRelationsReadout ∧
              EquationHistoryReadout.HasOnShellDivergenceEquations
                  onShellWithoutFiniteRelationsReadout ∧
                EquationHistoryReadout.IsMultidimensional
                  onShellWithoutFiniteRelationsReadout

theorem finite_invariance_does_not_supply_noether_bridge_without_relations :
    FiniteDivergenceReadout.HasFiniteInvariantGroup
        onShellWithoutFiniteRelationsReadout.finite ∧
      EquationHistoryReadout.IsMultidimensional
          onShellWithoutFiniteRelationsReadout ∧
        ¬FiniteDivergenceReadout.HasIndependentDivergenceRelations
            onShellWithoutFiniteRelationsReadout.finite ∧
          ¬noRelationSymmetryContext.NoetherBridge := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [FiniteDivergenceReadout.HasFiniteInvariantGroup,
      onShellWithoutFiniteRelationsReadout]
  · norm_num [EquationHistoryReadout.IsMultidimensional,
      onShellWithoutFiniteRelationsReadout]
  · norm_num [FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      onShellWithoutFiniteRelationsReadout]
  · intro bridge
    have conservation := bridge 1 1 (by
      norm_num [noRelationSymmetryContext,
        onShellWithoutFiniteRelationsReadout])
    norm_num [noRelationSymmetryContext,
      FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      onShellWithoutFiniteRelationsReadout] at conservation

theorem on_shell_status_without_noether_relations_does_not_supply_divergence_equations :
    EquationHistoryReadout.IsOnShell
        onShellWithoutFiniteRelationsReadout ∧
      ¬FiniteDivergenceReadout.HasIndependentDivergenceRelations
          onShellWithoutFiniteRelationsReadout.finite ∧
        ¬EquationHistoryReadout.HasOnShellDivergenceEquations
          onShellWithoutFiniteRelationsReadout := by
  refine ⟨?_, ?_, ?_⟩
  · intro fieldIndex fieldIndexBound
    norm_num [EquationHistoryReadout.IsOnShell,
      onShellWithoutFiniteRelationsReadout]
  · norm_num [FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      onShellWithoutFiniteRelationsReadout]
  · intro divergence
    have firstDivergence := divergence 0 (by
      norm_num [EquationHistoryReadout.HasOnShellDivergenceEquations,
        onShellWithoutFiniteRelationsReadout])
    norm_num [EquationHistoryReadout.HasOnShellDivergenceEquations,
      onShellWithoutFiniteRelationsReadout] at firstDivergence

structure FirstIntegralReadout where
  independentVariableCount : Nat
  relationCount : Nat
  initialHistory : Nat
  finalHistory : Nat
  currentDivergenceValue : Nat → Real
  initialIntegralValue : Nat → Real
  finalIntegralValue : Nat → Real

namespace FirstIntegralReadout

def HasDivergenceEquations (readout : FirstIntegralReadout) : Prop :=
  ∀ relationIndex,
    relationIndex < readout.relationCount →
      readout.currentDivergenceValue relationIndex = 0

def HasFirstIntegrals (readout : FirstIntegralReadout) : Prop :=
  0 < readout.relationCount ∧
    readout.initialHistory ≠ readout.finalHistory ∧
      ∀ relationIndex,
        relationIndex < readout.relationCount →
          readout.initialIntegralValue relationIndex =
            readout.finalIntegralValue relationIndex

def HasNonlinearDependence (readout : FirstIntegralReadout) : Prop :=
  2 ≤ readout.relationCount ∧
    readout.initialIntegralValue 1 =
        readout.initialIntegralValue 0 ^ 2 ∧
      readout.finalIntegralValue 1 =
        readout.finalIntegralValue 0 ^ 2

def HasMultidimensionalConservation
    (readout : FirstIntegralReadout) : Prop :=
  1 < readout.independentVariableCount ∧
    readout.HasDivergenceEquations

end FirstIntegralReadout

def oneDimensionalIntegralReadout : FirstIntegralReadout where
  independentVariableCount := 1
  relationCount := 2
  initialHistory := 0
  finalHistory := 1
  currentDivergenceValue := fun _ => 0
  initialIntegralValue := fun relationIndex =>
    if relationIndex = 0 then 2 else 4
  finalIntegralValue := fun relationIndex =>
    if relationIndex = 0 then 2 else 4

theorem one_dimensional_first_integral_does_not_supply_multidimensional_conservation :
    oneDimensionalIntegralReadout.independentVariableCount = 1 ∧
      FirstIntegralReadout.HasDivergenceEquations
          oneDimensionalIntegralReadout ∧
        FirstIntegralReadout.HasFirstIntegrals
            oneDimensionalIntegralReadout ∧
          ¬FirstIntegralReadout.HasMultidimensionalConservation
            oneDimensionalIntegralReadout := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro relationIndex relationIndexBound
    norm_num [FirstIntegralReadout.HasDivergenceEquations,
      oneDimensionalIntegralReadout]
  · refine ⟨by norm_num [oneDimensionalIntegralReadout],
      by norm_num [oneDimensionalIntegralReadout], ?_⟩
    intro relationIndex relationIndexBound
    simp [oneDimensionalIntegralReadout]
  · norm_num [FirstIntegralReadout.HasMultidimensionalConservation,
      oneDimensionalIntegralReadout]

theorem first_integral_existence_is_compatible_with_nonlinear_dependence :
    FirstIntegralReadout.HasFirstIntegrals
        oneDimensionalIntegralReadout ∧
      FirstIntegralReadout.HasNonlinearDependence
        oneDimensionalIntegralReadout := by
  constructor
  · refine ⟨by norm_num [oneDimensionalIntegralReadout],
      by norm_num [oneDimensionalIntegralReadout], ?_⟩
    intro relationIndex relationIndexBound
    simp [oneDimensionalIntegralReadout]
  · norm_num [FirstIntegralReadout.HasNonlinearDependence,
      oneDimensionalIntegralReadout, pow_two]

structure InfiniteExtensionReadout where
  finite : FiniteDivergenceReadout
  extensionArbitraryFunctionCount : Nat
  subgroupEmbeddingResidualValue : Real
  extensionInvarianceResidualValue : Real

def InfiniteExtensionReadout.HasInfiniteInvariantExtension
    (readout : InfiniteExtensionReadout) : Prop :=
  0 < readout.extensionArbitraryFunctionCount ∧
    readout.subgroupEmbeddingResidualValue = 0 ∧
      readout.extensionInvarianceResidualValue = 0

def finiteWithoutExtensionReadout : InfiniteExtensionReadout where
  finite := candidateFiniteDivergenceReadout .equationThirteenRetained
  extensionArbitraryFunctionCount := 0
  subgroupEmbeddingResidualValue := 1
  extensionInvarianceResidualValue := 1

theorem finite_symmetry_does_not_supply_infinite_invariant_extension :
    FiniteDivergenceReadout.HasFiniteInvariantGroup
        finiteWithoutExtensionReadout.finite ∧
      FiniteDivergenceReadout.HasIndependentDivergenceRelations
          finiteWithoutExtensionReadout.finite ∧
        FiniteDivergenceReadout.RetainsEquationThirteenFormula
            finiteWithoutExtensionReadout.finite ∧
          ¬InfiniteExtensionReadout.HasInfiniteInvariantExtension
            finiteWithoutExtensionReadout := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [FiniteDivergenceReadout.HasFiniteInvariantGroup,
      finiteWithoutExtensionReadout,
      candidateFiniteDivergenceReadout]
  · norm_num [FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      finiteWithoutExtensionReadout, candidateFiniteDivergenceReadout,
      Finset.sum_range_succ]
  · intro relationIndex relationIndexBound
    have relationIndexBoundOne : relationIndex < 1 := by
      simpa [finiteWithoutExtensionReadout,
        candidateFiniteDivergenceReadout] using relationIndexBound
    have relationIndexZero : relationIndex = 0 := by omega
    subst relationIndex
    norm_num [FiniteDivergenceReadout.RetainsEquationThirteenFormula,
      finiteWithoutExtensionReadout, candidateFiniteDivergenceReadout,
      Finset.sum_range_succ]
  · norm_num [InfiniteExtensionReadout.HasInfiniteInvariantExtension,
      finiteWithoutExtensionReadout]

structure ImproperCurrentReadout where
  finite : FiniteDivergenceReadout
  currentValue : Nat → Real
  eulerConstructedCurrentValue : Nat → Real
  divergenceFreeRemainderValue : Nat → Real
  remainderDivergenceValue : Nat → Real
  initialIntegralValue : Real
  finalIntegralValue : Real

namespace ImproperCurrentReadout

def HasOnShellDivergenceEquations
    (readout : ImproperCurrentReadout) : Prop :=
  ∀ relationIndex,
    relationIndex < readout.finite.essentialParameterCount →
      readout.finite.currentDivergenceValue relationIndex = 0

def HasFirstIntegral (readout : ImproperCurrentReadout) : Prop :=
  readout.initialIntegralValue = readout.finalIntegralValue

def HasImproperDivergenceRelations
    (readout : ImproperCurrentReadout) : Prop :=
  readout.finite.HasIndependentDivergenceRelations ∧
    ∀ relationIndex,
      relationIndex < readout.finite.declaredRelationCount →
        readout.currentValue relationIndex =
            readout.eulerConstructedCurrentValue relationIndex +
              readout.divergenceFreeRemainderValue relationIndex ∧
          readout.remainderDivergenceValue relationIndex = 0

end ImproperCurrentReadout

def properConservedCurrentReadout : ImproperCurrentReadout where
  finite :=
    { dependentVariableCount := 2
      essentialParameterCount := 1
      declaredRelationCount := 1
      invariantIntegralResidualValue := 0
      eulerExpressionValue := fun _ => 0
      generatorVariationValue := fun fieldIndex _ =>
        if fieldIndex = 0 then 1 else 0
      currentDivergenceValue := fun _ => 0 }
  currentValue := fun _ => 1
  eulerConstructedCurrentValue := fun _ => 0
  divergenceFreeRemainderValue := fun _ => 0
  remainderDivergenceValue := fun _ => 0
  initialIntegralValue := 1
  finalIntegralValue := 1

theorem divergence_relations_and_on_shell_conservation_do_not_establish_impropriety :
    FiniteDivergenceReadout.HasIndependentDivergenceRelations
        properConservedCurrentReadout.finite ∧
      FiniteDivergenceReadout.RetainsEquationThirteenFormula
          properConservedCurrentReadout.finite ∧
        ImproperCurrentReadout.HasOnShellDivergenceEquations
            properConservedCurrentReadout ∧
          ImproperCurrentReadout.HasFirstIntegral
              properConservedCurrentReadout ∧
            ¬ImproperCurrentReadout.HasImproperDivergenceRelations
              properConservedCurrentReadout := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · norm_num [FiniteDivergenceReadout.HasIndependentDivergenceRelations,
      properConservedCurrentReadout, Finset.sum_range_succ]
  · intro relationIndex relationIndexBound
    have relationIndexBoundOne : relationIndex < 1 := by
      simpa [properConservedCurrentReadout] using relationIndexBound
    have relationIndexZero : relationIndex = 0 := by omega
    subst relationIndex
    norm_num [FiniteDivergenceReadout.RetainsEquationThirteenFormula,
      properConservedCurrentReadout, Finset.sum_range_succ]
  · intro relationIndex relationIndexBound
    norm_num [ImproperCurrentReadout.HasOnShellDivergenceEquations,
      properConservedCurrentReadout]
  · intro improper
    have firstCurrent := improper.2 0 (by
      norm_num [ImproperCurrentReadout.HasImproperDivergenceRelations,
        properConservedCurrentReadout])
    norm_num [ImproperCurrentReadout.HasImproperDivergenceRelations,
      properConservedCurrentReadout] at firstCurrent

structure EquationDependenceReadout where
  remainingEquationCount : Nat
  dependentEquationCount : Nat
  remainingEquationResidualValue : Nat → Real
  dependentEquationResidualValue : Nat → Real
  identityBridgeResidualValue : Real

namespace EquationDependenceReadout

def RemainingEquationsHold
    (readout : EquationDependenceReadout) : Prop :=
  0 < readout.remainingEquationCount ∧
    ∀ equationIndex,
      equationIndex < readout.remainingEquationCount →
        readout.remainingEquationResidualValue equationIndex = 0

def DependentEquationsHold
    (readout : EquationDependenceReadout) : Prop :=
  0 < readout.dependentEquationCount ∧
    ∀ equationIndex,
      equationIndex < readout.dependentEquationCount →
        readout.dependentEquationResidualValue equationIndex = 0

def HasIdentityBridge (readout : EquationDependenceReadout) : Prop :=
  readout.identityBridgeResidualValue = 0

end EquationDependenceReadout

def remainingWithoutIdentityReadout : EquationDependenceReadout where
  remainingEquationCount := 1
  dependentEquationCount := 1
  remainingEquationResidualValue := fun _ => 0
  dependentEquationResidualValue := fun _ => 1
  identityBridgeResidualValue := 1

theorem remaining_equations_do_not_supply_dependent_equations_without_identity_bridge :
    EquationDependenceReadout.RemainingEquationsHold
        remainingWithoutIdentityReadout ∧
      ¬EquationDependenceReadout.HasIdentityBridge
          remainingWithoutIdentityReadout ∧
        ¬EquationDependenceReadout.DependentEquationsHold
          remainingWithoutIdentityReadout := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num [remainingWithoutIdentityReadout], ?_⟩
    intro equationIndex equationIndexBound
    norm_num [EquationDependenceReadout.RemainingEquationsHold,
      remainingWithoutIdentityReadout]
  · norm_num [EquationDependenceReadout.HasIdentityBridge,
      remainingWithoutIdentityReadout]
  · intro dependent
    have firstDependent := dependent.2 0 (by
      norm_num [EquationDependenceReadout.DependentEquationsHold,
        remainingWithoutIdentityReadout])
    norm_num [EquationDependenceReadout.DependentEquationsHold,
      remainingWithoutIdentityReadout] at firstDependent

end Countermodels

end VariationalFramework

end PhysicsLogic.Papers.Noether1918
