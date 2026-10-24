import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Balance Equations and Conservation Scope

This module extracts the inference independently used by Noether's 1918
multidimensional divergence equations and Einstein's 1916 matter
energy-momentum balance. A balance equation is not identified definitionally
with conservation: the physical scope and the bridge interpreting the
equation in that scope remain explicit.

The same separation is realized through the philosophy layer's distinct
model, theory, and world roles. A balance equation is a model consequence;
paper-local interpretations identify the containing theory and represented
physical case; and explicit paper proofs establish theory transfer and world
soundness. The technical route alone supplies none of that grounding. It also
does not identify the origins of the balance equations: Noether's
variational-symmetry route and Einstein's absent-exchange route remain
paper-local and distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uQuantity uSystem uRegime uTheory uWorld uDerivation

/-!
Ordinary coordinate-current semantics shared by Noether's finite currents and
Einstein's matter-plus-gravity complex. No transformation law or integrated
charge is inferred: both remain paper-local additional structure.
-/
namespace CoordinateCurrent

open scoped BigOperators

abbrev Point (dimension : ℕ) := Fin dimension → ℝ
abbrev Current (dimension : ℕ) := Point dimension → Fin dimension → ℝ

noncomputable def coordinateDerivative {n : ℕ} (field : Point n → ℝ)
    (point : Point n) (axis : Fin n) : ℝ :=
  deriv (fun value => field (Function.update point axis value)) (point axis)

def RegularAt {n : ℕ} (current : Current n) (point : Point n) : Prop :=
  ∀ axis, DifferentiableAt ℝ
    (fun value => current (Function.update point axis value) axis) (point axis)

noncomputable def divergence {n : ℕ} (current : Current n) (point : Point n) : ℝ :=
  ∑ axis, coordinateDerivative (fun location => current location axis) point axis

def SourceBalanceOn {n : ℕ} (current : Current n) (source : Point n → ℝ)
    (domain : Set (Point n)) : Prop :=
  ∀ point ∈ domain, RegularAt current point ∧ divergence current point = source point

def LocalBalanceOn {n : ℕ} (current : Current n) (domain : Set (Point n)) : Prop :=
  SourceBalanceOn current (fun _ => 0) domain

def NonvacuousLocalBalance {n : ℕ} (current : Current n) (domain : Set (Point n)) : Prop :=
  0 < n ∧ domain.Nonempty ∧ LocalBalanceOn current domain

theorem regular_sub {n : ℕ} (first second : Current n) (point : Point n)
    (firstRegular : RegularAt first point) (secondRegular : RegularAt second point) :
    RegularAt (fun location axis => first location axis - second location axis) point :=
  fun axis => (firstRegular axis).sub (secondRegular axis)

theorem divergence_sub {n : ℕ} (first second : Current n) (point : Point n)
    (firstRegular : RegularAt first point) (secondRegular : RegularAt second point) :
    divergence (fun location axis => first location axis - second location axis) point =
      divergence first point - divergence second point := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro axis _
  exact deriv_sub (firstRegular axis) (secondRegular axis)

theorem nonvacuous_balance_of_local_balance {n : ℕ} (current : Current n)
    (domain : Set (Point n)) (positiveDimension : 0 < n) (inhabited : domain.Nonempty)
    (balance : LocalBalanceOn current domain) : NonvacuousLocalBalance current domain :=
  ⟨positiveDimension, inhabited, balance⟩

theorem nonvacuous_balance_of_vanishing_source {n : ℕ} (current : Current n)
    (source : Point n → ℝ) (domain : Set (Point n))
    (positiveDimension : 0 < n) (inhabited : domain.Nonempty)
    (balance : SourceBalanceOn current source domain)
    (sourceZero : ∀ point ∈ domain, source point = 0) :
    NonvacuousLocalBalance current domain := by
  refine ⟨positiveDimension, inhabited, fun point inside => ?_⟩
  exact ⟨(balance point inside).1, (balance point inside).2.trans (sourceZero point inside)⟩

theorem nonvacuous_balance_of_scaled_divergence {n : ℕ} (current : Current n)
    (domain : Set (Point n)) (coupling : ℝ)
    (positiveDimension : 0 < n) (inhabited : domain.Nonempty)
    (regular : ∀ point ∈ domain, RegularAt current point) (nonzero : coupling ≠ 0)
    (equation : ∀ point ∈ domain, coupling * divergence current point = 0) :
    NonvacuousLocalBalance current domain := by
  refine ⟨positiveDimension, inhabited, fun point inside => ⟨regular point inside, ?_⟩⟩
  exact (mul_eq_zero.mp (equation point inside)).resolve_left nonzero

theorem nonvacuous_balance_restricts_to_inhabited_domain {n : ℕ}
    (current : Current n) (larger smaller : Set (Point n))
    (balance : NonvacuousLocalBalance current larger)
    (contained : smaller ⊆ larger) (inhabited : smaller.Nonempty) :
    NonvacuousLocalBalance current smaller :=
  ⟨balance.1, inhabited, fun point inside => balance.2.2 point (contained inside)⟩

theorem nonzero_source_excludes_local_balance {n : ℕ} (current : Current n)
    (source : Point n → ℝ) (domain : Set (Point n))
    (balance : SourceBalanceOn current source domain)
    (point : Point n) (inside : point ∈ domain) (nonzero : source point ≠ 0) :
    ¬LocalBalanceOn current domain := by
  intro conserved
  exact nonzero ((balance point inside).2.symm.trans (conserved point inside).2)

namespace Countermodels

noncomputable def rotating : Current 2 := fun point => ![-point 1, point 0]

theorem rotating_has_local_balance : NonvacuousLocalBalance rotating Set.univ := by
  refine ⟨by decide, Set.univ_nonempty, fun point _ => ⟨?_, ?_⟩⟩
  · intro axis
    fin_cases axis <;> simp [rotating, Function.update]
  · simp [divergence, coordinateDerivative, rotating, Function.update]

theorem a_conserved_current_need_not_be_pointwise_constant :
    NonvacuousLocalBalance rotating Set.univ ∧
      rotating ![0, 1] 0 ≠ rotating ![0, 0] 0 := by
  exact ⟨rotating_has_local_balance, by norm_num [rotating]⟩

noncomputable def producing : Current 2 := fun point => ![point 0, 0]

theorem producing_has_unit_source : SourceBalanceOn producing (fun _ => 1) Set.univ := by
  intro point _
  constructor
  · intro axis
    fin_cases axis <;> simp [producing, Function.update]
  · simp [divergence, coordinateDerivative, producing, Function.update]

theorem a_nonzero_source_is_not_conservation :
    SourceBalanceOn producing (fun _ => 1) Set.univ ∧
      ¬LocalBalanceOn producing Set.univ := by
  refine ⟨producing_has_unit_source, ?_⟩
  exact nonzero_source_excludes_local_balance producing (fun _ => 1) Set.univ
    producing_has_unit_source ![0, 0] (Set.mem_univ _) (by norm_num)

theorem vanishing_scaled_divergence_with_zero_coupling_is_not_balance :
    SourceBalanceOn producing (fun _ => 1) Set.univ ∧
      (∀ point, (0 : ℝ) * divergence producing point = 0) ∧
      ¬LocalBalanceOn producing Set.univ :=
  ⟨producing_has_unit_source, fun _ => zero_mul _, a_nonzero_source_is_not_conservation.2⟩

theorem an_empty_domain_is_not_nonvacuous_balance :
    NonvacuousLocalBalance rotating Set.univ ∧
      LocalBalanceOn rotating ∅ ∧ ¬NonvacuousLocalBalance rotating ∅ := by
  refine ⟨rotating_has_local_balance, fun _ inside => False.elim (Set.notMem_empty _ inside), ?_⟩
  intro nonvacuous
  exact Set.not_nonempty_empty nonvacuous.2.1

end Countermodels

end CoordinateCurrent

/--
Proof-free data selected from one balance-to-conservation argument. Besides
the quantity, system, and regime indices, the model retains all three
proposition-valued relation families used by the shared route.
-/
structure BalanceModel
    (Quantity : Type uQuantity) (System : Type uSystem)
    (Regime : Type uRegime) where
  quantity : Quantity
  system : System
  regime : Regime
  balanceEquation : Quantity → System → Regime → Prop
  conservationScope : Quantity → System → Regime → Prop
  conservedAt : Quantity → System → Regime → Prop

/--
The selected quantity and system constrained by one complete balance route.
Satisfaction additionally requires the balance equation, its physical scope,
and the paper-local interpretation bridge.
-/
structure BalanceConservationConstraint
    (Quantity : Type uQuantity) (System : Type uSystem) where
  quantity : Quantity
  system : System

/-!
The source-sensitive constraint retains the ordinary selected balance
constraint together with a typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no proof of the
balance equation, scope, bridge, or conservation conclusion.
-/
structure BalanceConservationDerivationConstraint
    (Quantity : Type uQuantity) (System : Type uSystem)
    (Derivation : Type uDerivation) where
  balanceConstraint : BalanceConservationConstraint Quantity System
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The scoped conservation phenomenon explained by the balance route. -/
structure ConservedQuantityPhenomenon
    (Quantity : Type uQuantity) (System : Type uSystem) where
  quantity : Quantity
  system : System

/-- A paper-local theory object paired with the selected balance model. -/
structure ConservationTheory
    (Theory : Type uTheory)
    (Quantity : Type uQuantity) (System : Type uSystem)
    (Regime : Type uRegime) where
  theory : Theory
  model : BalanceModel Quantity System Regime

/-- A paper-local physical case paired with the selected balance model. -/
structure ConservationWorld
    (World : Type uWorld)
    (Quantity : Type uQuantity) (System : Type uSystem)
    (Regime : Type uRegime) where
  world : World
  model : BalanceModel Quantity System Regime

/--
The distinct semantic stages retained by a balance-to-conservation route.
The balance equation is not named or transferred as though it were already
the conservation conclusion.
-/
inductive ConservationClaim where
  | selectedConservationSemantics
  | selectedConservationSetup
  | selectedBalanceEquation
  | selectedConservationScope
  | balanceToConservationBridge
  | conservationRouteApplicable
  | selectedConservation
  | establishedConservation
deriving DecidableEq, Repr

/--
Paper-local semantics relating a balance model to its containing theory and
represented physical case.

The technical balance-to-conservation route does not determine any of these
relations. Each paper must identify its own theory, physical case, and
conservation claims.
-/
structure ConservationInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Quantity : Type uQuantity) (System : Type uSystem)
    (Regime : Type uRegime) where
  theoryUsesBalanceModel :
    Theory → BalanceModel Quantity System Regime → Prop
  balanceModelRepresentsWorld :
    BalanceModel Quantity System Regime → World → Prop
  theoryConservationClaim :
    Theory →
      BalanceModel Quantity System Regime →
        ConservationClaim → Prop
  physicalConservationClaim :
    World →
      BalanceModel Quantity System Regime →
        ConservationClaim → Prop

/--
A technical context separating a local or covariant balance equation from
the physical scope in which it licenses a conservation claim. The context
owns the selected quantity, represented system, and regime before any route
premise is evaluated.
-/
structure ConservationContext
    (Quantity : Type uQuantity) (System : Type uSystem)
    (Regime : Type uRegime) where
  selectedQuantity : Quantity
  selectedSystem : System
  selectedRegime : Regime
  balanceEquation : Quantity → System → Regime → Prop
  conservationScope : Quantity → System → Regime → Prop
  conservedAt : Quantity → System → Regime → Prop

namespace BalanceModel

variable
  {Quantity : Type uQuantity} {System : Type uSystem}
  {Regime : Type uRegime}

def SelectedBalanceEquation
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.balanceEquation model.quantity model.system model.regime

def SelectedConservationScope
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.conservationScope model.quantity model.system model.regime

def SelectedConservation
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.conservedAt model.quantity model.system model.regime

/-- The typed constraint selected by this exact balance model. -/
def selectedBalanceConservationConstraint
    (model : BalanceModel Quantity System Regime) :
    BalanceConservationConstraint Quantity System :=
  ⟨model.quantity, model.system⟩

/-- The selected balance constraint with one paper-local derivation. -/
def selectedBalanceConservationDerivationConstraint
    (model : BalanceModel Quantity System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BalanceConservationDerivationConstraint
      Quantity System Derivation where
  balanceConstraint := model.selectedBalanceConservationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The typed conservation phenomenon selected by this exact model. -/
def selectedConservedQuantityPhenomenon
    (model : BalanceModel Quantity System Regime) :
    ConservedQuantityPhenomenon Quantity System :=
  ⟨model.quantity, model.system⟩

/--
The domain-specific mathematical and physical bridge from the selected
balance equation in the selected admissible scope to conservation.
-/
def BalanceToConservationBridge
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.SelectedBalanceEquation →
    model.SelectedConservationScope →
      model.SelectedConservation

/--
The technical route contains the balance equation, physical scope, and
explicit interpretation bridge, but not the conservation conclusion.
-/
def TechnicalRouteApplicable
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.SelectedBalanceEquation ∧
    model.SelectedConservationScope ∧
      model.BalanceToConservationBridge

/--
The selected balance route is active when both premises hold, their bridge is
therefore exercised, and the selected conservation conclusion is true.
-/
def NonvacuousBalanceConservationAt
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.TechnicalRouteApplicable ∧
    model.SelectedConservation

end BalanceModel

namespace ConservationContext

variable
  {Quantity : Type uQuantity} {System : Type uSystem}
  {Regime : Type uRegime}
  (context : ConservationContext Quantity System Regime)

def modelAt
    (quantity : Quantity) (system : System) (regime : Regime) :
    BalanceModel Quantity System Regime :=
  {
    quantity := quantity
    system := system
    regime := regime
    balanceEquation := context.balanceEquation
    conservationScope := context.conservationScope
    conservedAt := context.conservedAt
  }

/--
The unique balance model fixed by the context's selected physical quantity,
represented system, and conservation regime.
-/
def selectedModel : BalanceModel Quantity System Regime :=
  context.modelAt
    context.selectedQuantity context.selectedSystem context.selectedRegime

/--
The selected balance model is exactly the context-owned model. It retains the
three route-defining relation families at the fixed physical indices rather
than reconstructing selection from a candidate model.
-/
def SelectedConservationSemanticsAt
    (model : BalanceModel Quantity System Regime) : Prop :=
  model = context.selectedModel

def BalanceEquationAt
    (_context : ConservationContext Quantity System Regime)
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.SelectedBalanceEquation

def ConservationScopeAt
    (_context : ConservationContext Quantity System Regime)
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.SelectedConservationScope

def SelectedConservationAt
    (_context : ConservationContext Quantity System Regime)
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.SelectedConservation

/--
The exact pre-output boundary for grounding a selected conservation model.
It requires an actually realized balance equation in an actually realized
conservation scope, but neither the interpretation bridge nor conservation.
-/
def SelectedConservationSetupAt
    (model : BalanceModel Quantity System Regime) : Prop :=
  context.SelectedConservationSemanticsAt model ∧
    context.BalanceEquationAt model ∧
      context.ConservationScopeAt model

def BalanceToConservationBridgeAt
    (_context : ConservationContext Quantity System Regime)
    (model : BalanceModel Quantity System Regime) : Prop :=
  model.BalanceToConservationBridge

/--
A paper-local interpretation principle that supplies the selected bridge at
every quantity, system, and regime represented by this context.
-/
def BalanceToConservationBridge : Prop :=
  ∀ quantity system regime,
    (context.modelAt quantity system regime).BalanceToConservationBridge

/--
The selected balance-to-conservation route is applicable exactly when the
model retains the paper-local relation semantics and its model-local balance,
scope, and bridge all hold.
-/
def ConservationRouteApplicableAt
    (model : BalanceModel Quantity System Regime) : Prop :=
  context.SelectedConservationSetupAt model ∧
    context.BalanceToConservationBridgeAt model

/--
The established result retains the exact realized setup and direct
conservation output. The implication-valued interpretation bridge and full
route are reconstructible checked views rather than stored proof payload.
-/
def ConservationEstablishedAt
    (model : BalanceModel Quantity System Regime) : Prop :=
  context.SelectedConservationSetupAt model ∧
    context.SelectedConservationAt model

/--
Structural-explanation semantics for the complete selected balance route.
The typed constraint is satisfied only by the exact selected model with an
applicable balance, scope, and interpretation bridge. Conservation occurring
for some independent reason therefore does not satisfy this constraint.
-/
def toStructuralExplanationContext
    (model : BalanceModel Quantity System Regime) :
    StructuralExplanationContext
      (BalanceModel Quantity System Regime)
      (BalanceConservationConstraint Quantity System)
      (ConservedQuantityPhenomenon Quantity System)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedBalanceConservationConstraint ∧
        regime = model.regime ∧
          context.ConservationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedConservedQuantityPhenomenon ∧
        regime = model.regime ∧
          candidate.conservedAt
            phenomenon.quantity phenomenon.system regime

/--
The complete selected balance route structurally explains its scoped
conservation phenomenon.
-/
def DirectStructuralBalanceConservationExplanationAt
    (model : BalanceModel Quantity System Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedConservedQuantityPhenomenon model.regime

/-!
Source-sensitive structural semantics. The selected model, ordinary balance
constraint, complete technical route, and conservation phenomenon agree with
the neutral projection. Constraint satisfaction additionally requires one
independently realized paper-local derivation, so the shared endpoint does
not identify Noether's on-shell divergence-law argument with Einstein's
absent-gravitational-exchange reduction.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : BalanceModel Quantity System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (BalanceModel Quantity System Regime)
      (BalanceConservationDerivationConstraint
        Quantity System Derivation)
      (ConservedQuantityPhenomenon Quantity System)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedBalanceConservationDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.ConservationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedConservedQuantityPhenomenon ∧
        regime = model.regime ∧
          candidate.conservedAt
            phenomenon.quantity phenomenon.system regime

/-- A source-sensitive explanation of the selected conservation law. -/
def DirectSourceStructuralBalanceConservationExplanationAt
    (model : BalanceModel Quantity System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedConservedQuantityPhenomenon model.regime

theorem established_conservation_iff_selected_setup_and_output
    {model : BalanceModel Quantity System Regime} :
    context.ConservationEstablishedAt model ↔
      context.SelectedConservationSetupAt model ∧
        context.SelectedConservationAt model := by
  rfl

/-- The exact model-level meaning of each shared conservation claim. -/
def ClaimHoldsAt
    (model : BalanceModel Quantity System Regime) :
    ConservationClaim → Prop
  | .selectedConservationSemantics =>
      context.SelectedConservationSemanticsAt model
  | .selectedConservationSetup =>
      context.SelectedConservationSetupAt model
  | .selectedBalanceEquation =>
      context.BalanceEquationAt model
  | .selectedConservationScope =>
      context.ConservationScopeAt model
  | .balanceToConservationBridge =>
      context.BalanceToConservationBridgeAt model
  | .conservationRouteApplicable =>
      context.ConservationRouteApplicableAt model
  | .selectedConservation =>
      context.SelectedConservationAt model
  | .establishedConservation =>
      context.ConservationEstablishedAt model

def conservationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : BalanceModel Quantity System Regime) :
    ConservationTheory Theory Quantity System Regime :=
  ⟨theory, model⟩

def conservationWorldAt
    {World : Type uWorld}
    (world : World)
    (model : BalanceModel Quantity System Regime) :
    ConservationWorld World Quantity System Regime :=
  ⟨world, model⟩

/--
The balance model, paper-local theory, and represented physical world remain
distinct roles. Model entailment exposes semantic retention, the balance,
scope, bridge, applicability, conclusion, and established result as separate
claims; all theory/world meanings come from the explicit interpretation.
-/
def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime) :
    TheoryModelContext
      (ConservationWorld World Quantity System Regime)
      (ConservationTheory Theory Quantity System Regime)
      (BalanceModel Quantity System Regime)
      ConservationClaim Unit where
  modelOf := fun model theory =>
    theory.model = model ∧
      context.SelectedConservationSetupAt model ∧
        interpretation.theoryUsesBalanceModel theory.theory model
  represents := fun model world _scope =>
    world.model = model ∧
      context.SelectedConservationSetupAt model ∧
        interpretation.balanceModelRepresentsWorld model world.world
  modelEntails := fun model claim _scope =>
    context.SelectedConservationSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails := fun theory claim _scope =>
    interpretation.theoryUsesBalanceModel theory.theory theory.model ∧
      interpretation.theoryConservationClaim
        theory.theory theory.model claim
  trueIn := fun world claim _scope =>
    interpretation.balanceModelRepresentsWorld world.model world.world ∧
      interpretation.physicalConservationClaim
        world.world world.model claim

/--
The exact selected balance model is grounded in the philosophy layer when any
independently established model conclusion transfers to the corresponding
theory claim and is sound for the represented physical case.
-/
def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime)
    (theory : Theory) (world : World)
    (model : BalanceModel Quantity System Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (conservationTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (conservationWorldAt world model) ())

/--
The grounded established result retains the selected setup, direct
conservation output, and both philosophy-layer transfer bridges. The complete
technical route remains reconstructible.
-/
def TheoryModelGroundedConservationAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime)
    (theory : Theory) (world : World)
    (model : BalanceModel Quantity System Regime) : Prop :=
  context.ConservationEstablishedAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem balance_scope_and_bridge_make_conservation_route_applicable
    {model : BalanceModel Quantity System Regime}
    (selected : context.SelectedConservationSemanticsAt model)
    (balance : context.BalanceEquationAt model)
    (scope : context.ConservationScopeAt model)
    (bridge : context.BalanceToConservationBridgeAt model) :
    context.ConservationRouteApplicableAt model :=
  ⟨⟨selected, balance, scope⟩, bridge⟩

theorem applicable_route_exposes_balance_scope_and_bridge
    {model : BalanceModel Quantity System Regime}
    (applicable : context.ConservationRouteApplicableAt model) :
    context.SelectedConservationSemanticsAt model ∧
      context.BalanceEquationAt model ∧
        context.ConservationScopeAt model ∧
          context.BalanceToConservationBridgeAt model :=
  ⟨applicable.1.1, applicable.1.2.1,
    applicable.1.2.2, applicable.2⟩

theorem applicable_route_establishes_conservation
    {model : BalanceModel Quantity System Regime}
    (applicable : context.ConservationRouteApplicableAt model) :
    context.ConservationEstablishedAt model := by
  exact
    ⟨applicable.1,
      applicable.2 applicable.1.2.1 applicable.1.2.2⟩

/-- An applicable route directly exposes the inhabited conservation result. -/
theorem applicable_route_exhibits_nonvacuous_balance_conservation
    {model : BalanceModel Quantity System Regime}
    (applicable : context.ConservationRouteApplicableAt model) :
    model.NonvacuousBalanceConservationAt :=
  ⟨⟨applicable.1.2.1, applicable.1.2.2, applicable.2⟩,
    applicable.2 applicable.1.2.1 applicable.1.2.2⟩

/--
An applicable balance-and-scope route is a satisfied structural constraint
that necessitates conservation for the exact selected model.
-/
theorem applicable_route_realizes_structural_balance_conservation_explanation
    {model : BalanceModel Quantity System Regime}
    (applicable : context.ConservationRouteApplicableAt model) :
    context.DirectStructuralBalanceConservationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedBalanceConservationConstraint
        model.selectedConservedQuantityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        (context
          |>.applicable_route_exhibits_nonvacuous_balance_conservation
            candidateRoute).2⟩

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive structural explanation directly, without consuming an
established conservation endpoint or the ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_balance_conservation_explanation
    {model : BalanceModel Quantity System Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.ConservationRouteApplicableAt model) :
    context.DirectSourceStructuralBalanceConservationExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedBalanceConservationDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedConservedQuantityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        (context
          |>.applicable_route_exhibits_nonvacuous_balance_conservation
            candidateRoute).2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_balance_conservation_explanation_exposes_derivation
    {model : BalanceModel Quantity System Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBalanceConservationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary scoped
conservation explanation. The selected balance route and conserved-quantity
phenomenon remain fixed; only the independently realized source derivation is
discarded.
-/
theorem
    source_structural_balance_conservation_explanation_entails_ordinary_explanation
    {model : BalanceModel Quantity System Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBalanceConservationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralBalanceConservationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_balance_conservation_explanation
      satisfies.2.2.2.2

theorem established_conservation_exhibits_nonvacuous_balance_conservation
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    model.NonvacuousBalanceConservationAt :=
  ⟨⟨established.1.2.1, established.1.2.2,
      fun _balance _scope => established.2⟩,
    established.2⟩

theorem established_conservation_and_grounding_establish_theory_model_grounded_conservation
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime)
    {theory : Theory} {world : World}
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedConservationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem balance_scope_and_bridge_establish_conservation
    {model : BalanceModel Quantity System Regime}
    (selected : context.SelectedConservationSemanticsAt model)
    (balance : context.BalanceEquationAt model)
    (scope : context.ConservationScopeAt model)
    (bridge : context.BalanceToConservationBridgeAt model) :
    context.ConservationEstablishedAt model :=
  context.applicable_route_establishes_conservation
    (context.balance_scope_and_bridge_make_conservation_route_applicable
      selected balance scope bridge)

theorem established_conservation_exposes_selected_semantics
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    context.SelectedConservationSemanticsAt model :=
  established.1.1

theorem established_conservation_exposes_selected_setup
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    context.SelectedConservationSetupAt model :=
  established.1

theorem established_conservation_exposes_complete_route
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    context.ConservationRouteApplicableAt model :=
  ⟨established.1, fun _balance _scope => established.2⟩

/-- An established conservation result reconstructs its balance explanation. -/
theorem established_conservation_realizes_structural_balance_explanation
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    context.DirectStructuralBalanceConservationExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_balance_conservation_explanation
      (context.established_conservation_exposes_complete_route established)

/-- The structural explanation entails the exact selected conservation. -/
theorem structural_balance_explanation_entails_selected_conservation
    {model : BalanceModel Quantity System Regime}
    (explanation :
      context.DirectStructuralBalanceConservationExplanationAt model) :
    context.SelectedConservationAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedConservedQuantityPhenomenon model.regime explanation
  rcases obtains with
    ⟨_selectedModel, _selectedPhenomenon, _selectedRegime, conservation⟩
  simpa [SelectedConservationAt, BalanceModel.SelectedConservation,
    BalanceModel.selectedConservedQuantityPhenomenon] using conservation

theorem established_conservation_exposes_interpretation_bridge
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    context.BalanceToConservationBridgeAt model :=
  fun _balance _scope => established.2

theorem established_conservation_exposes_balance_scope_and_conclusion
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    context.BalanceEquationAt model ∧
      context.ConservationScopeAt model ∧
        context.SelectedConservationAt model :=
  ⟨established.1.2.1, established.1.2.2, established.2⟩

theorem conservation_conclusion_from_established_route
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    context.SelectedConservationAt model :=
  established.2

/--
An established balance-to-conservation route realizes every proposition in
the shared conservation vocabulary.
-/
theorem established_conservation_realizes_every_shared_claim
    {model : BalanceModel Quantity System Regime}
    (established : context.ConservationEstablishedAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  rcases established with
    ⟨⟨selected, balance, scope⟩, conservation⟩
  cases claim with
  | selectedConservationSemantics => exact selected
  | selectedConservationSetup => exact ⟨selected, balance, scope⟩
  | selectedBalanceEquation => exact balance
  | selectedConservationScope => exact scope
  | balanceToConservationBridge =>
      exact fun _balance _scope => conservation
  | conservationRouteApplicable =>
      exact
        ⟨⟨selected, balance, scope⟩,
          fun _balance _scope => conservation⟩
  | selectedConservation => exact conservation
  | establishedConservation =>
      exact ⟨⟨selected, balance, scope⟩, conservation⟩

/--
Ground one exact selected balance model with an actually realized balance
equation and conservation scope, without assuming the interpretation bridge
or conservation conclusion.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime)
    (theory : Theory) (world : World)
    (model : BalanceModel Quantity System Regime)
    (selectedSetup : context.SelectedConservationSetupAt model)
    (theoryUses :
      interpretation.theoryUsesBalanceModel theory model)
    (represents :
      interpretation.balanceModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryConservationClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalConservationClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (conservationTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (conservationWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_conservation_setup
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime)
    {theory : Theory} {world : World}
    {model : BalanceModel Quantity System Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedConservationSetupAt model :=
  grounding.1.1.2.1

theorem grounded_conservation_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime}
    {theory : Theory} {world : World}
    {model : BalanceModel Quantity System Regime}
    (grounded :
      context.TheoryModelGroundedConservationAt
        interpretation theory world model) :
    context.ConservationRouteApplicableAt model :=
  context.established_conservation_exposes_complete_route grounded.1

theorem grounded_conservation_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime}
    {theory : Theory} {world : World}
    {model : BalanceModel Quantity System Regime}
    (grounded :
      context.TheoryModelGroundedConservationAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

/--
Every retained stage of the established conservation route transfers
separately to the interpreted theory and represented physical case.
-/
theorem grounded_conservation_transfers_every_shared_claim
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime}
    {theory : Theory} {world : World}
    {model : BalanceModel Quantity System Regime}
    (grounded :
      context.TheoryModelGroundedConservationAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (conservationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (conservationWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1.1,
      context.established_conservation_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

theorem grounded_balance_is_conserved_in_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ConservationInterpretation
        Theory World Quantity System Regime}
    {theory : Theory} {world : World}
    {model : BalanceModel Quantity System Regime}
    (grounded :
      context.TheoryModelGroundedConservationAt
        interpretation theory world model) :
    (context.toTheoryModelContext interpretation).theoryEntails
        (conservationTheoryAt theory model)
        .selectedConservation () ∧
      (context.toTheoryModelContext interpretation).trueIn
        (conservationWorldAt world model)
        .selectedConservation () :=
  context.grounded_conservation_transfers_every_shared_claim
    grounded .selectedConservation

theorem scope_failure_blocks_selected_conservation_route
    {model : BalanceModel Quantity System Regime}
    (scopeFailure : ¬context.ConservationScopeAt model) :
    ¬context.ConservationRouteApplicableAt model := by
  intro applicable
  exact scopeFailure applicable.1.2.2

theorem balance_failure_blocks_selected_conservation_route
    {model : BalanceModel Quantity System Regime}
    (balanceFailure : ¬context.BalanceEquationAt model) :
    ¬context.ConservationRouteApplicableAt model := by
  intro applicable
  exact balanceFailure applicable.1.2.1

namespace Countermodels

def balancedButOutOfScope :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => True
  conservationScope := fun _ _ _ => False
  conservedAt := fun _ _ _ => False

theorem balance_equation_alone_does_not_establish_conservation :
    let model := balancedButOutOfScope.selectedModel
    model.SelectedBalanceEquation ∧
      ¬model.SelectedConservationScope ∧
      ¬model.SelectedConservation :=
  ⟨trivial, id, id⟩

def scopedButUnbalanced :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => False
  conservationScope := fun _ _ _ => True
  conservedAt := fun _ _ _ => False

theorem conservation_scope_alone_does_not_supply_balance_equation :
    let model := scopedButUnbalanced.selectedModel
    model.SelectedConservationScope ∧
      ¬model.SelectedBalanceEquation ∧
      ¬model.SelectedConservation :=
  ⟨trivial, id, id⟩

def premisesWithoutInterpretationBridge :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => True
  conservationScope := fun _ _ _ => True
  conservedAt := fun _ _ _ => False

theorem balance_and_scope_do_not_encode_the_interpretation_bridge :
    let model := premisesWithoutInterpretationBridge.selectedModel
    model.SelectedBalanceEquation ∧
      model.SelectedConservationScope ∧
      ¬model.BalanceToConservationBridge ∧
      ¬premisesWithoutInterpretationBridge.ConservationRouteApplicableAt
        model := by
  let model := premisesWithoutInterpretationBridge.selectedModel
  have noBridge : ¬model.BalanceToConservationBridge := by
    intro bridge
    exact bridge trivial trivial
  refine ⟨trivial, trivial, noBridge, ?_⟩
  intro applicable
  exact noBridge applicable.2

def vacuousInterpretationBridgeWithoutPremises :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => False
  conservationScope := fun _ _ _ => False
  conservedAt := fun _ _ _ => False

theorem implication_valued_bridge_without_balance_or_scope_is_not_applicable :
    let model :=
      vacuousInterpretationBridgeWithoutPremises.selectedModel
    model.BalanceToConservationBridge ∧
      ¬(vacuousInterpretationBridgeWithoutPremises
        |>.ConservationRouteApplicableAt model) ∧
      ¬(vacuousInterpretationBridgeWithoutPremises
        |>.ConservationEstablishedAt model) := by
  let model :=
    vacuousInterpretationBridgeWithoutPremises.selectedModel
  have bridge : model.BalanceToConservationBridge := by
    intro balance _
    exact False.elim balance
  have noRoute :
      ¬(vacuousInterpretationBridgeWithoutPremises
        |>.ConservationRouteApplicableAt model) := by
    intro applicable
    exact applicable.1.2.1
  exact ⟨bridge, noRoute, fun established => established.1.2.1⟩

def conservedForIndependentReason :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => False
  conservationScope := fun _ _ _ => False
  conservedAt := fun _ _ _ => True

theorem conservation_conclusion_does_not_reconstruct_balance_or_scope :
    let model := conservedForIndependentReason.selectedModel
    model.SelectedConservation ∧
      ¬model.SelectedBalanceEquation ∧
      ¬model.SelectedConservationScope ∧
      ¬conservedForIndependentReason.ConservationRouteApplicableAt model := by
  let model := conservedForIndependentReason.selectedModel
  exact
    ⟨trivial, id, id,
      conservedForIndependentReason
        |>.balance_failure_blocks_selected_conservation_route id⟩

/--
Conservation that obtains for an independent reason is not thereby explained
by the absent balance-and-scope route.
-/
theorem conservation_without_balance_route_is_not_structural_balance_explanation :
    let model := conservedForIndependentReason.selectedModel
    model.SelectedConservation ∧
      ¬(conservedForIndependentReason
        |>.DirectStructuralBalanceConservationExplanationAt model) := by
  let model := conservedForIndependentReason.selectedModel
  refine ⟨trivial, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_candidateEquality, _selectedConstraint, _selectedRegime, route⟩
  exact
    conservation_conclusion_does_not_reconstruct_balance_or_scope.2.2.2
      route

def completedBalanceRoute :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => True
  conservationScope := fun _ _ _ => True
  conservedAt := fun _ _ _ => True

/-!
The common balance route, established conservation endpoint, and ordinary
structural explanation do not determine whether Noether's or Einstein's
paper-local derivation obtained.
-/
theorem
    completed_conservation_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    let model := completedBalanceRoute.selectedModel
    completedBalanceRoute.ConservationRouteApplicableAt model ∧
      completedBalanceRoute.ConservationEstablishedAt model ∧
        completedBalanceRoute.DirectStructuralBalanceConservationExplanationAt
            model ∧
          ¬completedBalanceRoute.DirectSourceStructuralBalanceConservationExplanationAt
            model () (fun _ : Unit => False) := by
  dsimp only
  let model := completedBalanceRoute.selectedModel
  have route : completedBalanceRoute.ConservationRouteApplicableAt model :=
    completedBalanceRoute.balance_scope_and_bridge_make_conservation_route_applicable
      rfl trivial trivial (fun _balance _scope => trivial)
  have established :=
    completedBalanceRoute.applicable_route_establishes_conservation route
  have ordinary :=
    completedBalanceRoute
      |>.applicable_route_realizes_structural_balance_conservation_explanation
        route
  refine ⟨route, established, ordinary, ?_⟩
  intro sourced
  exact
    completedBalanceRoute
      |>.source_structural_balance_conservation_explanation_exposes_derivation
        sourced

def conservedOutsideSelectedScope :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => True
  conservationScope := fun _ _ _ => False
  conservedAt := fun _ _ _ => True

theorem selected_route_unavailability_does_not_negate_conservation :
    let model := conservedOutsideSelectedScope.selectedModel
    model.SelectedBalanceEquation ∧
      ¬model.SelectedConservationScope ∧
      ¬conservedOutsideSelectedScope.ConservationRouteApplicableAt model ∧
      model.SelectedConservation := by
  let model := conservedOutsideSelectedScope.selectedModel
  exact
    ⟨trivial, id,
      conservedOutsideSelectedScope
        |>.scope_failure_blocks_selected_conservation_route id,
      trivial⟩

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def declaredConservationInterpretation :
    ConservationInterpretation
      TestTheory TestWorld Unit Unit Unit where
  theoryUsesBalanceModel := fun _ _ => True
  balanceModelRepresentsWorld := fun _ _ => True
  theoryConservationClaim := fun _ _ _ => True
  physicalConservationClaim := fun _ _ _ => True

def rejectedConservationInterpretation :
    ConservationInterpretation
      TestTheory TestWorld Unit Unit Unit where
  theoryUsesBalanceModel := fun _ _ => True
  balanceModelRepresentsWorld := fun _ _ => True
  theoryConservationClaim := fun _ _ _ => False
  physicalConservationClaim := fun _ _ _ => True

def completedConservation :
    ConservationContext Unit Unit Unit where
  selectedQuantity := ()
  selectedSystem := ()
  selectedRegime := ()
  balanceEquation := fun _ _ _ => True
  conservationScope := fun _ _ _ => True
  conservedAt := fun _ _ _ => True

theorem completed_conservation_does_not_supply_theory_model_grounding :
    let model := completedConservation.selectedModel
    completedConservation.ConservationEstablishedAt model ∧
      ¬completedConservation.TheoryModelGroundingAt
        rejectedConservationInterpretation
        .selected .selected model := by
  let model := completedConservation.selectedModel
  have established :
      completedConservation.ConservationEstablishedAt model :=
    ⟨⟨rfl, trivial, trivial⟩, trivial⟩
  refine ⟨established, ?_⟩
  intro grounding
  exact (grounding.1.2 .selectedConservation ⟨rfl, trivial⟩).2

def selectedSetupGroundingWithoutConservationOutput :
    let model := premisesWithoutInterpretationBridge.selectedModel
    premisesWithoutInterpretationBridge.TheoryModelGroundingAt
      declaredConservationInterpretation
        .selected .selected model := by
  let model := premisesWithoutInterpretationBridge.selectedModel
  apply
    premisesWithoutInterpretationBridge.theory_model_inputs_establish_grounding
      declaredConservationInterpretation .selected .selected model
  · exact ⟨rfl, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

/--
An exact selected balance and scope can be grounded before any physical
interpretation bridge or conservation output has been established.
-/
theorem selected_conservation_setup_can_ground_without_bridge_or_output :
    let model := premisesWithoutInterpretationBridge.selectedModel
    premisesWithoutInterpretationBridge.SelectedConservationSetupAt model ∧
      premisesWithoutInterpretationBridge.TheoryModelGroundingAt
          declaredConservationInterpretation .selected .selected model ∧
        ¬premisesWithoutInterpretationBridge.BalanceToConservationBridgeAt
            model ∧
          ¬premisesWithoutInterpretationBridge.ConservationRouteApplicableAt
              model ∧
            ¬premisesWithoutInterpretationBridge.ConservationEstablishedAt
              model := by
  let model := premisesWithoutInterpretationBridge.selectedModel
  have noBridge :=
    balance_and_scope_do_not_encode_the_interpretation_bridge.2.2.1
  have noRoute :=
    balance_and_scope_do_not_encode_the_interpretation_bridge.2.2.2
  refine
    ⟨⟨rfl, trivial, trivial⟩,
      selectedSetupGroundingWithoutConservationOutput,
      noBridge, noRoute, ?_⟩
  intro established
  exact noBridge
    (premisesWithoutInterpretationBridge
      |>.established_conservation_exposes_interpretation_bridge established)

theorem theory_model_grounding_does_not_supply_conservation_route :
    let model := premisesWithoutInterpretationBridge.selectedModel
    premisesWithoutInterpretationBridge.TheoryModelGroundingAt
        declaredConservationInterpretation
          .selected .selected model ∧
      ¬premisesWithoutInterpretationBridge.ConservationRouteApplicableAt
        model := by
  let model := premisesWithoutInterpretationBridge.selectedModel
  exact
    ⟨selectedSetupGroundingWithoutConservationOutput,
      balance_and_scope_do_not_encode_the_interpretation_bridge.2.2.2⟩

/--
A conservation fact obtained for an independent reason cannot ground a
candidate model whose selected balance equation and scope are both absent.
-/
theorem conservation_output_without_selected_setup_cannot_ground :
    let model := conservedForIndependentReason.selectedModel
    model.SelectedConservation ∧
      ¬conservedForIndependentReason.SelectedConservationSetupAt model ∧
        ¬conservedForIndependentReason.TheoryModelGroundingAt
          declaredConservationInterpretation .selected .selected model := by
  let model := conservedForIndependentReason.selectedModel
  have noSetup :
      ¬conservedForIndependentReason.SelectedConservationSetupAt model := by
    intro setup
    exact setup.2.1
  refine ⟨trivial, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (conservedForIndependentReason
      |>.theory_model_grounding_exposes_selected_conservation_setup
        declaredConservationInterpretation grounding)

theorem theory_and_world_conservation_claims_do_not_reconstruct_balance_route :
    let model := conservedForIndependentReason.selectedModel
    let theory := conservationTheoryAt TestTheory.selected model
    let world := conservationWorldAt TestWorld.selected model
    (∀ claim,
      (conservedForIndependentReason.toTheoryModelContext
        declaredConservationInterpretation
          |>.theoryEntails theory claim ())) ∧
      (∀ claim,
        (conservedForIndependentReason.toTheoryModelContext
          declaredConservationInterpretation
            |>.trueIn world claim ())) ∧
      ¬conservedForIndependentReason.ConservationRouteApplicableAt model := by
  let model := conservedForIndependentReason.selectedModel
  refine ⟨(fun _ => ⟨trivial, trivial⟩),
    (fun _ => ⟨trivial, trivial⟩), ?_⟩
  exact
    conservedForIndependentReason
      |>.balance_failure_blocks_selected_conservation_route id

def selectedSemanticsContext :
    ConservationContext Bool Bool Bool where
  selectedQuantity := true
  selectedSystem := true
  selectedRegime := true
  balanceEquation := fun quantity system regime =>
    quantity && system && regime
  conservationScope := fun quantity system regime =>
    quantity && system && regime
  conservedAt := fun quantity system regime =>
    quantity && system && regime

def selectedSemanticsModel : BalanceModel Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedQuantityModel : BalanceModel Bool Bool Bool :=
  { selectedSemanticsModel with quantity := false }

def changedSystemModel : BalanceModel Bool Bool Bool :=
  { selectedSemanticsModel with system := false }

def changedRegimeModel : BalanceModel Bool Bool Bool :=
  { selectedSemanticsModel with regime := false }

def changedBalanceEquationModel : BalanceModel Bool Bool Bool :=
  { selectedSemanticsModel with balanceEquation := fun _ _ _ => False }

def changedConservationScopeModel : BalanceModel Bool Bool Bool :=
  { selectedSemanticsModel with conservationScope := fun _ _ _ => False }

def changedConservedAtModel : BalanceModel Bool Bool Bool :=
  { selectedSemanticsModel with conservedAt := fun _ _ _ => False }

theorem selected_conservation_model_realizes_nonvacuous_balance_route :
    selectedSemanticsContext.ConservationEstablishedAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.NonvacuousBalanceConservationAt := by
  have established :
      selectedSemanticsContext.ConservationEstablishedAt
        selectedSemanticsModel := by
    refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩ <;>
      simp [BalanceEquationAt, ConservationScopeAt, SelectedConservationAt,
        selectedSemanticsModel, selectedSemanticsContext,
        BalanceModel.SelectedBalanceEquation,
        BalanceModel.SelectedConservationScope,
        BalanceModel.SelectedConservation,
        selectedModel, modelAt]
  exact
    ⟨established,
      selectedSemanticsContext
        |>.established_conservation_exhibits_nonvacuous_balance_conservation
          established⟩

theorem selected_conservation_indices_are_distinct :
    selectedSemanticsContext.SelectedConservationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedQuantityModel) ∧
      (¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedSystemModel) ∧
      ¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.quantity) selected
    simp [changedQuantityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_conservation_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedBalanceEquationModel) ∧
      (¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedConservationScopeModel) ∧
      ¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedConservedAtModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.balanceEquation true true true)
        selected
    simp [changedBalanceEquationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.conservationScope true true true)
        selected
    simp [changedConservationScopeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.conservedAt true true true)
        selected
    simp [changedConservedAtModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem selected_conservation_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedConservationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedQuantityModel) ∧
      (¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedSystemModel) ∧
      ¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedBalanceEquationModel) ∧
      (¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedConservationScopeModel) ∧
      ¬selectedSemanticsContext.SelectedConservationSemanticsAt
        changedConservedAtModel) :=
  ⟨selected_conservation_indices_are_distinct,
    selected_conservation_relations_are_not_semantically_inert⟩

theorem all_three_selected_conservation_indices_change_route_used_semantics :
    selectedSemanticsModel.NonvacuousBalanceConservationAt ∧
      ¬changedQuantityModel.NonvacuousBalanceConservationAt ∧
      ¬changedSystemModel.NonvacuousBalanceConservationAt ∧
      ¬changedRegimeModel.NonvacuousBalanceConservationAt := by
  refine
    ⟨selected_conservation_model_realizes_nonvacuous_balance_route.2,
      ?_, ?_, ?_⟩ <;>
    simp [BalanceModel.NonvacuousBalanceConservationAt,
      BalanceModel.TechnicalRouteApplicable,
      BalanceModel.SelectedBalanceEquation,
      BalanceModel.SelectedConservationScope,
      BalanceModel.SelectedConservation,
      changedQuantityModel, changedSystemModel, changedRegimeModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_three_conservation_relations_change_route_used_semantics :
    selectedSemanticsModel.NonvacuousBalanceConservationAt ∧
      ¬changedBalanceEquationModel.NonvacuousBalanceConservationAt ∧
      ¬changedConservationScopeModel.NonvacuousBalanceConservationAt ∧
      ¬changedConservedAtModel.NonvacuousBalanceConservationAt := by
  refine
    ⟨selected_conservation_model_realizes_nonvacuous_balance_route.2,
      ?_, ?_, ?_⟩ <;>
    simp [BalanceModel.NonvacuousBalanceConservationAt,
      BalanceModel.TechnicalRouteApplicable,
      BalanceModel.SelectedBalanceEquation,
      BalanceModel.SelectedConservationScope,
      BalanceModel.SelectedConservation,
      changedBalanceEquationModel, changedConservationScopeModel,
      changedConservedAtModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalConservationSource where
  | noether1918InvariantVariationalProblems
  | einstein1916GeneralRelativityBalance
deriving DecidableEq, Repr

inductive PhysicalConservationSymmetry where
  | finiteConstantLieGenerator
  | infiniteParameterWithoutArbitraryFunctions
  | arbitraryFunctionGaugeGenerator
  | mixedFiniteAndArbitraryFunctionGroup
  | translationSubgroupOfArbitraryFunctionGroup
  | coordinateSelectedGravitationalBalance
deriving DecidableEq, Repr

inductive PhysicalConservationCurrent where
  | properFiniteNoetherCurrent
  | offShellGaugeIdentity
  | improperTranslationSuperpotentialCurrent
  | covariantMatterEnergyMomentum
  | coordinateDependentMatterGravityPseudotensorComplex
deriving DecidableEq, Repr

inductive PhysicalConservationDerivation where
  | finiteParameterVariationalDivergence
  | infiniteParameterDivergenceFamily
  | arbitraryFunctionEulerLagrangeIdentity
  | mixedIndependentDivergencesAndIdentities
  | improperTranslationEnergyRelation
  | oneDimensionalFirstIntegral
  | covariantMatterBalanceWithoutGravitationalExchange
  | coordinateSelectedMatterGravityEnergyComplex
deriving DecidableEq, Repr

inductive PhysicalConservationInterpretiveClaim where
  | selectedSourceConservationRouteIsEstablished
  | arbitraryFunctionIdentityAutomaticallyGivesGlobalCharge
  | infiniteParameterGroupAlwaysContainsArbitraryFunctions
  | everyTranslationEnergyCurrentIsProper
  | mixedFiniteAndGaugeRelationsAreAutomaticallyIndependent
  | oneDimensionalFirstIntegralProvesMultidimensionalConservation
  | localCurrentConservationEliminatesBoundaryFlux
  | covariantMatterBalanceImpliesOrdinaryMatterConservation
  | gravitationalPseudotensorTransformsAsTensor
  | totalComplexDefinesGenerallyCovariantLocalGravityEnergy
  | noetherGaugeIdentityAutomaticallyDefinesEinsteinPseudotensor
  | einsteinMatterBalanceAutomaticallyProvesNoetherGaugeIdentity
deriving DecidableEq, Repr

structure PhysicalConservationReadout where
  source : PhysicalConservationSource
  symmetry : PhysicalConservationSymmetry
  current : PhysicalConservationCurrent
  derivation : PhysicalConservationDerivation
  spacetimeDimension : Nat
  independentVariableCount : Nat
  dependentFieldCount : Nat
  finiteGeneratorCount : Nat
  arbitraryFunctionCount : Nat
  maximumArbitraryFunctionDerivativeOrder : Nat
  eulerExpressionZero : ℚ
  eulerExpressionOne : ℚ
  eulerExpressionDerivative : ℚ
  finiteGeneratorVariationZero : ℚ
  finiteGeneratorVariationOne : ℚ
  finiteEulerContraction : ℚ
  finiteCurrentDivergence : ℚ
  gaugeIdentityEulerCoefficient : ℚ
  gaugeIdentityDerivativeCoefficient : ℚ
  gaugeIdentityResidual : ℚ
  initialRegionCharge : ℚ
  finalRegionCharge : ℚ
  outwardBoundaryFlux : ℚ
  matterOrdinaryDivergence : ℚ
  matterCovariantDivergence : ℚ
  connectionExchangeTerm : ℚ
  gravitationalPseudotensorDivergence : ℚ
  totalComplexOrdinaryDivergence : ℚ
  selectedGravitationalEnergyComponent : ℚ
  transformedGravitationalEnergyComponent : ℚ
  matterStressComponent : ℚ
  metricComponent : ℚ
  matterTrace : ℚ
  traceAdjustedMatterSource : ℚ
  gravitationalCoupling : ℚ
  curvatureComponent : ℚ
  firstIntegralZero : ℚ
  firstIntegralOne : ℚ
  variationalIntegralInvariant : Bool
  firstVariationIdentityAvailable : Bool
  essentialFiniteGenerators : Bool
  arbitraryFunctionDependencePresent : Bool
  infiniteParameterGroupWithoutArbitraryFunctions : Bool
  infiniteIndependentDivergenceFamilyObtained : Bool
  integrationByPartsAdmissible : Bool
  fundamentalVariationalLemmaAdmissible : Bool
  onShellFieldEquations : Bool
  finiteDivergenceRelationsObtained : Bool
  arbitraryFunctionGaugeIdentitiesObtained : Bool
  finiteAndGaugeRelationsIndependent : Bool
  currentProper : Bool
  currentImproper : Bool
  identicallyDivergenceFreeSuperpotentialRemainder : Bool
  translationEmbeddedInArbitraryFunctionGroup : Bool
  boundedRegionBoundaryFluxControlled : Bool
  regionChargeConserved : Bool
  nonlinearFirstIntegralDependenceAcknowledged : Bool
  unimodularCoordinatesSelected : Bool
  sourcedFieldEquationAvailable : Bool
  covariantMatterBalanceEstablished : Bool
  gravitationalFieldPresent : Bool
  gravitationalExchangePresent : Bool
  ordinaryMatterConserved : Bool
  totalComplexIncludesMatterAndGravity : Bool
  totalComplexOrdinarilyConserved : Bool
  gravitationalEnergyTransformsAsTensor : Bool
  pseudotensorCoordinateDependenceAcknowledged : Bool
  generallyCovariantLocalGravitationalEnergyClaimed : Bool
  fourIndependentMatterEquationsSupplied : Bool
  noetherIdentityAutomaticallyProducesEinsteinPseudotensor : Bool
  einsteinMatterBalanceProvesNoetherGaugeIdentity : Bool

def physicalNoether1918FiniteCurrentReadout : PhysicalConservationReadout where
  source := .noether1918InvariantVariationalProblems
  symmetry := .finiteConstantLieGenerator
  current := .properFiniteNoetherCurrent
  derivation := .finiteParameterVariationalDivergence
  spacetimeDimension := 4
  independentVariableCount := 4
  dependentFieldCount := 2
  finiteGeneratorCount := 1
  arbitraryFunctionCount := 0
  maximumArbitraryFunctionDerivativeOrder := 0
  eulerExpressionZero := 0
  eulerExpressionOne := 0
  eulerExpressionDerivative := 0
  finiteGeneratorVariationZero := 1
  finiteGeneratorVariationOne := 2
  finiteEulerContraction := 0
  finiteCurrentDivergence := 0
  gaugeIdentityEulerCoefficient := 0
  gaugeIdentityDerivativeCoefficient := 0
  gaugeIdentityResidual := 0
  initialRegionCharge := 5
  finalRegionCharge := 5
  outwardBoundaryFlux := 0
  matterOrdinaryDivergence := 0
  matterCovariantDivergence := 0
  connectionExchangeTerm := 0
  gravitationalPseudotensorDivergence := 0
  totalComplexOrdinaryDivergence := 0
  selectedGravitationalEnergyComponent := 0
  transformedGravitationalEnergyComponent := 0
  matterStressComponent := 0
  metricComponent := 0
  matterTrace := 0
  traceAdjustedMatterSource := 0
  gravitationalCoupling := 0
  curvatureComponent := 0
  firstIntegralZero := 2
  firstIntegralOne := 4
  variationalIntegralInvariant := true
  firstVariationIdentityAvailable := true
  essentialFiniteGenerators := true
  arbitraryFunctionDependencePresent := false
  infiniteParameterGroupWithoutArbitraryFunctions := false
  infiniteIndependentDivergenceFamilyObtained := false
  integrationByPartsAdmissible := true
  fundamentalVariationalLemmaAdmissible := true
  onShellFieldEquations := true
  finiteDivergenceRelationsObtained := true
  arbitraryFunctionGaugeIdentitiesObtained := false
  finiteAndGaugeRelationsIndependent := false
  currentProper := true
  currentImproper := false
  identicallyDivergenceFreeSuperpotentialRemainder := false
  translationEmbeddedInArbitraryFunctionGroup := false
  boundedRegionBoundaryFluxControlled := true
  regionChargeConserved := true
  nonlinearFirstIntegralDependenceAcknowledged := false
  unimodularCoordinatesSelected := false
  sourcedFieldEquationAvailable := false
  covariantMatterBalanceEstablished := false
  gravitationalFieldPresent := false
  gravitationalExchangePresent := false
  ordinaryMatterConserved := false
  totalComplexIncludesMatterAndGravity := false
  totalComplexOrdinarilyConserved := false
  gravitationalEnergyTransformsAsTensor := false
  pseudotensorCoordinateDependenceAcknowledged := false
  generallyCovariantLocalGravitationalEnergyClaimed := false
  fourIndependentMatterEquationsSupplied := false
  noetherIdentityAutomaticallyProducesEinsteinPseudotensor := false
  einsteinMatterBalanceProvesNoetherGaugeIdentity := false

def physicalNoether1918OffShellDivergenceReadout :=
  { physicalNoether1918FiniteCurrentReadout with
      eulerExpressionZero := 2
      eulerExpressionOne := 1
      finiteEulerContraction := 4
      finiteCurrentDivergence := 4
      finalRegionCharge := 1
      onShellFieldEquations := false
      regionChargeConserved := false }

def physicalNoether1918GaugeIdentityReadout :=
  { physicalNoether1918FiniteCurrentReadout with
      symmetry := .arbitraryFunctionGaugeGenerator
      current := .offShellGaugeIdentity
      derivation := .arbitraryFunctionEulerLagrangeIdentity
      finiteGeneratorCount := 0
      arbitraryFunctionCount := 1
      maximumArbitraryFunctionDerivativeOrder := 1
      eulerExpressionZero := 2
      eulerExpressionDerivative := -2
      finiteGeneratorVariationZero := 0
      finiteGeneratorVariationOne := 0
      gaugeIdentityEulerCoefficient := 1
      gaugeIdentityDerivativeCoefficient := 1
      arbitraryFunctionDependencePresent := true
      essentialFiniteGenerators := false
      onShellFieldEquations := false
      finiteDivergenceRelationsObtained := false
      arbitraryFunctionGaugeIdentitiesObtained := true
      currentProper := false
      boundedRegionBoundaryFluxControlled := false
      regionChargeConserved := false }

def physicalNoether1918InfiniteParameterReadout :=
  { physicalNoether1918FiniteCurrentReadout with
      symmetry := .infiniteParameterWithoutArbitraryFunctions
      derivation := .infiniteParameterDivergenceFamily
      finiteGeneratorCount := 0
      essentialFiniteGenerators := false
      infiniteParameterGroupWithoutArbitraryFunctions := true
      infiniteIndependentDivergenceFamilyObtained := true }

def physicalNoether1918MixedGroupReadout :=
  { physicalNoether1918FiniteCurrentReadout with
      symmetry := .mixedFiniteAndArbitraryFunctionGroup
      derivation := .mixedIndependentDivergencesAndIdentities
      arbitraryFunctionCount := 1
      maximumArbitraryFunctionDerivativeOrder := 1
      gaugeIdentityEulerCoefficient := 1
      gaugeIdentityDerivativeCoefficient := 1
      arbitraryFunctionDependencePresent := true
      arbitraryFunctionGaugeIdentitiesObtained := true
      finiteAndGaugeRelationsIndependent := true }

def physicalNoether1918ImproperHilbertEnergyReadout :=
  { physicalNoether1918MixedGroupReadout with
      symmetry := .translationSubgroupOfArbitraryFunctionGroup
      current := .improperTranslationSuperpotentialCurrent
      derivation := .improperTranslationEnergyRelation
      eulerExpressionZero := 2
      eulerExpressionDerivative := -2
      finiteEulerContraction := 2
      finiteCurrentDivergence := 2
      onShellFieldEquations := false
      finiteAndGaugeRelationsIndependent := false
      currentProper := false
      currentImproper := true
      identicallyDivergenceFreeSuperpotentialRemainder := true
      translationEmbeddedInArbitraryFunctionGroup := true
      boundedRegionBoundaryFluxControlled := false
      regionChargeConserved := false }

def physicalNoether1918OneDimensionalFirstIntegralReadout :=
  { physicalNoether1918FiniteCurrentReadout with
      derivation := .oneDimensionalFirstIntegral
      spacetimeDimension := 1
      independentVariableCount := 1
      finiteGeneratorCount := 2
      nonlinearFirstIntegralDependenceAcknowledged := true }

def physicalNoether1918BoundaryLeakageReadout :=
  { physicalNoether1918FiniteCurrentReadout with
      finalRegionCharge := 3
      outwardBoundaryFlux := 2
      boundedRegionBoundaryFluxControlled := false
      regionChargeConserved := false }

def physicalEinstein1916AbsentExchangeMatterReadout :=
  { physicalNoether1918FiniteCurrentReadout with
      source := .einstein1916GeneralRelativityBalance
      symmetry := .coordinateSelectedGravitationalBalance
      current := .covariantMatterEnergyMomentum
      derivation := .covariantMatterBalanceWithoutGravitationalExchange
      dependentFieldCount := 1
      finiteGeneratorCount := 0
      finiteGeneratorVariationZero := 0
      finiteGeneratorVariationOne := 0
      initialRegionCharge := 7
      finalRegionCharge := 7
      matterStressComponent := 4
      metricComponent := 1
      matterTrace := 2
      traceAdjustedMatterSource := 3
      gravitationalCoupling := 2
      curvatureComponent := -6
      variationalIntegralInvariant := false
      firstVariationIdentityAvailable := false
      essentialFiniteGenerators := false
      integrationByPartsAdmissible := false
      fundamentalVariationalLemmaAdmissible := false
      finiteDivergenceRelationsObtained := false
      currentProper := false
      sourcedFieldEquationAvailable := true
      covariantMatterBalanceEstablished := true
      ordinaryMatterConserved := true
      fourIndependentMatterEquationsSupplied := true }

def physicalEinstein1916MatterGravityTotalComplexReadout :=
  { physicalEinstein1916AbsentExchangeMatterReadout with
      current := .coordinateDependentMatterGravityPseudotensorComplex
      derivation := .coordinateSelectedMatterGravityEnergyComplex
      matterOrdinaryDivergence := 3
      connectionExchangeTerm := -3
      gravitationalPseudotensorDivergence := -3
      selectedGravitationalEnergyComponent := -3
      transformedGravitationalEnergyComponent := 1
      unimodularCoordinatesSelected := true
      gravitationalFieldPresent := true
      gravitationalExchangePresent := true
      ordinaryMatterConserved := false
      totalComplexIncludesMatterAndGravity := true
      totalComplexOrdinarilyConserved := true
      pseudotensorCoordinateDependenceAcknowledged := true }

def PhysicalCommonBalanceAt (readout : PhysicalConservationReadout) : Prop :=
  selectedSemanticsModel.NonvacuousBalanceConservationAt ∧
    0 < readout.spacetimeDimension ∧
      readout.independentVariableCount = readout.spacetimeDimension ∧
        0 < readout.dependentFieldCount

def PhysicalNoetherFiniteDivergenceAt
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = .noether1918InvariantVariationalProblems ∧
    readout.symmetry = .finiteConstantLieGenerator ∧
      readout.current = .properFiniteNoetherCurrent ∧
        readout.derivation = .finiteParameterVariationalDivergence ∧
          PhysicalCommonBalanceAt readout ∧
            readout.variationalIntegralInvariant = true ∧
              readout.firstVariationIdentityAvailable = true ∧
                readout.essentialFiniteGenerators = true ∧
                  readout.finiteGeneratorCount = 1 ∧
                    readout.arbitraryFunctionCount = 0 ∧
                      readout.arbitraryFunctionDependencePresent = false ∧
                        readout.finiteEulerContraction =
                            readout.eulerExpressionZero *
                                readout.finiteGeneratorVariationZero +
                              readout.eulerExpressionOne *
                                readout.finiteGeneratorVariationOne ∧
                          readout.finiteCurrentDivergence =
                              readout.finiteEulerContraction ∧
                            readout.finiteDivergenceRelationsObtained = true ∧
                              readout.currentProper = true ∧
                                readout.currentImproper = false ∧
                                  readout.arbitraryFunctionGaugeIdentitiesObtained =
                                    false

def PhysicalNoetherFiniteCurrentAt
    (readout : PhysicalConservationReadout) : Prop :=
  PhysicalNoetherFiniteDivergenceAt readout ∧
    readout.onShellFieldEquations = true ∧
      readout.eulerExpressionZero = 0 ∧
        readout.eulerExpressionOne = 0 ∧
          readout.finiteCurrentDivergence = 0 ∧
            readout.boundedRegionBoundaryFluxControlled = true ∧
              readout.outwardBoundaryFlux = 0 ∧
                readout.finalRegionCharge = readout.initialRegionCharge ∧
                  readout.regionChargeConserved = true

def PhysicalNoetherOffShellDivergenceAt
    (readout : PhysicalConservationReadout) : Prop :=
  PhysicalNoetherFiniteDivergenceAt readout ∧
    readout.onShellFieldEquations = false ∧
      readout.eulerExpressionZero ≠ 0 ∧
        readout.finiteEulerContraction ≠ 0 ∧
          readout.finiteCurrentDivergence ≠ 0 ∧
            readout.regionChargeConserved = false

def PhysicalNoetherGaugeIdentityAt
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = .noether1918InvariantVariationalProblems ∧
    readout.symmetry = .arbitraryFunctionGaugeGenerator ∧
      readout.current = .offShellGaugeIdentity ∧
        readout.derivation = .arbitraryFunctionEulerLagrangeIdentity ∧
          PhysicalCommonBalanceAt readout ∧
            readout.variationalIntegralInvariant = true ∧
              readout.firstVariationIdentityAvailable = true ∧
                readout.arbitraryFunctionDependencePresent = true ∧
                  0 < readout.arbitraryFunctionCount ∧
                    0 < readout.maximumArbitraryFunctionDerivativeOrder ∧
                      readout.integrationByPartsAdmissible = true ∧
                        readout.fundamentalVariationalLemmaAdmissible = true ∧
                          readout.gaugeIdentityResidual =
                              readout.gaugeIdentityEulerCoefficient *
                                  readout.eulerExpressionZero +
                                readout.gaugeIdentityDerivativeCoefficient *
                                  readout.eulerExpressionDerivative ∧
                            readout.gaugeIdentityResidual = 0 ∧
                              readout.eulerExpressionZero ≠ 0 ∧
                                readout.onShellFieldEquations = false ∧
                                  readout.arbitraryFunctionGaugeIdentitiesObtained =
                                      true ∧
                                    readout.finiteDivergenceRelationsObtained =
                                        false ∧
                                      readout.currentProper = false ∧
                                        readout.regionChargeConserved = false ∧
                                          readout.noetherIdentityAutomaticallyProducesEinsteinPseudotensor =
                                            false

def PhysicalNoetherInfiniteParameterAt
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = .noether1918InvariantVariationalProblems ∧
    readout.symmetry = .infiniteParameterWithoutArbitraryFunctions ∧
      readout.derivation = .infiniteParameterDivergenceFamily ∧
        PhysicalCommonBalanceAt readout ∧
          readout.variationalIntegralInvariant = true ∧
            readout.firstVariationIdentityAvailable = true ∧
              readout.infiniteParameterGroupWithoutArbitraryFunctions = true ∧
                readout.infiniteIndependentDivergenceFamilyObtained = true ∧
                  readout.arbitraryFunctionCount = 0 ∧
                    readout.arbitraryFunctionDependencePresent = false ∧
                      readout.arbitraryFunctionGaugeIdentitiesObtained = false ∧
                        readout.finiteDivergenceRelationsObtained = true ∧
                          readout.currentProper = true

def PhysicalNoetherMixedGroupAt
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = .noether1918InvariantVariationalProblems ∧
    readout.symmetry = .mixedFiniteAndArbitraryFunctionGroup ∧
      readout.derivation = .mixedIndependentDivergencesAndIdentities ∧
        PhysicalCommonBalanceAt readout ∧
          readout.variationalIntegralInvariant = true ∧
            readout.firstVariationIdentityAvailable = true ∧
              readout.essentialFiniteGenerators = true ∧
                0 < readout.finiteGeneratorCount ∧
                  readout.arbitraryFunctionDependencePresent = true ∧
                    0 < readout.arbitraryFunctionCount ∧
                      readout.integrationByPartsAdmissible = true ∧
                        readout.fundamentalVariationalLemmaAdmissible = true ∧
                          readout.finiteDivergenceRelationsObtained = true ∧
                            readout.arbitraryFunctionGaugeIdentitiesObtained =
                                true ∧
                              readout.finiteAndGaugeRelationsIndependent = true ∧
                                readout.currentProper = true ∧
                                  readout.currentImproper = false

def PhysicalNoetherImproperHilbertEnergyAt
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = .noether1918InvariantVariationalProblems ∧
    readout.symmetry = .translationSubgroupOfArbitraryFunctionGroup ∧
      readout.current = .improperTranslationSuperpotentialCurrent ∧
        readout.derivation = .improperTranslationEnergyRelation ∧
          PhysicalCommonBalanceAt readout ∧
            readout.variationalIntegralInvariant = true ∧
              readout.arbitraryFunctionDependencePresent = true ∧
                0 < readout.arbitraryFunctionCount ∧
                  readout.translationEmbeddedInArbitraryFunctionGroup = true ∧
                    readout.arbitraryFunctionGaugeIdentitiesObtained = true ∧
                      readout.finiteEulerContraction =
                          readout.eulerExpressionZero *
                              readout.finiteGeneratorVariationZero +
                            readout.eulerExpressionOne *
                              readout.finiteGeneratorVariationOne ∧
                        readout.finiteCurrentDivergence =
                            readout.finiteEulerContraction ∧
                          readout.gaugeIdentityEulerCoefficient *
                                readout.eulerExpressionZero +
                              readout.gaugeIdentityDerivativeCoefficient *
                                readout.eulerExpressionDerivative = 0 ∧
                            readout.identicallyDivergenceFreeSuperpotentialRemainder =
                                true ∧
                              readout.currentImproper = true ∧
                                readout.currentProper = false ∧
                                  readout.regionChargeConserved = false

def PhysicalNoetherOneDimensionalIntegralAt
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = .noether1918InvariantVariationalProblems ∧
    readout.symmetry = .finiteConstantLieGenerator ∧
      readout.derivation = .oneDimensionalFirstIntegral ∧
        PhysicalCommonBalanceAt readout ∧
          readout.independentVariableCount = 1 ∧
            readout.finiteGeneratorCount = 2 ∧
              readout.variationalIntegralInvariant = true ∧
                readout.firstVariationIdentityAvailable = true ∧
                  readout.finiteDivergenceRelationsObtained = true ∧
                    readout.firstIntegralOne =
                        readout.firstIntegralZero ^ 2 ∧
                      readout.nonlinearFirstIntegralDependenceAcknowledged = true

def PhysicalNoetherBoundaryLeakageAt
    (readout : PhysicalConservationReadout) : Prop :=
  PhysicalNoetherFiniteDivergenceAt readout ∧
    readout.onShellFieldEquations = true ∧
      readout.finiteCurrentDivergence = 0 ∧
        0 < readout.outwardBoundaryFlux ∧
          readout.finalRegionCharge - readout.initialRegionCharge +
                readout.outwardBoundaryFlux = 0 ∧
            readout.boundedRegionBoundaryFluxControlled = false ∧
              readout.regionChargeConserved = false

def PhysicalEinsteinSourcedMatterBalanceAt
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = .einstein1916GeneralRelativityBalance ∧
    readout.symmetry = .coordinateSelectedGravitationalBalance ∧
      PhysicalCommonBalanceAt readout ∧
        readout.spacetimeDimension = 4 ∧
          readout.dependentFieldCount = 1 ∧
            readout.sourcedFieldEquationAvailable = true ∧
              readout.traceAdjustedMatterSource =
                  readout.matterStressComponent -
                    readout.metricComponent * readout.matterTrace / 2 ∧
                readout.curvatureComponent =
                    -readout.gravitationalCoupling *
                      readout.traceAdjustedMatterSource ∧
                  readout.covariantMatterBalanceEstablished = true ∧
                    readout.matterCovariantDivergence = 0 ∧
                      readout.matterOrdinaryDivergence +
                          readout.connectionExchangeTerm = 0 ∧
                        readout.fourIndependentMatterEquationsSupplied = true ∧
                          readout.einsteinMatterBalanceProvesNoetherGaugeIdentity =
                            false

def PhysicalEinsteinMatterNoExchangeAt
    (readout : PhysicalConservationReadout) : Prop :=
  PhysicalEinsteinSourcedMatterBalanceAt readout ∧
    readout.current = .covariantMatterEnergyMomentum ∧
      readout.derivation =
          .covariantMatterBalanceWithoutGravitationalExchange ∧
        readout.gravitationalFieldPresent = false ∧
          readout.gravitationalExchangePresent = false ∧
            readout.connectionExchangeTerm = 0 ∧
              readout.matterOrdinaryDivergence = 0 ∧
                readout.ordinaryMatterConserved = true ∧
                  readout.boundedRegionBoundaryFluxControlled = true ∧
                    readout.finalRegionCharge = readout.initialRegionCharge ∧
                      readout.regionChargeConserved = true ∧
                        readout.totalComplexIncludesMatterAndGravity = false

def PhysicalEinsteinMatterGravityTotalComplexAt
    (readout : PhysicalConservationReadout) : Prop :=
  PhysicalEinsteinSourcedMatterBalanceAt readout ∧
    readout.current = .coordinateDependentMatterGravityPseudotensorComplex ∧
      readout.derivation = .coordinateSelectedMatterGravityEnergyComplex ∧
        readout.unimodularCoordinatesSelected = true ∧
          readout.gravitationalFieldPresent = true ∧
            readout.gravitationalExchangePresent = true ∧
              readout.matterOrdinaryDivergence ≠ 0 ∧
                readout.gravitationalPseudotensorDivergence =
                    -readout.matterOrdinaryDivergence ∧
                  readout.totalComplexOrdinaryDivergence =
                      readout.matterOrdinaryDivergence +
                        readout.gravitationalPseudotensorDivergence ∧
                    readout.totalComplexOrdinaryDivergence = 0 ∧
                      readout.totalComplexIncludesMatterAndGravity = true ∧
                        readout.totalComplexOrdinarilyConserved = true ∧
                          readout.ordinaryMatterConserved = false ∧
                            readout.gravitationalEnergyTransformsAsTensor =
                                false ∧
                              readout.pseudotensorCoordinateDependenceAcknowledged =
                                  true ∧
                                readout.selectedGravitationalEnergyComponent ≠
                                    readout.transformedGravitationalEnergyComponent ∧
                                  readout.generallyCovariantLocalGravitationalEnergyClaimed =
                                      false ∧
                                    readout.noetherIdentityAutomaticallyProducesEinsteinPseudotensor =
                                      false

def PhysicalSourceConservationAt
    (source : PhysicalConservationSource)
    (readout : PhysicalConservationReadout) : Prop :=
  readout.source = source ∧
    ((source = .noether1918InvariantVariationalProblems ∧
          (PhysicalNoetherFiniteCurrentAt readout ∨
            PhysicalNoetherGaugeIdentityAt readout ∨
            PhysicalNoetherInfiniteParameterAt readout ∨
            PhysicalNoetherMixedGroupAt readout ∨
            PhysicalNoetherImproperHilbertEnergyAt readout ∨
            PhysicalNoetherOneDimensionalIntegralAt readout)) ∨
      (source = .einstein1916GeneralRelativityBalance ∧
          (PhysicalEinsteinMatterNoExchangeAt readout ∨
            PhysicalEinsteinMatterGravityTotalComplexAt readout)))

def physicalConservationInterpretationPossibility :
    PossibilityStatusContext
      PhysicalConservationInterpretiveClaim PhysicalConservationSource where
  consideredPossibleAt := fun _ _ => True

def physicalConservationInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalConservationInterpretiveClaim PhysicalConservationSource where
  establishedAt := fun claim _ =>
    claim = .selectedSourceConservationRouteIsEstablished

def physicalNoetherMissingInvariantIntegralControl :=
  { physicalNoether1918FiniteCurrentReadout with
      variationalIntegralInvariant := false }

def physicalNoetherMissingFirstVariationControl :=
  { physicalNoether1918FiniteCurrentReadout with
      firstVariationIdentityAvailable := false }

def physicalNoetherMissingEssentialGeneratorControl :=
  { physicalNoether1918FiniteCurrentReadout with
      essentialFiniteGenerators := false }

def physicalNoetherOffShellConservedChargeControl :=
  { physicalNoether1918OffShellDivergenceReadout with
      regionChargeConserved := true }

def physicalNoetherMissingBoundaryConditionControl :=
  { physicalNoether1918FiniteCurrentReadout with
      boundedRegionBoundaryFluxControlled := false }

def physicalNoetherFiniteGeneratorAsGaugeIdentityControl :=
  { physicalNoether1918GaugeIdentityReadout with
      arbitraryFunctionDependencePresent := false }

def physicalNoetherMissingIntegrationByPartsControl :=
  { physicalNoether1918GaugeIdentityReadout with
      integrationByPartsAdmissible := false }

def physicalNoetherMissingFundamentalLemmaControl :=
  { physicalNoether1918GaugeIdentityReadout with
      fundamentalVariationalLemmaAdmissible := false }

def physicalNoetherGaugeIdentityAsGlobalChargeControl :=
  { physicalNoether1918GaugeIdentityReadout with
      regionChargeConserved := true }

def physicalNoetherWrongGaugeDerivativeOrderControl :=
  { physicalNoether1918GaugeIdentityReadout with
      maximumArbitraryFunctionDerivativeOrder := 0 }

def physicalNoetherWrongGaugeIdentityResidualControl :=
  { physicalNoether1918GaugeIdentityReadout with
      eulerExpressionDerivative := 2 }

def physicalNoetherInfiniteParametersAsArbitraryFunctionsControl :=
  { physicalNoether1918InfiniteParameterReadout with
      arbitraryFunctionDependencePresent := true }

def physicalNoetherMissingInfiniteDivergenceFamilyControl :=
  { physicalNoether1918InfiniteParameterReadout with
      infiniteIndependentDivergenceFamilyObtained := false }

def physicalNoetherMissingMixedIndependenceControl :=
  { physicalNoether1918MixedGroupReadout with
      finiteAndGaugeRelationsIndependent := false }

def physicalNoetherMixedGroupWithoutGaugeIdentityControl :=
  { physicalNoether1918MixedGroupReadout with
      arbitraryFunctionGaugeIdentitiesObtained := false }

def physicalNoetherImproperEnergyClaimedProperControl :=
  { physicalNoether1918ImproperHilbertEnergyReadout with
      currentProper := true }

def physicalNoetherImproperEnergyMissingSuperpotentialControl :=
  { physicalNoether1918ImproperHilbertEnergyReadout with
      identicallyDivergenceFreeSuperpotentialRemainder := false }

def physicalNoetherImproperEnergyMissingGaugeEmbeddingControl :=
  { physicalNoether1918ImproperHilbertEnergyReadout with
      translationEmbeddedInArbitraryFunctionGroup := false }

def physicalNoetherFirstIntegralClaimedMultidimensionalControl :=
  { physicalNoether1918OneDimensionalFirstIntegralReadout with
      spacetimeDimension := 4
      independentVariableCount := 4 }

def physicalNoetherFirstIntegralsClaimedIndependentControl :=
  { physicalNoether1918OneDimensionalFirstIntegralReadout with
      nonlinearFirstIntegralDependenceAcknowledged := false }

def physicalNoetherBoundaryLeakageClaimedConservedControl :=
  { physicalNoether1918BoundaryLeakageReadout with
      regionChargeConserved := true }

def physicalNoetherBoundaryLeakageWrongFluxBalanceControl :=
  { physicalNoether1918BoundaryLeakageReadout with
      outwardBoundaryFlux := 1 }

def physicalEinsteinMissingSourcedFieldEquationControl :=
  { physicalEinstein1916AbsentExchangeMatterReadout with
      sourcedFieldEquationAvailable := false }

def physicalEinsteinWrongTraceAdjustedSourceControl :=
  { physicalEinstein1916AbsentExchangeMatterReadout with
      traceAdjustedMatterSource := 4 }

def physicalEinsteinMissingMatterBalanceControl :=
  { physicalEinstein1916AbsentExchangeMatterReadout with
      covariantMatterBalanceEstablished := false }

def physicalEinsteinMatterExchangeClaimedAbsentControl :=
  { physicalEinstein1916AbsentExchangeMatterReadout with
      gravitationalExchangePresent := true }

def physicalEinsteinMatterMissingBoundaryScopeControl :=
  { physicalEinstein1916AbsentExchangeMatterReadout with
      boundedRegionBoundaryFluxControlled := false }

def physicalEinsteinCovariantBalanceClaimedOrdinaryConservationControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      ordinaryMatterConserved := true }

def physicalEinsteinMissingUnimodularCoordinatesControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      unimodularCoordinatesSelected := false }

def physicalEinsteinMissingGravitationalPseudotensorControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      totalComplexIncludesMatterAndGravity := false }

def physicalEinsteinWrongGravityExchangeCancellationControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      gravitationalPseudotensorDivergence := -2 }

def physicalEinsteinPseudotensorClaimedCovariantControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      gravitationalEnergyTransformsAsTensor := true }

def physicalEinsteinCoordinateDependenceDeniedControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      transformedGravitationalEnergyComponent := -3 }

def physicalEinsteinClaimedLocalCovariantGravityEnergyControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      generallyCovariantLocalGravitationalEnergyClaimed := true }

def physicalEinsteinGaugeIdentityAsPseudotensorControl :=
  { physicalEinstein1916MatterGravityTotalComplexReadout with
      noetherIdentityAutomaticallyProducesEinsteinPseudotensor := true }

def physicalEinsteinMatterBalanceAsNoetherIdentityControl :=
  { physicalEinstein1916AbsentExchangeMatterReadout with
      einsteinMatterBalanceProvesNoetherGaugeIdentity := true }

theorem physical_noether_finite_variational_current_is_nonvacuous :
    PhysicalSourceConservationAt .noether1918InvariantVariationalProblems
        physicalNoether1918FiniteCurrentReadout ∧
      PhysicalNoetherFiniteCurrentAt physicalNoether1918FiniteCurrentReadout := by
  have finite : PhysicalNoetherFiniteCurrentAt
      physicalNoether1918FiniteCurrentReadout := by
    norm_num [PhysicalNoetherFiniteCurrentAt,
      PhysicalNoetherFiniteDivergenceAt, PhysicalCommonBalanceAt,
      physicalNoether1918FiniteCurrentReadout,
      selected_conservation_model_realizes_nonvacuous_balance_route]
  exact ⟨⟨rfl, Or.inl ⟨rfl, Or.inl finite⟩⟩, finite⟩

theorem physical_noether_off_shell_divergence_relation_is_nonvacuous :
    PhysicalNoetherOffShellDivergenceAt
      physicalNoether1918OffShellDivergenceReadout := by
  norm_num [PhysicalNoetherOffShellDivergenceAt,
    PhysicalNoetherFiniteDivergenceAt, PhysicalCommonBalanceAt,
    physicalNoether1918OffShellDivergenceReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem physical_noether_gauge_identity_is_nonvacuous :
    PhysicalNoetherGaugeIdentityAt physicalNoether1918GaugeIdentityReadout := by
  norm_num [PhysicalNoetherGaugeIdentityAt, PhysicalCommonBalanceAt,
    physicalNoether1918GaugeIdentityReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem physical_noether_infinite_parameter_divergence_family_is_nonvacuous :
    PhysicalNoetherInfiniteParameterAt
      physicalNoether1918InfiniteParameterReadout := by
  norm_num [PhysicalNoetherInfiniteParameterAt, PhysicalCommonBalanceAt,
    physicalNoether1918InfiniteParameterReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem physical_noether_mixed_group_is_nonvacuous :
    PhysicalNoetherMixedGroupAt physicalNoether1918MixedGroupReadout := by
  norm_num [PhysicalNoetherMixedGroupAt, PhysicalCommonBalanceAt,
    physicalNoether1918MixedGroupReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem physical_noether_improper_hilbert_energy_is_nonvacuous :
    PhysicalNoetherImproperHilbertEnergyAt
      physicalNoether1918ImproperHilbertEnergyReadout := by
  norm_num [PhysicalNoetherImproperHilbertEnergyAt, PhysicalCommonBalanceAt,
    physicalNoether1918ImproperHilbertEnergyReadout,
    physicalNoether1918MixedGroupReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem physical_noether_one_dimensional_first_integral_is_nonvacuous :
    PhysicalNoetherOneDimensionalIntegralAt
      physicalNoether1918OneDimensionalFirstIntegralReadout := by
  norm_num [PhysicalNoetherOneDimensionalIntegralAt, PhysicalCommonBalanceAt,
    physicalNoether1918OneDimensionalFirstIntegralReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem physical_noether_boundary_leakage_is_nonvacuous :
    PhysicalNoetherBoundaryLeakageAt
      physicalNoether1918BoundaryLeakageReadout := by
  norm_num [PhysicalNoetherBoundaryLeakageAt,
    PhysicalNoetherFiniteDivergenceAt, PhysicalCommonBalanceAt,
    physicalNoether1918BoundaryLeakageReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem physical_einstein_absent_exchange_matter_conservation_is_nonvacuous :
    PhysicalSourceConservationAt .einstein1916GeneralRelativityBalance
        physicalEinstein1916AbsentExchangeMatterReadout ∧
      PhysicalEinsteinMatterNoExchangeAt
        physicalEinstein1916AbsentExchangeMatterReadout := by
  have matter : PhysicalEinsteinMatterNoExchangeAt
      physicalEinstein1916AbsentExchangeMatterReadout := by
    norm_num [PhysicalEinsteinMatterNoExchangeAt,
      PhysicalEinsteinSourcedMatterBalanceAt, PhysicalCommonBalanceAt,
      physicalEinstein1916AbsentExchangeMatterReadout,
      physicalNoether1918FiniteCurrentReadout,
      selected_conservation_model_realizes_nonvacuous_balance_route]
  exact ⟨⟨rfl, Or.inr ⟨rfl, Or.inl matter⟩⟩, matter⟩

theorem physical_einstein_matter_gravity_total_complex_is_nonvacuous :
    PhysicalEinsteinMatterGravityTotalComplexAt
      physicalEinstein1916MatterGravityTotalComplexReadout := by
  norm_num [PhysicalEinsteinMatterGravityTotalComplexAt,
    PhysicalEinsteinSourcedMatterBalanceAt, PhysicalCommonBalanceAt,
    physicalEinstein1916MatterGravityTotalComplexReadout,
    physicalEinstein1916AbsentExchangeMatterReadout,
    physicalNoether1918FiniteCurrentReadout,
    selected_conservation_model_realizes_nonvacuous_balance_route]

theorem
    finite_global_symmetry_requires_on_shell_equations_and_boundary_flux_control :
    PhysicalNoetherFiniteCurrentAt physicalNoether1918FiniteCurrentReadout ∧
      PhysicalNoetherOffShellDivergenceAt
          physicalNoether1918OffShellDivergenceReadout ∧
        physicalNoether1918OffShellDivergenceReadout.finiteEulerContraction = 4 ∧
          physicalNoether1918OffShellDivergenceReadout.finiteCurrentDivergence =
              4 ∧
            ¬PhysicalNoetherFiniteCurrentAt
                physicalNoether1918OffShellDivergenceReadout ∧
              ¬PhysicalNoetherFiniteCurrentAt
                  physicalNoetherMissingInvariantIntegralControl ∧
                ¬PhysicalNoetherFiniteCurrentAt
                    physicalNoetherMissingFirstVariationControl ∧
                  ¬PhysicalNoetherFiniteCurrentAt
                      physicalNoetherMissingEssentialGeneratorControl ∧
                    ¬PhysicalNoetherFiniteCurrentAt
                        physicalNoetherMissingBoundaryConditionControl ∧
                      ¬PhysicalNoetherOffShellDivergenceAt
                        physicalNoetherOffShellConservedChargeControl := by
  obtain ⟨_, finite⟩ := physical_noether_finite_variational_current_is_nonvacuous
  refine ⟨finite, physical_noether_off_shell_divergence_relation_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNoetherFiniteCurrentAt,
      PhysicalNoetherOffShellDivergenceAt, PhysicalNoetherFiniteDivergenceAt,
      physicalNoether1918OffShellDivergenceReadout,
      physicalNoetherMissingInvariantIntegralControl,
      physicalNoetherMissingFirstVariationControl,
      physicalNoetherMissingEssentialGeneratorControl,
      physicalNoetherMissingBoundaryConditionControl,
      physicalNoetherOffShellConservedChargeControl,
      physicalNoether1918FiniteCurrentReadout]

theorem
    arbitrary_function_gauge_symmetry_yields_off_shell_identities_not_global_charges :
    PhysicalNoetherGaugeIdentityAt physicalNoether1918GaugeIdentityReadout ∧
      physicalNoether1918GaugeIdentityReadout.eulerExpressionZero = 2 ∧
        physicalNoether1918GaugeIdentityReadout.eulerExpressionDerivative = -2 ∧
          physicalNoether1918GaugeIdentityReadout.gaugeIdentityResidual = 0 ∧
            physicalNoether1918GaugeIdentityReadout.regionChargeConserved =
                false ∧
              ¬PhysicalNoetherGaugeIdentityAt
                  physicalNoetherFiniteGeneratorAsGaugeIdentityControl ∧
                ¬PhysicalNoetherGaugeIdentityAt
                    physicalNoetherMissingIntegrationByPartsControl ∧
                  ¬PhysicalNoetherGaugeIdentityAt
                      physicalNoetherMissingFundamentalLemmaControl ∧
                    ¬PhysicalNoetherGaugeIdentityAt
                        physicalNoetherGaugeIdentityAsGlobalChargeControl ∧
                      ¬PhysicalNoetherGaugeIdentityAt
                          physicalNoetherWrongGaugeDerivativeOrderControl ∧
                        ¬PhysicalNoetherGaugeIdentityAt
                          physicalNoetherWrongGaugeIdentityResidualControl := by
  refine ⟨physical_noether_gauge_identity_is_nonvacuous, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNoetherGaugeIdentityAt,
      physicalNoetherFiniteGeneratorAsGaugeIdentityControl,
      physicalNoetherMissingIntegrationByPartsControl,
      physicalNoetherMissingFundamentalLemmaControl,
      physicalNoetherGaugeIdentityAsGlobalChargeControl,
      physicalNoetherWrongGaugeDerivativeOrderControl,
      physicalNoetherWrongGaugeIdentityResidualControl,
      physicalNoether1918GaugeIdentityReadout,
      physicalNoether1918FiniteCurrentReadout]

theorem infinite_parameter_limit_is_not_arbitrary_function_gauge_symmetry :
    PhysicalNoetherInfiniteParameterAt
        physicalNoether1918InfiniteParameterReadout ∧
      physicalNoether1918InfiniteParameterReadout.arbitraryFunctionCount = 0 ∧
        physicalNoether1918InfiniteParameterReadout.arbitraryFunctionGaugeIdentitiesObtained =
            false ∧
          ¬PhysicalNoetherInfiniteParameterAt
              physicalNoetherInfiniteParametersAsArbitraryFunctionsControl ∧
            ¬PhysicalNoetherInfiniteParameterAt
              physicalNoetherMissingInfiniteDivergenceFamilyControl := by
  refine ⟨physical_noether_infinite_parameter_divergence_family_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalNoetherInfiniteParameterAt,
      physicalNoetherInfiniteParametersAsArbitraryFunctionsControl,
      physicalNoetherMissingInfiniteDivergenceFamilyControl,
      physicalNoether1918InfiniteParameterReadout,
      physicalNoether1918FiniteCurrentReadout]

theorem
    mixed_relations_require_independence_and_improper_hilbert_currents_require_gauge_embedding :
    PhysicalNoetherMixedGroupAt physicalNoether1918MixedGroupReadout ∧
      PhysicalNoetherImproperHilbertEnergyAt
          physicalNoether1918ImproperHilbertEnergyReadout ∧
        physicalNoether1918MixedGroupReadout.finiteAndGaugeRelationsIndependent =
            true ∧
          physicalNoether1918ImproperHilbertEnergyReadout.currentImproper =
              true ∧
            ¬PhysicalNoetherMixedGroupAt
                physicalNoetherMissingMixedIndependenceControl ∧
              ¬PhysicalNoetherMixedGroupAt
                  physicalNoetherMixedGroupWithoutGaugeIdentityControl ∧
                ¬PhysicalNoetherImproperHilbertEnergyAt
                    physicalNoetherImproperEnergyClaimedProperControl ∧
                  ¬PhysicalNoetherImproperHilbertEnergyAt
                      physicalNoetherImproperEnergyMissingSuperpotentialControl ∧
                    ¬PhysicalNoetherImproperHilbertEnergyAt
                      physicalNoetherImproperEnergyMissingGaugeEmbeddingControl := by
  refine ⟨physical_noether_mixed_group_is_nonvacuous,
    physical_noether_improper_hilbert_energy_is_nonvacuous, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNoetherMixedGroupAt,
      PhysicalNoetherImproperHilbertEnergyAt,
      physicalNoetherMissingMixedIndependenceControl,
      physicalNoetherMixedGroupWithoutGaugeIdentityControl,
      physicalNoetherImproperEnergyClaimedProperControl,
      physicalNoetherImproperEnergyMissingSuperpotentialControl,
      physicalNoetherImproperEnergyMissingGaugeEmbeddingControl,
      physicalNoether1918ImproperHilbertEnergyReadout,
      physicalNoether1918MixedGroupReadout,
      physicalNoether1918FiniteCurrentReadout]

theorem one_dimensional_first_integrals_do_not_prove_multidimensional_conservation :
    PhysicalNoetherOneDimensionalIntegralAt
        physicalNoether1918OneDimensionalFirstIntegralReadout ∧
      physicalNoether1918OneDimensionalFirstIntegralReadout.firstIntegralZero =
          2 ∧
        physicalNoether1918OneDimensionalFirstIntegralReadout.firstIntegralOne =
            4 ∧
          ¬PhysicalNoetherOneDimensionalIntegralAt
              physicalNoetherFirstIntegralClaimedMultidimensionalControl ∧
            ¬PhysicalNoetherOneDimensionalIntegralAt
              physicalNoetherFirstIntegralsClaimedIndependentControl := by
  refine ⟨physical_noether_one_dimensional_first_integral_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalNoetherOneDimensionalIntegralAt,
      physicalNoetherFirstIntegralClaimedMultidimensionalControl,
      physicalNoetherFirstIntegralsClaimedIndependentControl,
      physicalNoether1918OneDimensionalFirstIntegralReadout,
      physicalNoether1918FiniteCurrentReadout]

theorem local_noether_current_conservation_does_not_eliminate_boundary_flux :
    PhysicalNoetherBoundaryLeakageAt
        physicalNoether1918BoundaryLeakageReadout ∧
      physicalNoether1918BoundaryLeakageReadout.finiteCurrentDivergence = 0 ∧
        physicalNoether1918BoundaryLeakageReadout.initialRegionCharge = 5 ∧
          physicalNoether1918BoundaryLeakageReadout.finalRegionCharge = 3 ∧
            physicalNoether1918BoundaryLeakageReadout.outwardBoundaryFlux = 2 ∧
              ¬PhysicalNoetherFiniteCurrentAt
                  physicalNoether1918BoundaryLeakageReadout ∧
                ¬PhysicalNoetherBoundaryLeakageAt
                    physicalNoetherBoundaryLeakageClaimedConservedControl ∧
                  ¬PhysicalNoetherBoundaryLeakageAt
                    physicalNoetherBoundaryLeakageWrongFluxBalanceControl := by
  refine ⟨physical_noether_boundary_leakage_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalNoetherFiniteCurrentAt,
      PhysicalNoetherBoundaryLeakageAt, PhysicalNoetherFiniteDivergenceAt,
      physicalNoetherBoundaryLeakageClaimedConservedControl,
      physicalNoetherBoundaryLeakageWrongFluxBalanceControl,
      physicalNoether1918BoundaryLeakageReadout,
      physicalNoether1918FiniteCurrentReadout]

theorem
    einstein_covariant_matter_balance_does_not_imply_ordinary_matter_conservation :
    PhysicalEinsteinMatterNoExchangeAt
        physicalEinstein1916AbsentExchangeMatterReadout ∧
      PhysicalEinsteinMatterGravityTotalComplexAt
          physicalEinstein1916MatterGravityTotalComplexReadout ∧
        physicalEinstein1916MatterGravityTotalComplexReadout.matterCovariantDivergence =
            0 ∧
          physicalEinstein1916MatterGravityTotalComplexReadout.matterOrdinaryDivergence =
              3 ∧
            physicalEinstein1916MatterGravityTotalComplexReadout.connectionExchangeTerm =
                -3 ∧
              ¬PhysicalEinsteinMatterNoExchangeAt
                  physicalEinsteinMissingSourcedFieldEquationControl ∧
                ¬PhysicalEinsteinMatterNoExchangeAt
                    physicalEinsteinWrongTraceAdjustedSourceControl ∧
                  ¬PhysicalEinsteinMatterNoExchangeAt
                      physicalEinsteinMissingMatterBalanceControl ∧
                    ¬PhysicalEinsteinMatterNoExchangeAt
                        physicalEinsteinMatterExchangeClaimedAbsentControl ∧
                      ¬PhysicalEinsteinMatterNoExchangeAt
                          physicalEinsteinMatterMissingBoundaryScopeControl ∧
                        ¬PhysicalEinsteinMatterGravityTotalComplexAt
                            physicalEinsteinCovariantBalanceClaimedOrdinaryConservationControl ∧
                          ¬PhysicalEinsteinMatterNoExchangeAt
                            physicalEinsteinMatterBalanceAsNoetherIdentityControl := by
  obtain ⟨_, matter⟩ :=
    physical_einstein_absent_exchange_matter_conservation_is_nonvacuous
  refine ⟨matter, physical_einstein_matter_gravity_total_complex_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalEinsteinMatterNoExchangeAt,
      PhysicalEinsteinMatterGravityTotalComplexAt,
      PhysicalEinsteinSourcedMatterBalanceAt,
      physicalEinsteinMissingSourcedFieldEquationControl,
      physicalEinsteinWrongTraceAdjustedSourceControl,
      physicalEinsteinMissingMatterBalanceControl,
      physicalEinsteinMatterExchangeClaimedAbsentControl,
      physicalEinsteinMatterMissingBoundaryScopeControl,
      physicalEinsteinCovariantBalanceClaimedOrdinaryConservationControl,
      physicalEinsteinMatterBalanceAsNoetherIdentityControl,
      physicalEinstein1916MatterGravityTotalComplexReadout,
      physicalEinstein1916AbsentExchangeMatterReadout,
      physicalNoether1918FiniteCurrentReadout]

theorem
    einstein_coordinate_total_complex_cancels_matter_gravity_exchange_without_tensorial_energy :
    PhysicalEinsteinMatterGravityTotalComplexAt
        physicalEinstein1916MatterGravityTotalComplexReadout ∧
      physicalEinstein1916MatterGravityTotalComplexReadout.matterOrdinaryDivergence =
          3 ∧
        physicalEinstein1916MatterGravityTotalComplexReadout.gravitationalPseudotensorDivergence =
            -3 ∧
          physicalEinstein1916MatterGravityTotalComplexReadout.totalComplexOrdinaryDivergence =
              0 ∧
            physicalEinstein1916MatterGravityTotalComplexReadout.selectedGravitationalEnergyComponent =
                -3 ∧
              physicalEinstein1916MatterGravityTotalComplexReadout.transformedGravitationalEnergyComponent =
                  1 ∧
                ¬PhysicalEinsteinMatterGravityTotalComplexAt
                    physicalEinsteinMissingUnimodularCoordinatesControl ∧
                  ¬PhysicalEinsteinMatterGravityTotalComplexAt
                      physicalEinsteinMissingGravitationalPseudotensorControl ∧
                    ¬PhysicalEinsteinMatterGravityTotalComplexAt
                        physicalEinsteinWrongGravityExchangeCancellationControl ∧
                      ¬PhysicalEinsteinMatterGravityTotalComplexAt
                          physicalEinsteinPseudotensorClaimedCovariantControl ∧
                        ¬PhysicalEinsteinMatterGravityTotalComplexAt
                            physicalEinsteinCoordinateDependenceDeniedControl ∧
                          ¬PhysicalEinsteinMatterGravityTotalComplexAt
                              physicalEinsteinClaimedLocalCovariantGravityEnergyControl ∧
                            ¬PhysicalEinsteinMatterGravityTotalComplexAt
                              physicalEinsteinGaugeIdentityAsPseudotensorControl := by
  refine ⟨physical_einstein_matter_gravity_total_complex_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalEinsteinMatterGravityTotalComplexAt,
      PhysicalEinsteinSourcedMatterBalanceAt,
      physicalEinsteinMissingUnimodularCoordinatesControl,
      physicalEinsteinMissingGravitationalPseudotensorControl,
      physicalEinsteinWrongGravityExchangeCancellationControl,
      physicalEinsteinPseudotensorClaimedCovariantControl,
      physicalEinsteinCoordinateDependenceDeniedControl,
      physicalEinsteinClaimedLocalCovariantGravityEnergyControl,
      physicalEinsteinGaugeIdentityAsPseudotensorControl,
      physicalEinstein1916MatterGravityTotalComplexReadout,
      physicalEinstein1916AbsentExchangeMatterReadout,
      physicalNoether1918FiniteCurrentReadout]

theorem conservation_source_overclaims_remain_epistemically_open :
    physicalConservationInterpretationPossibility.TentativeAt
        physicalConservationInterpretationEstablishment
          .arbitraryFunctionIdentityAutomaticallyGivesGlobalCharge
            .noether1918InvariantVariationalProblems ∧
      physicalConservationInterpretationPossibility.TentativeAt
          physicalConservationInterpretationEstablishment
            .infiniteParameterGroupAlwaysContainsArbitraryFunctions
              .noether1918InvariantVariationalProblems ∧
        physicalConservationInterpretationPossibility.TentativeAt
            physicalConservationInterpretationEstablishment
              .everyTranslationEnergyCurrentIsProper
                .noether1918InvariantVariationalProblems ∧
          physicalConservationInterpretationPossibility.TentativeAt
              physicalConservationInterpretationEstablishment
                .mixedFiniteAndGaugeRelationsAreAutomaticallyIndependent
                  .noether1918InvariantVariationalProblems ∧
            physicalConservationInterpretationPossibility.TentativeAt
                physicalConservationInterpretationEstablishment
                  .oneDimensionalFirstIntegralProvesMultidimensionalConservation
                    .noether1918InvariantVariationalProblems ∧
              physicalConservationInterpretationPossibility.TentativeAt
                  physicalConservationInterpretationEstablishment
                    .localCurrentConservationEliminatesBoundaryFlux
                      .noether1918InvariantVariationalProblems ∧
                physicalConservationInterpretationPossibility.TentativeAt
                    physicalConservationInterpretationEstablishment
                      .covariantMatterBalanceImpliesOrdinaryMatterConservation
                        .einstein1916GeneralRelativityBalance ∧
                  physicalConservationInterpretationPossibility.TentativeAt
                      physicalConservationInterpretationEstablishment
                        .gravitationalPseudotensorTransformsAsTensor
                          .einstein1916GeneralRelativityBalance ∧
                    physicalConservationInterpretationPossibility.TentativeAt
                        physicalConservationInterpretationEstablishment
                          .totalComplexDefinesGenerallyCovariantLocalGravityEnergy
                            .einstein1916GeneralRelativityBalance ∧
                      physicalConservationInterpretationPossibility.TentativeAt
                          physicalConservationInterpretationEstablishment
                            .noetherGaugeIdentityAutomaticallyDefinesEinsteinPseudotensor
                              .einstein1916GeneralRelativityBalance ∧
                        physicalConservationInterpretationPossibility.TentativeAt
                            physicalConservationInterpretationEstablishment
                              .einsteinMatterBalanceAutomaticallyProvesNoetherGaugeIdentity
                                .einstein1916GeneralRelativityBalance := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalConservationInterpretationPossibility,
    physicalConservationInterpretationEstablishment]

theorem
    conservation_routes_distinguish_finite_currents_gauge_identities_improper_energies_and_gravitational_exchange :
    PhysicalSourceConservationAt .noether1918InvariantVariationalProblems
        physicalNoether1918FiniteCurrentReadout ∧
      PhysicalNoetherOffShellDivergenceAt
          physicalNoether1918OffShellDivergenceReadout ∧
        PhysicalNoetherGaugeIdentityAt
            physicalNoether1918GaugeIdentityReadout ∧
          PhysicalNoetherInfiniteParameterAt
              physicalNoether1918InfiniteParameterReadout ∧
            PhysicalNoetherMixedGroupAt
                physicalNoether1918MixedGroupReadout ∧
              PhysicalNoetherImproperHilbertEnergyAt
                  physicalNoether1918ImproperHilbertEnergyReadout ∧
                PhysicalNoetherOneDimensionalIntegralAt
                    physicalNoether1918OneDimensionalFirstIntegralReadout ∧
                  PhysicalNoetherBoundaryLeakageAt
                      physicalNoether1918BoundaryLeakageReadout ∧
                    PhysicalSourceConservationAt
                        .einstein1916GeneralRelativityBalance
                          physicalEinstein1916AbsentExchangeMatterReadout ∧
                      PhysicalEinsteinMatterGravityTotalComplexAt
                          physicalEinstein1916MatterGravityTotalComplexReadout ∧
                        physicalEinstein1916MatterGravityTotalComplexReadout.matterOrdinaryDivergence =
                            3 ∧
                          physicalEinstein1916MatterGravityTotalComplexReadout.gravitationalPseudotensorDivergence =
                              -3 ∧
                            physicalEinstein1916MatterGravityTotalComplexReadout.gravitationalEnergyTransformsAsTensor =
                              false := by
  obtain ⟨noether, _⟩ :=
    physical_noether_finite_variational_current_is_nonvacuous
  obtain ⟨einstein, _⟩ :=
    physical_einstein_absent_exchange_matter_conservation_is_nonvacuous
  exact ⟨noether, physical_noether_off_shell_divergence_relation_is_nonvacuous,
    physical_noether_gauge_identity_is_nonvacuous,
    physical_noether_infinite_parameter_divergence_family_is_nonvacuous,
    physical_noether_mixed_group_is_nonvacuous,
    physical_noether_improper_hilbert_energy_is_nonvacuous,
    physical_noether_one_dimensional_first_integral_is_nonvacuous,
    physical_noether_boundary_leakage_is_nonvacuous, einstein,
    physical_einstein_matter_gravity_total_complex_is_nonvacuous,
    rfl, rfl, rfl⟩

end Countermodels

end ConservationContext

end PhysicsLogic.Framework
