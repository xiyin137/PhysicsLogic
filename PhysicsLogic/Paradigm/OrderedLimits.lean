import Mathlib.Data.Real.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Ordered Physical Limits

A candidate value for an iterated limit, a physically admissible ordered
procedure, and a checked realization of that procedure are different
propositions. Two formal candidate values do not establish that either order
is physically realized. An established result in one order neither supplies
the reversed result nor licenses an interchange of limits.

The neutral contract is shared by the large-component/critical-temperature
distinction in Stanley 1968, the thermodynamic-then-zero-field order in
Mermin-Wagner 1966, and the circle-radius-then-coupling order in Witten 1995.
The numerical realization interface binds both orders to one observable family
and nontrivial approach filters. Calculations, physical interpretation, and
source-specific qualifiers remain in their respective paper modules.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.OrderedLimits

universe uSystem uOperation uObservable uValue uRegime

/--
Proof-free semantics for a selected physical system, two distinct limiting
operations, an observable, a candidate result, and its separate source-level
certification.
-/
structure OrderedLimitContext
    (System : Type uSystem) (Operation : Type uOperation)
    (Observable : Type uObservable) (Value : Type uValue)
    (Regime : Type uRegime) where
  systemAdmissibleAt : System -> Regime -> Prop
  operationAvailableAt : Operation -> System -> Regime -> Prop
  orderedOperationsAdmissibleAt :
    Operation -> Operation -> System -> Regime -> Prop
  observableAvailableAt : Observable -> System -> Regime -> Prop
  candidateValueAt :
    Operation -> Operation -> Observable -> Value ->
      System -> Regime -> Prop
  outcomeEstablishedAt :
    Operation -> Operation -> Observable -> Value ->
      System -> Regime -> Prop

variable
  {System : Type uSystem} {Operation : Type uOperation}
  {Observable : Type uObservable} {Value : Type uValue}
  {Regime : Type uRegime}

namespace OrderedLimitContext

/-- A meaningful ordered comparison has two genuinely distinct operations. -/
def OrderedRouteSetupAt
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (regime : Regime) : Prop :=
  Not (first = second) /\
    context.systemAdmissibleAt system regime /\
      context.operationAvailableAt first system regime /\
        context.operationAvailableAt second system regime /\
          context.orderedOperationsAdmissibleAt
              first second system regime /\
            context.observableAvailableAt observable system regime

/--
The paper can state a candidate result in an admissible order without having
proved that its limiting calculation actually attains that result.
-/
def CandidateOrderedValueAt
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (value : Value) (regime : Regime) : Prop :=
  context.OrderedRouteSetupAt system first second observable regime /\
    context.candidateValueAt first second observable value system regime

/--
An established ordered value retains the whole selected physical setup, the
particular value, and an independently supplied source-level realization.
-/
def EstablishedOrderedValueAt
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (value : Value) (regime : Regime) : Prop :=
  context.CandidateOrderedValueAt
      system first second observable value regime /\
    context.outcomeEstablishedAt
      first second observable value system regime

/-- Both order-dependent candidate values can be discussed before proof. -/
def CandidateOrderComparisonAt
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (firstValue secondValue : Value)
    (regime : Regime) : Prop :=
  context.CandidateOrderedValueAt
      system first second observable firstValue regime /\
    context.CandidateOrderedValueAt
      system second first observable secondValue regime

/--
A universal interchange rule is intentionally allowed to be vacuous when no
pair of established results exists.
-/
def OrderCommutationPrincipleAt
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (regime : Regime) : Prop :=
  forall firstValue secondValue,
    context.EstablishedOrderedValueAt
        system first second observable firstValue regime ->
      context.EstablishedOrderedValueAt
          system second first observable secondValue regime ->
        firstValue = secondValue

/--
Substantive commutation requires actual established results in both orders,
equality of their selected physical values, and a universal interchange
principle. The latter prevents multivalued certified outcomes from making
commutation and noncommutation true at the same time.
-/
def NonvacuousOrderCommutationAt
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (regime : Regime) : Prop :=
  exists firstValue secondValue,
    context.EstablishedOrderedValueAt
        system first second observable firstValue regime /\
      context.EstablishedOrderedValueAt
          system second first observable secondValue regime /\
        firstValue = secondValue /\
          context.OrderCommutationPrincipleAt
            system first second observable regime

/--
Physical noncommutation also requires both orders to be established. Merely
writing unequal unproved candidate expressions is not enough.
-/
def NoncommutingEstablishedOrdersAt
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (regime : Regime) : Prop :=
  exists firstValue secondValue,
    context.EstablishedOrderedValueAt
        system first second observable firstValue regime /\
      context.EstablishedOrderedValueAt
          system second first observable secondValue regime /\
        Not (firstValue = secondValue)

theorem established_ordered_value_retains_candidate_and_certification
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (value : Value) (regime : Regime)
    (established :
      context.EstablishedOrderedValueAt
        system first second observable value regime) :
    context.CandidateOrderedValueAt
        system first second observable value regime /\
      context.outcomeEstablishedAt
        first second observable value system regime :=
  established

theorem established_ordered_value_has_distinct_limiting_operations
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (value : Value) (regime : Regime)
    (established :
      context.EstablishedOrderedValueAt
        system first second observable value regime) :
    Not (first = second) :=
  established.1.1.1

theorem both_established_orders_commute_through_explicit_principle
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (firstValue secondValue : Value)
    (regime : Regime)
    (forward :
      context.EstablishedOrderedValueAt
        system first second observable firstValue regime)
    (reverse :
      context.EstablishedOrderedValueAt
        system second first observable secondValue regime)
    (interchange :
      context.OrderCommutationPrincipleAt
        system first second observable regime) :
    context.NonvacuousOrderCommutationAt
      system first second observable regime :=
  ⟨firstValue, secondValue, forward, reverse,
    interchange firstValue secondValue forward reverse, interchange⟩

theorem nonvacuous_commutation_exhibits_both_established_orders
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (regime : Regime)
    (commutation :
      context.NonvacuousOrderCommutationAt
        system first second observable regime) :
    exists firstValue secondValue,
      context.EstablishedOrderedValueAt
          system first second observable firstValue regime /\
        context.EstablishedOrderedValueAt
          system second first observable secondValue regime := by
  obtain ⟨firstValue, secondValue, forward, reverse, _agreement, _rule⟩ :=
    commutation
  exact ⟨firstValue, secondValue, forward, reverse⟩

theorem established_noncommutation_refutes_interchange_principle
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (regime : Regime)
    (noncommutation :
      context.NoncommutingEstablishedOrdersAt
        system first second observable regime) :
    Not (context.OrderCommutationPrincipleAt
      system first second observable regime) := by
  obtain ⟨firstValue, secondValue, forward, reverse, distinct⟩ :=
    noncommutation
  intro interchange
  exact distinct (interchange firstValue secondValue forward reverse)

theorem nonvacuous_commutation_excludes_established_noncommutation
    (context : OrderedLimitContext System Operation Observable Value Regime)
    (system : System) (first second : Operation)
    (observable : Observable) (regime : Regime)
    (commutation :
      context.NonvacuousOrderCommutationAt
        system first second observable regime) :
    Not (context.NoncommutingEstablishedOrdersAt
      system first second observable regime) := by
  obtain ⟨_firstValue, _secondValue, _forward, _reverse, _equal, rule⟩ :=
    commutation
  intro noncommutation
  exact
    context.established_noncommutation_refutes_interchange_principle
      system first second observable regime noncommutation rule

end OrderedLimitContext

/-! ## Actual observable-family realizations -/

open Filter Topology

universe uFirst uSecond uResult

/-- One observable family and its two approach filters, without stored limit results. -/
structure ObservableLimitFamily
    (First : Type uFirst) (Second : Type uSecond) (Result : Type uResult) where
  valueAt : First -> Second -> Result
  firstApproach : Filter First
  secondApproach : Filter Second

namespace ObservableLimitFamily

variable {First : Type uFirst} {Second : Type uSecond} {Result : Type uResult}

def swap (family : ObservableLimitFamily First Second Result) :
    ObservableLimitFamily Second First Result where
  valueAt := fun second first => family.valueAt first second
  firstApproach := family.secondApproach
  secondApproach := family.firstApproach

def NontrivialApproaches (family : ObservableLimitFamily First Second Result) : Prop :=
  family.firstApproach.NeBot /\ family.secondApproach.NeBot

/-- Inner limits need only hold eventually along the outer physical approach. -/
def RealizesFirstThenSecondAt [TopologicalSpace Result]
    (family : ObservableLimitFamily First Second Result)
    (intermediate : Second -> Result) (value : Result) : Prop :=
  family.NontrivialApproaches /\
    (∀ᶠ second in family.secondApproach,
      Tendsto (fun first => family.valueAt first second)
        family.firstApproach (nhds (intermediate second))) /\
      Tendsto intermediate family.secondApproach (nhds value)

def HasFirstThenSecondLimitAt [TopologicalSpace Result]
    (family : ObservableLimitFamily First Second Result) (value : Result) : Prop :=
  exists intermediate, family.RealizesFirstThenSecondAt intermediate value

def CommutingLimitsAt [TopologicalSpace Result]
    (family : ObservableLimitFamily First Second Result) : Prop :=
  exists value, family.HasFirstThenSecondLimitAt value /\
    family.swap.HasFirstThenSecondLimitAt value

def NoncommutingLimitsAt [TopologicalSpace Result]
    (family : ObservableLimitFamily First Second Result) : Prop :=
  exists firstValue secondValue,
    family.HasFirstThenSecondLimitAt firstValue /\
      family.swap.HasFirstThenSecondLimitAt secondValue /\ firstValue ≠ secondValue

theorem a_realized_order_requires_both_nontrivial_approaches [TopologicalSpace Result]
    (family : ObservableLimitFamily First Second Result) (value : Result)
    (realized : family.HasFirstThenSecondLimitAt value) :
    family.NontrivialApproaches :=
  realized.choose_spec.1

theorem two_realizations_of_one_order_have_the_same_value
    [TopologicalSpace Result] [T2Space Result]
    (family : ObservableLimitFamily First Second Result) (firstValue secondValue : Result)
    (first : family.HasFirstThenSecondLimitAt firstValue)
    (second : family.HasFirstThenSecondLimitAt secondValue) :
    firstValue = secondValue := by
  obtain ⟨firstIntermediate, nontrivial, firstInner, firstOuter⟩ := first
  obtain ⟨secondIntermediate, _nontrivial, secondInner, secondOuter⟩ := second
  letI := nontrivial.1
  letI := nontrivial.2
  have same : firstIntermediate =ᶠ[family.secondApproach] secondIntermediate := by
    filter_upwards [firstInner, secondInner] with parameter firstLimit secondLimit
    exact tendsto_nhds_unique firstLimit secondLimit
  exact tendsto_nhds_unique (firstOuter.congr' same) secondOuter

theorem actual_commutation_excludes_noncommutation
    [TopologicalSpace Result] [T2Space Result]
    (family : ObservableLimitFamily First Second Result)
    (commuting : family.CommutingLimitsAt) : Not family.NoncommutingLimitsAt := by
  obtain ⟨value, forward, reverse⟩ := commuting
  rintro ⟨firstValue, secondValue, first, second, different⟩
  exact different ((family.two_realizations_of_one_order_have_the_same_value firstValue value first forward).trans
    (family.swap.two_realizations_of_one_order_have_the_same_value secondValue value second reverse).symm)

theorem actual_noncommutation_excludes_commutation
    [TopologicalSpace Result] [T2Space Result]
    (family : ObservableLimitFamily First Second Result)
    (noncommuting : family.NoncommutingLimitsAt) : Not family.CommutingLimitsAt :=
  fun commuting => family.actual_commutation_excludes_noncommutation commuting noncommuting

theorem eventual_reexpression_preserves_the_same_iterated_value [TopologicalSpace Result]
    (family : ObservableLimitFamily First Second Result)
    (other : First -> Second -> Result) (value : Result)
    (agreement : ∀ᶠ second in family.secondApproach,
      (fun first => family.valueAt first second) =ᶠ[family.firstApproach]
        (fun first => other first second))
    (realized : family.HasFirstThenSecondLimitAt value) :
    ({ family with valueAt := other }).HasFirstThenSecondLimitAt value := by
  obtain ⟨intermediate, nontrivial, inner, outer⟩ := realized
  refine ⟨intermediate, nontrivial, ?_, outer⟩
  filter_upwards [agreement, inner] with parameter same limit
  exact limit.congr' same

end ObservableLimitFamily

/-! ## Explicit finite-size and positive-field readbacks

These equivalences introduce no new physical predicates. In the volume-first
order the size cutoff may depend on the fixed field; in the field-first order
the field cutoff may depend on the fixed size. Neither statement is uniform
convergence in both parameters, and neither includes the point of zero field.
-/

private theorem positive_field_eventually_iff (property : Real -> Prop) :
    (∀ᶠ field in nhdsWithin (0 : Real) (Set.Ioi 0), property field) ↔
      ∃ delta > 0, ∀ field, 0 < field -> field < delta -> property field := by
  simpa only [Set.mem_Ioi, Set.subset_def, Set.mem_Ioo, Set.mem_setOf_eq,
    and_imp] using
    (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : Real))
      (s := {field | property field}))

theorem volume_then_field_limit_iff_explicit_cutoffs
    (response : Nat -> Real -> Real) (value : Real) :
    (ObservableLimitFamily.mk response atTop
      (nhdsWithin (0 : Real) (Set.Ioi 0))).HasFirstThenSecondLimitAt value ↔
      ∃ intermediate : Real -> Real,
        (∃ delta > 0, ∀ field, 0 < field -> field < delta ->
          ∀ epsilon > 0, ∃ cutoff : Nat, ∀ size, cutoff ≤ size ->
            |response size field - intermediate field| < epsilon) ∧
        (∀ epsilon > 0, ∃ delta > 0, ∀ field,
          0 < field -> field < delta -> |intermediate field - value| < epsilon) := by
  simp only [ObservableLimitFamily.HasFirstThenSecondLimitAt,
    ObservableLimitFamily.RealizesFirstThenSecondAt,
    ObservableLimitFamily.NontrivialApproaches]
  have nontrivial : (atTop : Filter Nat).NeBot ∧
      (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot := ⟨inferInstance, inferInstance⟩
  simp only [nontrivial, true_and]
  simp_rw [Metric.tendsto_atTop, Metric.tendsto_nhds, Real.dist_eq,
    positive_field_eventually_iff]

theorem field_then_volume_limit_iff_explicit_cutoffs
    (response : Nat -> Real -> Real) (value : Real) :
    (ObservableLimitFamily.mk response atTop
      (nhdsWithin (0 : Real) (Set.Ioi 0))).swap.HasFirstThenSecondLimitAt value ↔
      ∃ intermediate : Nat -> Real,
        (∃ cutoff : Nat, ∀ size, cutoff ≤ size ->
          ∀ epsilon > 0, ∃ delta > 0, ∀ field,
            0 < field -> field < delta -> |response size field - intermediate size| < epsilon) ∧
        (∀ epsilon > 0, ∃ cutoff : Nat, ∀ size,
          cutoff ≤ size -> |intermediate size - value| < epsilon) := by
  simp only [ObservableLimitFamily.HasFirstThenSecondLimitAt,
    ObservableLimitFamily.RealizesFirstThenSecondAt,
    ObservableLimitFamily.NontrivialApproaches, ObservableLimitFamily.swap]
  have nontrivial : (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot ∧
      (atTop : Filter Nat).NeBot := ⟨inferInstance, inferInstance⟩
  simp only [nontrivial, true_and]
  simp_rw [Metric.tendsto_atTop, Metric.tendsto_nhds, Real.dist_eq,
    positive_field_eventually_iff, eventually_atTop]

/-! The following controls test certificate roles, not numerical limit realizations. -/
namespace Countermodels

inductive TestSystem where
  | magnetic
  | control
deriving DecidableEq

inductive TestOperation where
  | infiniteVolume
  | zeroField
  | largeDimension
  | criticalTemperature
deriving DecidableEq

inductive TestObservable where
  | magnetization
  | criticalIndex
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

private def admissiblePhysicalSystem :
    TestSystem -> TestRegime -> Prop
  | .magnetic, .selected => True
  | .control, .control => True
  | _, _ => False

private def availablePhysicalOperation :
    TestOperation -> TestSystem -> TestRegime -> Prop
  | .infiniteVolume, .magnetic, .selected => True
  | .zeroField, .magnetic, .selected => True
  | .largeDimension, .control, .control => True
  | .criticalTemperature, .control, .control => True
  | _, _, _ => False

private def admissiblePhysicalOrder :
    TestOperation -> TestOperation -> TestSystem -> TestRegime -> Prop
  | .infiniteVolume, .zeroField, .magnetic, .selected => True
  | .zeroField, .infiniteVolume, .magnetic, .selected => True
  | .largeDimension, .criticalTemperature, .control, .control => True
  | .criticalTemperature, .largeDimension, .control, .control => True
  | _, _, _, _ => False

private def observableAvailable :
    TestObservable -> TestSystem -> TestRegime -> Prop
  | .magnetization, .magnetic, .selected => True
  | .criticalIndex, .control, .control => True
  | _, _, _ => False

private def orderSensitiveCandidate :
    TestOperation -> TestOperation -> TestObservable -> Real ->
      TestSystem -> TestRegime -> Prop
  | .infiniteVolume, .zeroField, .magnetization, value,
      .magnetic, .selected => value = 1
  | .zeroField, .infiniteVolume, .magnetization, value,
      .magnetic, .selected => value = 0
  | .largeDimension, .criticalTemperature, .criticalIndex, value,
      .control, .control => value = 2
  | .criticalTemperature, .largeDimension, .criticalIndex, value,
      .control, .control => value = 2
  | _, _, _, _, _, _ => False

/--
Both source orders have meaningful candidate values, but only the
thermodynamic-then-field route is actually certified in the selected system.
The separate control realizes both orders with the same physical result.
-/
def forwardOrderOnly :
    OrderedLimitContext
      TestSystem TestOperation TestObservable Real TestRegime where
  systemAdmissibleAt := admissiblePhysicalSystem
  operationAvailableAt := availablePhysicalOperation
  orderedOperationsAdmissibleAt := admissiblePhysicalOrder
  observableAvailableAt := observableAvailable
  candidateValueAt := orderSensitiveCandidate
  outcomeEstablishedAt
    | .infiniteVolume, .zeroField, .magnetization, value,
        .magnetic, .selected => value = 1
    | .largeDimension, .criticalTemperature, .criticalIndex, value,
        .control, .control => value = 2
    | .criticalTemperature, .largeDimension, .criticalIndex, value,
        .control, .control => value = 2
    | _, _, _, _, _, _ => False

theorem ordered_limit_roles_distinguish_systems_operations_and_observables :
    forwardOrderOnly.systemAdmissibleAt .magnetic .selected /\
      Not (forwardOrderOnly.systemAdmissibleAt .control .selected) /\
        forwardOrderOnly.operationAvailableAt
            .infiniteVolume .magnetic .selected /\
          forwardOrderOnly.operationAvailableAt
              .zeroField .magnetic .selected /\
            Not (forwardOrderOnly.operationAvailableAt
                .largeDimension .magnetic .selected) /\
              forwardOrderOnly.observableAvailableAt
                  .magnetization .magnetic .selected /\
                Not (forwardOrderOnly.observableAvailableAt
                  .criticalIndex .magnetic .selected) := by
  simp [forwardOrderOnly, admissiblePhysicalSystem,
    availablePhysicalOperation, observableAvailable]

theorem source_selected_order_is_established :
    forwardOrderOnly.EstablishedOrderedValueAt
      .magnetic .infiniteVolume .zeroField .magnetization 1 .selected := by
  simp [OrderedLimitContext.EstablishedOrderedValueAt,
    OrderedLimitContext.CandidateOrderedValueAt,
    OrderedLimitContext.OrderedRouteSetupAt, forwardOrderOnly,
    admissiblePhysicalSystem, availablePhysicalOperation,
    admissiblePhysicalOrder, observableAvailable, orderSensitiveCandidate]

theorem reversed_order_is_a_candidate_but_not_an_established_result :
    forwardOrderOnly.CandidateOrderedValueAt
        .magnetic .zeroField .infiniteVolume .magnetization 0 .selected /\
      Not (forwardOrderOnly.EstablishedOrderedValueAt
        .magnetic .zeroField .infiniteVolume .magnetization 0 .selected) := by
  simp [OrderedLimitContext.EstablishedOrderedValueAt,
    OrderedLimitContext.CandidateOrderedValueAt,
    OrderedLimitContext.OrderedRouteSetupAt, forwardOrderOnly,
    admissiblePhysicalSystem, availablePhysicalOperation,
    admissiblePhysicalOrder, observableAvailable, orderSensitiveCandidate]

theorem established_order_does_not_supply_reversed_order :
    forwardOrderOnly.EstablishedOrderedValueAt
        .magnetic .infiniteVolume .zeroField .magnetization 1 .selected /\
      Not (exists value,
        forwardOrderOnly.EstablishedOrderedValueAt
          .magnetic .zeroField .infiniteVolume
            .magnetization value .selected) := by
  refine ⟨source_selected_order_is_established, ?_⟩
  rintro ⟨value, established⟩
  exact established.2

theorem unequal_candidates_do_not_establish_physical_noncommutation :
    forwardOrderOnly.CandidateOrderComparisonAt
        .magnetic .infiniteVolume .zeroField
          .magnetization 1 0 .selected /\
      Not ((1 : Real) = 0) /\
        Not (forwardOrderOnly.NoncommutingEstablishedOrdersAt
          .magnetic .infiniteVolume .zeroField
            .magnetization .selected) := by
  refine ⟨⟨source_selected_order_is_established.1,
    reversed_order_is_a_candidate_but_not_an_established_result.1⟩,
    by norm_num, ?_⟩
  rintro ⟨_first, _second, _forward, reverse, _different⟩
  exact reverse.2

theorem universal_interchange_rule_can_be_vacuous_without_reverse_route :
    forwardOrderOnly.OrderCommutationPrincipleAt
        .magnetic .infiniteVolume .zeroField .magnetization .selected /\
      Not (forwardOrderOnly.NonvacuousOrderCommutationAt
        .magnetic .infiniteVolume .zeroField .magnetization .selected) := by
  constructor
  · intro _first _second _forward reverse
    exact False.elim reverse.2
  · rintro ⟨_first, _second, _forward, reverse, _agreement, _rule⟩
    exact reverse.2

theorem independent_control_has_two_established_agreeing_orders :
    forwardOrderOnly.NonvacuousOrderCommutationAt
      .control .largeDimension .criticalTemperature
        .criticalIndex .control := by
  refine ⟨2, 2, ?_, ?_, rfl, ?_⟩
  · simp [OrderedLimitContext.EstablishedOrderedValueAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt, forwardOrderOnly,
      admissiblePhysicalSystem, availablePhysicalOperation,
      admissiblePhysicalOrder, observableAvailable, orderSensitiveCandidate]
  · simp [OrderedLimitContext.EstablishedOrderedValueAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt, forwardOrderOnly,
      admissiblePhysicalSystem, availablePhysicalOperation,
      admissiblePhysicalOrder, observableAvailable, orderSensitiveCandidate]
  · intro firstValue secondValue first second
    have firstValueTwo := first.2
    have secondValueTwo := second.2
    simp [forwardOrderOnly] at firstValueTwo secondValueTwo
    exact firstValueTwo.trans secondValueTwo.symm

/-- Both physically admissible orders are certified but yield different values. -/
def physicallyNoncommutingOrders :
    OrderedLimitContext
      TestSystem TestOperation TestObservable Real TestRegime where
  systemAdmissibleAt := admissiblePhysicalSystem
  operationAvailableAt := availablePhysicalOperation
  orderedOperationsAdmissibleAt := admissiblePhysicalOrder
  observableAvailableAt := observableAvailable
  candidateValueAt := orderSensitiveCandidate
  outcomeEstablishedAt := orderSensitiveCandidate

theorem independently_established_limit_orders_can_disagree :
    physicallyNoncommutingOrders.NoncommutingEstablishedOrdersAt
      .magnetic .infiniteVolume .zeroField
        .magnetization .selected := by
  refine ⟨1, 0, ?_, ?_, by norm_num⟩ <;>
    simp [OrderedLimitContext.EstablishedOrderedValueAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt, physicallyNoncommutingOrders,
      admissiblePhysicalSystem, availablePhysicalOperation,
      admissiblePhysicalOrder, observableAvailable, orderSensitiveCandidate]

theorem established_noncommuting_orders_reject_unjustified_interchange :
    physicallyNoncommutingOrders.NoncommutingEstablishedOrdersAt
        .magnetic .infiniteVolume .zeroField
          .magnetization .selected /\
      Not (physicallyNoncommutingOrders.OrderCommutationPrincipleAt
        .magnetic .infiniteVolume .zeroField
          .magnetization .selected) :=
  ⟨independently_established_limit_orders_can_disagree,
    OrderedLimitContext.established_noncommutation_refutes_interchange_principle
      physicallyNoncommutingOrders .magnetic .infiniteVolume .zeroField
        .magnetization .selected
        independently_established_limit_orders_can_disagree⟩

theorem repeated_operation_cannot_form_a_two_limit_comparison :
    Not (physicallyNoncommutingOrders.OrderedRouteSetupAt
      .magnetic .infiniteVolume .infiniteVolume
        .magnetization .selected) := by
  intro setup
  exact setup.1 rfl

/--
This source-independent control allows two different certified values for
each physical order. Equal witnesses alone must not count as commutation.
-/
def ambiguouslyCertifiedOrders :
    OrderedLimitContext
      TestSystem TestOperation TestObservable Real TestRegime where
  systemAdmissibleAt := admissiblePhysicalSystem
  operationAvailableAt := availablePhysicalOperation
  orderedOperationsAdmissibleAt := admissiblePhysicalOrder
  observableAvailableAt := observableAvailable
  candidateValueAt
    | .infiniteVolume, .zeroField, .magnetization, value,
        .magnetic, .selected => value = 0 ∨ value = 1
    | .zeroField, .infiniteVolume, .magnetization, value,
        .magnetic, .selected => value = 0 ∨ value = 1
    | .largeDimension, .criticalTemperature, .criticalIndex, value,
        .control, .control => value = 2
    | .criticalTemperature, .largeDimension, .criticalIndex, value,
        .control, .control => value = 2
    | _, _, _, _, _, _ => False
  outcomeEstablishedAt
    | .infiniteVolume, .zeroField, .magnetization, value,
        .magnetic, .selected => value = 0 ∨ value = 1
    | .zeroField, .infiniteVolume, .magnetization, value,
        .magnetic, .selected => value = 0 ∨ value = 1
    | .largeDimension, .criticalTemperature, .criticalIndex, value,
        .control, .control => value = 2
    | .criticalTemperature, .largeDimension, .criticalIndex, value,
        .control, .control => value = 2
    | _, _, _, _, _, _ => False

theorem equal_multivalued_witnesses_do_not_establish_order_commutation :
    ambiguouslyCertifiedOrders.EstablishedOrderedValueAt
        .magnetic .infiniteVolume .zeroField
          .magnetization 0 .selected ∧
      ambiguouslyCertifiedOrders.EstablishedOrderedValueAt
          .magnetic .zeroField .infiniteVolume
            .magnetization 0 .selected ∧
        ambiguouslyCertifiedOrders.NoncommutingEstablishedOrdersAt
            .magnetic .infiniteVolume .zeroField
              .magnetization .selected ∧
          Not (ambiguouslyCertifiedOrders.NonvacuousOrderCommutationAt
            .magnetic .infiniteVolume .zeroField
              .magnetization .selected) := by
  have forwardZero :
      ambiguouslyCertifiedOrders.EstablishedOrderedValueAt
        .magnetic .infiniteVolume .zeroField
          .magnetization 0 .selected := by
    simp [OrderedLimitContext.EstablishedOrderedValueAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt, ambiguouslyCertifiedOrders,
      admissiblePhysicalSystem, availablePhysicalOperation,
      admissiblePhysicalOrder, observableAvailable]
  have reverseZero :
      ambiguouslyCertifiedOrders.EstablishedOrderedValueAt
        .magnetic .zeroField .infiniteVolume
          .magnetization 0 .selected := by
    simp [OrderedLimitContext.EstablishedOrderedValueAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt, ambiguouslyCertifiedOrders,
      admissiblePhysicalSystem, availablePhysicalOperation,
      admissiblePhysicalOrder, observableAvailable]
  have forwardOne :
      ambiguouslyCertifiedOrders.EstablishedOrderedValueAt
        .magnetic .infiniteVolume .zeroField
          .magnetization 1 .selected := by
    simp [OrderedLimitContext.EstablishedOrderedValueAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt, ambiguouslyCertifiedOrders,
      admissiblePhysicalSystem, availablePhysicalOperation,
      admissiblePhysicalOrder, observableAvailable]
  have noncommutation :
      ambiguouslyCertifiedOrders.NoncommutingEstablishedOrdersAt
        .magnetic .infiniteVolume .zeroField
          .magnetization .selected :=
    ⟨1, 0, forwardOne, reverseZero, by norm_num⟩
  exact
    ⟨forwardZero, reverseZero, noncommutation, fun commutation =>
      OrderedLimitContext.nonvacuous_commutation_excludes_established_noncommutation
        ambiguouslyCertifiedOrders .magnetic .infiniteVolume .zeroField
          .magnetization .selected commutation noncommutation⟩

end Countermodels

end PhysicsLogic.Paradigm.OrderedLimits
