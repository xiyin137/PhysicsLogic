/-!
# Representation Redundancy and Gauge Interpretation

This module separates a relation on mathematical representatives from a claim
about represented physical states.  Gauge-related representatives describe
one physical state only when an explicit interpretation principle says so.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.SymmetryAndGauge

universe u v w x

structure RepresentationContext
    (MathematicalState : Type u) (PhysicalState : Type v)
    (Quantity : Type w) (Value : Type x) where
  represents : MathematicalState → PhysicalState → Prop
  relatedByRedundancy : MathematicalState → MathematicalState → Prop
  valueAt : Quantity → MathematicalState → Value

def RepresentationContext.RedundancyIdentifiesPhysicalState
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value) :
    Prop :=
  ∀ first second physical,
    context.relatedByRedundancy first second →
      context.represents first physical →
        context.represents second physical

def RepresentationContext.InvariantQuantity
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) : Prop :=
  ∀ first second,
    context.relatedByRedundancy first second →
      context.valueAt quantity first = context.valueAt quantity second

def RepresentationContext.HasRepresentation
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value) :
    Prop :=
  ∃ mathematical physical, context.represents mathematical physical

def RepresentationContext.HasRepresentativeAt
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (physical : PhysicalState) : Prop :=
  ∃ mathematical, context.represents mathematical physical

/-- Global representative agreement; this law may hold vacuously. -/
def RepresentationContext.RepresentativeValueAgreement
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) : Prop :=
  ∀ first second physical,
    context.represents first physical →
      context.represents second physical →
        context.valueAt quantity first = context.valueAt quantity second

/--
A quantity has a representative-independent value for one selected physical
state. This scoped form avoids upgrading a paper-local sector claim to all
physical states represented by the same mathematical context.
-/
def RepresentationContext.RepresentativeValueAgreementAt
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) (physical : PhysicalState) : Prop :=
  ∀ first second,
    context.represents first physical →
      context.represents second physical →
        context.valueAt quantity first = context.valueAt quantity second

/--
A quantity has at least one physical realization and agrees across every pair
of representatives of the same physical state.
-/
def RepresentationContext.ValueIsPhysical
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) : Prop :=
  context.HasRepresentation ∧
    context.RepresentativeValueAgreement quantity

/--
A quantity has a representative-independent value for one actually
represented physical state.
-/
def RepresentationContext.ValueIsPhysicalAt
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) (physical : PhysicalState) : Prop :=
  context.HasRepresentativeAt physical ∧
    context.RepresentativeValueAgreementAt quantity physical

/--
Redundancy invariance suffices for representative independence only when all
representatives of one physical state are related by that redundancy.
-/
def RepresentationContext.RepresentativesShareRedundancyOrbit
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value) :
    Prop :=
  ∀ first second physical,
    context.represents first physical →
      context.represents second physical →
      context.relatedByRedundancy first second

/-- Orbit completeness restricted to one selected physical state. -/
def RepresentationContext.RepresentativesShareRedundancyOrbitAt
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (physical : PhysicalState) : Prop :=
  ∀ first second,
    context.represents first physical →
      context.represents second physical →
        context.relatedByRedundancy first second

/-- Representative independence means one attained value shared by all
representatives of this state, not that the value identifies the state. -/
theorem physical_value_at_iff_one_attained_value
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context : RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) (physical : PhysicalState) :
    context.ValueIsPhysicalAt quantity physical ↔
      ∃ value,
        (∃ representative, context.represents representative physical ∧
          context.valueAt quantity representative = value) ∧
        ∀ representative, context.represents representative physical →
          context.valueAt quantity representative = value := by
  constructor
  · rintro ⟨⟨representative, represented⟩, agreement⟩
    exact ⟨context.valueAt quantity representative, ⟨representative, represented, rfl⟩,
      fun other otherRepresented => agreement other representative otherRepresented represented⟩
  · rintro ⟨value, ⟨representative, represented, _⟩, agreement⟩
    exact ⟨⟨representative, represented⟩,
      fun first second firstRepresents secondRepresents =>
        (agreement first firstRepresents).trans (agreement second secondRepresents).symm⟩

theorem invariant_quantity_and_orbit_yield_representative_agreement_at
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) (physical : PhysicalState)
    (invariant : context.InvariantQuantity quantity)
    (oneOrbit : context.RepresentativesShareRedundancyOrbitAt physical) :
    context.RepresentativeValueAgreementAt quantity physical := by
  intro first second firstRepresents secondRepresents
  exact
    invariant first second
      (oneOrbit first second firstRepresents secondRepresents)

theorem invariant_quantity_is_representation_independent_at
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity) (physical : PhysicalState)
    (represented : context.HasRepresentativeAt physical)
    (invariant : context.InvariantQuantity quantity)
    (oneOrbit : context.RepresentativesShareRedundancyOrbitAt physical) :
    context.ValueIsPhysicalAt quantity physical :=
  ⟨represented,
    invariant_quantity_and_orbit_yield_representative_agreement_at
      context quantity physical invariant oneOrbit⟩

theorem invariant_quantity_and_orbit_yield_representative_agreement
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity)
    (invariant : context.InvariantQuantity quantity)
    (oneOrbit : context.RepresentativesShareRedundancyOrbit) :
    context.RepresentativeValueAgreement quantity := by
  intro first second physical firstRepresents secondRepresents
  exact
    invariant_quantity_and_orbit_yield_representative_agreement_at
      context quantity physical invariant
        (fun first second => oneOrbit first second physical)
          first second firstRepresents secondRepresents

theorem invariant_quantity_is_representation_independent
    {MathematicalState : Type u} {PhysicalState : Type v}
    {Quantity : Type w} {Value : Type x}
    (context :
      RepresentationContext MathematicalState PhysicalState Quantity Value)
    (quantity : Quantity)
    (represented : context.HasRepresentation)
    (invariant : context.InvariantQuantity quantity)
    (oneOrbit : context.RepresentativesShareRedundancyOrbit) :
    context.ValueIsPhysical quantity :=
  ⟨represented,
    invariant_quantity_and_orbit_yield_representative_agreement
      context quantity invariant oneOrbit⟩

namespace Countermodels

inductive MathematicalState where
  | first
  | second
  | control
deriving DecidableEq

inductive PhysicalState where
  | first
  | second
  | control
deriving DecidableEq

inductive GaugeQuantity where
  | invariantPhase
  | representativePhase
deriving DecidableEq

inductive GaugeValue where
  | zero
  | one
deriving DecidableEq

def redundancyWithoutPhysicalIdentification :
    RepresentationContext
      MathematicalState PhysicalState GaugeQuantity GaugeValue where
  represents
    | .first, .first => True
    | .second, .second => True
    | .control, .control => True
    | _, _ => False
  relatedByRedundancy := fun left right =>
    (left = .first /\ right = .second) \/
      (left = .second /\ right = .first) \/ left = right
  valueAt
    | .invariantPhase, _ => .zero
    | .representativePhase, .first => .zero
    | .representativePhase, .second => .one
    | .representativePhase, .control => .one

theorem gauge_representatives_distinguish_physical_states_quantities_and_values :
    redundancyWithoutPhysicalIdentification.represents .first .first /\
      redundancyWithoutPhysicalIdentification.represents .second .second /\
      redundancyWithoutPhysicalIdentification.represents .control .control /\
      Not (redundancyWithoutPhysicalIdentification.represents
        .first .second) /\
      redundancyWithoutPhysicalIdentification.relatedByRedundancy
        .first .second /\
      Not (redundancyWithoutPhysicalIdentification.relatedByRedundancy
        .first .control) /\
      redundancyWithoutPhysicalIdentification.valueAt
        .invariantPhase .first = .zero /\
      redundancyWithoutPhysicalIdentification.valueAt
        .invariantPhase .second = .zero /\
      redundancyWithoutPhysicalIdentification.valueAt
        .representativePhase .first = .zero /\
      redundancyWithoutPhysicalIdentification.valueAt
        .representativePhase .second = .one /\
      Not (redundancyWithoutPhysicalIdentification.InvariantQuantity
        .representativePhase) := by
  simp [RepresentationContext.InvariantQuantity,
    redundancyWithoutPhysicalIdentification]
  exact ⟨.first, .second, Or.inl ⟨rfl, rfl⟩,
    fun equality => GaugeValue.noConfusion equality⟩

theorem representatives_are_related :
    redundancyWithoutPhysicalIdentification.relatedByRedundancy
      .first .second :=
  gauge_representatives_distinguish_physical_states_quantities_and_values.2.2.2.2.1

theorem representatives_describe_distinct_physical_states :
    redundancyWithoutPhysicalIdentification.represents
        .first .first ∧
      redundancyWithoutPhysicalIdentification.represents
        .second .second ∧
      PhysicalState.first ≠ PhysicalState.second := by
  exact ⟨trivial, trivial, by intro equality; cases equality⟩

theorem mathematical_redundancy_does_not_force_physical_identity :
    ¬RepresentationContext.RedundancyIdentifiesPhysicalState
      redundancyWithoutPhysicalIdentification := by
  intro principle
  have secondRepresentsFirst :=
    principle .first .second .first representatives_are_related trivial
  exact secondRepresentsFirst

theorem represented_invariant_quantity_has_a_physical_value :
    redundancyWithoutPhysicalIdentification.ValueIsPhysical
      .invariantPhase := by
  apply
    invariant_quantity_is_representation_independent
      redundancyWithoutPhysicalIdentification .invariantPhase
  · exact ⟨.first, .first, trivial⟩
  · intro left right related
    cases left <;> cases right <;> rfl
  · intro left right physical leftRepresents rightRepresents
    cases left <;> cases right <;> cases physical <;>
      simp [redundancyWithoutPhysicalIdentification] at *

def emptyRepresentation :
    RepresentationContext
      MathematicalState PhysicalState GaugeQuantity GaugeValue where
  represents := fun mathematical physical =>
    mathematical = .control /\ physical = .control
  relatedByRedundancy := fun left right =>
    (left = .first /\ right = .second) \/ left = right
  valueAt
    | .invariantPhase, _ => .zero
    | .representativePhase, .first => .zero
    | .representativePhase, .second => .one
    | .representativePhase, .control => .one

theorem empty_selected_gauge_scope_retains_a_physical_control_value :
    emptyRepresentation.represents .control .control /\
      emptyRepresentation.ValueIsPhysicalAt .invariantPhase .control /\
      Not (emptyRepresentation.HasRepresentativeAt .first) /\
      emptyRepresentation.valueAt .representativePhase .control = .one := by
  simp [RepresentationContext.ValueIsPhysicalAt,
    RepresentationContext.HasRepresentativeAt,
    RepresentationContext.RepresentativeValueAgreementAt,
    emptyRepresentation]

theorem empty_representative_agreement_is_not_a_physical_value :
    emptyRepresentation.InvariantQuantity .invariantPhase /\
      emptyRepresentation.RepresentativesShareRedundancyOrbitAt .first /\
        emptyRepresentation.RepresentativeValueAgreementAt
            .invariantPhase .first /\
          Not (emptyRepresentation.ValueIsPhysicalAt
            .invariantPhase .first) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro left right _related
    cases left <;> cases right <;> rfl
  · intro _left _right firstRepresents
    exact PhysicalState.noConfusion firstRepresents.2
  · intro _left _right firstRepresents
    exact PhysicalState.noConfusion firstRepresents.2
  · intro physical
    obtain ⟨_mathematical, represents⟩ := physical.1
    exact PhysicalState.noConfusion represents.2

end Countermodels

end PhysicsLogic.Philosophy.SymmetryAndGauge
