import PhysicsLogic.Philosophy.MathematicsAndNature

/-!
Archived quantity-representation extensions removed from the active package
after a semantic-client audit found no primary paper, framework, or
non-aggregate foundation user for either converse coverage or functional
value representation. The active module retains the independently exercised
faithfulness direction: Rabi 1939 and Penzias-Wilson 1965 realize it, while
Bohm 1952 realizes its failure for a contextual momentum observable.

These definitions remain possible extensions, but they should return to the
active philosophy layer only after independent papers determine their exact
physical scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.QuantityRepresentationExtensions

open PhysicsLogic.Philosophy.MathematicsAndNature

universe uSystem uPhysicalState uMathematicalState uPhysicalQuantity
  uMathematicalQuantity uPhysicalValue uMathematicalValue uRegime

variable
  {System : Type uSystem}
  {PhysicalState : Type uPhysicalState}
  {MathematicalState : Type uMathematicalState}
  {PhysicalQuantity : Type uPhysicalQuantity}
  {MathematicalQuantity : Type uMathematicalQuantity}
  {PhysicalValue : Type uPhysicalValue}
  {MathematicalValue : Type uMathematicalValue}
  {Regime : Type uRegime}

/--
Converse coverage prototype: every physical value on a represented state has
some assigned mathematical value representing it.
-/
def CompletelyRepresentsAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) : Prop :=
  context.mathematicalQuantityAdmissibleAt mathematicalQuantity regime ∧
    context.representsQuantityAt
        mathematicalQuantity physicalQuantity system regime ∧
      ∀ mathematicalState physicalState physicalValue,
        context.mathematicalStateAdmissibleAt mathematicalState regime →
          context.representsStateAt
              mathematicalState physicalState system regime →
            context.physicallyHasValueAt
                physicalQuantity physicalState system physicalValue regime →
              ∃ mathematicalValue,
                context.assignsValueAt
                    mathematicalQuantity mathematicalState mathematicalValue
                      regime ∧
                  context.representsValueAt
                    mathematicalValue physicalValue mathematicalQuantity
                      physicalQuantity regime

/-- One mathematical value represents at most one selected physical value. -/
def ValueRepresentationFunctionalAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (regime : Regime) : Prop :=
  ∀ mathematicalValue left right mathematicalQuantity physicalQuantity,
    context.representsValueAt
        mathematicalValue left mathematicalQuantity physicalQuantity regime →
      context.representsValueAt
          mathematicalValue right mathematicalQuantity physicalQuantity
            regime →
        left = right

theorem physical_value_gets_mathematical_assignment_only_through_completeness
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime)
    (stateAdmissible :
      context.mathematicalStateAdmissibleAt mathematicalState regime)
    (stateRepresentation :
      context.representsStateAt
        mathematicalState physicalState system regime)
    (physical :
      context.physicallyHasValueAt
        physicalQuantity physicalState system physicalValue regime)
    (complete :
      CompletelyRepresentsAt context
        mathematicalQuantity physicalQuantity system regime) :
    ∃ mathematicalValue,
      context.assignsValueAt
          mathematicalQuantity mathematicalState mathematicalValue regime ∧
        context.representsValueAt
          mathematicalValue physicalValue mathematicalQuantity
            physicalQuantity regime :=
  complete.2.2 mathematicalState physicalState physicalValue
    stateAdmissible stateRepresentation physical

theorem functional_value_representation_identifies_physical_value
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalValue : MathematicalValue)
    (left right : PhysicalValue)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (regime : Regime)
    (functional : ValueRepresentationFunctionalAt context regime)
    (leftRepresentation :
      context.representsValueAt
        mathematicalValue left mathematicalQuantity physicalQuantity regime)
    (rightRepresentation :
      context.representsValueAt
        mathematicalValue right mathematicalQuantity physicalQuantity
          regime) :
    left = right :=
  functional mathematicalValue left right mathematicalQuantity
    physicalQuantity leftRepresentation rightRepresentation

namespace Countermodels

def noMathematicalAssignments :
    QuantityRepresentationContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  physicallyHasValueAt := fun _ _ _ _ _ => True
  mathematicalStateAdmissibleAt := fun _ _ => True
  mathematicalQuantityAdmissibleAt := fun _ _ => True
  representsStateAt := fun _ _ _ _ => True
  representsQuantityAt := fun _ _ _ _ => True
  assignsValueAt := fun _ _ _ _ => False
  representsValueAt := fun _ _ _ _ _ => True

theorem faithfulness_does_not_imply_completeness :
    noMathematicalAssignments.FaithfullyRepresentsAt () () () () ∧
      ¬CompletelyRepresentsAt noMathematicalAssignments () () () () := by
  constructor
  · exact
      ⟨trivial, trivial,
        fun _ _ _ _ _ _ assignment _ => False.elim assignment⟩
  · intro complete
    obtain ⟨mathematicalValue, assignment, _representation⟩ :=
      complete.2.2 () () () trivial trivial trivial
    exact assignment

theorem completeness_does_not_imply_faithfulness :
    CompletelyRepresentsAt
        PhysicsLogic.Philosophy.MathematicsAndNature.Countermodels.assignedButPhysicallyWrong
          () () () () ∧
      ¬(PhysicsLogic.Philosophy.MathematicsAndNature.Countermodels.assignedButPhysicallyWrong).FaithfullyRepresentsAt
        () () () () := by
  constructor
  · refine ⟨trivial, trivial, ?_⟩
    intro mathematicalState physicalState physicalValue
      stateAdmissible stateRepresentation physical
    exact ⟨(), trivial, trivial⟩
  · exact
      PhysicsLogic.Philosophy.MathematicsAndNature.Countermodels.assignment_and_named_representation_do_not_establish_physical_value.2.2.2.2

theorem value_representation_need_not_be_functional :
    (PhysicsLogic.Philosophy.MathematicsAndNature.Countermodels.assignedButPhysicallyWrong).representsValueAt
        () .actual () () () ∧
      (PhysicsLogic.Philosophy.MathematicsAndNature.Countermodels.assignedButPhysicallyWrong).representsValueAt
          () .spurious () () () ∧
        ¬ValueRepresentationFunctionalAt
          PhysicsLogic.Philosophy.MathematicsAndNature.Countermodels.assignedButPhysicallyWrong
            () := by
  refine ⟨trivial, trivial, ?_⟩
  intro functional
  have equality := functional () .actual .spurious () () trivial trivial
  cases equality

end Countermodels

end PhysicsLogic.Deprecated.QuantityRepresentationExtensions
