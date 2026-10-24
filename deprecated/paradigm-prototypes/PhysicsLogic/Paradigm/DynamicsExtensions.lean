import PhysicsLogic.Paradigm.Dynamics

/-!
# Deprecated Dynamics Extensions

The active dynamics core retains forward existence, uniqueness, branching,
and selected-state predictive access because Bohm 1952, Landau 1946, Lorenz
1963, and GRW 1986 use them directly. Backward uniqueness and global
predictability had no paper client. The combined individual/ensemble registry
had only one client, GRW, whose stronger paper-local theorem already states
the two differently typed conclusions directly. These extensions are
preserved until independent primary papers require common semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.Dynamics

universe u v w

def Dynamics.BackwardDeterministic
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) : Prop :=
  forall time final first second,
    dynamics.evolves time first final ->
      dynamics.evolves time second final ->
        first = second

def PredictiveAccess.GloballyPredictable
    {State : Type u} {Time : Type v}
    (situation : PredictiveAccess State Time) : Prop :=
  forall time state, situation.successorPredictable time state

/--
Individual histories and ensemble states occupy different dynamical levels.
Their transition relations therefore have distinct state types and can carry
different determinism properties without contradiction.
-/
structure IndividualEnsembleDynamics
    (IndividualState : Type u) (EnsembleState : Type v)
    (Time : Type w) where
  individual : Dynamics IndividualState Time
  ensemble : Dynamics EnsembleState Time

def IndividualEnsembleDynamics.IndividualBranchingWithDeterministicEnsembleAt
    {IndividualState : Type u} {EnsembleState : Type v} {Time : Type w}
    (levels :
      IndividualEnsembleDynamics IndividualState EnsembleState Time)
    (time : Time) (initial : IndividualState) : Prop :=
  levels.individual.ForwardBranchingAt time initial ∧
    levels.ensemble.WellPosedForwardEvolution

namespace Countermodels

theorem deterministic_but_not_globally_predictable :
    deterministicButUnpredictable.toDynamics.ForwardDeterministic ∧
      ¬deterministicButUnpredictable.GloballyPredictable := by
  constructor
  · intro time initial first second _firstEvolution _secondEvolution
    cases first
    cases second
    rfl
  · intro predictable
    exact predictable () ()

def branchingIndividual : Dynamics Bool Unit where
  evolves := fun _ _ _ => True

def deterministicEnsemble : Dynamics Unit Unit where
  evolves := fun _ _ _ => True

def separatedDynamicalLevels :
    IndividualEnsembleDynamics Bool Unit Unit where
  individual := branchingIndividual
  ensemble := deterministicEnsemble

theorem individual_branching_and_ensemble_determinism_are_compatible :
    separatedDynamicalLevels
      |>.IndividualBranchingWithDeterministicEnsembleAt () false := by
  constructor
  · exact ⟨false, true, trivial, trivial, by decide⟩
  · constructor
    · intro time initial
      exact ⟨(), trivial⟩
    · intro time initial first second _firstEvolution _secondEvolution
      cases first
      cases second
      rfl

end Countermodels

end PhysicsLogic.Paradigm.Dynamics
