/-!
Archived feature-family prototypes removed from the active package after a
semantic-client audit found no primary paper, framework, or non-aggregate
foundation user. These definitions remain possible starting points, but the
paper-first lane does not present them as mature shared semantics until two
independent papers demonstrate the same contract. The independently realized
`ClassicalRecoveryContext` remains active in
`PhysicsLogic.Paradigm.ClassicalQuantum`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.ClassicalQuantumFeatureFamilies

universe uObservable uValue uRegime

structure ObservableContext
    (Observable : Type uObservable) (Regime : Type uRegime) where
  commutes : Observable → Observable → Regime → Prop
  jointlyMeasurable : Observable → Observable → Regime → Prop
  admitsJointValueAssignment : Observable → Observable → Regime → Prop

variable
  {Observable : Type uObservable} {Value : Type uValue}
  {Regime : Type uRegime}

def ObservableContext.CommutativityGivesOperationalCompatibility
    (context : ObservableContext Observable Regime) : Prop :=
  ∀ left right regime,
    context.commutes left right regime →
      context.jointlyMeasurable left right regime

def ObservableContext.JointMeasurementGivesJointValueAssignment
    (context : ObservableContext Observable Regime) : Prop :=
  ∀ left right regime,
    context.jointlyMeasurable left right regime →
      context.admitsJointValueAssignment left right regime

def ObservableContext.ClassicallyCompatibleAt
    (context : ObservableContext Observable Regime)
    (left right : Observable) (regime : Regime) : Prop :=
  context.commutes left right regime ∧
    context.jointlyMeasurable left right regime ∧
      context.admitsJointValueAssignment left right regime

theorem commuting_observables_are_classically_compatible_through_bridges
    (context : ObservableContext Observable Regime)
    (left right : Observable) (regime : Regime)
    (commutes : context.commutes left right regime)
    (operational : context.CommutativityGivesOperationalCompatibility)
    (assignment : context.JointMeasurementGivesJointValueAssignment) :
    context.ClassicallyCompatibleAt left right regime :=
  ⟨commutes,
    operational left right regime commutes,
    assignment left right regime
      (operational left right regime commutes)⟩

universe uState uTime uOutcome

structure EvolutionMeasurementContext
    (State : Type uState) (Time : Type uTime) (Outcome : Type uOutcome) where
  evolves : Time → State → State → Prop
  outcomePossible : State → Outcome → Prop

variable
  {State : Type uState} {Time : Type uTime} {Outcome : Type uOutcome}

def EvolutionMeasurementContext.ReversibleDeterministic
    (context : EvolutionMeasurementContext State Time Outcome) : Prop :=
  (∀ time initial first second,
      context.evolves time initial first →
        context.evolves time initial second →
          first = second) ∧
    (∀ time final first second,
      context.evolves time first final →
        context.evolves time second final →
          first = second)

def EvolutionMeasurementContext.MeasurementBranchesAt
    (context : EvolutionMeasurementContext State Time Outcome)
    (state : State) : Prop :=
  ∃ first second,
    context.outcomePossible state first ∧
      context.outcomePossible state second ∧
        first ≠ second

universe uWhole uLeft uRight

structure CompositeStateContext
    (WholeState : Type uWhole) (LeftState : Type uLeft)
    (RightState : Type uRight) where
  realizesProduct : LeftState → RightState → WholeState → Prop
  leftPart : WholeState → LeftState
  rightPart : WholeState → RightState

variable
  {WholeState : Type uWhole} {LeftState : Type uLeft}
  {RightState : Type uRight}

def CompositeStateContext.Separable
    (context : CompositeStateContext WholeState LeftState RightState)
    (state : WholeState) : Prop :=
  ∃ left right, context.realizesProduct left right state

def CompositeStateContext.Entangled
    (context : CompositeStateContext WholeState LeftState RightState)
    (state : WholeState) : Prop :=
  ¬context.Separable state

def CompositeStateContext.LocalPartsDetermineGlobalState
    (context : CompositeStateContext WholeState LeftState RightState) : Prop :=
  ∀ first second,
    context.leftPart first = context.leftPart second →
      context.rightPart first = context.rightPart second →
        first = second

theorem distinct_states_with_same_parts_exclude_local_determination
    (context : CompositeStateContext WholeState LeftState RightState)
    (first second : WholeState)
    (sameLeft : context.leftPart first = context.leftPart second)
    (sameRight : context.rightPart first = context.rightPart second)
    (distinct : first ≠ second) :
    ¬context.LocalPartsDetermineGlobalState := by
  intro determines
  exact distinct (determines first second sameLeft sameRight)

universe uQuantumState uClassicalState uQuantumObservable
  uClassicalObservable uAccuracy

structure CorrespondenceContext
    (QuantumState : Type uQuantumState)
    (ClassicalState : Type uClassicalState)
    (QuantumObservable : Type uQuantumObservable)
    (ClassicalObservable : Type uClassicalObservable)
    (Value : Type uValue) (Regime : Type uRegime)
    (Accuracy : Type uAccuracy) where
  classicalStateOf : QuantumState → ClassicalState
  classicalObservableOf : QuantumObservable → ClassicalObservable
  quantumPredicts : QuantumState → QuantumObservable → Value → Regime → Prop
  classicalPredicts :
    ClassicalState → ClassicalObservable → Value → Regime → Prop
  agreesWithin : Accuracy → Value → Value → Prop
  validAt : QuantumState → Regime → Prop

variable
  {QuantumState : Type uQuantumState}
  {ClassicalState : Type uClassicalState}
  {QuantumObservable : Type uQuantumObservable}
  {ClassicalObservable : Type uClassicalObservable}
  {Accuracy : Type uAccuracy}

def CorrespondenceContext.MatchesAt
    (context :
      CorrespondenceContext QuantumState ClassicalState
        QuantumObservable ClassicalObservable Value Regime Accuracy)
    (state : QuantumState) (observable : QuantumObservable)
    (regime : Regime) (accuracy : Accuracy) : Prop :=
  context.validAt state regime ∧
    (∀ quantumValue,
      context.quantumPredicts state observable quantumValue regime →
        ∃ classicalValue,
          context.classicalPredicts
              (context.classicalStateOf state)
              (context.classicalObservableOf observable)
              classicalValue regime ∧
            context.agreesWithin accuracy quantumValue classicalValue) ∧
    (∀ classicalValue,
      context.classicalPredicts
          (context.classicalStateOf state)
          (context.classicalObservableOf observable)
          classicalValue regime →
        ∃ quantumValue,
          context.quantumPredicts state observable quantumValue regime ∧
            context.agreesWithin accuracy quantumValue classicalValue)

def CorrespondenceContext.ClassicalInSector
    (context :
      CorrespondenceContext QuantumState ClassicalState
        QuantumObservable ClassicalObservable Value Regime Accuracy)
    (state : QuantumState) (regime : Regime)
    (sector : QuantumObservable → Prop) (accuracy : Accuracy) : Prop :=
  ∀ observable,
    sector observable →
      context.MatchesAt state observable regime accuracy

theorem classical_correspondence_exposes_state_sector_regime_and_accuracy
    (context :
      CorrespondenceContext QuantumState ClassicalState
        QuantumObservable ClassicalObservable Value Regime Accuracy)
    (state : QuantumState) (regime : Regime)
    (sector : QuantumObservable → Prop) (accuracy : Accuracy)
    (correspondence :
      context.ClassicalInSector state regime sector accuracy)
    (observable : QuantumObservable) (selected : sector observable) :
    context.MatchesAt state observable regime accuracy :=
  correspondence observable selected

namespace Countermodels

def algebraicallyCommutingButOperationallyIncompatible :
    ObservableContext Unit Unit where
  commutes := fun _ _ _ => True
  jointlyMeasurable := fun _ _ _ => False
  admitsJointValueAssignment := fun _ _ _ => False

theorem commutativity_does_not_by_itself_give_joint_measurability :
    algebraicallyCommutingButOperationallyIncompatible.commutes () () () ∧
      ¬algebraicallyCommutingButOperationallyIncompatible.jointlyMeasurable
        () () () :=
  ⟨trivial, id⟩

def reversibleEvolutionWithBranchingOutcomes :
    EvolutionMeasurementContext Unit Unit Bool where
  evolves := fun _ _ _ => True
  outcomePossible := fun _ _ => True

theorem evolution_is_reversible_and_deterministic :
    reversibleEvolutionWithBranchingOutcomes.ReversibleDeterministic := by
  constructor
  · intro time initial first second firstEvolution secondEvolution
    cases first
    cases second
    rfl
  · intro time final first second firstEvolution secondEvolution
    cases first
    cases second
    rfl

theorem outcomes_branch :
    reversibleEvolutionWithBranchingOutcomes.MeasurementBranchesAt () :=
  ⟨false, true, trivial, trivial, by
    intro equality
    cases equality⟩

theorem reversible_dynamics_is_compatible_with_branching_measurements :
    reversibleEvolutionWithBranchingOutcomes.ReversibleDeterministic ∧
      reversibleEvolutionWithBranchingOutcomes.MeasurementBranchesAt () :=
  ⟨evolution_is_reversible_and_deterministic, outcomes_branch⟩

inductive TestWholeState where
  | product
  | correlated
deriving DecidableEq

def locallyIdenticalCompositeStates :
    CompositeStateContext TestWholeState Unit Unit where
  realizesProduct := fun _ _ whole => whole = .product
  leftPart := fun _ => ()
  rightPart := fun _ => ()

theorem product_state_is_separable :
    locallyIdenticalCompositeStates.Separable .product :=
  ⟨(), (), rfl⟩

theorem correlated_state_is_entangled :
    locallyIdenticalCompositeStates.Entangled .correlated := by
  intro separable
  obtain ⟨left, right, equality⟩ := separable
  cases equality

theorem separable_and_entangled_states_can_share_all_local_parts :
    locallyIdenticalCompositeStates.Separable .product ∧
      locallyIdenticalCompositeStates.Entangled .correlated ∧
      locallyIdenticalCompositeStates.leftPart .product =
        locallyIdenticalCompositeStates.leftPart .correlated ∧
      locallyIdenticalCompositeStates.rightPart .product =
        locallyIdenticalCompositeStates.rightPart .correlated :=
  ⟨product_state_is_separable, correlated_state_is_entangled, rfl, rfl⟩

inductive TestObservable where
  | retained
  | omitted
deriving DecidableEq

def sectorLimitedClassicality :
    CorrespondenceContext
      Unit Unit TestObservable TestObservable Bool Unit Unit where
  classicalStateOf := fun _ => ()
  classicalObservableOf := id
  quantumPredicts := fun _ observable value _ =>
    match observable with
    | .retained => value = false
    | .omitted => value = true
  classicalPredicts := fun _ observable value _ =>
    match observable with
    | .retained => value = false
    | .omitted => value = false
  agreesWithin := fun _ left right => left = right
  validAt := fun _ _ => True

theorem retained_sector_has_classical_correspondence :
    sectorLimitedClassicality.ClassicalInSector
      () () (fun observable => observable = .retained) () := by
  intro observable selected
  rw [selected]
  constructor
  · trivial
  constructor
  · intro quantumValue quantumPrediction
    exact ⟨quantumValue, quantumPrediction, rfl⟩
  · intro classicalValue classicalPrediction
    exact ⟨classicalValue, classicalPrediction, rfl⟩

theorem omitted_observable_breaks_correspondence :
    ¬sectorLimitedClassicality.MatchesAt () .omitted () () := by
  intro correspondence
  obtain ⟨valid, quantumToClassical, classicalToQuantum⟩ := correspondence
  obtain ⟨classicalValue, classicalPrediction, agreement⟩ :=
    quantumToClassical true rfl
  have classicalFalse : classicalValue = false := classicalPrediction
  have quantumEqualsClassical : true = classicalValue := agreement
  rw [classicalFalse] at quantumEqualsClassical
  cases quantumEqualsClassical

theorem classicality_in_one_sector_does_not_imply_global_classicality :
    sectorLimitedClassicality.ClassicalInSector
        () () (fun observable => observable = .retained) () ∧
      ¬sectorLimitedClassicality.ClassicalInSector
        () () (fun _ => True) () := by
  constructor
  · exact retained_sector_has_classical_correspondence
  · intro global
    exact omitted_observable_breaks_correspondence
      (global .omitted trivial)

end Countermodels

end PhysicsLogic.Deprecated.ClassicalQuantumFeatureFamilies
