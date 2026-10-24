import PhysicsLogic.Paradigm.CoherenceAndDecoherence

/-!
# Deprecated Coherence Reduction and Preparation Extensions

This executable historical module preserves the former generic contracts for
nonselective reduction, sector-relative mixture agreement, proper-mixture
promotion, and preparation identifiability.  They left the active package
because no independent primary-paper pair uses these same contracts.

GRW 1986 now states pure-to-mixture production paper-locally. Zeh 1970 states
preparation underdetermination paper-locally. The active shared module retains
only prediction-level coherence comparison and outcome actualization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.CoherenceReductionAndPreparationExtensions

open PhysicsLogic.Paradigm.CoherenceAndDecoherence

universe uState uComponent uPreparation uMeasurement uOutcome uMechanism
  uRegime

structure Context
    (State : Type uState) (Component : Type uComponent)
    (Preparation : Type uPreparation) (Measurement : Type uMeasurement)
    (Outcome : Type uOutcome) (Mechanism : Type uMechanism)
    (Regime : Type uRegime) where
  coherence : CoherenceContext State Component Measurement Outcome Regime
  preparedBy : Preparation → State → Prop
  nonselectivelyReduces : State → Mechanism → State → Regime → Prop

variable
  {State : Type uState} {Component : Type uComponent}
  {Preparation : Type uPreparation} {Measurement : Type uMeasurement}
  {Outcome : Type uOutcome} {Mechanism : Type uMechanism}
  {Regime : Type uRegime}

def Context.ReductionMatchesMixtureIn
    (context :
      Context State Component Preparation Measurement Outcome Mechanism Regime)
    (original reduced mixture : State)
    (left right : Component) (mechanism : Mechanism)
    (regime : Regime) (sector : Measurement → Prop) : Prop :=
  context.coherence.coherentCombination original left right ∧
    context.coherence.statisticalMixture mixture left right ∧
      context.nonselectivelyReduces original mechanism reduced regime ∧
        context.coherence.PredictionEquivalentIn
          reduced mixture regime sector

def Context.DecoheresRelativeToMixture
    (context :
      Context State Component Preparation Measurement Outcome Mechanism Regime)
    (original reduced mixture : State)
    (left right : Component) (environment : Mechanism)
    (regime : Regime) (sector : Measurement → Prop) : Prop :=
  context.ReductionMatchesMixtureIn
    original reduced mixture left right environment regime sector

def Context.ProducesProperMixture
    (context :
      Context State Component Preparation Measurement Outcome Mechanism Regime)
    (original reduced : State) (left right : Component)
    (mechanism : Mechanism) (regime : Regime) : Prop :=
  context.coherence.coherentCombination original left right ∧
    context.nonselectivelyReduces original mechanism reduced regime ∧
      context.coherence.statisticalMixture reduced left right

def Context.ProperMixtureBridgeFor
    (context :
      Context State Component Preparation Measurement Outcome Mechanism Regime)
    (original reduced : State) (left right : Component)
    (mechanism : Mechanism) (regime : Regime) : Prop :=
  context.nonselectivelyReduces original mechanism reduced regime →
    context.coherence.statisticalMixture reduced left right

def Context.PreparationIdentifiableIn
    (context :
      Context State Component Preparation Measurement Outcome Mechanism Regime)
    (regime : Regime) (sector : Measurement → Prop) : Prop :=
  ∀ leftState rightState leftPreparation rightPreparation,
    context.preparedBy leftPreparation leftState →
      context.preparedBy rightPreparation rightState →
        context.coherence.PredictionEquivalentIn
            leftState rightState regime sector →
          leftPreparation = rightPreparation

theorem reduction_matching_yields_only_scoped_mixture_equivalence
    (context :
      Context State Component Preparation Measurement Outcome Mechanism Regime)
    (original reduced mixture : State)
    (left right : Component) (mechanism : Mechanism)
    (regime : Regime) (sector : Measurement → Prop)
    (reduction :
      context.ReductionMatchesMixtureIn
        original reduced mixture left right mechanism regime sector) :
    context.coherence.PredictionEquivalentIn
      reduced mixture regime sector :=
  reduction.2.2.2

theorem explicit_bridge_promotes_reduction_to_proper_mixture
    (context :
      Context State Component Preparation Measurement Outcome Mechanism Regime)
    (original reduced mixture : State)
    (left right : Component) (mechanism : Mechanism)
    (regime : Regime) (sector : Measurement → Prop)
    (reduction :
      context.ReductionMatchesMixtureIn
        original reduced mixture left right mechanism regime sector)
    (bridge :
      context.ProperMixtureBridgeFor
        original reduced left right mechanism regime) :
    context.ProducesProperMixture
      original reduced left right mechanism regime :=
  ⟨reduction.1, reduction.2.2.1, bridge reduction.2.2.1⟩

namespace Countermodels

inductive TestState where
  | coherent
  | properMixture
  | reduced
  | alternateMixture
deriving DecidableEq

inductive TestComponent where
  | left
  | right
deriving DecidableEq

inductive TestPreparation where
  | coherentPreparation
  | firstEnsemble
  | secondEnsemble
deriving DecidableEq

inductive TestMeasurement where
  | fringe
  | pointer
deriving DecidableEq

def model :
    Context
      TestState TestComponent TestPreparation TestMeasurement Bool Unit Unit where
  coherence :=
    { predictions :=
        { predicts := fun state measurement outcome _ =>
            match measurement, state with
            | .fringe, .coherent => outcome = true
            | .fringe, _ => outcome = false
            | .pointer, _ => True }
      coherentCombination := fun state first second =>
        state = .coherent ∧ first = .left ∧ second = .right
      statisticalMixture := fun state first second =>
        (state = .properMixture ∨ state = .alternateMixture) ∧
          first = .left ∧ second = .right }
  preparedBy
    | .coherentPreparation, state => state = .coherent
    | .firstEnsemble, state => state = .properMixture
    | .secondEnsemble, state => state = .alternateMixture
  nonselectivelyReduces := fun original _ reducedState _ =>
    original = .coherent ∧ reducedState = .reduced

theorem reduction_matches_mixture_in_pointer_sector :
    model.ReductionMatchesMixtureIn
      .coherent .reduced .properMixture .left .right () ()
        (fun measurement => measurement = .pointer) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨Or.inl rfl, rfl, rfl⟩,
    ⟨rfl, rfl⟩, ?_⟩
  intro measurement selected outcome
  rw [selected]
  rfl

theorem reduced_state_is_not_a_proper_mixture :
    ¬model.coherence.statisticalMixture .reduced .left .right := by
  intro mixture
  rcases mixture.1 with equality | equality <;> cases equality

theorem reduction_matching_does_not_create_proper_mixture :
    model.ReductionMatchesMixtureIn
        .coherent .reduced .properMixture .left .right () ()
          (fun measurement => measurement = .pointer) ∧
      ¬model.coherence.statisticalMixture .reduced .left .right :=
  ⟨reduction_matches_mixture_in_pointer_sector,
    reduced_state_is_not_a_proper_mixture⟩

theorem two_ensembles_have_same_predictions :
    model.coherence.PredictionEquivalentIn
      .properMixture .alternateMixture () (fun _ => True) := by
  intro measurement selected outcome
  cases measurement <;> rfl

theorem operational_predictions_do_not_identify_preparation_ensemble :
    ¬model.PreparationIdentifiableIn () (fun _ => True) := by
  intro identifiable
  have equality :=
    identifiable
      .properMixture .alternateMixture
      .firstEnsemble .secondEnsemble
      rfl rfl two_ensembles_have_same_predictions
  cases equality

end Countermodels

end PhysicsLogic.Deprecated.CoherenceReductionAndPreparationExtensions
