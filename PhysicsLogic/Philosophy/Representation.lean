/-!
# Representation and Empirical Content

The definitions here distinguish predictive agreement, empirical adequacy,
mathematical isomorphism, and physical equivalence.  None of these relations
is inferred from another without an explicit bridge principle.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Representation

universe u v w x y z uOutputAccuracy

/-- A selected observable sector. -/
abbrev ObservableSector (Observable : Type u) := Observable → Prop

/--
Predictions made by descriptions in regimes.  `predicts` is relational so the
signature can represent deterministic values, sets of allowed values, or
probabilistic outputs without choosing among them.
-/
structure PredictionContext
    (Description : Type u) (Regime : Type v)
    (Observable : Type w) (Value : Type x) where
  observableIn : Observable → Regime → Prop
  predicts : Description → Observable → Value → Prop

/--
A physical interpretation of a prediction context.  `describes` and `obtains`
are relations, not proof fields asserting that a chosen description is
adequate.
-/
structure EmpiricalContext
    (System : Type u) (Description : Type v) (Regime : Type w)
    (Observable : Type x) (Value : Type y)
    extends PredictionContext Description Regime Observable Value where
  describes : Description → System → Regime → Prop
  obtains : System → Observable → Value → Prop

/-!
## Mathematical representatives of physical states

The core vocabulary distinguishes a mathematical representative from the
physical state it represents. The context below makes the missing bridge
explicit. Mathematical admissibility, the representation relation, and
physical possibility are independent relations until a soundness principle
connects them.
-/

structure MathematicalRepresentationContext
    (System : Type u) (PhysicalState : Type v)
    (MathematicalRepresentation : Type w) (Regime : Type x) where
  physicallyPossibleAt : PhysicalState → System → Regime → Prop
  mathematicallyAdmissibleAt : MathematicalRepresentation → Regime → Prop
  representsAt :
    MathematicalRepresentation → PhysicalState → System → Regime → Prop

def MathematicalRepresentationContext.RepresentationSoundAt
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (system : System) (regime : Regime) : Prop :=
  ∀ mathematical physical,
    context.mathematicallyAdmissibleAt mathematical regime →
      context.representsAt mathematical physical system regime →
        context.physicallyPossibleAt physical system regime

def MathematicalRepresentationContext.PhysicallySoundRepresentationAt
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (mathematical : MathematicalRepresentation) (physical : PhysicalState)
    (system : System) (regime : Regime) : Prop :=
  context.mathematicallyAdmissibleAt mathematical regime ∧
    context.representsAt mathematical physical system regime ∧
      context.physicallyPossibleAt physical system regime

theorem admissible_representation_yields_physical_possibility
    {System : Type u} {PhysicalState : Type v}
    {MathematicalRepresentation : Type w} {Regime : Type x}
    (context :
      MathematicalRepresentationContext
        System PhysicalState MathematicalRepresentation Regime)
    (mathematical : MathematicalRepresentation) (physical : PhysicalState)
    (system : System) (regime : Regime)
    (admissible :
      context.mathematicallyAdmissibleAt mathematical regime)
    (represents :
      context.representsAt mathematical physical system regime)
    (sound : context.RepresentationSoundAt system regime) :
    context.PhysicallySoundRepresentationAt
      mathematical physical system regime :=
  ⟨admissible, represents,
    sound mathematical physical admissible represents⟩

/-- A description makes at least one prediction in the selected sector. -/
def PredictionContext.ActivePredictionSectorAt
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (description : Description) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∃ observable value,
    sector observable ∧
      context.observableIn observable regime ∧
        context.predicts description observable value

/-- Two descriptions share at least one prediction in the selected sector. -/
def PredictionContext.CommonPredictionSectorAt
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∃ observable value,
    sector observable ∧
      context.observableIn observable regime ∧
        context.predicts left observable value ∧
          context.predicts right observable value

/--
Extensional agreement of two prediction relations on a selected sector. This
low-level relation may hold vacuously when the sector or both prediction
relations are empty; `EmpiricallyEquivalent` adds a common prediction.
-/
def PredictionContext.SamePredictionsAt
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ observable,
    sector observable →
      context.observableIn observable regime →
        ∀ value,
          context.predicts left observable value ↔
            context.predicts right observable value

/--
Empirical equivalence combines exact predictive agreement with a concrete
observable and value predicted by both descriptions. The witness prevents an
empty sector or two predictionless descriptions from establishing empirical
equivalence.
-/
def PredictionContext.EmpiricallyEquivalent
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.CommonPredictionSectorAt left right regime sector ∧
    context.SamePredictionsAt left right regime sector

theorem active_prediction_and_exact_agreement_establish_empirical_equivalence
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable)
    (active : context.ActivePredictionSectorAt left regime sector)
    (agreement : context.SamePredictionsAt left right regime sector) :
    context.EmpiricallyEquivalent left right regime sector := by
  obtain ⟨observable, value, inSector, observableIn, leftPrediction⟩ :=
    active
  exact
    ⟨⟨observable, value, inSector, observableIn, leftPrediction,
        (agreement observable inSector observableIn value).1 leftPrediction⟩,
      agreement⟩

theorem empirical_equivalence_contains_common_prediction
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable)
    (equivalent : context.EmpiricallyEquivalent left right regime sector) :
    context.CommonPredictionSectorAt left right regime sector :=
  equivalent.1

theorem active_prediction_is_empirically_equivalent_to_itself
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (description : Description) (regime : Regime)
    (sector : ObservableSector Observable)
    (active : context.ActivePredictionSectorAt description regime sector) :
    context.EmpiricallyEquivalent description description regime sector := by
  apply
    active_prediction_and_exact_agreement_establish_empirical_equivalence
      context description description regime sector active
  intro observable inSector observableIn value
  rfl

theorem empirical_equivalence_is_symmetric
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable)
    (equivalent : context.EmpiricallyEquivalent left right regime sector) :
    context.EmpiricallyEquivalent right left regime sector := by
  obtain ⟨observable, value, inSector, observableIn,
      leftPrediction, rightPrediction⟩ := equivalent.1
  refine
    ⟨⟨observable, value, inSector, observableIn,
        rightPrediction, leftPrediction⟩, ?_⟩
  intro candidate candidateIn candidateObservable candidateValue
  exact
    (equivalent.2 candidate candidateIn candidateObservable candidateValue).symm

theorem empirical_equivalence_is_transitive
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x}
    (context : PredictionContext Description Regime Observable Value)
    (left middle right : Description) (regime : Regime)
    (sector : ObservableSector Observable)
    (leftMiddle :
      context.EmpiricallyEquivalent left middle regime sector)
    (middleRight :
      context.EmpiricallyEquivalent middle right regime sector) :
    context.EmpiricallyEquivalent left right regime sector := by
  obtain ⟨observable, value, inSector, observableIn,
      leftPrediction, middlePrediction⟩ := leftMiddle.1
  refine
    ⟨⟨observable, value, inSector, observableIn, leftPrediction,
        (middleRight.2 observable inSector observableIn value).1
          middlePrediction⟩, ?_⟩
  intro candidate candidateIn candidateObservable candidateValue
  exact
    (leftMiddle.2 candidate candidateIn candidateObservable candidateValue).trans
      (middleRight.2 candidate candidateIn candidateObservable candidateValue)

/--
An empirically adequate description represents the system, makes at least one
selected prediction, and agrees with physical outcomes throughout the sector.
The active prediction and agreement jointly ensure at least one realized
prediction rather than merely a vacuous universal statement.
-/
def EmpiricalContext.EmpiricallyAdequate
    {System : Type u} {Description : Type v} {Regime : Type w}
    {Observable : Type x} {Value : Type y}
    (context : EmpiricalContext System Description Regime Observable Value)
    (description : Description) (system : System) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.describes description system regime ∧
    context.toPredictionContext.ActivePredictionSectorAt
        description regime sector ∧
      ∀ observable,
        sector observable →
          context.observableIn observable regime →
            ∀ value,
              context.predicts description observable value ↔
                context.obtains system observable value

theorem empirical_adequacy_contains_realized_prediction
    {System : Type u} {Description : Type v} {Regime : Type w}
    {Observable : Type x} {Value : Type y}
    (context : EmpiricalContext System Description Regime Observable Value)
    (description : Description) (system : System) (regime : Regime)
    (sector : ObservableSector Observable)
    (adequate :
      context.EmpiricallyAdequate description system regime sector) :
    ∃ observable value,
      sector observable ∧
        context.observableIn observable regime ∧
          context.predicts description observable value ∧
            context.obtains system observable value := by
  obtain ⟨observable, value, inSector, observableIn, prediction⟩ :=
    adequate.2.1
  exact
    ⟨observable, value, inSector, observableIn, prediction,
      (adequate.2.2 observable inSector observableIn value).1 prediction⟩

def EmpiricalContext.RepresentationUniqueAt
    {System : Type u} {Description : Type v} {Regime : Type w}
    {Observable : Type x} {Value : Type y}
    (context : EmpiricalContext System Description Regime Observable Value)
    (system : System) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ left right,
    context.EmpiricallyAdequate left system regime sector →
      context.EmpiricallyAdequate right system regime sector →
        left = right

theorem empirical_adequacy_transfers_across_prediction_equivalence
    {System : Type u} {Description : Type v} {Regime : Type w}
    {Observable : Type x} {Value : Type y}
    (context : EmpiricalContext System Description Regime Observable Value)
    (left right : Description) (system : System) (regime : Regime)
    (sector : ObservableSector Observable)
    (leftAdequate :
      context.EmpiricallyAdequate left system regime sector)
    (rightDescribes : context.describes right system regime)
    (equivalent :
      context.toPredictionContext.EmpiricallyEquivalent
        left right regime sector) :
    context.EmpiricallyAdequate right system regime sector := by
  refine ⟨rightDescribes, ?_, ?_⟩
  · obtain ⟨observable, value, inSector, observableIn,
        _leftPrediction, rightPrediction⟩ := equivalent.1
    exact
      ⟨observable, value, inSector, observableIn, rightPrediction⟩
  intro observable inSector observableIn value
  exact
    (equivalent.2 observable inSector observableIn value).symm.trans
      (leftAdequate.2.2 observable inSector observableIn value)

/--
One description approximates another when every target prediction in the
selected sector has an agreeing prediction in the approximating description.
The direction is intentional.
-/
def PredictionContext.Approximates
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context : PredictionContext Description Regime Observable Value)
    (agreesWithin : Accuracy → Value → Value → Prop)
    (approximate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy) : Prop :=
  ∀ observable,
    sector observable →
      context.observableIn observable regime →
        ∀ targetValue,
          context.predicts target observable targetValue →
            ∃ approximateValue,
              context.predicts approximate observable approximateValue ∧
                agreesWithin accuracy approximateValue targetValue

/-- Reexpress values through an actual observable-dependent map. Distinct
input predictions may merge; no inverse reconstruction is implicit. -/
def PredictionContext.mapValues
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Output : Type z}
    (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output) :
    PredictionContext Description Regime Observable Output where
  observableIn := context.observableIn
  predicts := fun description observable output =>
    ∃ value, context.predicts description observable value ∧
      output = readout observable value

/-- A total readout neither creates nor deletes the existence of a prediction
in the same available sector. It need not be injective, and this says nothing
about physical validity or the ability to distinguish descriptions. -/
theorem active_prediction_sector_iff_value_readout
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Output : Type z}
    (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output)
    (description : Description) (regime : Regime)
    (sector : ObservableSector Observable) :
    context.ActivePredictionSectorAt description regime sector ↔
      (context.mapValues readout).ActivePredictionSectorAt description regime sector := by
  constructor
  · rintro ⟨observable, value, selected, available, predicted⟩
    exact ⟨observable, readout observable value, selected, available, value, predicted, rfl⟩
  · rintro ⟨observable, _output, selected, available, value, predicted, _readout⟩
    exact ⟨observable, value, selected, available, predicted⟩

/-- An actual value readout preserves agreement, including its prediction
witness. It can nevertheless discard distinctions between predicted values. -/
theorem empirical_equivalence_is_preserved_by_value_readout
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Output : Type z}
    (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable)
    (equivalent : context.EmpiricallyEquivalent left right regime sector) :
    (context.mapValues readout).EmpiricallyEquivalent left right regime sector := by
  obtain ⟨observable, value, selected, available, leftPrediction, rightPrediction⟩ := equivalent.1
  refine ⟨⟨observable, readout observable value, selected, available,
    ⟨value, leftPrediction, rfl⟩, ⟨value, rightPrediction, rfl⟩⟩, ?_⟩
  intro observable selected available output
  constructor
  · rintro ⟨value, prediction, rfl⟩
    exact ⟨value, (equivalent.2 observable selected available value).mp prediction, rfl⟩
  · rintro ⟨value, prediction, rfl⟩
    exact ⟨value, (equivalent.2 observable selected available value).mpr prediction, rfl⟩

/-- To reflect agreement it suffices that the readout separates values
predicted by the two selected descriptions on the available sector. Global
injectivity, including values neither description predicts, is not required.
This criterion is sufficient, not claimed necessary for an already agreeing pair. -/
theorem empirical_equivalence_iff_readout_equivalence_of_separating_predictions
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Output : Type z}
    (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable)
    (separates : ∀ observable, sector observable → context.observableIn observable regime →
      ∀ leftValue rightValue, context.predicts left observable leftValue →
        context.predicts right observable rightValue →
          readout observable leftValue = readout observable rightValue → leftValue = rightValue) :
    context.EmpiricallyEquivalent left right regime sector ↔
      (context.mapValues readout).EmpiricallyEquivalent left right regime sector := by
  refine ⟨empirical_equivalence_is_preserved_by_value_readout
    context readout left right regime sector, ?_⟩
  intro equivalent
  have active : context.ActivePredictionSectorAt left regime sector := by
    obtain ⟨observable, output, selected, available, ⟨value, prediction, _⟩, _⟩ := equivalent.1
    exact ⟨observable, value, selected, available, prediction⟩
  apply active_prediction_and_exact_agreement_establish_empirical_equivalence
    context left right regime sector active
  intro observable selected available value
  constructor
  · intro prediction
    have mapped : (context.mapValues readout).predicts left observable (readout observable value) :=
      ⟨value, prediction, rfl⟩
    obtain ⟨other, rightPrediction, sameReadout⟩ :=
      (equivalent.2 observable selected available (readout observable value)).mp mapped
    have same := separates observable selected available value other prediction rightPrediction sameReadout
    simpa only [← same] using rightPrediction
  · intro prediction
    have mapped : (context.mapValues readout).predicts right observable (readout observable value) :=
      ⟨value, prediction, rfl⟩
    obtain ⟨other, leftPrediction, sameReadout⟩ :=
      (equivalent.2 observable selected available (readout observable value)).mpr mapped
    have same := separates observable selected available other value leftPrediction prediction sameReadout.symm
    simpa only [same] using leftPrediction

theorem directed_approximations_compose_with_an_explicit_accuracy_rule
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context : PredictionContext Description Regime Observable Value)
    (agreesWithin : Accuracy → Value → Value → Prop)
    (approximate intermediate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (first second combined : Accuracy)
    (firstApproximation : context.Approximates agreesWithin
      approximate intermediate regime sector first)
    (secondApproximation : context.Approximates agreesWithin
      intermediate target regime sector second)
    (composeAccuracy : ∀ left middle right,
      agreesWithin first left middle → agreesWithin second middle right →
        agreesWithin combined left right) :
    context.Approximates agreesWithin approximate target regime sector combined := by
  intro observable selected applicable targetValue targetPrediction
  obtain ⟨middleValue, middlePrediction, secondAgreement⟩ :=
    secondApproximation observable selected applicable targetValue targetPrediction
  obtain ⟨approximateValue, approximatePrediction, firstAgreement⟩ :=
    firstApproximation observable selected applicable middleValue middlePrediction
  exact ⟨approximateValue, approximatePrediction,
    composeAccuracy _ _ _ firstAgreement secondAgreement⟩

theorem directed_approximation_transfers_through_a_stable_readout
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    {Output : Type z} {OutputAccuracy : Type uOutputAccuracy}
    (context : PredictionContext Description Regime Observable Value)
    (readout : Observable → Value → Output)
    (agreesWithin : Accuracy → Value → Value → Prop)
    (outputAgreesWithin : OutputAccuracy → Output → Output → Prop)
    (approximate target : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy)
    (outputAccuracy : OutputAccuracy)
    (approximation : context.Approximates agreesWithin
      approximate target regime sector accuracy)
    (stable : ∀ observable, sector observable → context.observableIn observable regime →
      ∀ left right, agreesWithin accuracy left right →
        outputAgreesWithin outputAccuracy (readout observable left) (readout observable right)) :
    (context.mapValues readout).Approximates outputAgreesWithin
      approximate target regime sector outputAccuracy := by
  intro observable selected applicable targetOutput targetPrediction
  obtain ⟨targetValue, originalTarget, rfl⟩ := targetPrediction
  obtain ⟨approximateValue, originalApproximate, agreement⟩ :=
    approximation observable selected applicable targetValue originalTarget
  exact ⟨readout observable approximateValue,
    ⟨approximateValue, originalApproximate, rfl⟩,
      stable observable selected applicable _ _ agreement⟩

def PredictionContext.MutuallyApproximates
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context : PredictionContext Description Regime Observable Value)
    (agreesWithin : Accuracy → Value → Value → Prop)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy) : Prop :=
  context.Approximates agreesWithin left right regime sector accuracy ∧
    context.Approximates agreesWithin right left regime sector accuracy

theorem exact_agreement_implies_mutual_approximation
    {Description : Type u} {Regime : Type v}
    {Observable : Type w} {Value : Type x} {Accuracy : Type y}
    (context : PredictionContext Description Regime Observable Value)
    (agreesWithin : Accuracy → Value → Value → Prop)
    (left right : Description) (regime : Regime)
    (sector : ObservableSector Observable) (accuracy : Accuracy)
    (reflexiveAgreement : ∀ value, agreesWithin accuracy value value)
    (equivalent :
      context.EmpiricallyEquivalent left right regime sector) :
    context.MutuallyApproximates
      agreesWithin left right regime sector accuracy := by
  constructor
  · intro observable inSector observableIn targetValue targetPrediction
    exact
      ⟨targetValue,
        (equivalent.2 observable inSector observableIn targetValue).2
          targetPrediction,
        reflexiveAgreement targetValue⟩
  · intro observable inSector observableIn targetValue targetPrediction
    exact
      ⟨targetValue,
        (equivalent.2 observable inSector observableIn targetValue).1
          targetPrediction,
        reflexiveAgreement targetValue⟩

/--
Mathematical models and physical interpretations are represented by separate
relations.  Isomorphism of models therefore has no built-in physical
consequence.
-/
structure InterpretationContext
    (Description : Type u) (Model : Type v) (Regime : Type w) where
  modelOf : Description → Model
  mathematicallyIsomorphic : Model → Model → Prop
  physicallyEquivalent : Description → Description → Regime → Prop

def InterpretationContext.IsomorphismPreservesInterpretation
    {Description : Type u} {Model : Type v} {Regime : Type w}
    (context : InterpretationContext Description Model Regime) : Prop :=
  ∀ left right regime,
    context.mathematicallyIsomorphic
        (context.modelOf left) (context.modelOf right) →
      context.physicallyEquivalent left right regime

theorem physical_equivalence_from_interpretation_preserving_isomorphism
    {Description : Type u} {Model : Type v} {Regime : Type w}
    (context : InterpretationContext Description Model Regime)
    (left right : Description) (regime : Regime)
    (isomorphism :
      context.mathematicallyIsomorphic
        (context.modelOf left) (context.modelOf right))
    (preserves : context.IsomorphismPreservesInterpretation) :
    context.physicallyEquivalent left right regime :=
  preserves left right regime isomorphism

namespace Countermodels

inductive PhysicalSystem where
  | selected
  | control
deriving DecidableEq

inductive PhysicalState where
  | actual
  | impossible
  | control
deriving DecidableEq

inductive MathematicalState where
  | selected
  | alternative
  | control
deriving DecidableEq

inductive TestRegime where
  | declared
  | excluded
deriving DecidableEq

inductive ObservableQuantity where
  | selected
  | omitted
deriving DecidableEq

inductive ObservedValue where
  | actual
  | alternative
deriving DecidableEq

inductive TwoDescriptions where
  | first
  | second
deriving DecidableEq

inductive MathematicalModel where
  | first
  | second
deriving DecidableEq

def selectedObservable : ObservableSector ObservableQuantity :=
  fun observable => observable = .selected

def omittedObservable : ObservableSector ObservableQuantity :=
  fun observable => observable = .omitted

def admissibleWithoutPhysicalCounterpart :
    MathematicalRepresentationContext
      PhysicalSystem PhysicalState MathematicalState TestRegime where
  physicallyPossibleAt := fun physical system regime =>
    physical = .control /\ system = .control /\ regime = .excluded
  mathematicallyAdmissibleAt := fun mathematical regime =>
    (mathematical = .selected /\ regime = .declared) \/
      (mathematical = .control /\ regime = .excluded)
  representsAt := fun mathematical physical system regime =>
    mathematical = .control /\ physical = .control /\
      system = .control /\ regime = .excluded

theorem mathematical_representations_distinguish_states_systems_and_regimes :
    admissibleWithoutPhysicalCounterpart.mathematicallyAdmissibleAt
        .selected .declared /\
      Not (admissibleWithoutPhysicalCounterpart.mathematicallyAdmissibleAt
        .selected .excluded) /\
      admissibleWithoutPhysicalCounterpart.physicallyPossibleAt
        .control .control .excluded /\
      admissibleWithoutPhysicalCounterpart.representsAt
        .control .control .control .excluded /\
      Not (exists physical,
        admissibleWithoutPhysicalCounterpart.physicallyPossibleAt
          physical .selected .declared) := by
  simp [admissibleWithoutPhysicalCounterpart]

theorem mathematical_admissibility_does_not_imply_physical_possibility :
    admissibleWithoutPhysicalCounterpart.mathematicallyAdmissibleAt
        .selected .declared /\
      Not (exists physical,
        admissibleWithoutPhysicalCounterpart.physicallyPossibleAt
          physical .selected .declared) :=
  ⟨mathematical_representations_distinguish_states_systems_and_regimes.1,
    mathematical_representations_distinguish_states_systems_and_regimes.2.2.2.2⟩

def namedRepresentationWithoutSoundness :
    MathematicalRepresentationContext
      PhysicalSystem PhysicalState MathematicalState TestRegime where
  physicallyPossibleAt := fun physical system regime =>
    physical = .control /\ system = .control /\ regime = .excluded
  mathematicallyAdmissibleAt := fun mathematical regime =>
    (mathematical = .selected /\ regime = .declared) \/
      (mathematical = .control /\ regime = .excluded)
  representsAt := fun mathematical physical system regime =>
    (mathematical = .selected /\ physical = .impossible /\
      system = .selected /\ regime = .declared) \/
      (mathematical = .control /\ physical = .control /\
        system = .control /\ regime = .excluded)

theorem named_representation_distinguishes_unsound_and_sound_physical_states :
    namedRepresentationWithoutSoundness.mathematicallyAdmissibleAt
        .selected .declared /\
      namedRepresentationWithoutSoundness.representsAt
        .selected .impossible .selected .declared /\
      Not (namedRepresentationWithoutSoundness.physicallyPossibleAt
        .impossible .selected .declared) /\
      namedRepresentationWithoutSoundness.PhysicallySoundRepresentationAt
        .control .control .control .excluded /\
      Not (namedRepresentationWithoutSoundness.PhysicallySoundRepresentationAt
        .selected .impossible .selected .declared) := by
  simp [MathematicalRepresentationContext.PhysicallySoundRepresentationAt,
    namedRepresentationWithoutSoundness]

theorem representation_relation_alone_does_not_establish_physical_possibility :
    namedRepresentationWithoutSoundness.mathematicallyAdmissibleAt
        .selected .declared /\
      namedRepresentationWithoutSoundness.representsAt
        .selected .impossible .selected .declared /\
      Not (namedRepresentationWithoutSoundness.physicallyPossibleAt
        .impossible .selected .declared) :=
  ⟨named_representation_distinguishes_unsound_and_sound_physical_states.1,
    named_representation_distinguishes_unsound_and_sound_physical_states.2.1,
    named_representation_distinguishes_unsound_and_sound_physical_states.2.2.1⟩

def nonuniqueEmpiricalContext :
    EmpiricalContext
      PhysicalSystem TwoDescriptions TestRegime
        ObservableQuantity ObservedValue where
  observableIn := fun observable regime =>
    (observable = .selected /\ regime = .declared) \/
      (observable = .omitted /\ regime = .excluded)
  predicts := fun description observable value =>
    ((description = .first \/ description = .second) /\
      observable = .selected /\ value = .actual) \/
      (description = .second /\ observable = .omitted /\
        value = .alternative)
  describes := fun description system regime =>
    ((description = .first \/ description = .second) /\
      system = .selected /\ regime = .declared) \/
      (description = .second /\ system = .control /\
        regime = .excluded)
  obtains := fun system observable value =>
    (system = .selected /\ observable = .selected /\ value = .actual) \/
      (system = .control /\ observable = .omitted /\
        value = .alternative)

theorem empirical_representation_distinguishes_systems_observables_and_values :
    nonuniqueEmpiricalContext.observableIn .selected .declared /\
      Not (nonuniqueEmpiricalContext.observableIn .omitted .declared) /\
      nonuniqueEmpiricalContext.predicts .first .selected .actual /\
      nonuniqueEmpiricalContext.predicts .second .selected .actual /\
      Not (nonuniqueEmpiricalContext.predicts
        .first .selected .alternative) /\
      nonuniqueEmpiricalContext.predicts
        .second .omitted .alternative /\
      nonuniqueEmpiricalContext.describes
        .first .selected .declared /\
      nonuniqueEmpiricalContext.describes
        .second .selected .declared /\
      Not (nonuniqueEmpiricalContext.describes
        .first .control .excluded) /\
      nonuniqueEmpiricalContext.obtains .selected .selected .actual /\
      Not (nonuniqueEmpiricalContext.obtains
        .selected .selected .alternative) /\
      nonuniqueEmpiricalContext.obtains
        .control .omitted .alternative := by
  simp [nonuniqueEmpiricalContext]

theorem first_description_is_adequate :
    nonuniqueEmpiricalContext.EmpiricallyAdequate
      .first .selected .declared selectedObservable := by
  simp [EmpiricalContext.EmpiricallyAdequate,
    PredictionContext.ActivePredictionSectorAt,
    nonuniqueEmpiricalContext, selectedObservable]

theorem second_description_is_adequate :
    nonuniqueEmpiricalContext.EmpiricallyAdequate
      .second .selected .declared selectedObservable := by
  simp [EmpiricalContext.EmpiricallyAdequate,
    PredictionContext.ActivePredictionSectorAt,
    nonuniqueEmpiricalContext, selectedObservable]

theorem empirical_adequacy_does_not_force_unique_representation :
    Not (nonuniqueEmpiricalContext.RepresentationUniqueAt
      .selected .declared selectedObservable) := by
  intro unique
  have equality :=
    unique .first .second
      first_description_is_adequate second_description_is_adequate
  cases equality

def predictionlessContext :
    PredictionContext
      TwoDescriptions TestRegime ObservableQuantity ObservedValue where
  observableIn := fun observable regime =>
    (observable = .selected /\ regime = .declared) \/
      (observable = .omitted /\ regime = .excluded)
  predicts := fun description observable value =>
    description = .second /\ observable = .omitted /\
      value = .alternative

theorem predictionless_selected_sector_retains_an_actual_control_prediction :
    predictionlessContext.observableIn .selected .declared /\
      predictionlessContext.predicts .second .omitted .alternative /\
      Not (predictionlessContext.predicts .first .selected .actual) /\
      Not (predictionlessContext.predicts .second .selected .actual) /\
      predictionlessContext.ActivePredictionSectorAt
        .second .excluded omittedObservable := by
  simp [PredictionContext.ActivePredictionSectorAt,
    predictionlessContext, omittedObservable]

theorem empty_sector_has_vacuous_exact_agreement_but_no_empirical_equivalence :
    predictionlessContext.SamePredictionsAt
        .first .second .declared (fun _ => False) /\
      Not (predictionlessContext.EmpiricallyEquivalent
        .first .second .declared (fun _ => False)) := by
  constructor
  · intro _observable inSector
    exact False.elim inSector
  · intro equivalent
    obtain ⟨_observable, _value, inSector, _observableIn,
        _leftPrediction, _rightPrediction⟩ := equivalent.1
    exact inSector

theorem predictionless_descriptions_have_vacuous_exact_agreement_but_no_empirical_equivalence :
    predictionlessContext.SamePredictionsAt
        .first .second .declared selectedObservable /\
      Not (predictionlessContext.EmpiricallyEquivalent
        .first .second .declared selectedObservable) := by
  constructor
  · intro observable inSector _observableIn value
    change observable = .selected at inSector
    subst observable
    simp [predictionlessContext]
  · intro equivalent
    obtain ⟨_observable, _value, _inSector, _observableIn,
        leftPrediction, _rightPrediction⟩ := equivalent.1
    exact TwoDescriptions.noConfusion leftPrediction.1

def describedButPredictionless :
    EmpiricalContext
      PhysicalSystem TwoDescriptions TestRegime
        ObservableQuantity ObservedValue where
  observableIn := fun observable regime =>
    (observable = .selected /\ regime = .declared) \/
      (observable = .omitted /\ regime = .excluded)
  predicts := fun description observable value =>
    description = .second /\ observable = .omitted /\
      value = .alternative
  describes := fun description system regime =>
    (description = .first /\ system = .selected /\
      regime = .declared) \/
      (description = .second /\ system = .control /\
        regime = .excluded)
  obtains := fun system observable value =>
    system = .control /\ observable = .omitted /\
      value = .alternative

theorem predictionless_selected_description_retains_an_adequate_control :
    describedButPredictionless.describes .first .selected .declared /\
      Not (describedButPredictionless.predicts
        .first .selected .actual) /\
      Not (describedButPredictionless.obtains
        .selected .selected .actual) /\
      describedButPredictionless.EmpiricallyAdequate
        .second .control .excluded omittedObservable := by
  simp [EmpiricalContext.EmpiricallyAdequate,
    PredictionContext.ActivePredictionSectorAt,
    describedButPredictionless, omittedObservable]

theorem description_and_vacuous_outcome_agreement_do_not_establish_empirical_adequacy :
    describedButPredictionless.describes .first .selected .declared /\
      (∀ observable,
        selectedObservable observable ->
          describedButPredictionless.observableIn observable .declared ->
            ∀ value,
              describedButPredictionless.predicts .first observable value ↔
                describedButPredictionless.obtains
                  .selected observable value) /\
      Not (describedButPredictionless.EmpiricallyAdequate
        .first .selected .declared selectedObservable) := by
  refine
    ⟨predictionless_selected_description_retains_an_adequate_control.1,
      ?_, ?_⟩
  · intro observable inSector _observableIn value
    change observable = .selected at inSector
    subst observable
    simp [describedButPredictionless]
  · intro adequate
    obtain ⟨_observable, _value, _inSector, _observableIn, prediction⟩ :=
      adequate.2.1
    exact TwoDescriptions.noConfusion prediction.1

def isomorphicButPhysicallyDistinct :
    InterpretationContext TwoDescriptions MathematicalModel TestRegime where
  modelOf
    | .first => .first
    | .second => .second
  mathematicallyIsomorphic := fun left right =>
    (left = .first /\ right = .second) \/
      (left = .second /\ right = .first) \/ left = right
  physicallyEquivalent := fun left right regime =>
    left = right /\ regime = .declared

theorem isomorphic_models_distinguish_representatives_and_physical_equivalence :
    isomorphicButPhysicallyDistinct.modelOf .first = .first /\
      isomorphicButPhysicallyDistinct.modelOf .second = .second /\
      isomorphicButPhysicallyDistinct.modelOf .first ≠
        isomorphicButPhysicallyDistinct.modelOf .second /\
      isomorphicButPhysicallyDistinct.mathematicallyIsomorphic
        .first .second /\
      isomorphicButPhysicallyDistinct.mathematicallyIsomorphic
        .first .first /\
      Not (isomorphicButPhysicallyDistinct.physicallyEquivalent
        .first .second .declared) /\
      isomorphicButPhysicallyDistinct.physicallyEquivalent
        .first .first .declared /\
      Not (isomorphicButPhysicallyDistinct.physicallyEquivalent
        .first .first .excluded) := by
  simp [isomorphicButPhysicallyDistinct]

theorem models_are_isomorphic :
    isomorphicButPhysicallyDistinct.mathematicallyIsomorphic
      (isomorphicButPhysicallyDistinct.modelOf .first)
      (isomorphicButPhysicallyDistinct.modelOf .second) :=
  isomorphic_models_distinguish_representatives_and_physical_equivalence.2.2.2.1

theorem descriptions_are_not_physically_equivalent :
    Not (isomorphicButPhysicallyDistinct.physicallyEquivalent
      .first .second .declared) :=
  isomorphic_models_distinguish_representatives_and_physical_equivalence.2.2.2.2.2.1

theorem mathematical_isomorphism_does_not_force_physical_equivalence :
    exists (context :
        InterpretationContext TwoDescriptions MathematicalModel TestRegime)
        (left right : TwoDescriptions) (regime : TestRegime),
      context.mathematicallyIsomorphic
          (context.modelOf left) (context.modelOf right) /\
        Not (context.physicallyEquivalent left right regime) :=
  ⟨isomorphicButPhysicallyDistinct, .first, .second, .declared,
    models_are_isomorphic, descriptions_are_not_physically_equivalent⟩

inductive ApproximationDescription where
  | narrow
  | broad
deriving DecidableEq

inductive ApproximationValue where
  | retained
  | extra
deriving DecidableEq

inductive ApproximationAccuracy where
  | exact
  | coarse
deriving DecidableEq

def agreesAtAccuracy :
    ApproximationAccuracy -> ApproximationValue -> ApproximationValue -> Prop :=
  fun accuracy approximation target =>
    (accuracy = .exact /\ approximation = target) \/
      (accuracy = .coarse /\ approximation = .retained)

def directionalPredictionContext :
    PredictionContext
      ApproximationDescription TestRegime
        ObservableQuantity ApproximationValue where
  observableIn := fun observable regime =>
    (observable = .selected /\ regime = .declared) \/
      (observable = .omitted /\ regime = .excluded)
  predicts
    | .narrow, observable, value =>
        observable = .selected /\ value = .retained
    | .broad, observable, value =>
        (observable = .selected /\
          (value = .retained \/ value = .extra)) \/
          (observable = .omitted /\ value = .retained)

theorem directional_prediction_distinguishes_observables_values_and_accuracy :
    directionalPredictionContext.observableIn .selected .declared /\
      Not (directionalPredictionContext.observableIn
        .omitted .declared) /\
      directionalPredictionContext.predicts .narrow .selected .retained /\
      Not (directionalPredictionContext.predicts
        .narrow .selected .extra) /\
      directionalPredictionContext.predicts .broad .selected .retained /\
      directionalPredictionContext.predicts .broad .selected .extra /\
      directionalPredictionContext.predicts .broad .omitted .retained /\
      agreesAtAccuracy .exact .retained .retained /\
      Not (agreesAtAccuracy .exact .retained .extra) /\
      agreesAtAccuracy .coarse .retained .extra := by
  simp [directionalPredictionContext, agreesAtAccuracy]

theorem broad_approximates_narrow :
    directionalPredictionContext.Approximates
      agreesAtAccuracy
      .broad .narrow .declared selectedObservable .exact := by
  intro observable inSector _observableIn targetValue targetPrediction
  change observable = .selected at inSector
  subst observable
  refine ⟨targetValue, ?_, ?_⟩
  · exact Or.inl ⟨rfl, Or.inl targetPrediction.2⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem narrow_does_not_approximate_broad :
    Not (directionalPredictionContext.Approximates
      agreesAtAccuracy
      .narrow .broad .declared selectedObservable .exact) := by
  intro approximation
  obtain ⟨value, narrowPrediction, agreement⟩ :=
    approximation .selected rfl (Or.inl ⟨rfl, rfl⟩)
      .extra (Or.inl ⟨rfl, Or.inr rfl⟩)
  have retained : value = .retained := narrowPrediction.2
  have extra : value = .extra := by
    simpa [agreesAtAccuracy] using agreement
  rw [retained] at extra
  cases extra

theorem approximation_is_not_generally_symmetric :
    directionalPredictionContext.Approximates
        agreesAtAccuracy
        .broad .narrow .declared selectedObservable .exact /\
      Not (directionalPredictionContext.Approximates
        agreesAtAccuracy
        .narrow .broad .declared selectedObservable .exact) :=
  ⟨broad_approximates_narrow, narrow_does_not_approximate_broad⟩

end Countermodels

end PhysicsLogic.Philosophy.Representation
