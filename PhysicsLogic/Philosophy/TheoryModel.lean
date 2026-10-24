/-!
# Theories, Models, Worlds, and Dual Descriptions

Model-level consequence, theory-level consequence, and truth about a physical
world are different relations.  Observable transfer across dual descriptions
also requires an explicit, scoped dictionary.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.TheoryModel

universe uWorld uTheory uModel uClaim uRegime

structure TheoryModelContext
    (World : Type uWorld) (Theory : Type uTheory) (Model : Type uModel)
    (Claim : Type uClaim) (Regime : Type uRegime) where
  modelOf : Model → Theory → Prop
  represents : Model → World → Regime → Prop
  modelEntails : Model → Claim → Regime → Prop
  theoryEntails : Theory → Claim → Regime → Prop
  trueIn : World → Claim → Regime → Prop

variable
  {World : Type uWorld} {Theory : Type uTheory} {Model : Type uModel}
  {Claim : Type uClaim} {Regime : Type uRegime}

/-- A model-to-theory interpretation law. It does not assert that the model
has produced a conclusion; use `GroundedModelConclusionAt` for that. -/
def TheoryModelContext.ModelConclusionsTransferToTheory
    (context : TheoryModelContext World Theory Model Claim Regime)
    (model : Model) (theory : Theory) (regime : Regime) : Prop :=
  context.modelOf model theory ∧
    ∀ claim,
      context.modelEntails model claim regime →
        context.theoryEntails theory claim regime

/-- A model-to-world interpretation law. It does not assert that the model
has produced a conclusion; use `GroundedModelConclusionAt` for that. -/
def TheoryModelContext.ModelConclusionsAreWorldSound
    (context : TheoryModelContext World Theory Model Claim Regime)
    (model : Model) (world : World) (regime : Regime) : Prop :=
  context.represents model world regime ∧
    ∀ claim,
      context.modelEntails model claim regime →
        context.trueIn world claim regime

/-- One concrete model conclusion together with the two bridges needed to
interpret it as a theory claim and a claim about the represented world. -/
def TheoryModelContext.GroundedModelConclusionAt
    (context : TheoryModelContext World Theory Model Claim Regime)
    (model : Model) (theory : Theory) (world : World)
    (claim : Claim) (regime : Regime) : Prop :=
  context.modelEntails model claim regime ∧
    context.ModelConclusionsTransferToTheory model theory regime ∧
      context.ModelConclusionsAreWorldSound model world regime

theorem model_conclusion_transfers_to_theory_through_soundness_bridge
    (context : TheoryModelContext World Theory Model Claim Regime)
    (model : Model) (theory : Theory) (claim : Claim) (regime : Regime)
    (conclusion : context.modelEntails model claim regime)
    (transfer :
      context.ModelConclusionsTransferToTheory model theory regime) :
    context.theoryEntails theory claim regime :=
  transfer.2 claim conclusion

theorem model_conclusion_transfers_to_world_through_representation_bridge
    (context : TheoryModelContext World Theory Model Claim Regime)
    (model : Model) (world : World) (claim : Claim) (regime : Regime)
    (conclusion : context.modelEntails model claim regime)
    (sound :
      context.ModelConclusionsAreWorldSound model world regime) :
    context.trueIn world claim regime :=
  sound.2 claim conclusion

theorem grounded_model_conclusion_is_theory_and_world_sound
    (context : TheoryModelContext World Theory Model Claim Regime)
    (model : Model) (theory : Theory) (world : World)
    (claim : Claim) (regime : Regime)
    (grounded :
      context.GroundedModelConclusionAt
        model theory world claim regime) :
    context.theoryEntails theory claim regime ∧
      context.trueIn world claim regime :=
  ⟨grounded.2.1.2 claim grounded.1,
    grounded.2.2.2 claim grounded.1⟩

universe uDescription uFeature

structure ComparativeContext
    (Description : Type uDescription) (Feature : Type uFeature)
    (Regime : Type uRegime) where
  hasFeature : Description → Feature → Regime → Prop
  physicallyEquivalent : Description → Description → Regime → Prop

variable
  {Description : Type uDescription} {Feature : Type uFeature}

/-- Agreement on an inhabited selected family of features. -/
def ComparativeContext.AgreesOn
    (context : ComparativeContext Description Feature Regime)
    (left right : Description) (regime : Regime)
    (selected : Feature → Prop) : Prop :=
  (∃ feature, selected feature) ∧
    ∀ feature,
      selected feature →
        (context.hasFeature left feature regime ↔
          context.hasFeature right feature regime)

def ComparativeContext.FeatureAgreementDeterminesEquivalence
    (context : ComparativeContext Description Feature Regime)
    (selected : Feature → Prop) : Prop :=
  ∀ left right regime,
    context.AgreesOn left right regime selected →
      context.physicallyEquivalent left right regime

theorem feature_agreement_yields_equivalence_only_through_bridge
    (context : ComparativeContext Description Feature Regime)
    (left right : Description) (regime : Regime)
    (selected : Feature → Prop)
    (agreement : context.AgreesOn left right regime selected)
    (bridge : context.FeatureAgreementDeterminesEquivalence selected) :
    context.physicallyEquivalent left right regime :=
  bridge left right regime agreement

universe uObservable uValue

structure DualityContext
    (Description : Type uDescription) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime) where
  observableIn : Description → Observable → Regime → Prop
  predicts : Description → Observable → Value → Regime → Prop
  translateObservable :
    Description → Description → Observable → Observable
  physicallyDual : Description → Description → Regime → Prop

variable {Observable : Type uObservable} {Value : Type uValue}

/-- A scoped dictionary with at least one selected source observable. -/
def DualityContext.DictionaryTotalAt
    (context : DualityContext Description Observable Value Regime)
    (left right : Description) (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  (∃ observable,
      sector observable ∧ context.observableIn left observable regime) ∧
    ∀ observable,
      sector observable →
        context.observableIn left observable regime →
          context.observableIn right
            (context.translateObservable left right observable) regime

def DualityContext.DualityPreservesPredictionsAt
    (context : DualityContext Description Observable Value Regime)
    (left right : Description) (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  context.physicallyDual left right regime →
    ∀ observable,
      sector observable →
        context.observableIn left observable regime →
          ∀ value,
            context.predicts left observable value regime ↔
              context.predicts right
                (context.translateObservable left right observable)
                value regime

/-- Prediction agreement on an inhabited selected source-observable sector. -/
def DualityContext.MappedEmpiricalAgreementAt
    (context : DualityContext Description Observable Value Regime)
    (left right : Description) (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  (∃ observable,
      sector observable ∧ context.observableIn left observable regime) ∧
    ∀ observable,
      sector observable →
        context.observableIn left observable regime →
          context.observableIn right
              (context.translateObservable left right observable) regime ∧
            ∀ value,
              context.predicts left observable value regime ↔
                context.predicts right
                  (context.translateObservable left right observable)
                  value regime

theorem exact_duality_with_total_dictionary_yields_mapped_agreement
    (context : DualityContext Description Observable Value Regime)
    (left right : Description) (regime : Regime)
    (sector : Observable → Prop)
    (duality : context.physicallyDual left right regime)
    (total : context.DictionaryTotalAt left right regime sector)
    (preserves :
      context.DualityPreservesPredictionsAt left right regime sector) :
    context.MappedEmpiricalAgreementAt left right regime sector := by
  refine ⟨total.1, ?_⟩
  intro observable selected observableIn
  exact
    ⟨total.2 observable selected observableIn,
      preserves duality observable selected observableIn⟩

namespace Countermodels

inductive TestWorld where
  | physical
  | alternate
deriving DecidableEq

inductive TestTheory where
  | selected
  | control
deriving DecidableEq

inductive TestModel where
  | selected
  | control
deriving DecidableEq

inductive TestClaim where
  | selected
  | control
deriving DecidableEq

inductive TestRegime where
  | declared
  | excluded
deriving DecidableEq

inductive TestDescription where
  | first
  | second
deriving DecidableEq

inductive TestFeature where
  | shared
  | distinguishing
deriving DecidableEq

inductive TestObservable where
  | selected
  | omitted
deriving DecidableEq

inductive TestValue where
  | predicted
  | alternative
deriving DecidableEq

def modelResultDoesNotTransfer :
    TheoryModelContext TestWorld TestTheory TestModel TestClaim TestRegime where
  modelOf := fun model theory =>
    (model = .selected /\ theory = .selected) \/
      (model = .control /\ theory = .control)
  represents := fun model world regime =>
    (model = .selected /\ world = .physical /\ regime = .declared) \/
      (model = .control /\ world = .alternate /\ regime = .excluded)
  modelEntails := fun model claim regime =>
    (model = .selected /\ claim = .selected /\ regime = .declared) \/
      (model = .control /\ claim = .control /\ regime = .excluded)
  theoryEntails := fun theory claim regime =>
    theory = .control /\ claim = .control /\ regime = .excluded
  trueIn := fun world claim regime =>
    world = .alternate /\ claim = .control /\ regime = .excluded

theorem model_theory_and_world_distinguish_claims_and_regimes :
    modelResultDoesNotTransfer.modelOf .selected .selected /\
      Not (modelResultDoesNotTransfer.modelOf .selected .control) /\
      modelResultDoesNotTransfer.represents .selected .physical .declared /\
      Not (modelResultDoesNotTransfer.represents
        .selected .alternate .declared) /\
      modelResultDoesNotTransfer.modelEntails
        .selected .selected .declared /\
      Not (modelResultDoesNotTransfer.modelEntails
        .selected .control .declared) /\
      modelResultDoesNotTransfer.theoryEntails
        .control .control .excluded /\
      Not (modelResultDoesNotTransfer.theoryEntails
        .selected .selected .declared) /\
      modelResultDoesNotTransfer.trueIn .alternate .control .excluded /\
      Not (modelResultDoesNotTransfer.trueIn
        .physical .selected .declared) := by
  simp [modelResultDoesNotTransfer]

theorem model_has_conclusion :
    modelResultDoesNotTransfer.modelEntails
      .selected .selected .declared :=
  model_theory_and_world_distinguish_claims_and_regimes.2.2.2.2.1

theorem containing_theory_lacks_conclusion :
    Not (modelResultDoesNotTransfer.theoryEntails
      .selected .selected .declared) :=
  model_theory_and_world_distinguish_claims_and_regimes.2.2.2.2.2.2.2.1

theorem represented_world_lacks_conclusion :
    Not (modelResultDoesNotTransfer.trueIn
      .physical .selected .declared) :=
  model_theory_and_world_distinguish_claims_and_regimes.2.2.2.2.2.2.2.2.2

theorem model_consequence_does_not_automatically_transfer :
    modelResultDoesNotTransfer.modelEntails
        .selected .selected .declared /\
      Not (modelResultDoesNotTransfer.theoryEntails
        .selected .selected .declared) /\
      Not (modelResultDoesNotTransfer.trueIn
        .physical .selected .declared) :=
  ⟨model_has_conclusion, containing_theory_lacks_conclusion,
    represented_world_lacks_conclusion⟩

def conclusionFreeBridges :
    TheoryModelContext TestWorld TestTheory TestModel TestClaim TestRegime where
  modelOf := fun model theory =>
    (model = .selected /\ theory = .selected) \/
      (model = .control /\ theory = .control)
  represents := fun model world regime =>
    (model = .selected /\ world = .physical /\ regime = .declared) \/
      (model = .control /\ world = .alternate /\ regime = .excluded)
  modelEntails := fun model claim regime =>
    model = .control /\ claim = .control /\ regime = .excluded
  theoryEntails := fun theory claim regime =>
    (theory = .selected /\ claim = .selected /\ regime = .declared) \/
      (theory = .control /\ claim = .control /\ regime = .excluded)
  trueIn := fun world claim regime =>
    (world = .physical /\ claim = .selected /\ regime = .declared) \/
      (world = .alternate /\ claim = .control /\ regime = .excluded)

theorem conclusion_free_selected_bridges_preserve_a_control_conclusion :
    conclusionFreeBridges.modelOf .selected .selected /\
      conclusionFreeBridges.represents .selected .physical .declared /\
      conclusionFreeBridges.theoryEntails
        .selected .selected .declared /\
      conclusionFreeBridges.trueIn .physical .selected .declared /\
      Not (conclusionFreeBridges.modelEntails
        .selected .selected .declared) /\
      conclusionFreeBridges.GroundedModelConclusionAt
        .control .control .alternate .control .excluded := by
  simp [TheoryModelContext.GroundedModelConclusionAt,
    TheoryModelContext.ModelConclusionsTransferToTheory,
    TheoryModelContext.ModelConclusionsAreWorldSound,
    conclusionFreeBridges]

theorem bridge_laws_can_hold_without_a_grounded_model_conclusion :
    conclusionFreeBridges.ModelConclusionsTransferToTheory
        .selected .selected .declared /\
      conclusionFreeBridges.ModelConclusionsAreWorldSound
        .selected .physical .declared /\
        Not (exists claim,
          conclusionFreeBridges.GroundedModelConclusionAt
            .selected .selected .physical claim .declared) := by
  have distinctions :=
    conclusion_free_selected_bridges_preserve_a_control_conclusion
  refine ⟨⟨distinctions.1, ?_⟩, ⟨distinctions.2.1, ?_⟩, ?_⟩
  · intro _claim conclusion
    exact TestModel.noConfusion conclusion.1
  · intro _claim conclusion
    exact TestModel.noConfusion conclusion.1
  · rintro ⟨_claim, conclusion, _transfer, _sound⟩
    exact TestModel.noConfusion conclusion.1

def featureMatchedButDistinct :
    ComparativeContext TestDescription TestFeature TestRegime where
  hasFeature := fun description feature regime =>
    regime = .declared /\
      (feature = .shared \/
        (description = .first /\ feature = .distinguishing))
  physicallyEquivalent := fun left right regime =>
    left = right /\ regime = .declared

def selectedSharedFeature : TestFeature -> Prop :=
  fun feature => feature = .shared

theorem selected_features_distinguish_shared_and_unselected_behavior :
    featureMatchedButDistinct.hasFeature .first .shared .declared /\
      featureMatchedButDistinct.hasFeature .second .shared .declared /\
      featureMatchedButDistinct.hasFeature
        .first .distinguishing .declared /\
      Not (featureMatchedButDistinct.hasFeature
        .second .distinguishing .declared) /\
      selectedSharedFeature .shared /\
      Not (selectedSharedFeature .distinguishing) /\
      featureMatchedButDistinct.physicallyEquivalent
        .first .first .declared /\
      Not (featureMatchedButDistinct.physicallyEquivalent
        .first .second .declared) := by
  simp [featureMatchedButDistinct, selectedSharedFeature]

theorem all_selected_features_agree :
    featureMatchedButDistinct.AgreesOn
      .first .second .declared selectedSharedFeature := by
  simp [ComparativeContext.AgreesOn,
    featureMatchedButDistinct, selectedSharedFeature]

theorem matched_features_do_not_force_physical_equivalence :
    featureMatchedButDistinct.AgreesOn
        .first .second .declared selectedSharedFeature /\
      Not (featureMatchedButDistinct.physicallyEquivalent
        .first .second .declared) := by
  constructor
  · exact all_selected_features_agree
  · exact selected_features_distinguish_shared_and_unselected_behavior.2.2.2.2.2.2.2

theorem empty_feature_selection_does_not_establish_agreement :
    Not (featureMatchedButDistinct.AgreesOn
      .first .second .declared (fun _ => False)) := by
  rintro ⟨⟨_feature, selected⟩, _agreement⟩
  exact selected

def emptySectorDuality :
    DualityContext TestDescription TestObservable TestValue TestRegime where
  observableIn := fun description observable regime =>
    regime = .declared /\
      ((description = .first /\ observable = .selected) \/
        (description = .second /\ observable = .selected))
  predicts := fun description observable value regime =>
    (description = .first /\ observable = .selected /\
      value = .predicted /\ regime = .declared) \/
      (description = .second /\ observable = .selected /\
        value = .predicted /\ regime = .declared)
  translateObservable := fun _ _ observable => observable
  physicallyDual := fun left right regime =>
    left = .first /\ right = .second /\ regime = .declared

def selectedObservable : TestObservable -> Prop :=
  fun observable => observable = .selected

theorem nonempty_duality_dictionary_distinguishes_observables_and_values :
    emptySectorDuality.observableIn .first .selected .declared /\
      emptySectorDuality.observableIn .second .selected .declared /\
      Not (emptySectorDuality.observableIn .first .omitted .declared) /\
      emptySectorDuality.predicts
        .first .selected .predicted .declared /\
      emptySectorDuality.predicts
        .second .selected .predicted .declared /\
      Not (emptySectorDuality.predicts
        .second .selected .alternative .declared) /\
      emptySectorDuality.physicallyDual .first .second .declared /\
      emptySectorDuality.DictionaryTotalAt
        .first .second .declared selectedObservable /\
      emptySectorDuality.MappedEmpiricalAgreementAt
        .first .second .declared selectedObservable := by
  simp [DualityContext.DictionaryTotalAt,
    DualityContext.MappedEmpiricalAgreementAt,
    emptySectorDuality, selectedObservable]

theorem empty_observable_sector_does_not_establish_mapped_agreement :
    Not (emptySectorDuality.MappedEmpiricalAgreementAt
      .first .second .declared (fun _ => False)) := by
  rintro ⟨⟨_observable, selected, _observableIn⟩, _agreement⟩
  exact selected

end Countermodels

end PhysicsLogic.Philosophy.TheoryModel
