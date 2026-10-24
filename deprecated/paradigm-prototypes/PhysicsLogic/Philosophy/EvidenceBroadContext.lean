/-!
# Evidence, Confirmation, and Underdetermination

Evidence for a model, evidence for a theory, truth, robustness,
discrimination, and underdetermination are represented separately. Transfer
between model support and theory support requires an explicit bridge.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Evidence

universe uTheory uModel uEvidence uRegime

structure EvidenceSupportContext
    (Theory : Type uTheory) (Model : Type uModel)
    (Evidence : Type uEvidence) (Regime : Type uRegime) where
  modelOf : Model → Theory → Prop
  accessible : Evidence → Regime → Prop
  obtains : Evidence → Regime → Prop
  supportsModel : Evidence → Model → Regime → Prop
  supportsTheory : Evidence → Theory → Regime → Prop

variable
  {Theory : Type uTheory} {Model : Type uModel}
  {Evidence : Type uEvidence} {Regime : Type uRegime}

def EvidenceSupportContext.SupportsModel
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (evidence : Evidence) (model : Model) (regime : Regime) : Prop :=
  context.accessible evidence regime ∧
    context.obtains evidence regime ∧
      context.supportsModel evidence model regime

def EvidenceSupportContext.SupportsTheory
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (evidence : Evidence) (theory : Theory) (regime : Regime) : Prop :=
  context.accessible evidence regime ∧
    context.obtains evidence regime ∧
      context.supportsTheory evidence theory regime

def EvidenceSupportContext.ModelEvidenceTransfersToTheory
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (regime : Regime) : Prop :=
  context.modelOf model theory ∧
    ∀ evidence,
      context.SupportsModel evidence model regime →
        context.SupportsTheory evidence theory regime

theorem support_for_model_reaches_theory_only_through_explicit_transfer
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (evidence : Evidence) (regime : Regime)
    (modelSupport : context.SupportsModel evidence model regime)
    (transfer :
      context.ModelEvidenceTransfersToTheory model theory regime) :
    context.SupportsTheory evidence theory regime :=
  transfer.2 evidence modelSupport

structure EvidenceContext
    (Theory : Type uTheory) (Model : Type uModel)
    (Evidence : Type uEvidence) (Regime : Type uRegime) where
  modelOf : Model → Theory → Prop
  accessible : Evidence → Regime → Prop
  obtains : Evidence → Regime → Prop
  supportsModel : Evidence → Model → Regime → Prop
  supportsTheory : Evidence → Theory → Regime → Prop
  rulesOutModel : Evidence → Model → Regime → Prop
  independent : Evidence → Evidence → Prop
  trueTheory : Theory → Prop

variable
  {Theory : Type uTheory} {Model : Type uModel}
  {Evidence : Type uEvidence} {Regime : Type uRegime}

def EvidenceContext.toEvidenceSupportContext
    (context : EvidenceContext Theory Model Evidence Regime) :
    EvidenceSupportContext Theory Model Evidence Regime where
  modelOf := context.modelOf
  accessible := context.accessible
  obtains := context.obtains
  supportsModel := context.supportsModel
  supportsTheory := context.supportsTheory

def EvidenceContext.SupportsModel
    (context : EvidenceContext Theory Model Evidence Regime)
    (evidence : Evidence) (model : Model) (regime : Regime) : Prop :=
  context.accessible evidence regime ∧
    context.obtains evidence regime ∧
      context.supportsModel evidence model regime

def EvidenceContext.SupportsTheory
    (context : EvidenceContext Theory Model Evidence Regime)
    (evidence : Evidence) (theory : Theory) (regime : Regime) : Prop :=
  context.accessible evidence regime ∧
    context.obtains evidence regime ∧
      context.supportsTheory evidence theory regime

def EvidenceContext.ModelEvidenceTransfersToTheory
    (context : EvidenceContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (regime : Regime) : Prop :=
  context.modelOf model theory ∧
    ∀ evidence,
      context.SupportsModel evidence model regime →
        context.SupportsTheory evidence theory regime

theorem full_context_model_support_is_support_context_model_support
    (context : EvidenceContext Theory Model Evidence Regime)
    (evidence : Evidence) (model : Model) (regime : Regime) :
    context.SupportsModel evidence model regime ↔
      context.toEvidenceSupportContext.SupportsModel
        evidence model regime :=
  Iff.rfl

theorem full_context_theory_support_is_support_context_theory_support
    (context : EvidenceContext Theory Model Evidence Regime)
    (evidence : Evidence) (theory : Theory) (regime : Regime) :
    context.SupportsTheory evidence theory regime ↔
      context.toEvidenceSupportContext.SupportsTheory
        evidence theory regime :=
  Iff.rfl

theorem full_context_transfer_is_support_context_transfer
    (context : EvidenceContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (regime : Regime) :
    context.ModelEvidenceTransfersToTheory model theory regime ↔
      context.toEvidenceSupportContext.ModelEvidenceTransfersToTheory
        model theory regime :=
  Iff.rfl

def EvidenceContext.RobustlySupports
    (context : EvidenceContext Theory Model Evidence Regime)
    (model : Model) (regime : Regime) : Prop :=
  ∃ first second,
    first ≠ second ∧
      context.independent first second ∧
        context.SupportsModel first model regime ∧
          context.SupportsModel second model regime

def EvidenceContext.ObtainedEvidenceExistsAt
    (context : EvidenceContext Theory Model Evidence Regime)
    (regime : Regime) : Prop :=
  ∃ evidence,
    context.accessible evidence regime ∧
      context.obtains evidence regime

def EvidenceContext.SharedSupportingEvidenceExistsAt
    (context : EvidenceContext Theory Model Evidence Regime)
    (left right : Model) (regime : Regime) : Prop :=
  ∃ evidence,
    context.SupportsModel evidence left regime ∧
      context.SupportsModel evidence right regime

/-- Agreement of model support across accessible evidence; possibly vacuous. -/
def EvidenceContext.SupportAgreementLaw
    (context : EvidenceContext Theory Model Evidence Regime)
    (left right : Model) (regime : Regime) : Prop :=
  ∀ evidence,
    context.accessible evidence regime →
      (context.SupportsModel evidence left regime ↔
        context.SupportsModel evidence right regime)

/--
Two distinct models are empirically underdetermined in a regime only when
some accessible obtained evidence supports both and all accessible evidence
has the same support status for both models.
-/
def EvidenceContext.EmpiricallyUnderdetermined
    (context : EvidenceContext Theory Model Evidence Regime)
    (left right : Model) (regime : Regime) : Prop :=
  left ≠ right ∧
    context.SharedSupportingEvidenceExistsAt left right regime ∧
      context.SupportAgreementLaw left right regime

theorem empirical_underdetermination_contains_shared_support
    (context : EvidenceContext Theory Model Evidence Regime)
    (left right : Model) (regime : Regime)
    (underdetermined :
      context.EmpiricallyUnderdetermined left right regime) :
    context.SharedSupportingEvidenceExistsAt left right regime :=
  underdetermined.2.1

theorem empirical_underdetermination_contains_obtained_evidence
    (context : EvidenceContext Theory Model Evidence Regime)
    (left right : Model) (regime : Regime)
    (underdetermined :
      context.EmpiricallyUnderdetermined left right regime) :
    context.ObtainedEvidenceExistsAt regime := by
  obtain ⟨evidence, leftSupport, _rightSupport⟩ :=
    underdetermined.2.1
  exact ⟨evidence, leftSupport.1, leftSupport.2.1⟩

def EvidenceContext.Discriminates
    (context : EvidenceContext Theory Model Evidence Regime)
    (evidence : Evidence) (left right : Model) (regime : Regime) : Prop :=
  (context.SupportsModel evidence left regime ∧
      ¬context.SupportsModel evidence right regime) ∨
    (context.SupportsModel evidence right regime ∧
      ¬context.SupportsModel evidence left regime)

theorem model_evidence_supports_theory_through_explicit_transfer
    (context : EvidenceContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (evidence : Evidence) (regime : Regime)
    (modelSupport : context.SupportsModel evidence model regime)
    (transfer :
      context.ModelEvidenceTransfersToTheory model theory regime) :
    context.SupportsTheory evidence theory regime :=
  transfer.2 evidence modelSupport

theorem discriminating_evidence_excludes_empirical_underdetermination
    (context : EvidenceContext Theory Model Evidence Regime)
    (evidence : Evidence) (left right : Model) (regime : Regime)
    (discriminates : context.Discriminates evidence left right regime) :
    ¬context.EmpiricallyUnderdetermined left right regime := by
  intro underdetermined
  rcases discriminates with leftSupported | rightSupported
  · have equivalence :=
      underdetermined.2.2 evidence leftSupported.1.1
    exact leftSupported.2 (equivalence.1 leftSupported.1)
  · have equivalence :=
      underdetermined.2.2 evidence rightSupported.1.1
    exact rightSupported.2 (equivalence.2 rightSupported.1)

namespace Countermodels

def supportedModelWithoutSupportTransfer :
    EvidenceSupportContext Unit Unit Unit Unit where
  modelOf := fun _ _ => True
  accessible := fun _ _ => True
  obtains := fun _ _ => True
  supportsModel := fun _ _ _ => True
  supportsTheory := fun _ _ _ => False

theorem model_support_without_transfer_does_not_reach_theory :
    supportedModelWithoutSupportTransfer.SupportsModel () () () ∧
      ¬supportedModelWithoutSupportTransfer.SupportsTheory () () () ∧
      ¬supportedModelWithoutSupportTransfer.ModelEvidenceTransfersToTheory
        () () () := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_⟩
  · intro support
    exact support.2.2
  · intro transfer
    exact transfer.2 () ⟨trivial, trivial, trivial⟩ |>.2.2

def modelSupportedWithoutTheorySupport :
    EvidenceContext Unit Unit Unit Unit where
  modelOf := fun _ _ => True
  accessible := fun _ _ => True
  obtains := fun _ _ => True
  supportsModel := fun _ _ _ => True
  supportsTheory := fun _ _ _ => False
  rulesOutModel := fun _ _ _ => False
  independent := fun _ _ => False
  trueTheory := fun _ => False

theorem evidence_supports_model :
    modelSupportedWithoutTheorySupport.SupportsModel () () () :=
  ⟨trivial, trivial, trivial⟩

theorem evidence_does_not_support_theory :
    ¬modelSupportedWithoutTheorySupport.SupportsTheory () () () := by
  intro support
  exact support.2.2

theorem evidence_for_model_does_not_automatically_support_theory :
    modelSupportedWithoutTheorySupport.SupportsModel () () () ∧
      ¬modelSupportedWithoutTheorySupport.SupportsTheory () () () :=
  ⟨evidence_supports_model, evidence_does_not_support_theory⟩

inductive EvidenceRoute where
  | analytic
  | numerical
deriving DecidableEq

def robustButFalse :
    EvidenceContext Unit Unit EvidenceRoute Unit where
  modelOf := fun _ _ => True
  accessible := fun _ _ => True
  obtains := fun _ _ => True
  supportsModel := fun _ _ _ => True
  supportsTheory := fun _ _ _ => True
  rulesOutModel := fun _ _ _ => False
  independent := fun left right => left ≠ right
  trueTheory := fun _ => False

theorem empirically_supported_theory_need_not_be_true :
    robustButFalse.SupportsTheory .analytic () () ∧
      ¬robustButFalse.trueTheory () :=
  ⟨⟨trivial, trivial, trivial⟩, id⟩

theorem independent_routes_robustly_support_model :
    robustButFalse.RobustlySupports () () := by
  refine ⟨.analytic, .numerical, ?_, ?_, ?_, ?_⟩
  · intro equality
    cases equality
  · intro equality
    cases equality
  · exact ⟨trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial, trivial⟩

theorem robust_support_does_not_entail_truth :
    robustButFalse.RobustlySupports () () ∧
      ¬robustButFalse.trueTheory () :=
  ⟨independent_routes_robustly_support_model, id⟩

inductive TestModel where
  | left
  | right
deriving DecidableEq

inductive TestEvidence where
  | current
  | later
deriving DecidableEq

inductive TestRegime where
  | present
  | future
deriving DecidableEq

def timeIndexedEvidence :
    EvidenceContext Unit TestModel TestEvidence TestRegime where
  modelOf := fun _ _ => True
  accessible
    | .current, .present => True
    | .later, .future => True
    | _, _ => False
  obtains := fun _ _ => True
  supportsModel
    | .current, _, .present => True
    | .later, .left, .future => True
    | _, _, _ => False
  supportsTheory := fun _ _ _ => False
  rulesOutModel := fun _ _ _ => False
  independent := fun left right => left ≠ right
  trueTheory := fun _ => False

theorem current_evidence_underdetermines_models :
    timeIndexedEvidence.EmpiricallyUnderdetermined
      .left .right .present := by
  refine ⟨?_, ?_, ?_⟩
  · intro equality
    cases equality
  · exact
      ⟨.current, ⟨trivial, trivial, trivial⟩,
        ⟨trivial, trivial, trivial⟩⟩
  · intro evidence accessible
    cases evidence with
    | current =>
        simp [EvidenceContext.SupportsModel, timeIndexedEvidence]
    | later =>
        exact False.elim accessible

theorem later_evidence_discriminates_models :
    timeIndexedEvidence.Discriminates .later .left .right .future := by
  left
  constructor
  · exact ⟨trivial, trivial, trivial⟩
  · intro support
    exact support.2.2

theorem present_underdetermination_can_be_broken_by_later_evidence :
    timeIndexedEvidence.EmpiricallyUnderdetermined
        .left .right .present ∧
      timeIndexedEvidence.Discriminates
        .later .left .right .future :=
  ⟨current_evidence_underdetermines_models,
    later_evidence_discriminates_models⟩

def noObtainedEvidence :
    EvidenceContext Unit TestModel Unit Unit where
  modelOf := fun _ _ => True
  accessible := fun _ _ => False
  obtains := fun _ _ => False
  supportsModel := fun _ _ _ => False
  supportsTheory := fun _ _ _ => False
  rulesOutModel := fun _ _ _ => False
  independent := fun _ _ => False
  trueTheory := fun _ => False

theorem empty_evidence_agreement_does_not_establish_empirical_underdetermination :
    TestModel.left ≠ TestModel.right ∧
      noObtainedEvidence.SupportAgreementLaw .left .right () ∧
        ¬noObtainedEvidence.EmpiricallyUnderdetermined
          .left .right () := by
  refine ⟨?_, ?_, ?_⟩
  · intro equality
    cases equality
  · intro evidence accessible
    exact False.elim accessible
  · intro underdetermined
    obtain ⟨_evidence, leftSupport, _rightSupport⟩ := underdetermined.2.1
    exact leftSupport.1

end Countermodels

end PhysicsLogic.Philosophy.Evidence
