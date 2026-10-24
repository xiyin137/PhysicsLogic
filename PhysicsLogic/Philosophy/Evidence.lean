/-!
# Evidence, Confirmation, and Underdetermination

Model support, transfer to theory support, independent-route robustness,
model exclusion, truth, and underdetermination are separate contracts. A
paper using one clause need not invent the relations needed by another.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Evidence

universe uTheory uModel uEvidence uRegime

/-- Accessible obtained evidence supporting a model in a declared regime. -/
structure ModelEvidenceContext
    (Model : Type uModel) (Evidence : Type uEvidence)
    (Regime : Type uRegime) where
  accessible : Evidence -> Regime -> Prop
  obtains : Evidence -> Regime -> Prop
  supportsModel : Evidence -> Model -> Regime -> Prop

variable
  {Theory : Type uTheory} {Model : Type uModel}
  {Evidence : Type uEvidence} {Regime : Type uRegime}

def ModelEvidenceContext.SupportsModel
    (context : ModelEvidenceContext Model Evidence Regime)
    (evidence : Evidence) (model : Model) (regime : Regime) : Prop :=
  context.accessible evidence regime /\
    context.obtains evidence regime /\
      context.supportsModel evidence model regime

def ModelEvidenceContext.ObtainedEvidenceExistsAt
    (context : ModelEvidenceContext Model Evidence Regime)
    (regime : Regime) : Prop :=
  exists evidence,
    context.accessible evidence regime /\ context.obtains evidence regime

def ModelEvidenceContext.SharedSupportingEvidenceExistsAt
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime) : Prop :=
  exists evidence,
    context.accessible evidence regime /\ context.obtains evidence regime /\
      context.supportsModel evidence left regime /\
        context.supportsModel evidence right regime

/-- Agreement of raw model support on accessible obtained evidence; possibly
vacuous. It says nothing about the support status of an unobtained result. -/
def ModelEvidenceContext.SupportAgreementLaw
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime) : Prop :=
  forall evidence,
    context.accessible evidence regime ->
      context.obtains evidence regime ->
        (context.supportsModel evidence left regime <->
          context.supportsModel evidence right regime)

/--
Two distinct models are empirically underdetermined only when some accessible
obtained evidence supports both and every accessible obtained result has the
same support status for both. This is not equivalence of all possible predictions.
-/
def ModelEvidenceContext.EmpiricallyUnderdetermined
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime) : Prop :=
  left ≠ right /\
    context.SharedSupportingEvidenceExistsAt left right regime /\
      context.SupportAgreementLaw left right regime

def ModelEvidenceContext.Discriminates
    (context : ModelEvidenceContext Model Evidence Regime)
    (evidence : Evidence) (left right : Model) (regime : Regime) : Prop :=
  (context.SupportsModel evidence left regime /\
      Not (context.SupportsModel evidence right regime)) \/
    (context.SupportsModel evidence right regime /\
      Not (context.SupportsModel evidence left regime))

theorem shared_support_iff_two_obtained_supports
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime) :
    context.SharedSupportingEvidenceExistsAt left right regime ↔
      ∃ evidence, context.SupportsModel evidence left regime ∧
        context.SupportsModel evidence right regime := by
  constructor
  · rintro ⟨evidence, accessible, obtained, leftSupport, rightSupport⟩
    exact ⟨evidence, ⟨accessible, obtained, leftSupport⟩, accessible, obtained, rightSupport⟩
  · rintro ⟨evidence, leftSupport, rightSupport⟩
    exact ⟨evidence, leftSupport.1, leftSupport.2.1, leftSupport.2.2, rightSupport.2.2⟩

theorem support_agreement_iff_obtained_support_equivalence
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime) :
    context.SupportAgreementLaw left right regime ↔
      ∀ evidence, context.accessible evidence regime →
        (context.SupportsModel evidence left regime ↔
          context.SupportsModel evidence right regime) := by
  constructor
  · intro agreement evidence accessible
    constructor
    · rintro ⟨_, obtained, support⟩
      exact ⟨accessible, obtained, (agreement evidence accessible obtained).mp support⟩
    · rintro ⟨_, obtained, support⟩
      exact ⟨accessible, obtained, (agreement evidence accessible obtained).mpr support⟩
  · intro agreement evidence accessible obtained
    constructor
    · intro support
      exact ((agreement evidence accessible).mp ⟨accessible, obtained, support⟩).2.2
    · intro support
      exact ((agreement evidence accessible).mpr ⟨accessible, obtained, support⟩).2.2

theorem empirical_underdetermination_iff_explicit_obtained_support
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime) :
    context.EmpiricallyUnderdetermined left right regime ↔
      left ≠ right ∧
        (∃ evidence, context.accessible evidence regime ∧ context.obtains evidence regime ∧
          context.supportsModel evidence left regime ∧ context.supportsModel evidence right regime) ∧
        (∀ evidence, context.accessible evidence regime → context.obtains evidence regime →
          (context.supportsModel evidence left regime ↔ context.supportsModel evidence right regime)) :=
  Iff.rfl

theorem empirical_underdetermination_contains_shared_support
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime)
    (underdetermined : context.EmpiricallyUnderdetermined left right regime) :
    context.SharedSupportingEvidenceExistsAt left right regime :=
  underdetermined.2.1

theorem empirical_underdetermination_contains_obtained_evidence
    (context : ModelEvidenceContext Model Evidence Regime)
    (left right : Model) (regime : Regime)
    (underdetermined : context.EmpiricallyUnderdetermined left right regime) :
    context.ObtainedEvidenceExistsAt regime := by
  obtain ⟨evidence, accessible, obtained, _leftSupport, _rightSupport⟩ := underdetermined.2.1
  exact ⟨evidence, accessible, obtained⟩

theorem discriminating_evidence_excludes_empirical_underdetermination
    (context : ModelEvidenceContext Model Evidence Regime)
    (evidence : Evidence) (left right : Model) (regime : Regime)
    (discriminates : context.Discriminates evidence left right regime) :
    Not (context.EmpiricallyUnderdetermined left right regime) := by
  intro underdetermined
  rcases discriminates with leftSupported | rightSupported
  · have equivalence := (support_agreement_iff_obtained_support_equivalence
      context left right regime).mp underdetermined.2.2 evidence leftSupported.1.1
    exact leftSupported.2 (equivalence.1 leftSupported.1)
  · have equivalence := (support_agreement_iff_obtained_support_equivalence
      context left right regime).mp underdetermined.2.2 evidence rightSupported.1.1
    exact rightSupported.2 (equivalence.2 rightSupported.1)

/-- Model support plus the exact extra relations needed for theory transfer. -/
structure EvidenceSupportContext
    (Theory : Type uTheory) (Model : Type uModel)
    (Evidence : Type uEvidence) (Regime : Type uRegime) where
  modelEvidence : ModelEvidenceContext Model Evidence Regime
  modelOf : Model -> Theory -> Prop
  supportsTheory : Evidence -> Theory -> Regime -> Prop

def EvidenceSupportContext.SupportsModel
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (evidence : Evidence) (model : Model) (regime : Regime) : Prop :=
  context.modelEvidence.SupportsModel evidence model regime

def EvidenceSupportContext.SupportsTheory
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (evidence : Evidence) (theory : Theory) (regime : Regime) : Prop :=
  context.modelEvidence.accessible evidence regime /\
    context.modelEvidence.obtains evidence regime /\
      context.supportsTheory evidence theory regime

def EvidenceSupportContext.ModelEvidenceTransfersToTheory
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (regime : Regime) : Prop :=
  context.modelOf model theory /\
    forall evidence,
      context.SupportsModel evidence model regime ->
        context.SupportsTheory evidence theory regime

theorem support_for_model_reaches_theory_only_through_explicit_transfer
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (evidence : Evidence) (regime : Regime)
    (modelSupport : context.SupportsModel evidence model regime)
    (transfer : context.ModelEvidenceTransfersToTheory model theory regime) :
    context.SupportsTheory evidence theory regime :=
  transfer.2 evidence modelSupport

theorem model_evidence_supports_theory_through_explicit_transfer
    (context : EvidenceSupportContext Theory Model Evidence Regime)
    (model : Model) (theory : Theory) (evidence : Evidence) (regime : Regime)
    (modelSupport : context.SupportsModel evidence model regime)
    (transfer : context.ModelEvidenceTransfersToTheory model theory regime) :
    context.SupportsTheory evidence theory regime :=
  support_for_model_reaches_theory_only_through_explicit_transfer
    context model theory evidence regime modelSupport transfer

/-- The exact extension needed to compare independent supporting routes. -/
structure RobustEvidenceContext
    (Model : Type uModel) (Evidence : Type uEvidence)
    (Regime : Type uRegime) where
  modelEvidence : ModelEvidenceContext Model Evidence Regime
  independent : Evidence -> Evidence -> Prop

def RobustEvidenceContext.SupportsModel
    (context : RobustEvidenceContext Model Evidence Regime)
    (evidence : Evidence) (model : Model) (regime : Regime) : Prop :=
  context.modelEvidence.SupportsModel evidence model regime

def RobustEvidenceContext.RobustlySupports
    (context : RobustEvidenceContext Model Evidence Regime)
    (model : Model) (regime : Regime) : Prop :=
  exists first second,
    first ≠ second /\
      context.independent first second /\
        context.SupportsModel first model regime /\
          context.SupportsModel second model regime

/-- Model support plus an independently meaningful explicit-exclusion relation. -/
structure ModelExclusionContext
    (Model : Type uModel) (Evidence : Type uEvidence)
    (Regime : Type uRegime) where
  modelEvidence : ModelEvidenceContext Model Evidence Regime
  rulesOutModel : Evidence -> Model -> Regime -> Prop

def ModelExclusionContext.SupportsModel
    (context : ModelExclusionContext Model Evidence Regime)
    (evidence : Evidence) (model : Model) (regime : Regime) : Prop :=
  context.modelEvidence.SupportsModel evidence model regime

def ModelExclusionContext.Discriminates
    (context : ModelExclusionContext Model Evidence Regime)
    (evidence : Evidence) (left right : Model) (regime : Regime) : Prop :=
  context.modelEvidence.Discriminates evidence left right regime

namespace Countermodels

inductive TestTheory where
  | selected
  | control
deriving DecidableEq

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

inductive EvidenceRoute where
  | analytic
  | numerical
deriving DecidableEq

def supportedModelWithoutSupportTransfer :
    EvidenceSupportContext TestTheory TestModel TestEvidence TestRegime where
  modelEvidence :=
    { accessible := fun evidence regime =>
        (evidence = .current /\ regime = .present) \/
          (evidence = .later /\ regime = .future)
      obtains := fun evidence regime =>
        (evidence = .current /\ regime = .present) \/
          (evidence = .later /\ regime = .future)
      supportsModel := fun evidence model regime =>
        (evidence = .current /\ model = .left /\ regime = .present) \/
          (evidence = .later /\ model = .right /\ regime = .future) }
  modelOf := fun model theory =>
    (model = .left /\ theory = .selected) \/
      (model = .right /\ theory = .control)
  supportsTheory := fun evidence theory regime =>
    evidence = .later /\ theory = .control /\ regime = .future

theorem model_and_theory_support_distinguish_observations_and_targets :
    supportedModelWithoutSupportTransfer.SupportsModel
        .current .left .present /\
      supportedModelWithoutSupportTransfer.SupportsTheory
        .later .control .future /\
      Not (supportedModelWithoutSupportTransfer.SupportsTheory
        .current .selected .present) /\
      Not (supportedModelWithoutSupportTransfer.SupportsModel
        .current .right .present) /\
      supportedModelWithoutSupportTransfer.modelOf .left .selected /\
      Not (supportedModelWithoutSupportTransfer.modelOf .right .selected) := by
  simp [EvidenceSupportContext.SupportsModel,
    EvidenceSupportContext.SupportsTheory,
    ModelEvidenceContext.SupportsModel,
    supportedModelWithoutSupportTransfer]

theorem model_support_without_transfer_does_not_reach_theory :
    supportedModelWithoutSupportTransfer.SupportsModel
        .current .left .present /\
      Not (supportedModelWithoutSupportTransfer.SupportsTheory
        .current .selected .present) /\
      Not (supportedModelWithoutSupportTransfer.ModelEvidenceTransfersToTheory
        .left .selected .present) := by
  have distinctions :=
    model_and_theory_support_distinguish_observations_and_targets
  refine ⟨distinctions.1, distinctions.2.2.1, ?_⟩
  · intro transfer
    exact distinctions.2.2.1 (transfer.2 .current distinctions.1)

theorem evidence_for_model_does_not_automatically_support_theory :
    supportedModelWithoutSupportTransfer.SupportsModel
        .current .left .present /\
      Not (supportedModelWithoutSupportTransfer.SupportsTheory
        .current .selected .present) :=
  ⟨model_and_theory_support_distinguish_observations_and_targets.1,
    model_and_theory_support_distinguish_observations_and_targets.2.2.1⟩

def robustButFalse :
    RobustEvidenceContext TestModel EvidenceRoute TestRegime where
  modelEvidence :=
    { accessible := fun evidence regime =>
        (evidence = .analytic \/ evidence = .numerical) /\
          regime = .present
      obtains := fun evidence regime =>
        (evidence = .analytic \/ evidence = .numerical) /\
          regime = .present
      supportsModel := fun evidence model regime =>
        (evidence = .analytic \/ evidence = .numerical) /\
          model = .left /\ regime = .present }
  independent := fun first second =>
    (first = .analytic /\ second = .numerical) \/
      (first = .numerical /\ second = .analytic)

def theoryTrue : TestTheory -> Prop := fun theory => theory = .control

def supportedTheoryButFalse :
    EvidenceSupportContext TestTheory TestModel TestEvidence TestRegime where
  modelEvidence :=
    { accessible := fun evidence regime =>
        (evidence = .current /\ regime = .present) \/
          (evidence = .later /\ regime = .future)
      obtains := fun evidence regime =>
        (evidence = .current /\ regime = .present) \/
          (evidence = .later /\ regime = .future)
      supportsModel := fun evidence model regime =>
        (evidence = .current /\ model = .left /\ regime = .present) \/
          (evidence = .later /\ model = .right /\ regime = .future) }
  modelOf := fun model theory =>
    (model = .left /\ theory = .selected) \/
      (model = .right /\ theory = .control)
  supportsTheory := fun evidence theory regime =>
    (evidence = .current /\ theory = .selected /\ regime = .present) \/
      (evidence = .later /\ theory = .control /\ regime = .future)

theorem supported_theories_and_truth_distinguish_selected_and_control_cases :
    supportedTheoryButFalse.SupportsTheory .current .selected .present /\
      supportedTheoryButFalse.SupportsTheory .later .control .future /\
      theoryTrue .control /\
      Not (theoryTrue .selected) /\
      Not (supportedTheoryButFalse.SupportsTheory
        .current .control .present) := by
  simp [EvidenceSupportContext.SupportsTheory,
    supportedTheoryButFalse, theoryTrue]

theorem empirically_supported_theory_need_not_be_true :
    supportedTheoryButFalse.SupportsTheory .current .selected .present /\
      Not (theoryTrue .selected) :=
  ⟨supported_theories_and_truth_distinguish_selected_and_control_cases.1,
    supported_theories_and_truth_distinguish_selected_and_control_cases.2.2.2.1⟩

theorem robust_routes_distinguish_independent_observations_and_models :
    robustButFalse.SupportsModel .analytic .left .present /\
      robustButFalse.SupportsModel .numerical .left .present /\
      Not (robustButFalse.SupportsModel .analytic .right .present) /\
      robustButFalse.independent .analytic .numerical /\
      Not (robustButFalse.independent .analytic .analytic) := by
  simp [RobustEvidenceContext.SupportsModel,
    ModelEvidenceContext.SupportsModel, robustButFalse]

theorem independent_routes_robustly_support_model :
    robustButFalse.RobustlySupports .left .present := by
  have distinctions :=
    robust_routes_distinguish_independent_observations_and_models
  refine ⟨.analytic, .numerical, ?_, ?_, ?_, ?_⟩
  · intro equality
    cases equality
  · exact distinctions.2.2.2.1
  · exact distinctions.1
  · exact distinctions.2.1

theorem robust_support_does_not_entail_truth :
    robustButFalse.RobustlySupports .left .present /\
      Not (theoryTrue .selected) :=
  ⟨independent_routes_robustly_support_model,
    supported_theories_and_truth_distinguish_selected_and_control_cases.2.2.2.1⟩

def timeIndexedEvidence :
    ModelEvidenceContext TestModel TestEvidence TestRegime where
  accessible
    | .current, .present => True
    | .later, .future => True
    | _, _ => False
  obtains
    | .current, .present => True
    | .later, .future => True
    | _, _ => False
  supportsModel
    | .current, _, .present => True
    | .later, .left, .future => True
    | _, _, _ => False

theorem time_indexed_evidence_distinguishes_access_obtainment_and_models :
    timeIndexedEvidence.accessible .current .present /\
      Not (timeIndexedEvidence.accessible .later .present) /\
      timeIndexedEvidence.obtains .current .present /\
      Not (timeIndexedEvidence.obtains .current .future) /\
      timeIndexedEvidence.SupportsModel .current .left .present /\
      timeIndexedEvidence.SupportsModel .current .right .present /\
      timeIndexedEvidence.SupportsModel .later .left .future /\
      Not (timeIndexedEvidence.SupportsModel .later .right .future) := by
  simp [ModelEvidenceContext.SupportsModel, timeIndexedEvidence]

theorem current_evidence_underdetermines_models :
    timeIndexedEvidence.EmpiricallyUnderdetermined .left .right .present := by
  refine ⟨by decide, ?_, ?_⟩
  · exact
      ⟨.current, trivial, trivial, trivial, trivial⟩
  · intro evidence accessible
    cases evidence with
    | current => simp [timeIndexedEvidence]
    | later => exact False.elim accessible

theorem later_evidence_discriminates_models :
    timeIndexedEvidence.Discriminates .later .left .right .future := by
  left
  exact ⟨⟨trivial, trivial, trivial⟩, fun support => support.2.2⟩

theorem present_underdetermination_can_be_broken_by_later_evidence :
    timeIndexedEvidence.EmpiricallyUnderdetermined .left .right .present /\
      timeIndexedEvidence.Discriminates .later .left .right .future :=
  ⟨current_evidence_underdetermines_models,
    later_evidence_discriminates_models⟩

def noObtainedEvidence :
    ModelEvidenceContext TestModel TestEvidence TestRegime where
  accessible := fun evidence regime =>
    evidence = .later /\ regime = .future
  obtains := fun evidence regime =>
    evidence = .current /\ regime = .future
  supportsModel := fun evidence model regime =>
    evidence = .later /\ model = .left /\ regime = .future

theorem misaligned_evidence_preserves_distinct_access_and_obtainment :
    noObtainedEvidence.accessible .later .future /\
      noObtainedEvidence.obtains .current .future /\
      Not (noObtainedEvidence.ObtainedEvidenceExistsAt .future) /\
      Not (noObtainedEvidence.ObtainedEvidenceExistsAt .present) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨_evidence, accessible, obtained⟩
    exact TestEvidence.noConfusion (accessible.1.symm.trans obtained.1)
  · rintro ⟨_evidence, accessible, _obtained⟩
    exact TestRegime.noConfusion accessible.2

theorem empty_evidence_agreement_does_not_establish_empirical_underdetermination :
    TestModel.left ≠ TestModel.right /\
      noObtainedEvidence.SupportAgreementLaw .left .right .present /\
        Not (noObtainedEvidence.EmpiricallyUnderdetermined
          .left .right .present) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro _evidence accessible
    exact TestRegime.noConfusion accessible.2
  · intro underdetermined
    obtain ⟨_evidence, accessible, _obtained, _leftSupport, _rightSupport⟩ := underdetermined.2.1
    exact TestRegime.noConfusion accessible.2

end Countermodels

end PhysicsLogic.Philosophy.Evidence
