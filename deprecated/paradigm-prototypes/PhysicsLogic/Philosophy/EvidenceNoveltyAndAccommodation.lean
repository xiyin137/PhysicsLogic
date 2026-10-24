import PhysicsLogic.Philosophy.Evidence

/-!
# Deprecated Evidence Novelty and Accommodation Extension

The active evidence core is independently exercised by paper adapters for
support, discrimination, transfer, and robustness. Its former outcome,
prediction-history, and post-evidence-adjustment fields had no semantic client:
paper-local adapters populated them, but no paper theorem used the resulting
generic novelty or accommodation propositions. This extension preserves those
stronger notions until independent primary papers earn shared semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Evidence

universe uTheory uModel uEvidence uOutcome uRegime

structure NoveltyAccommodationContext
    (Theory : Type uTheory) (Model : Type uModel)
    (Evidence : Type uEvidence) (Outcome : Type uOutcome)
    (Regime : Type uRegime)
    extends EvidenceContext Theory Model Evidence Regime where
  indicates : Evidence -> Outcome -> Regime -> Prop
  predicts : Model -> Outcome -> Regime -> Prop
  predictedBeforeEvidence : Model -> Outcome -> Evidence -> Regime -> Prop
  adjustedAfterEvidence : Model -> Evidence -> Regime -> Prop

variable
  {Theory : Type uTheory} {Model : Type uModel}
  {Evidence : Type uEvidence} {Outcome : Type uOutcome}
  {Regime : Type uRegime}

def NoveltyAccommodationContext.NovellyPredicts
    (context :
      NoveltyAccommodationContext Theory Model Evidence Outcome Regime)
    (model : Model) (evidence : Evidence) (regime : Regime) : Prop :=
  context.toEvidenceContext.SupportsModel evidence model regime ∧
    ∃ outcome,
      context.indicates evidence outcome regime ∧
        context.predicts model outcome regime ∧
          context.predictedBeforeEvidence model outcome evidence regime

def NoveltyAccommodationContext.Accommodates
    (context :
      NoveltyAccommodationContext Theory Model Evidence Outcome Regime)
    (model : Model) (evidence : Evidence) (regime : Regime) : Prop :=
  context.toEvidenceContext.SupportsModel evidence model regime ∧
    context.adjustedAfterEvidence model evidence regime

namespace Countermodels

def accommodatedWithoutNovelPrediction :
    NoveltyAccommodationContext Unit Unit Unit Unit Unit where
  toEvidenceContext := modelSupportedWithoutTheorySupport
  indicates := fun _ _ _ => True
  predicts := fun _ _ _ => True
  predictedBeforeEvidence := fun _ _ _ _ => False
  adjustedAfterEvidence := fun _ _ _ => True

theorem accommodation_need_not_be_novel_prediction :
    accommodatedWithoutNovelPrediction.Accommodates () () () ∧
      ¬accommodatedWithoutNovelPrediction.NovellyPredicts () () () := by
  constructor
  · exact ⟨evidence_supports_model, trivial⟩
  · intro novel
    obtain ⟨_support, _outcome, _indication, _prediction, prior⟩ := novel
    exact prior

end Countermodels

end PhysicsLogic.Philosophy.Evidence
