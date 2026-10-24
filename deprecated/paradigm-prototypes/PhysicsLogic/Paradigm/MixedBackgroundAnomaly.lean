/-!
# Deprecated Generic Mixed-Background Anomaly

This executable historical module preserves the former generic mixed-anomaly
extension. Generalized global symmetries 2014 contains the only active
paper-local realization, so the abstraction has not earned a shared active
contract from two independent papers.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.MixedBackgroundAnomaly

universe uSymmetry uBackground

structure MixedBackgroundAnomalyContext
    (Symmetry : Type uSymmetry) (Background : Type uBackground) where
  quantumGlobalSymmetry : Symmetry → Prop
  couplesToBackground : Symmetry → Background → Prop
  currentConservedIn : Symmetry → Background → Prop
  currentImprovementExists : Symmetry → Background → Prop
  canGaugeTogether : Symmetry → Symmetry → Prop
  hasMixedAnomaly : Symmetry → Symmetry → Prop

variable
  {Symmetry : Type uSymmetry} {Background : Type uBackground}

def MixedBackgroundAnomalyContext.MixedBackgroundObstruction
    (context : MixedBackgroundAnomalyContext Symmetry Background)
    (left right : Symmetry) : Prop :=
  context.quantumGlobalSymmetry left ∧
    context.quantumGlobalSymmetry right ∧
      ∃ background,
        context.couplesToBackground right background ∧
          ¬context.currentConservedIn left background ∧
          ¬context.currentImprovementExists left background

def MixedBackgroundAnomalyContext.MixedAnomalyCriterion
    (context : MixedBackgroundAnomalyContext Symmetry Background) : Prop :=
  ∀ left right,
    context.MixedBackgroundObstruction left right →
      context.hasMixedAnomaly left right ∧
        ¬context.canGaugeTogether left right

theorem background_obstruction_yields_mixed_anomaly_through_criterion
    (context : MixedBackgroundAnomalyContext Symmetry Background)
    (left right : Symmetry)
    (obstruction : context.MixedBackgroundObstruction left right)
    (criterion : context.MixedAnomalyCriterion) :
    context.hasMixedAnomaly left right ∧
      ¬context.canGaugeTogether left right :=
  criterion left right obstruction

namespace Countermodels

inductive TestSymmetry where
  | electric
  | magnetic
deriving DecidableEq

def mixedAnomalyModel :
    MixedBackgroundAnomalyContext TestSymmetry Unit where
  quantumGlobalSymmetry := fun _ => True
  couplesToBackground := fun symmetry _ => symmetry = .magnetic
  currentConservedIn := fun symmetry _ => symmetry ≠ .electric
  currentImprovementExists := fun _ _ => False
  canGaugeTogether := fun left right =>
    ¬(left = .electric ∧ right = .magnetic)
  hasMixedAnomaly := fun left right =>
    left = .electric ∧ right = .magnetic

theorem electric_magnetic_background_obstruction :
    mixedAnomalyModel.MixedBackgroundObstruction .electric .magnetic := by
  refine ⟨trivial, trivial, (), rfl, ?_, ?_⟩
  · intro conserved
    exact conserved rfl
  · exact id

theorem electric_magnetic_mixed_anomaly_criterion :
    mixedAnomalyModel.MixedAnomalyCriterion := by
  intro left right obstruction
  rcases obstruction with
    ⟨_leftGlobal, _rightGlobal, background, coupled, notConserved,
      _noImprovement⟩
  cases left with
  | electric =>
      cases right with
      | electric =>
          cases coupled
      | magnetic =>
          exact ⟨⟨rfl, rfl⟩, fun gaugeable => gaugeable ⟨rfl, rfl⟩⟩
  | magnetic =>
      have conserved :
          mixedAnomalyModel.currentConservedIn .magnetic background := by
        simp [mixedAnomalyModel]
      exact (notConserved conserved).elim

theorem mixed_anomaly_coexists_with_both_global_symmetries :
    mixedAnomalyModel.quantumGlobalSymmetry .electric ∧
      mixedAnomalyModel.quantumGlobalSymmetry .magnetic ∧
      mixedAnomalyModel.hasMixedAnomaly .electric .magnetic ∧
      ¬mixedAnomalyModel.canGaugeTogether .electric .magnetic := by
  have result :=
    background_obstruction_yields_mixed_anomaly_through_criterion
      mixedAnomalyModel .electric .magnetic
        electric_magnetic_background_obstruction
        electric_magnetic_mixed_anomaly_criterion
  exact ⟨trivial, trivial, result⟩

end Countermodels

end PhysicsLogic.Deprecated.MixedBackgroundAnomaly
