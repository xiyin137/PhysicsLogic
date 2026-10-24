import PhysicsLogic.Philosophy.Covariance

open PhysicsLogic.Philosophy.Covariance
universe u v w z
variable {D : Type u} {T : Type v} {L : Type w} {S : Type z}

example (admissible : T → Prop) (reexpresses : T → D → D → Prop) :
    (RedescriptionContext.mk admissible reexpresses).admissibleReexpression = admissible ∧
      (RedescriptionContext.mk admissible reexpresses).reexpresses = reexpresses := ⟨rfl, rfl⟩
example (scope : RedescriptionContext D T) (satisfies : L → D → Prop) :
    (LawCovarianceContext.mk scope satisfies).toRedescriptionContext = scope ∧
      (LawCovarianceContext.mk scope satisfies).lawSatisfied = satisfies := ⟨rfl, rfl⟩
example (scope : RedescriptionContext D T) (represents : D → S → Prop) :
    (PhysicalRedescriptionContext.mk scope represents).toRedescriptionContext = scope ∧
      (PhysicalRedescriptionContext.mk scope represents).represents = represents := ⟨rfl, rfl⟩

example (scope : RedescriptionContext D T) : scope.ScopeInhabited =
    (∃ transformation first second, scope.admissibleReexpression transformation ∧
      scope.reexpresses transformation first second) := rfl
example (context : LawCovarianceContext D T L) (law : L) :
    context.LawCovariant law =
      (∀ transformation first second, context.admissibleReexpression transformation →
        context.reexpresses transformation first second →
          (context.lawSatisfied law first ↔ context.lawSatisfied law second)) := rfl
example (context : LawCovarianceContext D T L) : context.ReexpressionScopeInhabited =
    (∃ transformation first second, context.admissibleReexpression transformation ∧
      context.reexpresses transformation first second) := rfl
example (context : LawCovarianceContext D T L) (law : L) :
    context.NonvacuousLawCovariant law =
      ((∀ transformation first second, context.admissibleReexpression transformation →
        context.reexpresses transformation first second →
          (context.lawSatisfied law first ↔ context.lawSatisfied law second)) ∧
        ∃ transformation first second, context.admissibleReexpression transformation ∧
          context.reexpresses transformation first second) := rfl
example (context : PhysicalRedescriptionContext D T S) (first second : D) :
    context.SamePhysicalSituation first second =
      (∃ situation, context.represents first situation ∧ context.represents second situation) := rfl
example (context : PhysicalRedescriptionContext D T S) : context.InterpretationBridge =
    (∀ transformation first second, context.admissibleReexpression transformation →
      context.reexpresses transformation first second →
        ∃ situation, context.represents first situation ∧ context.represents second situation) := rfl
