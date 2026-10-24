import PhysicsLogic.Papers.WittenIndex1982.Fidelity

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.WittenIndex1982
open PhysicsLogic.Logic
universe u v w
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

example (system : IndexSystem Volume Regime Energy) :
    Fidelity.countermodelMatrix system .nonzeroPairNotUntruncatedTower ↔
      RankOneCartan.pairOperator ≠ 0 ∧ ¬RankOneCartan.pairOperator ^ 2 ≠ 0 := Iff.rfl

example (system : IndexSystem Volume Regime Energy) :
    Fidelity.countermodelMatrix system .nonzeroComponentsNotNonzeroMixedProducts ↔
      (RankOneCartan.pairOperator ≠ 0 ∧ ∀ spin, RankOneCartan.creator spin ≠ 0) ∧
        ¬(∃ spin, RankOneCartan.pairOperator * RankOneCartan.creator spin ≠ 0 ∨
          RankOneCartan.creator spin * RankOneCartan.pairOperator ≠ 0) := Iff.rfl

example (system : IndexSystem Volume Regime Energy) :
    Fidelity.countermodelMatrix system .twoSpinModesNotNonzeroCubicWord ↔
      (∀ spin, RankOneCartan.creator spin ≠ 0) ∧
        ¬(∃ spins : Fin 3 → Fin 2, RankOneCartan.creator (spins 0) *
          RankOneCartan.creator (spins 1) * RankOneCartan.creator (spins 2) ≠ 0) := Iff.rfl

example (system : IndexSystem Volume Regime Energy) :
    Fidelity.countermodelMatrix system .nonzeroPseudoComponentNotNonzeroSelfSquare ↔
      (RankOneCartan.creator 0 ≠ 0 ∧ RankOneCartan.creator 0 * RankOneCartan.creator 1 =
        (1 / 2 : Complex) • RankOneCartan.pairOperator ∧ RankOneCartan.pairOperator ≠ 0) ∧
        ¬RankOneCartan.creator 0 * RankOneCartan.creator 0 ≠ 0 := Iff.rfl

example : ∀ system : IndexSystem Volume Regime Energy,
    PaperFidelity.CountermodelMatrixRealized (Fidelity.countermodelMatrix system) :=
  PhysicsLogic.Papers.WittenIndex1982.Fidelity.countermodel_matrix_is_realized

#print axioms PhysicsLogic.Papers.WittenIndex1982.Fidelity.countermodel_matrix_is_realized
