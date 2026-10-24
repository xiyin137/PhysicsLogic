import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
universe u v w
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

example : ∀ (system : PeriodicIndexData Volume Regime Energy) (colors : Nat),
    system.PeriodicZeroModeFermionicData colors →
    CartanFock.uOperator (system.suRank colors) ^ (system.suRank colors + 1) = 0 ∧
      (∀ spins : Fin (system.suRank colors) → Fin 2,
        CartanFock.uOperator (system.suRank colors) * CartanFock.vOperator (system.suRank colors) spins = 0 ∧
          CartanFock.vOperator (system.suRank colors) spins * CartanFock.uOperator (system.suRank colors) = 0) ∧
      ∀ firstSpins secondSpins : Fin (system.suRank colors) → Fin 2,
        ∃ coefficient : Complex,
          CartanFock.vOperator (system.suRank colors) firstSpins *
            CartanFock.vOperator (system.suRank colors) secondSpins =
              coefficient • CartanFock.uOperator (system.suRank colors) ^ system.suRank colors :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_zero_mode_data_exposes_actual_operator_products

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_zero_mode_data_exposes_actual_operator_products

