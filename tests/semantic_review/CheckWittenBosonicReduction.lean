import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
universe u v w
variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

example : ∀ (s : PeriodicIndexData Volume Regime Energy),
    s.PeriodicWeakCouplingReduction →
      s.bosonicZeroModeGroundStateCount s.periodicZeroModeTheory = 1 :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_reduction_derives_the_bosonic_zero_mode_count

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.periodic_reduction_derives_the_bosonic_zero_mode_count
