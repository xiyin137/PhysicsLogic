import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982

universe u v w
example : ∀ {Volume : Type u} {Regime : Type v} {Energy : Type w}
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) (regime : Regime),
    system.PureN1SUTheory colors → system.PeriodicZeroModeCalculationData colors →
      (system.flatConnectionsAreCommutingCartanConstants regime ↔
        PeriodicConnections.FlatConnectionsHavePeriodicCartanRepresentatives colors
          (system.periodicCartanGaugeReadout regime).boxLength) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.classical_reduction_uses_the_quantized_source_color_count

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicIndexData.classical_reduction_uses_the_quantized_source_color_count
