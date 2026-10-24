import PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections

open PhysicsLogic.Papers.WittenIndex1982
open scoped Matrix.Norms.Elementwise

example : ∀ {colors : Nat} (constants : Fin 3 → Fin colors → Real),
    PeriodicConnections.IsFlat (PeriodicConnections.cartanConnection constants) :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections.cartan_connections_are_flat
example : PeriodicConnections.IsPeriodicSUField 1 PeriodicConnections.Diagnostic.noncommutingConstants ∧
    ¬PeriodicConnections.IsFlat PeriodicConnections.Diagnostic.noncommutingConstants :=
  PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections.Diagnostic.periodic_noncommuting_constants_are_not_flat

#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections.cartan_connections_are_flat
#print axioms PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections.Diagnostic.periodic_noncommuting_constants_are_not_flat
