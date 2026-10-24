import PhysicsLogic.Papers.WittenIndex1982

open PhysicsLogic.Papers.WittenIndex1982
open SpatialSpinBoundaryReadout

example : Coordinate = (Fin 3 → Real) := rfl
example (axis : Fin 3) (length : Real) (coordinate : Fin 3 → Real) :
    translatedCoordinate axis length coordinate = coordinate + Pi.single axis length := rfl
example (phase : Fin 3 → Complex) (length : Real) (profile : (Fin 3 → Real) → Complex) :
    PhaseBoundaryAt phase length profile =
      (∀ axis coordinate, profile (coordinate + Pi.single axis length) = phase axis * profile coordinate) := rfl
example (length : Real) (profile : (Fin 3 → Real) → Complex) :
    PeriodicComponentAt length profile =
      (∀ axis coordinate, profile (coordinate + Pi.single axis length) = profile coordinate) := rfl
example (readout : SpatialSpinBoundaryReadout) :
    readout.PeriodicSpatialSpinsAt =
      (∀ axis, readout.bosonicPhase axis = 1 ∧ readout.fermionicPhase axis = 1) := rfl
example : mixedSpatialSpins.bosonicPhase = (fun _ => 1) := rfl
example : mixedSpatialSpins.fermionicPhase = (fun axis => if axis = 0 then -1 else 1) := rfl
example (coordinate : Fin 3 → Real) :
    antiperiodicComponent coordinate = Complex.exp ((Real.pi * coordinate 0 : Real) * Complex.I) := rfl
