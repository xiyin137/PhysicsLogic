import PhysicsLogic.Papers.WittenIndex1982.CartanFock

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.WittenIndex1982.CartanFock
variable {colors : Nat} (d : GaugeActionReadout colors)
variable (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
variable (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) (character : VacuumCharacter)

example : d.GaussLawAt ↔
    ∀ state ∈ d.physicalStates, ∀ g : d.Gauge, Joined 1 g → d.action g state = state := Iff.rfl
example : d.PeriodicShiftsAt basis length ↔
    (∀ winding, Joined 1 (d.periodicShift winding)) ∧
      ∀ state winding coordinates,
        d.cartanProfile (d.action (d.periodicShift winding) state) coordinates =
          d.cartanProfile state (translatedCoordinates basis length (-winding) coordinates) := Iff.rfl
example : d.WeylRepresentativesConnectedAt ↔
    ∀ permutation, Joined 1 (d.weylRepresentative permutation) := Iff.rfl
example : d.PeriodicPhysicalProfilesAt basis length ↔
    ∀ state ∈ d.physicalStates, ∀ winding coordinates,
      d.cartanProfile state (translatedCoordinates basis length winding coordinates) =
        d.cartanProfile state coordinates := Iff.rfl
example : d.WeylInvariantPhysicalStatesAt ↔
    ∀ state ∈ d.physicalStates, ∀ permutation,
      d.action (d.weylRepresentative permutation) state = state := Iff.rfl
example : d.WeylCartanCovarianceAt frame character ↔
    ∀ state permutation coordinates,
      d.cartanProfile (d.action (d.weylRepresentative permutation) state) coordinates =
        weyl frame character permutation
          (d.cartanProfile state (weylCoordinates frame permutation.symm coordinates)) := Iff.rfl

-- These types expose the actual representation, domain and selected lifts.
example : Representation Complex d.Gauge d.QuantumState := d.action
example : Submodule Complex d.QuantumState := d.physicalStates
example : d.QuantumState →ₗ[Complex] (Coordinates (colors - 1) → State (colors - 1)) := d.cartanProfile
example : (Fin 3 × Fin (colors - 1) → Int) → d.Gauge := d.periodicShift
example : Equiv.Perm (Fin colors) → d.Gauge := d.weylRepresentative
