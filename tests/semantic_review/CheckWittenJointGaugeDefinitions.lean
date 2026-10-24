import PhysicsLogic.Papers.WittenIndex1982.CartanFock

set_option autoImplicit false
noncomputable section
open Module PhysicsLogic.Papers.WittenIndex1982.CartanFock

example (rank : Nat) : Coordinates rank = (Fin 3 × Fin rank → Real) := rfl

example {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real) (length : Real)
    (winding : Fin 3 × Fin rank → Int) (coordinates : Coordinates rank) :
    translatedCoordinates basis length winding coordinates =
      fun mode => coordinates mode + (2 * Real.pi / length) *
        basis.mulVec (fun direction => (winding (mode.1, direction) : Real)) mode.2 := rfl

example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (permutation : Equiv.Perm (Fin colors)) (coordinates : Coordinates (colors - 1)) :
    weylCoordinates frame permutation coordinates = fun mode =>
      ((weylCartanMatrix frame permutation).mulVec
        (fun direction => (coordinates (mode.1, direction) : Complex)) mode.2).re := rfl

example {colors : Nat} (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real)
    (length : Real) (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (profile : Coordinates (colors - 1) → State (colors - 1)) :
    profile ∈ jointGaugeProfiles basis length frame character ↔
      (∀ winding coordinates, profile (translatedCoordinates basis length winding coordinates) =
        profile coordinates) ∧
      ∀ permutation coordinates, weyl frame character permutation
        (profile (weylCoordinates frame permutation.symm coordinates)) = profile coordinates := Iff.rfl

example (rank : Nat) (state : State rank) : constantProfile rank state = fun _ => state := rfl

example {colors : Nat} (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real)
    (length : Real) (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (profile : Coordinates (colors - 1) → State (colors - 1)) :
    profile ∈ constantGaugeProfiles basis length frame character ↔
      profile ∈ jointGaugeProfiles basis length frame character ∧
        ∃ state : State (colors - 1), constantProfile (colors - 1) state = profile := Iff.rfl
