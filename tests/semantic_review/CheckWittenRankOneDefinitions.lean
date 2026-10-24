import PhysicsLogic.Papers.WittenIndex1982.RankOneCartan

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.WittenIndex1982.RankOneCartan

example (label : Fin 4) : basisState label = Pi.single label (1 : Complex) := rfl
example (spin : Fin 2) : creator spin =
    ![!![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0],
      !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]] spin := rfl
example : pairOperator = creator 0 * creator 1 - creator 1 * creator 0 := rfl
example : numberOperator =
    creator 0 * (creator 0).conjTranspose + creator 1 * (creator 1).conjTranspose := rfl
example : occupation = ![0, 1, 1, 2] := rfl
example : grading = Matrix.diagonal (fun label => (-1 : Complex) ^ occupation label) := rfl
example (character : VacuumCharacter) : weyl character =
    (vacuumSign character : Complex) • grading := rfl
example : vacuumSign .invariant = 1 ∧ vacuumSign .pseudoInvariant = -1 := ⟨rfl, rfl⟩
example (character : VacuumCharacter) : physicalProjector character =
    (1 / 2 : Complex) • (1 + weyl character) := rfl
example (character : VacuumCharacter) : projectedSupertrace character =
    Matrix.trace (grading * physicalProjector character) := rfl
example (length : Real) (winding : Fin 3 → Int) (coordinates : CartanCoordinates) :
    translatedCoordinates length winding coordinates =
      fun axis => coordinates axis + (2 * Real.pi / length) * winding axis := rfl
example (length : Real) (profile : CartanCoordinates → State) :
    PeriodicAt length profile ↔ ∀ winding coordinates,
      profile (translatedCoordinates length winding coordinates) = profile coordinates := Iff.rfl
example (character : VacuumCharacter) (profile : CartanCoordinates → State) :
    WeylInvariantAt character profile ↔ ∀ coordinates,
      (weyl character).mulVec (profile (-coordinates)) = profile coordinates := Iff.rfl
example (state : State) : constantProfile state = fun _ => state := rfl
example (length : Real) (character : VacuumCharacter) (profile : CartanCoordinates → State) :
    SourceGaugeStateAt length character profile ↔
      0 < length ∧ PeriodicAt length profile ∧ WeylInvariantAt character profile := Iff.rfl
example (length : Real) : oddCoordinateProfile length =
    fun coordinates => (Real.sin (length * coordinates 0) : Complex) • basisState 1 := rfl
