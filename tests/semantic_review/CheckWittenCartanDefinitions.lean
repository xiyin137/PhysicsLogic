import PhysicsLogic.Papers.WittenIndex1982.CartanFock

set_option autoImplicit false
noncomputable section
open Module PhysicsLogic.Papers.WittenIndex1982.CartanFock

example (rank : Nat) : Mode rank = (Fin rank × Fin 2) := rfl
example (rank : Nat) : OneParticle rank = (Fin rank × Fin 2 → Complex) := rfl
example (rank : Nat) : State rank = ExteriorAlgebra Complex (OneParticle rank) := rfl
example (rank : Nat) (mode : Mode rank) :
    creator rank mode = ExteriorAlgebra.ι Complex (Pi.single mode 1) := rfl
example (rank : Nat) : vacuum rank = 1 := rfl
example (rank : Nat) (scalar : Complex) : numberPhase rank scalar =
    ExteriorAlgebra.map (scalar • LinearMap.id : OneParticle rank →ₗ[Complex] OneParticle rank) := rfl
example (rank : Nat) (scalar : Complex) : spinComponentScaling rank scalar =
    ExteriorAlgebra.map (LinearMap.pi (fun mode : Fin rank × Fin 2 =>
      (if mode.2 = 1 then scalar else 1) •
        (LinearMap.proj mode : (Fin rank × Fin 2 → Complex) →ₗ[Complex] Complex))) := rfl
example {rank : Nat} (state : State rank) (number : Nat) : HasCreationNumber state number ↔
    state ≠ 0 ∧ ∀ scalar : Complex, numberPhase rank scalar state = scalar ^ number • state := Iff.rfl
example (rank : Nat) : parity rank =
    ExteriorAlgebra.map (-LinearMap.id : OneParticle rank →ₗ[Complex] OneParticle rank) := rfl
example (rank : Nat) : uOperator rank = ∑ cartan : Fin rank,
    (creator rank (cartan, 0) * creator rank (cartan, 1) -
      creator rank (cartan, 1) * creator rank (cartan, 0)) := rfl
example {n : Nat} (permutation : Equiv.Perm (Fin n)) :
    permutationSign permutation = ((Equiv.Perm.sign permutation : Int) : Complex) := rfl
example (rank : Nat) (spins : Fin rank → Fin 2) : vOperator rank spins =
    ∑ permutation : Equiv.Perm (Fin rank),
      ((Equiv.Perm.sign permutation : Int) : Complex) •
        (List.ofFn (fun cartan : Fin rank => creator rank (permutation cartan, spins cartan))).prod := rfl
example {colors : Nat} (permutation : Equiv.Perm (Fin colors)) :
    vacuumCharacterValue .invariant permutation = 1 ∧
      vacuumCharacterValue .pseudoInvariant permutation = permutationSign permutation := ⟨rfl, rfl⟩
example (rank : Nat) (component : Fin (rank + 1)) : componentSpins rank component =
    fun cartan => if cartan.val < component.val then 1 else 0 := rfl
example (rank : Nat) (component : Fin (rank + 1)) :
    candidate rank .invariant component = uOperator rank ^ component.val ∧
      candidate rank .pseudoInvariant component = vOperator rank (componentSpins rank component) := ⟨rfl, rfl⟩
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) :
    IsSUCartanFrame frame ↔
      (∀ row column, (frame row column).im = 0) ∧ frame.conjTranspose * frame = 1 ∧
        ∀ diagonal : Fin colors → Complex, (∑ entry, diagonal entry) = 0 ↔
          ∃ coordinates : Fin (colors - 1) → Complex, frame.mulVec coordinates = diagonal := Iff.rfl
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (permutation : Equiv.Perm (Fin colors)) : weylCartanMatrix frame permutation =
      fun row column => ∑ entry, star (frame entry row) * frame (permutation.symm entry) column := rfl
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (permutation : Equiv.Perm (Fin colors)) : weylOneParticle frame permutation =
      Matrix.toLin' (fun row column : Mode (colors - 1) =>
        if row.2 = column.2 then weylCartanMatrix frame permutation row.1 column.1 else 0) := rfl
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (permutation : Equiv.Perm (Fin colors)) :
    weyl frame character permutation = vacuumCharacterValue character permutation •
      (ExteriorAlgebra.map (weylOneParticle frame permutation)).toLinearMap := rfl
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (state : State (colors - 1)) :
    state ∈ physicalSpace frame character ↔
      ∀ permutation, weyl frame character permutation state = state := Iff.rfl
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (state : physicalSpace frame character) :
    (physicalGrading frame character state : State (colors - 1)) =
      parity (colors - 1) (state : State (colors - 1)) := rfl

example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter)
    (basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character)) :
    SourceBasisAt frame character basis ↔
      ∀ component, (basis component : State (colors - 1)) =
        candidate (colors - 1) character component := Iff.rfl
example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) : SourceStateClassification frame character ↔
      LinearIndependent Complex (candidate (colors - 1) character) ∧
        Submodule.span Complex (Set.range (candidate (colors - 1) character)) =
          physicalSpace frame character := Iff.rfl

example {rank : Nat} (coefficient : Fin rank → Fin rank → Fin rank → Complex) :
    SymmetricCartanCubic coefficient ↔
      (∀ first second third, coefficient first second third = coefficient second first third) ∧
        ∀ first second third, coefficient first second third = coefficient first third second := Iff.rfl

example (rank : Nat) (coefficient : Fin rank → Fin rank → Fin rank → Complex)
    (spins : Fin 3 → Fin 2) : cubicOperator rank coefficient spins =
      ∑ first, ∑ second, ∑ third, coefficient first second third •
        (creator rank (first, spins 0) * creator rank (second, spins 1) *
          creator rank (third, spins 2)) := rfl

example (rank : Nat) : SourceOperatorAlgebra rank ↔
    (∀ level : Fin (rank + 1), uOperator rank ^ level.val ≠ 0) ∧
      (∀ component : Fin (rank + 1), vOperator rank (componentSpins rank component) ≠ 0) ∧
      uOperator rank ^ (rank + 1) = 0 ∧
      (∀ spins : Fin rank → Fin 2,
        uOperator rank * vOperator rank spins = 0 ∧ vOperator rank spins * uOperator rank = 0) ∧
      (∀ firstSpins secondSpins : Fin rank → Fin 2,
        ∃ coefficient : Complex,
          vOperator rank firstSpins * vOperator rank secondSpins =
            coefficient • uOperator rank ^ rank) ∧
      (∀ coefficient : Fin rank → Fin rank → Fin rank → Complex,
        ((∀ first second third, coefficient first second third = coefficient second first third) ∧
          ∀ first second third, coefficient first second third = coefficient first third second) →
          ∀ spins : Fin 3 → Fin 2, cubicOperator rank coefficient spins = 0) := Iff.rfl

example (rank : Nat) : candidateParity rank .invariant = 1 ∧
    candidateParity rank .pseudoInvariant = (-1 : Complex) ^ rank := ⟨rfl, rfl⟩

example {colors : Nat} (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) : SourceNonzeroStateClassification frame character ↔
      (∀ component, candidate (colors - 1) character component ≠ 0) ∧
        Submodule.span Complex (Set.range (candidate (colors - 1) character)) =
          physicalSpace frame character := Iff.rfl
