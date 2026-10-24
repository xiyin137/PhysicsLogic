import PhysicsLogic.Papers.WittenIndex1982.CartanFock

open Module PhysicsLogic.Papers.WittenIndex1982.CartanFock

example : ∀ {n : Nat} (basis : Matrix (Fin (n - 1)) (Fin (n - 1)) Real)
    (length : Real) (frame : Matrix (Fin n) (Fin (n - 1)) Complex)
    (character : VacuumCharacter) (state : State (n - 1)),
    constantProfile (n - 1) state ∈ jointGaugeProfiles basis length frame character ↔
      state ∈ physicalSpace frame character :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.constant_profile_obeys_joint_constraint_iff

example : ∀ {n : Nat} (basis : Matrix (Fin (n - 1)) (Fin (n - 1)) Real)
    (length : Real) (frame : Matrix (Fin n) (Fin (n - 1)) Complex)
    (character : VacuumCharacter) (profile : constantGaugeProfiles basis length frame character)
    (coordinates : Coordinates (n - 1)),
    (constantGaugeGrading basis length frame character profile).val coordinates =
      parity (n - 1) (profile.val coordinates) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.constant_joint_grading_is_pointwise_exterior_parity

example : ∀ {n : Nat} (basis : Matrix (Fin (n - 1)) (Fin (n - 1)) Real)
    (length : Real) (frame : Matrix (Fin n) (Fin (n - 1)) Complex)
    (character : VacuumCharacter),
    LinearMap.trace Complex (constantGaugeProfiles basis length frame character)
        (constantGaugeGrading basis length frame character) =
      LinearMap.trace Complex (physicalSpace frame character) (physicalGrading frame character) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.joint_constant_profile_trace_equals_the_fermionic_trace

example : ∀ rank : Nat, (∀ mode, creator rank mode * creator rank mode = 0) ∧
    ∀ first second, creator rank first * creator rank second +
      creator rank second * creator rank first = 0 :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_actual_creators_obey_fermionic_statistics

example : ∀ rank : Nat, parity rank (vacuum rank) = vacuum rank :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_empty_state_has_even_exterior_parity

example : ∀ rank : Nat, parity rank (uOperator rank) = uOperator rank :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.u_has_even_exterior_parity

example : ∀ (rank : Nat) (spins : Fin rank → Fin 2),
    parity rank (vOperator rank spins) = ((-1 : Complex) ^ rank) • vOperator rank spins :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.v_has_rank_exterior_parity

example : ∀ {rank : Nat} (scalar : Complex) (modes : List (Mode rank)),
    numberPhase rank scalar (modes.map (creator rank)).prod =
      scalar ^ modes.length • (modes.map (creator rank)).prod :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.number_phase_of_creation_word

example : ∀ (rank level : Nat) (scalar : Complex),
    numberPhase rank scalar (uOperator rank ^ level) =
      scalar ^ (2 * level) • (uOperator rank ^ level) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.number_phase_of_u_power

example : ∀ (rank : Nat) (scalar : Complex) (spins : Fin rank → Fin 2),
    numberPhase rank scalar (vOperator rank spins) = scalar ^ rank • vOperator rank spins :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.number_phase_of_v_operator

example : ∀ rank : Nat, numberPhase rank (-1) = parity rank :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.number_phase_at_minus_one_is_exterior_parity

example : ∀ {rank : Nat} {state : State rank} {first second : Nat},
    HasCreationNumber state first → HasCreationNumber state second → first = second :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.a_nonzero_state_has_at_most_one_creation_number

example : ∀ {colors : Nat} {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex},
    SourceStateClassification frame .invariant → ∀ component : Fin ((colors - 1) + 1),
      HasCreationNumber (candidate (colors - 1) .invariant component) (2 * component.val) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_classified_u_states_have_creation_number_twice_the_level

example : ∀ {colors : Nat} {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex},
    SourceStateClassification frame .pseudoInvariant → ∀ component : Fin ((colors - 1) + 1),
      HasCreationNumber (candidate (colors - 1) .pseudoInvariant component) (colors - 1) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_classified_v_states_have_creation_number_equal_to_rank

example : ∀ rank : Nat,
    HasCreationNumber (vacuum rank) 0 ∧ ¬HasCreationNumber (vacuum rank) 1 :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_nonzero_empty_state_rejects_a_one_fermion_readout

example : ∀ {colors : Nat} {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex}
    {character : VacuumCharacter}, SourceStateClassification frame character →
      ∃ basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character),
        SourceBasisAt frame character basis :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_state_classification_constructs_an_identified_physical_basis

example : ∀ {colors : Nat} {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex}
    {character : VacuumCharacter}, SourceStateClassification frame character →
      LinearMap.trace Complex (physicalSpace frame character) (physicalGrading frame character) =
        candidateParity (colors - 1) character * (((colors - 1) + 1 : Nat) : Complex) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_actual_state_classification_determines_the_gauge_fixed_supertrace

example : IsSUCartanFrame ThreeColorDiagnostic.frame :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.ThreeColorDiagnostic.the_frame_spans_the_actual_real_orthonormal_traceless_cartan

example : weylCartanMatrix ThreeColorDiagnostic.frame (Equiv.swap (1 : Fin 3) 2) 0 0 = (1 / 2 : Complex) :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.ThreeColorDiagnostic.an_actual_weyl_transposition_is_not_a_cartan_label_permutation

example : vacuum 2 ∈ physicalSpace ThreeColorDiagnostic.frame .invariant ∧
    creator 2 (0, 0) ≠ 0 ∧ creator 2 (0, 0) ∉ physicalSpace ThreeColorDiagnostic.frame .invariant :=
  PhysicsLogic.Papers.WittenIndex1982.CartanFock.ThreeColorDiagnostic.a_nonzero_one_fermion_state_is_not_a_physical_weyl_singlet

#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.the_actual_state_classification_determines_the_gauge_fixed_supertrace
#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.joint_constant_profile_trace_equals_the_fermionic_trace
#print axioms PhysicsLogic.Papers.WittenIndex1982.CartanFock.ThreeColorDiagnostic.a_nonzero_one_fermion_state_is_not_a_physical_weyl_singlet
