import PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960

open PhysicsLogic.Papers.HughesRobinsonBeltranLopez1960
open RankTwoNuclearSpectrum

example : ∀ w q : Real, adjacentFrequency 1 w q 0 = w :=
  spin_half_reference_gap_is_unchanged

example : ∀ w q : Real,
    adjacentFrequency 3 w q 0 = w - 6 * q ∧
      adjacentFrequency 3 w q 1 = w ∧ adjacentFrequency 3 w q 2 = w + 6 * q :=
  spin_three_halves_has_three_explicit_gaps

example : ∀ w q : Real, (∀ i, 0 < adjacentFrequency 3 w q i) ↔ 6 * |q| < w :=
  all_three_gaps_are_positive_iff

example : ∀ w q : Real,
    (∃ v, ∀ i, adjacentFrequency 3 w q i = v) ↔ q = 0 :=
  a_single_gap_value_iff_zero_rank_two_response

example : ∀ w q : Real, q ≠ 0 →
    adjacentFrequency 3 w q 0 ≠ adjacentFrequency 3 w q 1 ∧
      adjacentFrequency 3 w q 1 ≠ adjacentFrequency 3 w q 2 ∧
        adjacentFrequency 3 w q 0 ≠ adjacentFrequency 3 w q 2 :=
  nonzero_rank_two_response_separates_all_three_gaps

example : let response := fun c : Real => (3 * c ^ 2 - 1) / 2
    0 < Real.sqrt ((1 : Real) / 3) ∧ Real.sqrt ((1 : Real) / 3) < 1 ∧
      (∀ i, adjacentFrequency 3 10 (response (Real.sqrt ((1 : Real) / 3))) i = 10) ∧
        (∀ i, 0 < adjacentFrequency 3 10 (response 1) i) ∧
          ¬∃ v, ∀ i, adjacentFrequency 3 10 (response 1) i = v :=
  one_unsplit_configuration_does_not_supply_global_isotropy

example : ∀ a b x y : Real, 0 < a → 0 < b → a ≠ b →
    0 < adjacentFrequency 1 a x 0 ∧ 0 < adjacentFrequency 1 b y 0 ∧
      adjacentFrequency 1 a x 0 - a = 0 ∧ adjacentFrequency 1 b y 0 - b = 0 ∧
        adjacentFrequency 1 a x 0 ≠ adjacentFrequency 1 b y 0 :=
  rank_two_insensitivity_does_not_stabilize_the_larmor_frequency

example : ∀ (T : HughesTypes) (f : HughesFramework T) (w q : T.Orientation → Real),
    (∀ o, 0 < w o) →
    (∀ o, f.referenceAnisotropyFrequencyShiftAt f.protonReferenceFrequency o f.selectedRegime =
      adjacentFrequency 1 (w o) (q o) 0 - w o) →
    f.ReferenceInsensitiveAt f.protonReferenceFrequency f.selectedRegime ∧
      ∀ o, 0 < adjacentFrequency 1 (w o) (q o) 0 :=
  fun _ => HughesFramework.rank_two_spin_half_response_supplies_proton_reference_control

#print axioms HughesFramework.rank_two_spin_half_response_supplies_proton_reference_control
