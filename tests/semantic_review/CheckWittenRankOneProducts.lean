import PhysicsLogic.Papers.WittenIndex1982.RankOneCartan

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.WittenIndex1982.RankOneCartan

example : pairOperator ≠ 0 ∧ pairOperator ^ 2 = 0 :=
  the_pair_is_nonzero_but_its_second_power_vanishes

example : (∀ spin, creator spin ≠ 0) ∧
    ∀ spin, pairOperator * creator spin = 0 ∧ creator spin * pairOperator = 0 :=
  nonzero_components_have_zero_mixed_products

example : (∀ spin, creator spin ≠ 0) ∧
    ∀ spins : Fin 3 → Fin 2, creator (spins 0) * creator (spins 1) * creator (spins 2) = 0 :=
  every_three_creator_word_vanishes_in_the_two_mode_sector

example : creator 0 * creator 1 = (1 / 2 : Complex) • pairOperator ∧
    creator 1 * creator 0 = (-1 / 2 : Complex) • pairOperator ∧
      ∀ spin, creator spin * creator spin = 0 :=
  v_products_depend_on_both_spin_components

#print axioms the_pair_is_nonzero_but_its_second_power_vanishes
#print axioms nonzero_components_have_zero_mixed_products
#print axioms every_three_creator_word_vanishes_in_the_two_mode_sector
#print axioms v_products_depend_on_both_spin_components

