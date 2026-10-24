import PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting

example : forall (contactOrder loopOrder : Int) (loops : Nat),
    PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.momentumOrder
      (fun _ => contactOrder) loopOrder (List.replicate (loops + 1) 0) =
      ((loops : Int) + 1) * contactOrder + (loops : Int) * loopOrder :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.leading_bubble_chain_order

example : forall (contactOrder loopOrder : Int),
    (forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
      PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.momentumOrder
        (fun _ => contactOrder) loopOrder (List.replicate (loops + 1) 0) = -1) ↔
      (contactOrder = -1 ∧ loopOrder = 1) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.unbounded_leading_bubbles_iff_source_orders

-- Matching the tree's enhanced order alone is insufficient: a wrong loop
-- exponent destroys the unbounded leading sector. Natural MS also lacks it.
example : ¬(forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
    PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.momentumOrder
      (fun _ => (-1 : Int)) 2 (List.replicate (loops + 1) 0) = -1) := by
  rw [PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.unbounded_leading_bubbles_iff_source_orders]
  norm_num

example : ¬(forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
    PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.momentumOrder
      (fun _ => (0 : Int)) 1 (List.replicate (loops + 1) 0) = -1) := by
  rw [PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting.unbounded_leading_bubbles_iff_source_orders]
  norm_num

open PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting

example : forall (c : Nat -> Int) (l : Int),
    ((forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
        momentumOrder (fun _ => c 0) l (List.replicate (loops + 1) 0) = -1) ∧
      (forall v : List Nat, v ≠ [] -> (momentumOrder c l v <= 0 ↔ v.sum <= 1))) ↔
      c 0 = -1 ∧ l = 1 ∧ c 1 = -2 ∧
        (forall n, 2 <= n -> 1 <= c n + 2 * (n : Int)) :=
  first_correction_sector_iff_minimal_contact_orders

example : forall (c : Nat -> Int) (l : Int),
    c 0 = -1 -> c 1 = -2 ->
    (forall n, 2 <= n -> 1 <= c n + 2 * (n : Int)) -> l = 1 ->
    (forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
      momentumOrder (fun _ => c 0) l (List.replicate (loops + 1) 0) = -1) ∧
    (forall v : List Nat, v ≠ [] -> (momentumOrder c l v <= 0 ↔
      v = List.replicate v.length 0 ∨
        exists a b : Nat, v = List.replicate a 0 ++ [1] ++ List.replicate b 0)) :=
  minimal_orders_select_leading_bubbles_and_one_derivative_insertion

-- Excluded contacts need not have the source's exact enhanced order.
-- Their natural order zero still leaves the whole first-correction sector intact.
example :
    let c : Nat -> Int := fun n => if n = 0 then -1 else if n = 1 then -2 else 0
    ((forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
        momentumOrder (fun _ => c 0) 1 (List.replicate (loops + 1) 0) = -1) ∧
      (forall v : List Nat, v ≠ [] -> (momentumOrder c 1 v <= 0 ↔ v.sum <= 1))) ∧
      ¬(forall n, c n = -((n : Int) + 1)) := by
  dsimp only
  refine ⟨(first_correction_sector_iff_minimal_contact_orders
    (fun n => if n = 0 then -1 else if n = 1 then -2 else 0) 1).mpr
    ⟨by norm_num, rfl, by norm_num, ?_⟩, ?_⟩
  · intro n high
    simp only [if_neg (by omega : n ≠ 0), if_neg (by omega : n ≠ 1), zero_add]
    omega
  · intro exactOrders
    have wrong := exactOrders 2
    norm_num at wrong

-- A C4 vertex at order zero is not excluded: the higher-vertex inequality
-- is a genuine physics-logic boundary, not a dispensable interface condition.
example :
    let c : Nat -> Int := fun n => if n = 0 then -1 else if n = 1 then -2 else -4
    momentumOrder c 1 [2] = 0 ∧ ¬([2] : List Nat).sum <= 1 := by
  norm_num [momentumOrder]

-- Promoting C2 to order -3 admits arbitrarily many derivative insertions
-- at leading order, rather than the single insertion of the source argument.
example :
    let c : Nat -> Int := fun n => if n = 0 then -1 else -3
    momentumOrder c 1 [1, 1] = -1 ∧ ¬([1, 1] : List Nat).sum <= 1 := by
  norm_num [momentumOrder]

#print axioms first_correction_sector_iff_minimal_contact_orders
#print axioms minimal_orders_select_leading_bubbles_and_one_derivative_insertion

example : forall (v : List Nat), v ≠ [] ->
    momentumOrder (fun n => -((n : Int) + 1)) 1 v = (v.sum : Int) - 1 :=
  enhanced_order_counts_derivatives_not_leading_bubbles

example : forall (v : List Nat),
    momentumOrder (fun _ => 0) 1 v = 2 * (v.sum : Int) + ((v.length - 1 : Nat) : Int) :=
  natural_order_counts_both_derivatives_and_loops

example : forall (v : List Nat), v ≠ [] ->
    (momentumOrder (fun n => -((n : Int) + 1)) 1 v <= -1 <->
      v = List.replicate v.length 0) := leading_order_iff_only_leading_contacts

example : forall (v : List Nat), v ≠ [] ->
    (momentumOrder (fun n => -((n : Int) + 1)) 1 v = 0 <->
      exists l r : Nat, v = List.replicate l 0 ++ [1] ++ List.replicate r 0) :=
  first_correction_iff_one_dressed_derivative_contact

example : forall (v : List Nat), v ≠ [] ->
    (momentumOrder (fun n => -((n : Int) + 1)) 1 v <= 0 <->
      v = List.replicate v.length 0 ∨
      exists l r : Nat, v = List.replicate l 0 ++ [1] ++ List.replicate r 0) :=
  through_first_correction_iff_leading_or_single_insertion

example : forall cutoff : Nat, exists v : List Nat, v ≠ [] ∧
    cutoff < v.length - 1 ∧ momentumOrder (fun n => -((n : Int) + 1)) 1 v = -1 :=
  no_finite_loop_cutoff_is_complete_at_leading_order

example : forall (v : List Nat), v ≠ [] -> forall order : Int,
    (momentumOrder (fun n => -((n : Int) + 1)) 1 v <= order <->
      (v.sum : Int) <= order + 1) := fixed_order_bounds_derivative_degree

example : forall (v : List Nat) (order : Nat),
    momentumOrder (fun _ => 0) 1 v <= (order : Int) -> v.length - 1 <= order :=
  natural_counting_bounds_loop_count

example : momentumOrder (fun n => -((n : Int) + 1)) 1 [1, 1] = 1 ∧
    ¬momentumOrder (fun n => -((n : Int) + 1)) 1 [1, 1] <= 0 :=
  two_derivative_insertions_are_beyond_the_first_correction

example : forall (c : Nat -> Int) (l : Int),
    (forall n, c n = -((n : Int) + 1)) -> l = 1 ->
    (forall cutoff : Nat, exists v : List Nat, v ≠ [] ∧ cutoff < v.length - 1 ∧
      momentumOrder c l v = -1) ∧
    (forall v : List Nat, v ≠ [] ->
      (momentumOrder c l v <= 0 <-> v = List.replicate v.length 0 ∨
        exists a b : Nat, v = List.replicate a 0 ++ [1] ++ List.replicate b 0)) :=
  enhanced_counting_requires_all_leading_bubbles_and_only_one_first_correction

#print axioms enhanced_counting_requires_all_leading_bubbles_and_only_one_first_correction

example : ∀ bound : Nat, ∃ v : List Nat, v ≠ [] ∧
    momentumOrder (fun n => -((n : Int) + 1)) 1 v ≤ 0 ∧ bound < v.count 0 :=
  leading_contact_occurrences_unbounded_through_first_correction

example : ∀ n : Nat, 0 < n → ∀ v : List Nat, v ≠ [] →
    momentumOrder (fun k => -((k : Int) + 1)) 1 v ≤ 0 → v.count n ≤ 1 :=
  derivative_contact_occurrences_bounded_through_first_correction

example : ∀ bound : Nat, ∃ v : List Nat, v ≠ [] ∧
    momentumOrder (fun n => -((n : Int) + 1)) 1 v = 0 ∧
      v.count 1 = 1 ∧ bound < v.length - 1 :=
  single_derivative_insertion_has_unbounded_loop_dressing
