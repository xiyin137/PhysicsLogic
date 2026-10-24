import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Which Contact Chains Belong to a Fixed Order?

Source: the original author TeX, between labels 11 and 14. This is the
pionless two-body bubble-chain sector, not the pion-inclusive theory.

A nonempty list records the successive contact vertices of one chain.
An entry n denotes C_(2n) p^(2n); k vertices have k-1 loop factors.
The imported physical power-counting inputs are the coupling exponents and
the loop exponent. Products add exponents. These are assigned soft-momentum
orders, not bounds on amplitudes or proofs of convergence; cancellations,
vanishing coefficients, and extra fine tuning need separate treatment.

Natural MS counting assigns coupling order zero and loop order one. KSW's
enhanced PDS counting at mu of order p assigns C_(2n) order -(n+1), with
loop order one. The latter scaling assignment is an input here, not a
deduction from a large scattering length alone. The theorems derive which
diagrams that assignment requires, rather than assume a resummation flag.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting

/-- Order of the vertex product and k-1 loops of a nonempty contact chain.
The empty list is not a physical chain; physical statements exclude it. -/
def momentumOrder (couplingOrder : Nat -> Int) (loopOrder : Int)
    (vertices : List Nat) : Int :=
  (vertices.map (fun n => couplingOrder n + 2 * (n : Int))).sum +
    loopOrder * ((vertices.length - 1 : Nat) : Int)

private theorem enhanced_vertex_sum (vertices : List Nat) :
    (vertices.map (fun (n : Nat) => -((n : Int) + 1) + 2 * (n : Int))).sum =
      (vertices.sum : Int) - (vertices.length : Int) := by
  induction vertices with
  | nil => simp
  | cons n tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    rw [ih]
    omega

private theorem natural_vertex_sum (vertices : List Nat) :
    (vertices.map (fun (n : Nat) => (0 : Int) + 2 * (n : Int))).sum =
      2 * (vertices.sum : Int) := by
  induction vertices with
  | nil => simp
  | cons n tail ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]
    omega

theorem enhanced_order_counts_derivatives_not_leading_bubbles
    (vertices : List Nat) (nonempty : vertices ≠ []) :
    momentumOrder (fun n => -((n : Int) + 1)) 1 vertices =
      (vertices.sum : Int) - 1 := by
  have positive : 0 < vertices.length := List.length_pos_iff.mpr nonempty
  unfold momentumOrder
  rw [enhanced_vertex_sum]
  simp only [one_mul]
  omega

theorem natural_order_counts_both_derivatives_and_loops
    (vertices : List Nat) :
    momentumOrder (fun _ => 0) 1 vertices =
      2 * (vertices.sum : Int) + ((vertices.length - 1 : Nat) : Int) := by
  simp only [momentumOrder, natural_vertex_sum, one_mul]

private theorem zero_sum_iff_leading_contacts (vertices : List Nat) :
    vertices.sum = 0 <-> vertices = List.replicate vertices.length 0 := by
  induction vertices with
  | nil => simp
  | cons n tail ih =>
    simp [List.replicate_succ, ih, Nat.add_eq_zero_iff]

private theorem one_sum_iff_single_derivative_contact (vertices : List Nat) :
    vertices.sum = 1 <->
      exists left right : Nat,
        vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0 := by
  constructor
  · induction vertices with
    | nil => simp
    | cons n tail ih =>
      intro total
      have sum : n + tail.sum = 1 := total
      by_cases zero : n = 0
      · subst n
        obtain ⟨left, right, shape⟩ := ih (by omega)
        exact ⟨left + 1, right, by simp [List.replicate_succ, shape]⟩
      · have one : n = 1 := by omega
        have tailZero : tail.sum = 0 := by omega
        exact ⟨0, tail.length, by
          rw [one, (zero_sum_iff_leading_contacts tail).mp tailZero]
          simp⟩
  · rintro ⟨left, right, rfl⟩
    simp

/-- At leading order every allowed chain contains C0 only. There is no
restriction on its loop count. This is an order-selection statement, not
the evaluation or convergence of the infinite bubble sum. -/
theorem leading_order_iff_only_leading_contacts
    (vertices : List Nat) (nonempty : vertices ≠ []) :
    momentumOrder (fun n => -((n : Int) + 1)) 1 vertices <= -1 <->
      vertices = List.replicate vertices.length 0 := by
  rw [enhanced_order_counts_derivatives_not_leading_bubbles vertices nonempty]
  rw [← zero_sum_iff_leading_contacts]
  omega

/-- At order p^0 there is exactly one C2 p^2 vertex, with any number of
C0 vertices on either side. In particular this is not a C0+C2 resummation. -/
theorem first_correction_iff_one_dressed_derivative_contact
    (vertices : List Nat) (nonempty : vertices ≠ []) :
    momentumOrder (fun n => -((n : Int) + 1)) 1 vertices = 0 <->
      exists left right : Nat,
        vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0 := by
  rw [enhanced_order_counts_derivatives_not_leading_bubbles vertices nonempty]
  rw [← one_sum_iff_single_derivative_contact]
  omega

/-- Complete diagram selection through the first correction, conditional on
the stated PDS scaling assignment and the contact-chain topology. -/
theorem through_first_correction_iff_leading_or_single_insertion
    (vertices : List Nat) (nonempty : vertices ≠ []) :
    momentumOrder (fun n => -((n : Int) + 1)) 1 vertices <= 0 <->
      vertices = List.replicate vertices.length 0 ∨
        exists left right : Nat,
          vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0 := by
  rw [enhanced_order_counts_derivatives_not_leading_bubbles vertices nonempty]
  rw [← zero_sum_iff_leading_contacts, ← one_sum_iff_single_derivative_contact]
  omega

/-- Every finite loop cutoff omits a chain still assigned leading order.
This obstructs order-completeness of a finite loop truncation, not numerical
convergence of a geometric series at a particular momentum. -/
theorem no_finite_loop_cutoff_is_complete_at_leading_order (cutoff : Nat) :
    exists vertices : List Nat, vertices ≠ [] ∧
      cutoff < vertices.length - 1 ∧
      momentumOrder (fun n => -((n : Int) + 1)) 1 vertices = -1 := by
  refine ⟨List.replicate (cutoff + 2) 0, by simp, ?_, ?_⟩
  · simp
  · rw [enhanced_order_counts_derivatives_not_leading_bubbles _ (by simp)]
    simp

/-- The literal order of a chain with only leading contacts. No assignment
to the derivative contacts is needed to decide this sector. -/
theorem leading_bubble_chain_order (contactOrder loopOrder : Int) (loops : Nat) :
    momentumOrder (fun _ => contactOrder) loopOrder (List.replicate (loops + 1) 0) =
      ((loops : Int) + 1) * contactOrder + (loops : Int) * loopOrder := by
  simp [momentumOrder, List.map_replicate, List.sum_replicate, mul_comm]

/-- In this chain topology, unbounded loop count at assigned order -1 is
equivalent to the source's leading-contact and loop exponents. It concerns
order completeness, not failure of numerical convergence of a bubble sum. -/
theorem unbounded_leading_bubbles_iff_source_orders (contactOrder loopOrder : Int) :
    (forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
      momentumOrder (fun _ => contactOrder) loopOrder (List.replicate (loops + 1) 0) = -1) ↔
      (contactOrder = -1 ∧ loopOrder = 1) := by
  simp_rw [leading_bubble_chain_order]
  constructor
  · intro unbounded
    obtain ⟨first, _positive, firstOrder⟩ := unbounded 0
    obtain ⟨second, larger, secondOrder⟩ := unbounded first
    have distinct : (first : Int) < (second : Int) := by exact_mod_cast larger
    have cancelled : contactOrder + loopOrder = 0 := by
      have product : ((second : Int) - first) * (contactOrder + loopOrder) = 0 := by
        linear_combination secondOrder - firstOrder
      exact (mul_eq_zero.mp product).resolve_left (by omega)
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩ cutoff
    exact ⟨cutoff + 1, by omega, by omega⟩

private theorem augmented_vertex_sum (couplingOrder : Nat -> Int)
    (vertices : List Nat) :
    (vertices.map (fun n => couplingOrder n + 2 * (n : Int) + 1)).sum =
      (vertices.map (fun n => couplingOrder n + 2 * (n : Int))).sum + vertices.length := by
  induction vertices with
  | nil => simp
  | cons n tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    omega

private theorem first_correction_vertex_sum
    (weight : Nat -> Int) (leading : weight 0 = 0) (derivative : weight 1 = 1)
    (higher : forall n, 2 <= n -> 2 <= weight n) (vertices : List Nat) :
    0 <= (vertices.map weight).sum ∧
      ((vertices.map weight).sum <= 0 ↔ vertices.sum = 0) ∧
      ((vertices.map weight).sum <= 1 ↔ vertices.sum <= 1) := by
  induction vertices with
  | nil => simp
  | cons n tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases ih with ⟨nonnegative, zero, one⟩
    rcases n with _ | n
    · simp only [leading, zero_add]
      exact ⟨nonnegative, zero, one⟩
    · rcases n with _ | n
      · simp only [derivative]
        omega
      · have large : 2 <= weight (n + 1 + 1) := higher _ (by omega)
        omega

/-- Exact assumptions for the complete leading/first-correction chain sector.
The source's all-order equality is sufficient but unnecessarily strong here:
only the two retained contacts have fixed orders. Every higher vertex merely
has to lie beyond order zero. These are assigned diagram orders, not numerical
amplitude bounds, nonzero coefficients, or a physical remainder estimate. -/
theorem first_correction_sector_iff_minimal_contact_orders
    (couplingOrder : Nat -> Int) (loopOrder : Int) :
    ((forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
        momentumOrder (fun _ => couplingOrder 0) loopOrder
          (List.replicate (loops + 1) 0) = -1) ∧
      (forall vertices : List Nat, vertices ≠ [] ->
        (momentumOrder couplingOrder loopOrder vertices <= 0 ↔ vertices.sum <= 1))) ↔
      couplingOrder 0 = -1 ∧ loopOrder = 1 ∧ couplingOrder 1 = -2 ∧
        (forall n, 2 <= n -> 1 <= couplingOrder n + 2 * (n : Int)) := by
  constructor
  · rintro ⟨bubbles, selected⟩
    obtain ⟨leading, loop⟩ :=
      (unbounded_leading_bubbles_iff_source_orders _ _).mp bubbles
    have single := (selected [1] (by simp)).mpr (by norm_num)
    have double := (selected [1, 1] (by simp)).not.mpr (by norm_num)
    have derivative : couplingOrder 1 = -2 := by
      simp [momentumOrder, loop] at single double
      omega
    refine ⟨leading, loop, derivative, ?_⟩
    intro n higher
    have excluded := (selected [n] (by simp)).not.mpr (by simp; omega)
    simpa [momentumOrder] using excluded
  · rintro ⟨leading, loop, derivative, higher⟩
    refine ⟨(unbounded_leading_bubbles_iff_source_orders _ _).mpr ⟨leading, loop⟩, ?_⟩
    intro vertices nonempty
    have positive : 0 < vertices.length := List.length_pos_iff.mpr nonempty
    have classified := first_correction_vertex_sum
      (fun n => couplingOrder n + 2 * (n : Int) + 1)
      (by simp [leading]) (by simp [derivative])
      (fun n hn => by dsimp; have := higher n hn; omega) vertices
    have sum := augmented_vertex_sum couplingOrder vertices
    simp only [momentumOrder, loop, one_mul]
    omega

/-- The same minimal criterion in the source-shaped language: arbitrarily
many leading bubbles and exactly one dressed derivative insertion through
the first correction. No exact order for an excluded higher contact is needed. -/
theorem minimal_orders_select_leading_bubbles_and_one_derivative_insertion
    (couplingOrder : Nat -> Int) (loopOrder : Int)
    (leading : couplingOrder 0 = -1) (derivative : couplingOrder 1 = -2)
    (higher : forall n, 2 <= n -> 1 <= couplingOrder n + 2 * (n : Int))
    (loop : loopOrder = 1) :
    (forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
      momentumOrder (fun _ => couplingOrder 0) loopOrder
        (List.replicate (loops + 1) 0) = -1) ∧
    (forall vertices : List Nat, vertices ≠ [] ->
      (momentumOrder couplingOrder loopOrder vertices <= 0 ↔
        vertices = List.replicate vertices.length 0 ∨
          exists left right : Nat,
            vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0)) := by
  have sector := (first_correction_sector_iff_minimal_contact_orders _ _).mpr
    ⟨leading, loop, derivative, higher⟩
  refine ⟨sector.1, ?_⟩
  intro vertices nonempty
  rw [sector.2 vertices nonempty, ← zero_sum_iff_leading_contacts,
    ← one_sum_iff_single_derivative_contact]
  omega

/-- At a fixed assigned order, derivative degree is bounded even though the
number of leading bubbles is unbounded. No estimate of omitted terms follows. -/
theorem fixed_order_bounds_derivative_degree
    (vertices : List Nat) (nonempty : vertices ≠ []) (order : Int) :
    momentumOrder (fun n => -((n : Int) + 1)) 1 vertices <= order <->
      (vertices.sum : Int) <= order + 1 := by
  rw [enhanced_order_counts_derivatives_not_leading_bubbles vertices nonempty]
  omega

/-- Unlike enhanced counting, natural counting admits only finitely many
loops at each fixed nonnegative momentum order. -/
theorem natural_counting_bounds_loop_count
    (vertices : List Nat) (order : Nat)
    (retained : momentumOrder (fun _ => 0) 1 vertices <= (order : Int)) :
    vertices.length - 1 <= order := by
  rw [natural_order_counts_both_derivatives_and_loops] at retained
  omega

/-- Resumming C2 along with C0 includes diagrams outside the first correction.
The two-insertion chain is admitted as a diagram, but has order p^1, not p^0. -/
theorem two_derivative_insertions_are_beyond_the_first_correction :
    momentumOrder (fun n => -((n : Int) + 1)) 1 [1, 1] = 1 ∧
      ¬momentumOrder (fun n => -((n : Int) + 1)) 1 [1, 1] <= 0 := by
  norm_num [momentumOrder]

/-- No finite bound on the number of C0 vertices retains every chain through
the first correction. This is a statement about required diagram content. -/
theorem leading_contact_occurrences_unbounded_through_first_correction (bound : Nat) :
    exists vertices : List Nat, vertices ≠ [] ∧
      momentumOrder (fun n => -((n : Int) + 1)) 1 vertices <= 0 ∧
      bound < vertices.count 0 := by
  refine ⟨List.replicate (bound + 1) 0, by simp, ?_, by simp⟩
  rw [enhanced_order_counts_derivatives_not_leading_bubbles _ (by simp)]
  simp

/-- Every positive-derivative contact has finitely many allowed insertions
through order zero. The bound concerns insertions, not the number of C0
bubbles dressing them, and makes no numerical convergence assertion. -/
theorem derivative_contact_occurrences_bounded_through_first_correction
    (contact : Nat) (derivative : 0 < contact)
    (vertices : List Nat) (nonempty : vertices ≠ [])
    (retained : momentumOrder (fun n => -((n : Int) + 1)) 1 vertices <= 0) :
    vertices.count contact <= 1 := by
  rcases (through_first_correction_iff_leading_or_single_insertion vertices nonempty).mp
      retained with leading | ⟨left, right, insertion⟩
  · rw [leading]
    simp [List.count_replicate, (Nat.ne_of_gt derivative).symm]
  · rw [insertion]
    by_cases one : contact = 1
    · simp [one, List.count_replicate]
    · simp [List.count_replicate, (Nat.ne_of_gt derivative).symm, Ne.symm one]

/-- A single perturbative C2 insertion can be dressed by arbitrarily many
leading loops. A finite insertion bound must not be read as a loop bound. -/
theorem single_derivative_insertion_has_unbounded_loop_dressing (bound : Nat) :
    exists vertices : List Nat, vertices ≠ [] ∧
      momentumOrder (fun n => -((n : Int) + 1)) 1 vertices = 0 ∧
      vertices.count 1 = 1 ∧ bound < vertices.length - 1 := by
  refine ⟨List.replicate (bound + 2) 0 ++ [1], by simp, ?_, ?_, by simp⟩
  · rw [enhanced_order_counts_derivatives_not_leading_bubbles _ (by simp)]
    simp
  · simp [List.count_replicate]

/-- The physical scaling inputs force an unbounded leading bubble sector
and select precisely the leading chains plus one dressed C2 insertion
through order p^0. Neither conclusion is an input. The topology and the
interpretation of the assigned orders are exposed above; convergence,
remainder bounds and derivation of the coupling exponents remain separate. -/
theorem enhanced_counting_requires_all_leading_bubbles_and_only_one_first_correction
    (couplingOrder : Nat -> Int) (loopOrder : Int)
    (couplingScaling : forall n, couplingOrder n = -((n : Int) + 1))
    (loopScaling : loopOrder = 1) :
    (forall cutoff : Nat, exists vertices : List Nat, vertices ≠ [] ∧
      cutoff < vertices.length - 1 ∧
      momentumOrder couplingOrder loopOrder vertices = -1) ∧
    (forall vertices : List Nat, vertices ≠ [] ->
      (momentumOrder couplingOrder loopOrder vertices <= 0 <->
        vertices = List.replicate vertices.length 0 ∨
          exists left right : Nat,
            vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0)) := by
  rw [show couplingOrder = (fun (n : Nat) => -((n : Int) + 1)) from funext couplingScaling,
    loopScaling]
  exact ⟨no_finite_loop_cutoff_is_complete_at_leading_order,
    through_first_correction_iff_leading_or_single_insertion⟩

end PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting
