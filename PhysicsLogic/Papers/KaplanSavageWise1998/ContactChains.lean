import PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching
import PhysicsLogic.Papers.KaplanSavageWise1998.ContactPowerCounting
import PhysicsLogic.Framework.LargeScatteringLengthResummation
import PhysicsLogic.Paradigm.EffectiveTheory
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Actual Finite Pionless Contact Chains

In the original author TeX before label 6, the PDS loop supplies
`-M/(4 pi) (mu + i p)`. Write `g_n = M C_(2n)/(4 pi)` and
`f = M A/(4 pi)`. One ordered, nonempty chain has one factor g_n per
contact, p^(2 sum n), and length-1 normalized loop factors. Its overall
minus sign agrees with the tree term of the source amplitude.

This scalar on-shell pionless S-wave model uses the paper's loop evaluation
and derivative reduction. It is not an arbitrary QFT diagram evaluator.
Empty lists are not physical chains. No sum over infinitely many chains is
defined, and no convergence or physical remainder estimate is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains

/-- The reduced amplitude of one ordered chain after the PDS loop calculation.
The physical domain and the exclusion of the empty list are theorem premises. -/
noncomputable def amplitude (g : Nat -> Real) (mu p : Real) (vertices : List Nat) : Complex :=
  -((vertices.map (fun n => (g n : Complex))).prod *
    (p : Complex) ^ (2 * vertices.sum) *
    (-((mu : Complex) + Complex.I * (p : Complex))) ^ (vertices.length - 1))

private theorem amplitude_tree (g : Nat -> Real) (mu p : Real) (n : Nat) :
    amplitude g mu p [n] = -(g n : Complex) * (p : Complex) ^ (2 * n) := by
  simp [amplitude]

private theorem amplitude_prepend (g : Nat -> Real) (mu p : Real)
    (n : Nat) (tail : List Nat) (nonempty : tail ≠ []) :
    amplitude g mu p (n :: tail) =
      (g n : Complex) * (p : Complex) ^ (2 * n) *
        (-((mu : Complex) + Complex.I * (p : Complex))) * amplitude g mu p tail := by
  have positive : 0 < tail.length := List.length_pos_iff.mpr nonempty
  have loop : (-((mu : Complex) + Complex.I * (p : Complex))) ^ tail.length =
      (-((mu : Complex) + Complex.I * (p : Complex))) ^ (tail.length - 1) *
        (-((mu : Complex) + Complex.I * (p : Complex))) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 <= tail.length)] using
      (pow_succ (-((mu : Complex) + Complex.I * (p : Complex))) (tail.length - 1))
  simp only [amplitude, List.map_cons, List.prod_cons, List.sum_cons, List.length_cons,
    Nat.add_sub_cancel, Nat.mul_add, pow_add]
  rw [loop]
  ring

/-- A complete characterization on physical, nonempty chains by the tree
vertex and the effect of adjoining one PDS bubble and vertex. The original
source supplies the scalar on-shell vertex and subtracted loop rules; this
checks their composition for every chain. The empty-list value is unconstrained,
and these finite rules do not evaluate an infinite bubble sum. -/
theorem chain_evaluation_iff_tree_and_pds_composition
    (g : Nat -> Real) (mu p : Real) (evaluate : List Nat -> Complex) :
    (forall vertices, vertices ≠ [] -> evaluate vertices = amplitude g mu p vertices) ↔
      ((forall n, evaluate [n] = -(g n : Complex) * (p : Complex) ^ (2 * n)) ∧
        (forall n tail, tail ≠ [] -> evaluate (n :: tail) =
          (g n : Complex) * (p : Complex) ^ (2 * n) *
            (-((mu : Complex) + Complex.I * (p : Complex))) * evaluate tail)) := by
  constructor
  · intro agrees
    constructor
    · intro n
      rw [agrees [n] (by simp), amplitude_tree]
    · intro n tail nonempty
      rw [agrees (n :: tail) (by simp), agrees tail nonempty]
      exact amplitude_prepend g mu p n tail nonempty
  · rintro ⟨tree, prepend⟩ vertices
    induction vertices with
    | nil => simp
    | cons n tail ih =>
      intro _
      by_cases empty : tail = []
      · subst tail
        rw [tree, amplitude_tree]
      · rw [prepend n tail empty, ih empty, amplitude_prepend g mu p n tail empty]

private theorem chain_norm (g : Nat -> Real) (mu p : Real) (vertices : List Nat)
    (nonnegative : 0 <= p) :
    ‖amplitude g mu p vertices‖ =
      (vertices.map (fun n => |g n|)).prod * p ^ (2 * vertices.sum) *
        ‖(mu : Complex) + Complex.I * (p : Complex)‖ ^ (vertices.length - 1) := by
  simp only [amplitude, norm_neg, norm_mul, norm_pow, List.norm_prod, List.map_map,
    Function.comp_def, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg nonnegative]

private theorem normalized_product (g : Nat -> Real) (cutoff p : Real)
    (cutoffPositive : 0 < cutoff) (positive : 0 < p) (vertices : List Nat) :
    (vertices.map (fun n => |cutoff ^ n * p ^ (n + 1) * g n|)).prod =
      cutoff ^ vertices.sum * p ^ (vertices.sum + vertices.length) *
        (vertices.map (fun n => |g n|)).prod := by
  induction vertices with
  | nil => simp
  | cons n tail ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
    rw [ih]
    simp only [abs_mul, abs_of_pos (pow_pos cutoffPositive _),
      abs_of_pos (pow_pos positive _), abs_of_pos positive,
      pow_add, pow_succ]
    ring

/-- Exact rescaling with the actual subtraction scale retained. The source
chooses mu comparable to p, not necessarily equal to p. The derivative degree
comes from the same evaluated vertex and loop factors, not an assigned label. -/
theorem normalized_chain_magnitude_at_scale
    (g : Nat -> Real) (mu cutoff p : Real) (vertices : List Nat)
    (cutoffPositive : 0 < cutoff) (positive : 0 < p) (nonempty : Ne vertices []) :
    p * ‖amplitude g mu p vertices‖ =
      ‖((mu / p : Real) : Complex) + Complex.I‖ ^ (vertices.length - 1) *
        (p / cutoff) ^ vertices.sum *
          (vertices.map (fun n => |cutoff ^ n * p ^ (n + 1) * g n|)).prod := by
  have loop : (mu : Complex) + Complex.I * (p : Complex) =
      (p : Complex) * (((mu / p : Real) : Complex) + Complex.I) := by
    push_cast
    field_simp [ne_of_gt positive]
  rw [chain_norm g mu p vertices (le_of_lt positive), loop, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos positive, mul_pow,
    normalized_product g cutoff p cutoffPositive positive vertices]
  have lengthPositive : 0 < vertices.length := List.length_pos_iff.mpr nonempty
  have exponents : vertices.sum + vertices.length =
      vertices.sum + (vertices.length - 1) + 1 := by omega
  rw [exponents]
  simp only [div_pow, two_mul, pow_add, pow_succ]
  field_simp

/-- The former equal-scale identity is preserved exactly as a specialization. -/
theorem normalized_chain_magnitude
    (g : Nat -> Real) (cutoff p : Real) (vertices : List Nat)
    (cutoffPositive : 0 < cutoff) (positive : 0 < p) (nonempty : Ne vertices []) :
    p * ‖amplitude g p p vertices‖ =
      ‖(1 : Complex) + Complex.I‖ ^ (vertices.length - 1) *
        (p / cutoff) ^ vertices.sum *
          (vertices.map (fun n => |cutoff ^ n * p ^ (n + 1) * g n|)).prod := by
  simpa only [div_self (ne_of_gt positive), Complex.ofReal_one] using
    normalized_chain_magnitude_at_scale g p cutoff p vertices cutoffPositive positive nonempty

private theorem product_bound (b : Nat -> Real) (a r : Real) (vertices : List Nat)
    (aNonnegative : 0 <= a) (rNonnegative : 0 <= r)
    (bounds : forall n, n ∈ vertices -> |b n| <= a * r ^ n) :
    (vertices.map (fun n => |b n|)).prod <= a ^ vertices.length * r ^ vertices.sum := by
  induction vertices with
  | nil => simp
  | cons n tail ih =>
    have tailBound := ih (fun j member => bounds j (List.mem_cons_of_mem _ member))
    have headBound := bounds n (List.mem_cons_self ..)
    have product := mul_le_mul headBound tailBound
      (List.prod_nonneg (fun x member => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
        exact abs_nonneg _)) (mul_nonneg aNonnegative (pow_nonneg rNonnegative _))
    simpa [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons,
      pow_succ, pow_add, mul_assoc, mul_left_comm, mul_comm] using product

/-- A finite contact bound transfers to every chain built from those contacts.
The prefactor depends on chain length; this is not a bound on the infinite sum. -/
theorem contact_bounds_bound_chain
    (g : Nat -> Real) (cutoff p a r : Real) (vertices : List Nat)
    (cutoffPositive : 0 < cutoff) (positive : 0 < p) (nonempty : Ne vertices [])
    (aNonnegative : 0 <= a) (rNonnegative : 0 <= r)
    (bounds : forall n, n ∈ vertices -> |cutoff ^ n * p ^ (n + 1) * g n| <= a * r ^ n) :
    p * ‖amplitude g p p vertices‖ <=
      ‖(1 : Complex) + Complex.I‖ ^ (vertices.length - 1) * a ^ vertices.length *
        (r * p / cutoff) ^ vertices.sum := by
  rw [normalized_chain_magnitude g cutoff p vertices cutoffPositive positive nonempty]
  have controlled := product_bound (fun n => cutoff ^ n * p ^ (n + 1) * g n)
    a r vertices aNonnegative rNonnegative bounds
  calc
    _ <= ‖(1 : Complex) + Complex.I‖ ^ (vertices.length - 1) * (p / cutoff) ^ vertices.sum *
        (a ^ vertices.length * r ^ vertices.sum) :=
      mul_le_mul_of_nonneg_left controlled (by positivity)
    _ = _ := by simp only [mul_div_assoc, mul_pow]; ring

/-- Finite effective-range matching bounds actual PDS chains. No coupling or
loop exponent assignment is a hypothesis. Only contacts through last occur. -/
theorem matching_bounds_every_retained_chain
    (g k : Nat -> Real) (last : Nat) (p cutoff inverseLength rho bound : Real)
    (positive : 0 < p) (cutoffPositive : 0 < cutoff) (belowCutoff : p <= cutoff)
    (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (boundNonnegative : 0 <= bound)
    (leading : (inverseLength - p) * g 0 = 1)
    (matching : forall n, n < last -> (inverseLength - p) * g (n + 1) =
      (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j))
    (natural : forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound)
    (vertices : List Nat) (nonempty : Ne vertices [])
    (retained : forall n, n ∈ vertices -> n <= last) :
    p * ‖amplitude g p p vertices‖ <=
      ‖(1 : Complex) + Complex.I‖ ^ (vertices.length - 1) *
        (1 / (1 - rho)) ^ vertices.length *
          ((1 + bound / (1 - rho)) * p / cutoff) ^ vertices.sum := by
  have marginPositive : 0 < 1 - rho := sub_pos.mpr ratioBelowOne
  apply contact_bounds_bound_chain g cutoff p (1 / (1 - rho))
    (1 + bound / (1 - rho)) vertices cutoffPositive positive nonempty
    (by positivity) (by positivity)
  intro n member
  exact ContactMatching.finite_matching_jet_derives_enhanced_contact_bounds g k last
    p cutoff inverseLength rho bound positive cutoffPositive belowCutoff window ratioBelowOne
    boundNonnegative leading matching natural n (retained n member)

/-- Leading matching gives a lower bound as well as an upper bound. This
rules out a vanishing C0 and needs no effective-range naturalness premise. -/
theorem leading_matching_bounds_normalized_contact
    (g0 p inverseLength rho : Real) (positive : 0 < p)
    (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (leading : (inverseLength - p) * g0 = 1) :
    1 / (1 + rho) <= |p * g0| /\ |p * g0| <= 1 / (1 - rho) := by
  have ratioNonnegative : 0 <= rho := by nlinarith [abs_nonneg inverseLength]
  have sides := abs_le.mp window
  have denominatorNegative : inverseLength - p < 0 := by nlinarith
  have matched := congrArg abs leading
  rw [abs_mul, abs_of_neg denominatorNegative, abs_one] at matched
  have lower := mul_le_mul_of_nonneg_right
    (show (1 - rho) * p <= -(inverseLength - p) by nlinarith) (abs_nonneg g0)
  have upper := mul_le_mul_of_nonneg_right
    (show -(inverseLength - p) <= (1 + rho) * p by nlinarith) (abs_nonneg g0)
  rw [abs_mul, abs_of_pos positive]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 1 + rho)).2
    nlinarith
  · apply (le_div_iff₀ (sub_pos.mpr ratioBelowOne)).2
    nlinarith

/-- Every additional leading bubble multiplies the normalized magnitude by
the same dimensionless factor. No p/Lambda factor is gained from the loop. -/
theorem leading_chain_magnitude (g : Nat -> Real) (p : Real)
    (positive : 0 < p) (loops : Nat) :
    p * ‖amplitude g p p (List.replicate (loops + 1) 0)‖ =
      ‖(1 : Complex) + Complex.I‖ ^ loops * |p * g 0| ^ (loops + 1) := by
  simpa using normalized_chain_magnitude g 1 p (List.replicate (loops + 1) 0)
    (by norm_num) positive (by simp)

private theorem leading_chain_is_geometric_term (g : Nat -> Real) (mu p : Real) (loops : Nat) :
    amplitude g mu p (List.replicate (loops + 1) 0) =
      -(g 0 : Complex) * (-(g 0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))) ^ loops := by
  have rules := (chain_evaluation_iff_tree_and_pds_composition g mu p (amplitude g mu p)).mp
    (fun _ _ => rfl)
  induction loops with
  | zero => simpa using rules.1 0
  | succ loops ih =>
    rw [List.replicate_succ, rules.2 0 _ (by simp), ih, pow_succ]
    simp only [Nat.mul_zero, pow_zero, mul_one]
    ring

private theorem geometric_partial_sum_error (a q f : Complex)
    (nonpole : 1 - q ≠ 0) (resummed : f * (1 - q) = a) (loopCut : Nat) :
    ‖(Finset.range (loopCut + 1)).sum (fun loops => a * q ^ loops) - f‖ =
      ‖q‖ ^ (loopCut + 1) * ‖f‖ := by
  have error : (Finset.range (loopCut + 1)).sum (fun loops => a * q ^ loops) - f =
      -f * q ^ (loopCut + 1) := by
    rw [<- Finset.mul_sum]
    apply mul_right_cancel₀ nonpole
    have geometric := geom_sum_mul q (loopCut + 1)
    linear_combination -a * geometric + (q ^ (loopCut + 1) - 1) * resummed
  rw [error, norm_mul, norm_neg, norm_pow, mul_comm]

/-- The finite leading-contact sum at an arbitrary real subtraction scale.
This is the same PDS loop and source amplitude, with no choice mu=p and no
assumption that the geometric series converges. -/
theorem finite_leading_sum_has_exact_error_at_scale
    (g0 mu p : Real) (leadingAmplitude : Complex)
    (positive : 0 < p)
    (sourceTerm : leadingAmplitude = -(g0 : Complex) /
      (1 + (g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))))
    (loopCut : Nat) :
    ‖(Finset.range (loopCut + 1)).sum (fun loops =>
        -(g0 : Complex) * (-(g0 : Complex) *
          ((mu : Complex) + Complex.I * (p : Complex))) ^ loops) - leadingAmplitude‖ =
      (|g0| * ‖(mu : Complex) + Complex.I * (p : Complex)‖) ^ (loopCut + 1) *
        ‖leadingAmplitude‖ := by
  let q : Complex := -(g0 : Complex) * ((mu : Complex) + Complex.I * (p : Complex))
  have nonpole : 1 - q ≠ 0 := by
    simpa [q, PhysicsLogic.Framework.ElasticSWave.contactDenominator] using
      PhysicsLogic.Framework.ElasticSWave.contact_denominator_ne_zero_of_positive_momentum
        g0 mu p positive
  have source : leadingAmplitude * (1 - q) = -(g0 : Complex) := by
    rw [sourceTerm]
    simpa [q] using div_mul_cancel₀ (-(g0 : Complex)) nonpole
  simpa [q, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] using
    geometric_partial_sum_error (-(g0 : Complex)) q leadingAmplitude nonpole source loopCut

/-- Error of the actual finite leading bubble sum against the imported
resummed amplitude, not the magnitude of an individual omitted diagram.
No convergence of the geometric series is needed for this finite identity. -/
theorem finite_leading_sum_has_exact_error
    (g : Nat -> Real) (p : Real) (leadingAmplitude : Complex)
    (positive : 0 < p)
    (sourceTerm : leadingAmplitude = -(g 0 : Complex) /
      (1 + (g 0 : Complex) * ((p : Complex) + Complex.I * (p : Complex))))
    (loopCut : Nat) :
    ‖(Finset.range (loopCut + 1)).sum (fun loops =>
        amplitude g p p (List.replicate (loops + 1) 0)) - leadingAmplitude‖ =
      (‖(1 : Complex) + Complex.I‖ * |p * g 0|) ^ (loopCut + 1) *
        ‖leadingAmplitude‖ := by
  let q : Complex := -(g 0 : Complex) * ((p : Complex) + Complex.I * (p : Complex))
  have term : forall loops : Nat,
      amplitude g p p (List.replicate (loops + 1) 0) = -(g 0 : Complex) * q ^ loops := by
    exact leading_chain_is_geometric_term g p p
  have nonpole : 1 - q ≠ 0 := by
    simpa [q, PhysicsLogic.Framework.ElasticSWave.contactDenominator] using
      PhysicsLogic.Framework.ElasticSWave.contact_denominator_ne_zero_of_positive_momentum
        (g 0) p p positive
  have source : leadingAmplitude * (1 - q) = -(g 0 : Complex) := by
    rw [sourceTerm]
    simpa [q] using div_mul_cancel₀ (-(g 0 : Complex)) nonpole
  have ratio : ‖q‖ = ‖(1 : Complex) + Complex.I‖ * |p * g 0| := by
    have reshape : q = -((p * g 0 : Real) : Complex) * (1 + Complex.I) := by
      dsimp [q]
      push_cast
      ring
    rw [reshape, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  simp_rw [term]
  rw [geometric_partial_sum_error _ _ _ nonpole source, ratio]

/-- On this sufficient large-length window, no finite leading bubble sum is
even within the leading amplitude's own norm of the resummed answer. The
extra window bound is explicit; nonzero omitted diagrams alone do not imply
this conclusion. This is failure of raw loop truncation, not of the EFT's
resummed derivative expansion. -/
theorem matching_obstructs_finite_leading_loop_approximation
    (g : Nat -> Real) (p inverseLength rho : Real) (leadingAmplitude : Complex)
    (positive : 0 < p) (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (leading : (inverseLength - p) * g 0 = 1)
    (sourceTerm : leadingAmplitude = -(g 0 : Complex) /
      (1 + (g 0 : Complex) * ((p : Complex) + Complex.I * (p : Complex))))
    (deepWindow : 1 + rho <= ‖(1 : Complex) + Complex.I‖) (loopCut : Nat) :
    ‖leadingAmplitude‖ <=
      ‖(Finset.range (loopCut + 1)).sum (fun loops =>
        amplitude g p p (List.replicate (loops + 1) 0)) - leadingAmplitude‖ := by
  have nonnegative : 0 <= rho := by nlinarith [abs_nonneg inverseLength]
  have lower := (leading_matching_bounds_normalized_contact (g 0) p inverseLength rho
    positive window ratioBelowOne leading).1
  have loopRatio : 1 <= ‖(1 : Complex) + Complex.I‖ * |p * g 0| := calc
    1 <= ‖(1 : Complex) + Complex.I‖ / (1 + rho) :=
      (one_le_div₀ (by positivity)).2 deepWindow
    _ = ‖(1 : Complex) + Complex.I‖ * (1 / (1 + rho)) := by ring
    _ <= _ := mul_le_mul_of_nonneg_left lower (norm_nonneg _)
  rw [finite_leading_sum_has_exact_error g p leadingAmplitude positive sourceTerm loopCut]
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ loopRatio) (norm_nonneg leadingAmplitude)

/-- All finite leading chains have two-sided bounds with constants depending
on loop count and the fixed window ratio, not on p/Lambda. This does not
assert convergence, nor a lower bound on a sum where cancellation may occur. -/
theorem matching_bounds_leading_chains_on_both_sides
    (g : Nat -> Real) (p inverseLength rho : Real) (positive : 0 < p)
    (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (leading : (inverseLength - p) * g 0 = 1) (loops : Nat) :
    ‖(1 : Complex) + Complex.I‖ ^ loops * (1 / (1 + rho)) ^ (loops + 1) <=
      p * ‖amplitude g p p (List.replicate (loops + 1) 0)‖ /\
    p * ‖amplitude g p p (List.replicate (loops + 1) 0)‖ <=
      ‖(1 : Complex) + Complex.I‖ ^ loops * (1 / (1 - rho)) ^ (loops + 1) := by
  obtain ⟨lower, upper⟩ := leading_matching_bounds_normalized_contact
    (g 0) p inverseLength rho positive window ratioBelowOne leading
  have ratioNonnegative : 0 <= rho := by nlinarith [abs_nonneg inverseLength]
  rw [leading_chain_magnitude g p positive loops]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lower _)
      (pow_nonneg (norm_nonneg _) _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) upper _)
      (pow_nonneg (norm_nonneg _) _)⟩

/-- A loop cutoff misses a nonzero leading chain with a quantitative lower
bound, not merely a chain labelled leading by an ordinal convention. -/
theorem every_finite_loop_cut_misses_a_leading_chain
    (g : Nat -> Real) (p inverseLength rho : Real) (positive : 0 < p)
    (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (leading : (inverseLength - p) * g 0 = 1) (loopCut : Nat) :
    exists vertices : List Nat, Ne vertices [] /\
      loopCut < vertices.length - 1 /\ vertices.sum = 0 /\
      0 < p * ‖amplitude g p p vertices‖ /\
      ‖(1 : Complex) + Complex.I‖ ^ (loopCut + 1) *
        (1 / (1 + rho)) ^ (loopCut + 2) <= p * ‖amplitude g p p vertices‖ := by
  have ratioNonnegative : 0 <= rho := by nlinarith [abs_nonneg inverseLength]
  have loopPositive : 0 < ‖(1 : Complex) + Complex.I‖ := by
    have lower := Complex.re_le_norm ((1 : Complex) + Complex.I)
    norm_num at lower
    linarith
  have lower := (matching_bounds_leading_chains_on_both_sides g p inverseLength rho
    positive window ratioBelowOne leading (loopCut + 1)).1
  refine ⟨List.replicate (loopCut + 2) 0, by simp, by simp, by simp, ?_, lower⟩
  exact lt_of_lt_of_le (by positivity) lower

/-- The quantitative argument on one nonempty matching window. All physical
coefficients and bounding constants are fixed before the momentum quantifier.
The finite-jet bound and nonzero omitted leading chains are actual amplitude
statements; the last clause classifies the conservative derivative degree.
It does not assert that an allowed derivative chain is nonzero, that the
infinite chain sum converges, or that these bounds control the physical
remainder after resummation. -/
theorem fixed_matching_window_controls_actual_chains
    (g : Real -> Nat -> Real) (k : Nat -> Real) (last : Nat)
    (cutoff inverseLength rho bound : Real)
    (cutoffPositive : 0 < cutoff) (windowFeasible : |inverseLength| <= rho * cutoff)
    (ratioBelowOne : rho < 1) (boundNonnegative : 0 <= bound)
    (natural : forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound)
    (leading : forall p, 0 < p -> p <= cutoff -> |inverseLength| <= rho * p ->
      (inverseLength - p) * g p 0 = 1)
    (matching : forall p, 0 < p -> p <= cutoff -> |inverseLength| <= rho * p ->
      forall n, n < last -> (inverseLength - p) * g p (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g p j)) :
    (exists p : Real, 0 < p /\ p <= cutoff /\ |inverseLength| <= rho * p) /\
    (forall p, 0 < p -> p <= cutoff -> |inverseLength| <= rho * p ->
      (forall vertices : List Nat, Ne vertices [] ->
        (forall n, n ∈ vertices -> n <= last) ->
        p * ‖amplitude (g p) p p vertices‖ <=
          ‖(1 : Complex) + Complex.I‖ ^ (vertices.length - 1) *
            (1 / (1 - rho)) ^ vertices.length *
              ((1 + bound / (1 - rho)) * p / cutoff) ^ vertices.sum) /\
      (forall loopCut : Nat, exists vertices : List Nat, Ne vertices [] /\
        loopCut < vertices.length - 1 /\ vertices.sum = 0 /\
        0 < p * ‖amplitude (g p) p p vertices‖ /\
        ‖(1 : Complex) + Complex.I‖ ^ (loopCut + 1) *
          (1 / (1 + rho)) ^ (loopCut + 2) <= p * ‖amplitude (g p) p p vertices‖)) /\
    (forall vertices : List Nat, Ne vertices [] ->
      (vertices.sum <= 1 <-> vertices = List.replicate vertices.length 0 ∨
        exists left right : Nat,
          vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0)) := by
  refine ⟨⟨cutoff, cutoffPositive, le_rfl, windowFeasible⟩, ?_, ?_⟩
  · intro p positive belowCutoff window
    exact ⟨matching_bounds_every_retained_chain (g p) k last p cutoff inverseLength rho bound
      positive cutoffPositive belowCutoff window ratioBelowOne boundNonnegative
      (leading p positive belowCutoff window) (matching p positive belowCutoff window) natural,
      every_finite_loop_cut_misses_a_leading_chain (g p) p inverseLength rho
        positive window ratioBelowOne (leading p positive belowCutoff window)⟩
  · intro vertices nonempty
    have selection := ContactPowerCounting.through_first_correction_iff_leading_or_single_insertion
      vertices nonempty
    rw [ContactPowerCounting.enhanced_order_counts_derivatives_not_leading_bubbles
      vertices nonempty] at selection
    exact (by omega : vertices.sum <= 1 <-> (vertices.sum : Int) - 1 <= 0).trans selection

private theorem comparable_scale_matching_bounds_chain
    (g k : Nat -> Real) (last : Nat) (mu p cutoff inverseLength rho bound c : Real)
    (positive : 0 < p) (muPositive : 0 < mu) (cutoffPositive : 0 < cutoff)
    (belowCutoff : mu <= cutoff) (window : |inverseLength| <= rho * mu)
    (ratioBelowOne : rho < 1) (boundNonnegative : 0 <= bound) (cPositive : 0 < c)
    (comparable : p <= c * mu ∧ mu <= c * p)
    (leading : (inverseLength - mu) * g 0 = 1)
    (matching : forall n, n < last -> (inverseLength - mu) * g (n + 1) =
      (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j))
    (natural : forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound)
    (vertices : List Nat) (nonempty : vertices ≠ [])
    (retained : forall n, n ∈ vertices -> n <= last) :
    p * ‖amplitude g mu p vertices‖ <=
      (c + 1) ^ (vertices.length - 1) * (c / (1 - rho)) ^ vertices.length *
        (c * (1 + bound / (1 - rho)) * p / cutoff) ^ vertices.sum := by
  have marginPositive : 0 < 1 - rho := sub_pos.mpr ratioBelowOne
  have coefficients := ContactMatching.finite_matching_jet_derives_enhanced_contact_bounds
    g k last mu cutoff inverseLength rho bound muPositive cutoffPositive belowCutoff window
    ratioBelowOne boundNonnegative leading matching natural
  have normalized : forall n, n ∈ vertices ->
      |cutoff ^ n * p ^ (n + 1) * g n| <=
        (c / (1 - rho)) * (c * (1 + bound / (1 - rho))) ^ n := by
    intro n member
    have power := pow_le_pow_left₀ positive.le comparable.1 (n + 1)
    calc
      _ = cutoff ^ n * p ^ (n + 1) * |g n| := by
        simp only [abs_mul, abs_of_pos (pow_pos cutoffPositive _),
          abs_of_pos (pow_pos positive _)]
      _ <= cutoff ^ n * (c * mu) ^ (n + 1) * |g n| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power (by positivity)) (abs_nonneg _)
      _ = c ^ (n + 1) * |cutoff ^ n * mu ^ (n + 1) * g n| := by
        simp only [abs_mul, abs_of_pos (pow_pos cutoffPositive _),
          abs_of_pos (pow_pos muPositive _), mul_pow]
        ring
      _ <= c ^ (n + 1) * ((1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ n) :=
        mul_le_mul_of_nonneg_left (coefficients n (retained n member)) (by positivity)
      _ = _ := by rw [pow_succ, mul_pow]; ring
  have loopBound : ‖((mu / p : Real) : Complex) + Complex.I‖ <= c + 1 := by
    calc
      _ <= ‖((mu / p : Real) : Complex)‖ + ‖Complex.I‖ := norm_add_le _ _
      _ = mu / p + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos muPositive positive),
          Complex.norm_I]
      _ <= c + 1 := by linarith [(div_le_iff₀ positive).2 comparable.2]
  rw [normalized_chain_magnitude_at_scale g mu cutoff p vertices cutoffPositive positive nonempty]
  have product := product_bound (fun n => cutoff ^ n * p ^ (n + 1) * g n)
    (c / (1 - rho)) (c * (1 + bound / (1 - rho))) vertices
    (by positivity) (by positivity) normalized
  calc
    _ <= (c + 1) ^ (vertices.length - 1) * (p / cutoff) ^ vertices.sum *
        ((c / (1 - rho)) ^ vertices.length *
          (c * (1 + bound / (1 - rho))) ^ vertices.sum) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) loopBound _) (by positivity)) product
        (List.prod_nonneg (fun _ member => by
          obtain ⟨n, _, rfl⟩ := List.mem_map.mp member
          exact abs_nonneg _)) (by positivity)
    _ = _ := by simp only [mul_div_assoc, mul_pow]; ring

private theorem comparable_scale_matching_bounds_leading_chain_below
    (g : Nat -> Real) (mu p inverseLength rho c : Real)
    (positive : 0 < p) (muPositive : 0 < mu) (window : |inverseLength| <= rho * mu)
    (ratioBelowOne : rho < 1) (cPositive : 0 < c) (upperScale : mu <= c * p)
    (leading : (inverseLength - mu) * g 0 = 1) (loops : Nat) :
    (1 / (c * (1 + rho))) ^ (loops + 1) <=
      p * ‖amplitude g mu p (List.replicate (loops + 1) 0)‖ := by
  have rhoNonnegative : 0 <= rho := by nlinarith [abs_nonneg inverseLength]
  have lower := (leading_matching_bounds_normalized_contact (g 0) mu inverseLength rho
    muPositive window ratioBelowOne leading).1
  have contactLower : 1 / (c * (1 + rho)) <= |p * g 0| := by
    rw [abs_mul, abs_of_pos muPositive] at lower
    rw [abs_mul, abs_of_pos positive]
    apply (div_le_iff₀ (by positivity : 0 < c * (1 + rho))).2
    have comparison := mul_le_mul_of_nonneg_right upperScale
      (mul_nonneg (abs_nonneg (g 0)) (by positivity : 0 <= 1 + rho))
    have first := (div_le_iff₀ (by positivity : 0 < 1 + rho)).mp lower
    nlinarith
  have loopLower : 1 <= ‖((mu / p : Real) : Complex) + Complex.I‖ := by
    simpa using Complex.abs_im_le_norm (((mu / p : Real) : Complex) + Complex.I)
  have normalized : p * ‖amplitude g mu p (List.replicate (loops + 1) 0)‖ =
      ‖((mu / p : Real) : Complex) + Complex.I‖ ^ loops * |p * g 0| ^ (loops + 1) := by
    simpa using normalized_chain_magnitude_at_scale g mu 1 p
      (List.replicate (loops + 1) 0) (by norm_num) positive (by simp)
  rw [normalized]
  calc
    _ <= |p * g 0| ^ (loops + 1) := pow_le_pow_left₀ (by positivity) contactLower _
    _ <= _ := le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ loopLower : 1 <= ‖((mu / p : Real) : Complex) + Complex.I‖ ^ loops)

/-- The source's mu~p regime as one quantitative window: c, rho, the
effective-range coefficients and their naturalness bound are fixed before
both scale and momentum quantifiers. All evaluated finite chains have the
conservative derivative-degree bound, while every finite loop cutoff omits
a nonzero leading chain with a window-uniform lower bound.
No assigned exponents, exact nonzero derivative orders or physical remainder
estimate are inputs or conclusions. Constants may grow with chain length;
the nonempty coefficient window alone is not an EFT applicability claim. -/
theorem comparable_matching_window_controls_actual_chains
    (g : Real -> Nat -> Real) (k : Nat -> Real) (last : Nat)
    (cutoff inverseLength rho bound c : Real)
    (cutoffPositive : 0 < cutoff) (windowFeasible : |inverseLength| <= rho * cutoff)
    (ratioBelowOne : rho < 1) (boundNonnegative : 0 <= bound) (comparability : 1 <= c)
    (natural : forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound)
    (leading : forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
      (inverseLength - mu) * g mu 0 = 1)
    (matching : forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
      forall n, n < last -> (inverseLength - mu) * g mu (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g mu j)) :
    (exists mu p : Real, 0 < mu ∧ mu <= cutoff ∧ |inverseLength| <= rho * mu ∧
      0 < p ∧ p <= c * mu ∧ mu <= c * p) ∧
    (forall mu p, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
      0 < p -> p <= c * mu -> mu <= c * p ->
      (forall vertices : List Nat, vertices ≠ [] ->
        (forall n, n ∈ vertices -> n <= last) ->
        p * ‖amplitude (g mu) mu p vertices‖ <=
          (c + 1) ^ (vertices.length - 1) * (c / (1 - rho)) ^ vertices.length *
            (c * (1 + bound / (1 - rho)) * p / cutoff) ^ vertices.sum) ∧
      (forall loopCut : Nat, exists vertices : List Nat, vertices ≠ [] ∧
        loopCut < vertices.length - 1 ∧ vertices.sum = 0 ∧
        0 < p * ‖amplitude (g mu) mu p vertices‖ ∧
        (1 / (c * (1 + rho))) ^ (loopCut + 2) <=
          p * ‖amplitude (g mu) mu p vertices‖)) ∧
    (forall vertices : List Nat, vertices ≠ [] ->
      (vertices.sum <= 1 ↔ vertices = List.replicate vertices.length 0 ∨
        exists left right : Nat,
          vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0)) := by
  have cPositive : 0 < c := lt_of_lt_of_le (by norm_num) comparability
  have rhoNonnegative : 0 <= rho := by nlinarith [abs_nonneg inverseLength]
  have cutoffComparable : cutoff <= c * cutoff := by nlinarith
  refine ⟨⟨cutoff, cutoff, cutoffPositive, le_rfl, windowFeasible, cutoffPositive,
    cutoffComparable, cutoffComparable⟩, ?_, ?_⟩
  · intro mu p muPositive belowCutoff window positive lowerScale upperScale
    refine ⟨comparable_scale_matching_bounds_chain (g mu) k last mu p cutoff inverseLength
      rho bound c positive muPositive cutoffPositive belowCutoff window ratioBelowOne
      boundNonnegative cPositive ⟨lowerScale, upperScale⟩
      (leading mu muPositive belowCutoff window) (matching mu muPositive belowCutoff window)
      natural, ?_⟩
    intro loopCut
    have lower := comparable_scale_matching_bounds_leading_chain_below (g mu) mu p inverseLength
      rho c positive muPositive window ratioBelowOne cPositive upperScale
      (leading mu muPositive belowCutoff window) (loopCut + 1)
    refine ⟨List.replicate (loopCut + 2) 0, by simp, by simp, by simp, ?_, lower⟩
    exact lt_of_lt_of_le (by positivity) lower
  · exact (fixed_matching_window_controls_actual_chains g k last cutoff inverseLength rho bound
      cutoffPositive windowFeasible ratioBelowOne boundNonnegative natural leading matching).2.2

open PhysicsLogic.Framework.ElasticSWave

/-- Coefficient extraction from the single scalar PDS scattering equation.
The formal variable counts derivative degree after enhanced counting, not
loops or the numerical momentum. Arbitrary higher coefficients cannot enter
these two equations. This is not evaluation of an infinite series. Source:
the expansion and two terms following author TeX label 11, before label 14. -/
theorem graded_scattering_equation_iff_first_two_terms
    (interaction result : PowerSeries Complex) (loop : Complex) :
    (forall n : Nat, n <= 1 -> PowerSeries.coeff n
      (result + interaction * PowerSeries.C loop * result + interaction) = 0) ↔
    (PowerSeries.coeff 0 result + PowerSeries.coeff 0 interaction * loop *
        PowerSeries.coeff 0 result = -PowerSeries.coeff 0 interaction ∧
      PowerSeries.coeff 1 result + PowerSeries.coeff 0 interaction * loop *
        PowerSeries.coeff 1 result = -PowerSeries.coeff 1 interaction *
          (1 + loop * PowerSeries.coeff 0 result)) := by
  have constant : PowerSeries.coeff 0
      (result + interaction * PowerSeries.C loop * result + interaction) =
      PowerSeries.coeff 0 result + PowerSeries.coeff 0 interaction * loop *
        PowerSeries.coeff 0 result + PowerSeries.coeff 0 interaction := by simp
  have linear : PowerSeries.coeff 1
      (result + interaction * PowerSeries.C loop * result + interaction) =
      PowerSeries.coeff 1 result + PowerSeries.coeff 0 interaction * loop *
        PowerSeries.coeff 1 result + PowerSeries.coeff 1 interaction *
          (1 + loop * PowerSeries.coeff 0 result) := by
    simp only [map_add, PowerSeries.coeff_one_mul, PowerSeries.coeff_mul_C,
      map_mul, PowerSeries.constantCoeff_C, PowerSeries.coeff_zero_eq_constantCoeff]
    ring
  constructor
  · intro coefficients
    have zero := coefficients 0 (by omega)
    have one := coefficients 1 le_rfl
    rw [constant] at zero
    rw [linear] at one
    exact ⟨eq_neg_of_add_eq_zero_left zero, by
      simpa only [neg_mul] using eq_neg_of_add_eq_zero_left one⟩
  · rintro ⟨zero, one⟩ n retained
    have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl
    · rw [constant, zero]; ring
    · rw [linear, one]; ring

/-- The grading of an actual evaluated chain is the sum of its derivative
indices. Each vertex contributes X^n and each leading PDS loop degree zero.
The coefficient multiplying that monomial is exactly the existing numerical
chain amplitude. Its p/Lambda interpretation requires the matching bounds
above; this algebra alone does not assign physical scaling exponents. -/
theorem graded_chain_is_actual_amplitude_monomial
    (g : Nat -> Real) (mu p : Real) (vertices : List Nat) :
    -((vertices.map (fun n =>
        PowerSeries.C ((g n : Complex) * (p : Complex) ^ (2 * n)) *
          (PowerSeries.X : PowerSeries Complex) ^ n)).prod *
      PowerSeries.C (-((mu : Complex) + Complex.I * (p : Complex))) ^
        (vertices.length - 1)) =
      PowerSeries.C (amplitude g mu p vertices) * PowerSeries.X ^ vertices.sum := by
  have product : (vertices.map (fun n =>
      PowerSeries.C ((g n : Complex) * (p : Complex) ^ (2 * n)) *
        (PowerSeries.X : PowerSeries Complex) ^ n)).prod =
      PowerSeries.C ((vertices.map (fun n => (g n : Complex))).prod *
        (p : Complex) ^ (2 * vertices.sum)) * PowerSeries.X ^ vertices.sum := by
    induction vertices with
    | nil => simp
    | cons n tail ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih]
      simp only [Nat.mul_add, pow_add, map_mul]
      ring
  rw [product]
  simp only [amplitude, map_neg, map_mul, map_pow]
  ring

/-- Substitute an affine interaction and amplitude into the scalar scattering
equation. Removing its explicit quadratic term leaves precisely the two local
leading/single-insertion equations. The parameter counts insertions, not powers
of momentum. This is an exact polynomial identity, not an error bound against
the unknown physical amplitude or a claim that the residual vanishes at one. -/
theorem local_equations_iff_quadratic_scattering_residual
    (coupling insertion mu p : Real) (leading correction : Complex) :
    (leading + (coupling : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
        leading = -(coupling : Complex) ∧
      correction + (coupling : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
        correction = -(insertion : Complex) *
          (1 + ((mu : Complex) + Complex.I * (p : Complex)) * leading)) ↔
    (forall parameter : Real,
      (leading + (parameter : Complex) * correction) +
        ((coupling + parameter * insertion : Real) : Complex) *
          ((mu : Complex) + Complex.I * (p : Complex)) *
            (leading + (parameter : Complex) * correction) +
        ((coupling + parameter * insertion : Real) : Complex) =
      (parameter : Complex) ^ 2 * (insertion : Complex) *
        ((mu : Complex) + Complex.I * (p : Complex)) * correction) := by
  constructor
  · rintro ⟨first, second⟩ parameter
    push_cast
    linear_combination first + (parameter : Complex) * second
  · intro residual
    have zero := residual 0
    have one := residual 1
    push_cast at zero one
    constructor
    · linear_combination zero
    · linear_combination one - zero

/-- Algebraic reconstruction of the leading bubble sum and one dressed
derivative insertion from the local interaction equations. The insertion is
allowed on either side of a leading bubble, but never twice. These equations
are equivalent to the source's two closed formulas, including their nonpole
domain; no convergence of an infinite graph sum is asserted. -/
theorem local_interaction_equations_iff_source_amplitudes
    (coupling insertion mu p : Real) (leading correction : Complex) :
    (leading + (coupling : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
        leading = -(coupling : Complex) ∧
      correction + (coupling : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) *
        correction = -(insertion : Complex) *
          (1 + ((mu : Complex) + Complex.I * (p : Complex)) * leading)) ↔
    (contactDenominator coupling mu p ≠ 0 ∧
      leading = contactAmplitude coupling mu p ∧
      correction = contactInsertionAmplitude coupling insertion mu p) := by
  constructor
  · rintro ⟨leadingEquation, correctionEquation⟩
    have leadingBalance : contactDenominator coupling mu p * leading = -(coupling : Complex) := by
      simpa only [contactDenominator, add_mul, one_mul] using leadingEquation
    have nonpole : contactDenominator coupling mu p ≠ 0 := by
      intro zero
      have couplingZero : (coupling : Complex) = 0 := by
        rw [zero, zero_mul] at leadingBalance
        exact neg_eq_zero.mp leadingBalance.symm
      simp [contactDenominator, couplingZero] at zero
    have leadingValue : leading = contactAmplitude coupling mu p := by
      apply (eq_div_iff nonpole).mpr
      simpa only [mul_comm] using leadingBalance
    refine ⟨nonpole, leadingValue, ?_⟩
    rw [leadingValue] at correctionEquation
    change correction = -(insertion : Complex) / contactDenominator coupling mu p ^ 2
    apply (eq_div_iff (pow_ne_zero 2 nonpole)).mpr
    dsimp only [contactAmplitude] at correctionEquation
    field_simp [nonpole] at correctionEquation
    simp only [contactDenominator] at correctionEquation ⊢
    linear_combination correctionEquation
  · rintro ⟨nonpole, rfl, rfl⟩
    constructor <;> dsimp only [contactAmplitude, contactInsertionAmplitude]
    · field_simp [nonpole]
      simp only [contactDenominator]
      ring
    · field_simp [nonpole]
      simp only [contactDenominator]
      ring

/-- In minimal subtraction, matching fixes alpha*g=1 and the evaluated loop
factor is i*p. The same resummed observable has a raw C0 loop-series radius
p<|alpha|=1/|a|, irrespective of the short-distance scale. This is a statement
about that leading series, not a sufficient criterion for full EFT validity.
The finite coefficient does not exist at alpha=0. Source: author TeX after
label 11, together with the loop and amplitude formulas before label 8. -/
theorem minimal_subtraction_matching_fixes_loop_series_radius
    (g inverseLength p : Real) (f : Complex)
    (positive : 0 < p) (matching : inverseLength * g = 1)
    (observable : f = (-(inverseLength : Complex) - Complex.I * (p : Complex))⁻¹) :
    let loopSum := fun loopCut : Nat => (Finset.range (loopCut + 1)).sum (fun loops =>
      amplitude (fun _ => g) 0 p (List.replicate (loops + 1) 0))
    (forall loopCut, ‖loopSum loopCut - f‖ =
      (p / |inverseLength|) ^ (loopCut + 1) * ‖f‖) /\
    (Filter.Tendsto (fun loopCut => ‖loopSum loopCut - f‖)
      Filter.atTop (nhds 0) ↔ p < |inverseLength|) := by
  dsimp only
  simp only [leading_chain_is_geometric_term, Complex.ofReal_zero, zero_add]
  have alphaNonzero : inverseLength ≠ 0 := by
    intro zero
    simp [zero] at matching
  have value : g = inverseLength⁻¹ := by
    apply (mul_left_cancel₀ alphaNonzero)
    simpa [alphaNonzero] using matching
  have nonpole : 1 - (-(g : Complex) * (Complex.I * (p : Complex))) ≠ 0 := by
    simpa [contactDenominator] using contact_denominator_ne_zero_of_positive_momentum g 0 p positive
  have matched := (matched_contacts_recover_the_two_effective_range_terms
    g 0 inverseLength 0 0 p (by simpa using matching) (by simp)).1
  have source : f * (1 - (-(g : Complex) * (Complex.I * (p : Complex)))) = -(g : Complex) := by
    have formula : f = -(g : Complex) / (1 - (-(g : Complex) * (Complex.I * (p : Complex)))) := by
      exact observable.trans (by
        simpa [contactAmplitude, contactDenominator, reducedAmplitude, denominator] using matched.symm)
    rw [formula]
    exact div_mul_cancel₀ _ nonpole
  have ratio : ‖-(g : Complex) * (Complex.I * (p : Complex))‖ = p / |inverseLength| := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos positive,
      value, div_eq_mul_inv, mul_comm]
  have error := fun loopCut => geometric_partial_sum_error
    (-(g : Complex)) (-(g : Complex) * (Complex.I * (p : Complex))) f nonpole source loopCut
  simp only [ratio] at error
  refine ⟨error, ?_⟩
  simp_rw [error]
  have fPositive : 0 < ‖f‖ := by
    rw [norm_pos_iff, observable]
    apply inv_ne_zero
    simpa [denominator] using denominator_ne_zero_of_positive_momentum (-inverseLength) p positive
  constructor
  · intro tends
    by_contra notSmall
    have lower : 1 <= p / |inverseLength| :=
      (one_le_div₀ (abs_pos.mpr alphaNonzero)).mpr (le_of_not_gt notSmall)
    have impossible : ‖f‖ <= 0 := ge_of_tendsto tends (Filter.Eventually.of_forall (fun n => by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ lower : 1 <= (p / |inverseLength|) ^ (n + 1))
        (norm_nonneg f)))
    exact (not_le_of_gt fPositive) impossible
  · intro small
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg positive.le (abs_nonneg inverseLength))
      ((div_lt_one (abs_pos.mpr alphaNonzero)).mpr small)
    simpa [pow_succ] using (decay.mul_const (p / |inverseLength|)).mul_const ‖f‖

/-- A diagnostic real inverse-amplitude function with the same first two
threshold coefficients as the leading model. Its leading MS sum converges,
and its full positive-momentum amplitude is elastic-unitary, but the unchecked
quartic shape term produces a 200% error at p=1/2. This is not a nuclear model
or a counterexample to a theorem with bounds on all higher shape coefficients. -/
theorem ms_leading_convergence_does_not_control_an_uncontrolled_shape_term :
    let phase : Real -> Real := fun q => -1 + 16 * q ^ 4
    let leading := reducedAmplitude (-1) (1 / 2)
    let full := reducedAmplitude (phase (1 / 2)) (1 / 2)
    PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients phase (-1) 0 /\
    (forall q, 0 < q -> ElasticUnitaryAt q (reducedAmplitude (phase q) q)) /\
    Filter.Tendsto (fun cut : Nat =>
      ‖(Finset.range (cut + 1)).sum (fun n =>
        amplitude (fun _ => 1) 0 (1 / 2) (List.replicate (n + 1) 0)) - leading‖)
      Filter.atTop (nhds 0) /\
    ‖full - leading‖ = 2 * ‖leading‖ /\ 0 < ‖leading‖ := by
  dsimp only
  have small := PhysicsLogic.Framework.EffectiveRangeExpansion.the_approach_really_tends_to_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have identity : (fun q : Real => (-1 + 16 * q ^ 4 - -1) / q ^ 2) =
        (fun q => 16 * q ^ 2) := by
      funext q
      by_cases zero : q = 0
      · simp [zero]
      · field_simp
        ring
    change Filter.Tendsto (fun q : Real => (-1 + 16 * q ^ 4 - -1) / q ^ 2)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach (nhds 0)
    rw [identity]
    simpa using (small.pow 2).const_mul (16 : Real)
  · intro q positive
    exact reduced_amplitude_is_elastic_unitary _ q
      (denominator_ne_zero_of_positive_momentum _ q positive)
  · exact (minimal_subtraction_matching_fixes_loop_series_radius
      1 1 (1 / 2) (reducedAmplitude (-1) (1 / 2)) (by norm_num) (by norm_num)
      (by norm_num [reducedAmplitude, denominator])).2.mpr (by norm_num)
  · have difference : reducedAmplitude (-1 + 16 * (1 / 2) ^ 4) (1 / 2) -
        reducedAmplitude (-1) (1 / 2) =
          (-2 * Complex.I) * reducedAmplitude (-1) (1 / 2) := by
      norm_num [reducedAmplitude, denominator, Complex.ext_iff, Complex.inv_def,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
    rw [difference, norm_mul]
    norm_num
  · rw [norm_pos_iff]
    exact inv_ne_zero (denominator_ne_zero_of_positive_momentum (-1) (1 / 2) (by norm_num))

/-- The first-order physical distinction needs only the first two threshold
coefficients, not an arbitrary higher matching jet. Original author TeX labels
8, 9, 11 and 14 fix K=q cot(delta), G=M C/(4 pi), g0=M C0/(4 pi),
g1=M C2/(4 pi), k1=r0/2 and f=M A/(4 pi). Here mu=p is held fixed while q
approaches zero. The two local equations encode the imported PDS interaction
rule and zero/one derivative insertion; they are not an infinite-series limit.

The literal finite geometric sum is the leading bubble truncation. Its error
can stay large while the first derivative correction is small. The sufficient
rho window is our deduction, not a numerical source claim. This theorem says
nothing about omitted physical terms, nuclear applicability, or higher contact
coefficients. The separate full-chain theorem retains those finite-jet inputs.
Each supplied quadratic limit also derives its constant limit; they are not
four independently requested threshold conditions.
For every finite MS coupling matched to the same inverse length, the last
clause gives the exact raw MS loop error and proves it exceeds the resummed
amplitude on this window. No new physical predicate or premise is introduced.
At alpha=0 no such finite MS coupling exists; the PDS conclusions still hold. -/
theorem observable_matching_separates_loop_and_derivative_expansions
    (phase contact : Real -> Real) (g0 g1 k1 p cutoff inverseLength rho bound : Real)
    (leadingAmplitude correctionAmplitude : Complex)
    (positive : 0 < p) (belowCutoff : p <= cutoff)
    (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (observable : Filter.Tendsto (fun q => (phase q - (-inverseLength)) / q ^ 2)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach (nhds k1))
    (couplings : Filter.Tendsto (fun q => (contact q - g0) / q ^ 2)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach (nhds g1))
    (inverseAmplitude : Filter.Eventually
      (fun q => (phase q + p) * contact q = -1)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach)
    (natural : |cutoff * k1| <= bound)
    (localEquations :
      leadingAmplitude + (g0 : Complex) * ((p : Complex) + Complex.I * (p : Complex)) *
        leadingAmplitude = -(g0 : Complex) /\
      correctionAmplitude + (g0 : Complex) * ((p : Complex) + Complex.I * (p : Complex)) *
        correctionAmplitude = -(g1 : Complex) * (p : Complex) ^ 2 *
          (1 + ((p : Complex) + Complex.I * (p : Complex)) * leadingAmplitude)) :
    (forall loopCut : Nat,
      let loopSum := (Finset.range (loopCut + 1)).sum (fun loops =>
        -(g0 : Complex) * (-(g0 : Complex) * ((p : Complex) + Complex.I * (p : Complex))) ^ loops)
      ‖loopSum - leadingAmplitude‖ =
          (‖(1 : Complex) + Complex.I‖ * |p * g0|) ^ (loopCut + 1) * ‖leadingAmplitude‖ /\
        (1 + rho <= ‖(1 : Complex) + Complex.I‖ ->
          ‖leadingAmplitude‖ <= ‖loopSum - leadingAmplitude‖)) /\
    leadingAmplitude = (-(inverseLength : Complex) - Complex.I * (p : Complex))⁻¹ /\
    correctionAmplitude = -((k1 * p ^ 2 : Real) : Complex) * leadingAmplitude ^ 2 /\
    ‖correctionAmplitude‖ <= (bound * p / cutoff) * ‖leadingAmplitude‖ /\
    (bound * p < cutoff -> ‖correctionAmplitude‖ < ‖leadingAmplitude‖) /\
    (forall parameter : Real,
      (leadingAmplitude + (parameter : Complex) * correctionAmplitude) +
        ((g0 + parameter * (g1 * p ^ 2) : Real) : Complex) *
          ((p : Complex) + Complex.I * (p : Complex)) *
            (leadingAmplitude + (parameter : Complex) * correctionAmplitude) +
        ((g0 + parameter * (g1 * p ^ 2) : Real) : Complex) =
      (parameter : Complex) ^ 2 * ((g1 * p ^ 2 : Real) : Complex) *
        ((p : Complex) + Complex.I * (p : Complex)) * correctionAmplitude) /\
    (forall msCoupling : Real, inverseLength * msCoupling = 1 -> forall loopCut : Nat,
      let msLoopSum := (Finset.range (loopCut + 1)).sum (fun loops =>
        -(msCoupling : Complex) * (-(msCoupling : Complex) * (Complex.I * (p : Complex))) ^ loops)
      ‖msLoopSum - leadingAmplitude‖ =
          (p / |inverseLength|) ^ (loopCut + 1) * ‖leadingAmplitude‖ /\
        ‖leadingAmplitude‖ < ‖msLoopSum - leadingAmplitude‖) := by
  have matching := ContactMatching.observable_coefficients_determine_contact_matching
    phase contact p inverseLength k1 g0 g1
    observable couplings inverseAmplitude
  have source := (local_interaction_equations_iff_source_amplitudes
    g0 (g1 * p ^ 2) p p leadingAmplitude correctionAmplitude).mp (by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using localEquations)
  have terms := matched_contacts_recover_the_two_effective_range_terms
    g0 g1 inverseLength k1 p p matching.1 matching.2
  have relative : ‖correctionAmplitude‖ <= (bound * p / cutoff) * ‖leadingAmplitude‖ := by
    rw [source.2.1, source.2.2]
    exact matched_contacts_bound_the_relative_range_insertion
      _ _ _ _ _ _ _ _ positive (positive.trans_le belowCutoff) matching.1 matching.2 natural
  have nonzero : leadingAmplitude ≠ 0 := by
    rw [source.2.1, terms.1]
    exact inv_ne_zero (denominator_ne_zero_of_positive_momentum _ _ positive)
  have leadingValue : leadingAmplitude =
      (-(inverseLength : Complex) - Complex.I * (p : Complex))⁻¹ := by
    simpa [reducedAmplitude, denominator] using source.2.1.trans terms.1
  refine ⟨?_, leadingValue, ?_, relative, ?_, ?_, ?_⟩
  · intro loopCut
    simpa only [leading_chain_is_geometric_term] using
      And.intro (finite_leading_sum_has_exact_error (fun _ => g0) p leadingAmplitude
        positive source.2.1 loopCut)
        (fun deepWindow => matching_obstructs_finite_leading_loop_approximation
          (fun _ => g0) p inverseLength rho leadingAmplitude positive window ratioBelowOne
          matching.1 source.2.1 deepWindow loopCut)
  · rw [source.2.2, terms.2, source.2.1, terms.1]
    rfl
  · intro small
    exact relative.trans_lt (by
      simpa using mul_lt_mul_of_pos_right
        ((div_lt_one (positive.trans_le belowCutoff)).2 small) (norm_pos_iff.mpr nonzero))
  · apply (local_equations_iff_quadratic_scattering_residual
      g0 (g1 * p ^ 2) p p leadingAmplitude correctionAmplitude).mp
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using localEquations
  · intro msCoupling msMatching loopCut
    have ms := minimal_subtraction_matching_fixes_loop_series_radius
      msCoupling inverseLength p leadingAmplitude positive msMatching leadingValue
    simp only [leading_chain_is_geometric_term, Complex.ofReal_zero, zero_add] at ms
    refine ⟨ms.1 loopCut, ?_⟩
    rw [ms.1 loopCut]
    have alphaNonzero : inverseLength ≠ 0 := by
      intro zero
      simp [zero] at msMatching
    have grows : 1 < p / |inverseLength| :=
      (one_lt_div (abs_pos.mpr alphaNonzero)).mpr (by nlinarith)
    have power := one_lt_pow₀ grows (by omega : loopCut + 1 ≠ 0)
    simpa using mul_lt_mul_of_pos_right power (norm_pos_iff.mpr nonzero)

/-- The shared treatment API generated by the retained chain sector, rather
than supplied as independent flags. An index labels an allowed interaction,
including one whose coefficient vanishes. The supplied coefficient jet ends
at last: contribution, retention and treatment do not certify unsupported
indices. Required chains contain only supplied indices. A false predicate
outside this scope is not a physical classification of that interaction.
Contribution and retention are scoped through the first correction.
Suppression compares the calculated resummed leading term and once-inserted
correction, not bare vertices or every pair of higher interactions. Its
numerical validity is proved below.
The derivative grade is justified by the actual chain identity and matching
bounds above; it is not an assertion of exact nonzero asymptotic orders.
Source: the pionless expansion between author TeX labels 11 and 14. -/
noncomputable def firstOrderCountingContext (last : Nat) (leading correction : Complex) :
    PhysicsLogic.Paradigm.EffectiveTheory.PowerCountingContext Nat Int Unit where
  contributesAt := fun n _ q => n <= last ∧ q <= 0 ∧ (n : Int) - 1 = q
  noLaterThan := fun q s => q <= s
  suppressedRelativeTo := fun _ n m => 1 <= last ∧ n = 1 ∧ m = 0 ∧ ‖correction‖ < ‖leading‖
  retainedThrough := fun n q => q <= 0 ∧ ∃ vertices : List Nat,
    vertices ≠ [] ∧ n ∈ vertices ∧ (∀ j, j ∈ vertices -> j <= last) ∧
      (vertices.sum : Int) - 1 <= q
  resummedAt := fun n _ => ∀ bound : Nat, ∃ vertices : List Nat,
    vertices ≠ [] ∧ (∀ j, j ∈ vertices -> j <= last) ∧
      vertices.sum <= 1 ∧ bound < vertices.count n
  perturbativeAt := fun n _ => n <= last ∧ ∃ bound : Nat, ∀ vertices : List Nat,
    vertices ≠ [] -> (∀ j, j ∈ vertices -> j <= last) ->
      vertices.sum <= 1 -> vertices.count n <= bound

/-- All treatment information is generated by chain membership and insertion
counts. The only numerical soundness obligation is the actual relative size
of the two calculated terms. No freely assigned coupling orders, treatment
predicates or interpretation certificate are premises. -/
theorem first_order_counting_context_characterization
    (last : Nat) (leading correction : Complex) :
    let context := firstOrderCountingContext last leading correction
    (forall n q, context.retainedThrough n q ↔ n <= last ∧ q <= 0 ∧ (n : Int) - 1 <= q) ∧
    (forall n, context.resummedAt n () ↔ n = 0) ∧
    (forall n, context.perturbativeAt n () ↔ n ≠ 0 ∧ n <= last) ∧
    (context.NonvacuousSoundAt () ↔ 1 <= last ∧ ‖correction‖ < ‖leading‖) := by
  intro context
  have memberBound (n : Nat) (vertices : List Nat) (member : n ∈ vertices) :
      n <= vertices.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) n member
  have resummed (n : Nat) : context.resummedAt n () ↔ n = 0 := by
    constructor
    · intro unbounded
      by_contra nonzero
      obtain ⟨vertices, nonempty, included, retained, exceeds⟩ := unbounded 1
      have countBound :=
        ContactPowerCounting.derivative_contact_occurrences_bounded_through_first_correction
          n (Nat.pos_of_ne_zero nonzero) vertices nonempty (by
            rw [ContactPowerCounting.enhanced_order_counts_derivatives_not_leading_bubbles
              vertices nonempty]
            omega)
      omega
    · rintro rfl bound
      exact ⟨List.replicate (bound + 1) 0, by simp, by simp, by simp, by simp⟩
  refine ⟨?_, resummed, ?_, ?_⟩
  · intro n q
    constructor
    · rintro ⟨scope, vertices, nonempty, member, included, retained⟩
      have lower := memberBound n vertices member
      exact ⟨included n member, scope, by omega⟩
    · rintro ⟨included, scope, retained⟩
      exact ⟨scope, [n], by simp, by simp, by simpa using included, by simpa using retained⟩
  · intro n
    constructor
    · rintro ⟨included, bound, bounded⟩
      refine ⟨?_, included⟩
      intro zero
      have unbounded := (resummed n).mpr zero bound
      obtain ⟨vertices, nonempty, valid, retained, exceeds⟩ := unbounded
      exact (not_lt_of_ge (bounded vertices nonempty valid retained)) exceeds
    · rintro ⟨nonzero, included⟩
      refine ⟨included, 1, ?_⟩
      intro vertices nonempty valid retained
      exact ContactPowerCounting.derivative_contact_occurrences_bounded_through_first_correction
        n (Nat.pos_of_ne_zero nonzero) vertices nonempty (by
          rw [ContactPowerCounting.enhanced_order_counts_derivatives_not_leading_bubbles
            vertices nonempty]
          omega)
  · constructor
    · intro sound
      obtain ⟨n, m, q, s, first, second, ordered, strict⟩ := sound.2
      have suppression := sound.1 n m q s first second ordered strict
      exact ⟨suppression.1, suppression.2.2.2⟩
    · rintro ⟨firstRetained, smaller⟩
      constructor
      · intro n m q s first second ordered strict
        change n <= last ∧ q <= 0 ∧ (n : Int) - 1 = q at first
        change m <= last ∧ s <= 0 ∧ (m : Int) - 1 = s at second
        change q <= s at ordered
        change ¬s <= q at strict
        have leadingIndex : n = 0 := by omega
        have correctionIndex : m = 1 := by omega
        exact ⟨firstRetained, correctionIndex, leadingIndex, smaller⟩
      · exact ⟨0, 1, -1, 0, by simp [context, firstOrderCountingContext],
          by simpa [context, firstOrderCountingContext] using firstRetained,
          by norm_num [context, firstOrderCountingContext],
          by norm_num [context, firstOrderCountingContext]⟩

/-- Exact readable reduction of the complete generated treatment output.
All chain-based API conclusions are derived; the only remaining numerical
condition is already a conclusion of the value argument. This does not
validate the context's field meanings or any unsupplied higher coefficient.
Source: the pionless counting discussion between author TeX labels 11 and 14. -/
theorem first_order_treatment_contract_iff_numerical_suppression
    (last : Nat) (leading correction : Complex) (p cutoff bound : Real)
    (firstRetained : 1 <= last) :
    (let context := firstOrderCountingContext last leading correction
     context.HasResummedLeadingSector () (-1) ∧
       ¬context.UniformlyPerturbativeThrough () 0 ∧
       context.TreatmentsAreSeparatedAt () 0 ∧
       (forall n, context.retainedThrough n 0 ↔ n <= 1) ∧
       (bound * p < cutoff -> context.NonvacuousSoundAt ())) ↔
    (bound * p < cutoff -> ‖correction‖ < ‖leading‖) := by
  let context := firstOrderCountingContext last leading correction
  have meaning := first_order_counting_context_characterization last leading correction
  constructor
  · intro contract small
    exact (meaning.2.2.2.mp (contract.2.2.2.2 small)).2
  · intro small
    have resummed : context.resummedAt 0 () := (meaning.2.1 0).mpr rfl
    have notPerturbative : ¬context.perturbativeAt 0 () := by
      intro perturbative
      exact ((meaning.2.2.1 0).mp perturbative).1 rfl
    refine ⟨⟨0, by simp [firstOrderCountingContext],
      (meaning.1 0 (-1)).mpr (by simp), resummed⟩, ?_, ?_, ?_, ?_⟩
    · intro uniform
      exact notPerturbative (uniform 0 ((meaning.1 0 0).mpr (by simp)))
    · intro n retained
      by_cases zero : n = 0
      · subst n
        exact ⟨Or.inl resummed, fun both => notPerturbative both.2⟩
      · have included := ((meaning.1 n 0).mp retained).1
        have perturbative := (meaning.2.2.1 n).mpr ⟨zero, included⟩
        exact ⟨Or.inr perturbative, fun both => zero ((meaning.2.1 n).mp both.1)⟩
    · intro n
      rw [meaning.1]
      omega
    · intro smallParameter
      exact meaning.2.2.2.mpr ⟨firstRetained, small smallParameter⟩

/-- A complete conditional pionless power-counting argument at a selected
positive momentum with mu=p. Matching and naturalness bound the actual finite
chains. The local leading and single-insertion equations determine the two
source amplitudes. The exact error of every finite leading loop sum is derived; on the
stated deeper window it is at least the leading amplitude's norm. In contrast,
the norm implication controls the first resummed derivative correction. The
final identity identifies the exact quadratic residual in the scalar contact
equation, with a parameter counting insertions rather than powers of momentum.

The observable and contact limits at fixed mu=p derive the first two matching
equations. Only coefficients from degree two through last remain imported
as a finite inverse-amplitude jet. The limit variable q is not the prediction
momentum p. No higher coefficient follows from the first two limits, and no
condition on omitted coefficients or convergence is imposed.
The local equations are an algebraic reconstruction of the source graph
rules, not a convergent-series assertion. The conclusion concerns the selected two
terms, not the error against the unknown full physical amplitude. All higher
contact bounds remain restricted to the supplied finite matching jet.
Positivity of the cutoff and nonnegativity of the bound follow from the
momentum domain and the retained first naturalness bound, respectively.
Source: author TeX labels 6, 8, 9, 11 and 14. -/
theorem matching_and_local_equations_control_the_pionless_expansion
    (g k : Nat -> Real) (last : Nat) (phase contact : Real -> Real)
    (p cutoff inverseLength rho bound : Real)
    (leadingAmplitude correctionAmplitude : Complex)
    (firstCorrectionRetained : 1 <= last)
    (positive : 0 < p) (belowCutoff : p <= cutoff)
    (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (observable : PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
      phase (-inverseLength) (k 1))
    (couplings : PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
      contact (g 0) (g 1))
    (inverseAmplitude : Filter.Eventually
      (fun q => (phase q + p) * contact q = -1)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach)
    (higherInverseAmplitudeJet : forall n, 2 <= n -> n <= last ->
      PowerSeries.coeff n
        (PowerSeries.mk g * (PowerSeries.C (inverseLength - p) -
          PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
        PowerSeries.coeff n (1 : PowerSeries Real))
    (natural : forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound)
    (localEquations :
      leadingAmplitude + (g 0 : Complex) * ((p : Complex) + Complex.I * (p : Complex)) *
        leadingAmplitude = -(g 0 : Complex) /\
      correctionAmplitude + (g 0 : Complex) * ((p : Complex) + Complex.I * (p : Complex)) *
        correctionAmplitude = -(g 1 : Complex) * (p : Complex) ^ 2 *
          (1 + ((p : Complex) + Complex.I * (p : Complex)) * leadingAmplitude)) :
    (forall vertices : List Nat, Ne vertices [] -> (forall n, n ∈ vertices -> n <= last) ->
      p * ‖amplitude g p p vertices‖ <=
        ‖(1 : Complex) + Complex.I‖ ^ (vertices.length - 1) * (1 / (1 - rho)) ^ vertices.length *
          ((1 + bound / (1 - rho)) * p / cutoff) ^ vertices.sum) /\
    (forall loopCut : Nat,
      ‖(Finset.range (loopCut + 1)).sum (fun loops =>
          amplitude g p p (List.replicate (loops + 1) 0)) - leadingAmplitude‖ =
        (‖(1 : Complex) + Complex.I‖ * |p * g 0|) ^ (loopCut + 1) * ‖leadingAmplitude‖ /\
      (1 + rho <= ‖(1 : Complex) + Complex.I‖ ->
        ‖leadingAmplitude‖ <=
          ‖(Finset.range (loopCut + 1)).sum (fun loops =>
            amplitude g p p (List.replicate (loops + 1) 0)) - leadingAmplitude‖)) /\
    (forall vertices : List Nat, Ne vertices [] ->
      (vertices.sum <= 1 <-> vertices = List.replicate vertices.length 0 ∨
        exists left right : Nat, vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0)) /\
    leadingAmplitude = (-(inverseLength : Complex) - Complex.I * (p : Complex))⁻¹ /\
    correctionAmplitude = -((k 1 * p ^ 2 : Real) : Complex) * leadingAmplitude ^ 2 /\
    ‖correctionAmplitude‖ <= (bound * p / cutoff) * ‖leadingAmplitude‖ /\
    (bound * p < cutoff -> ‖correctionAmplitude‖ < ‖leadingAmplitude‖) /\
    (forall parameter : Real,
      (leadingAmplitude + (parameter : Complex) * correctionAmplitude) +
        ((g 0 + parameter * (g 1 * p ^ 2) : Real) : Complex) *
          ((p : Complex) + Complex.I * (p : Complex)) *
            (leadingAmplitude + (parameter : Complex) * correctionAmplitude) +
        ((g 0 + parameter * (g 1 * p ^ 2) : Real) : Complex) =
      (parameter : Complex) ^ 2 * ((g 1 * p ^ 2 : Real) : Complex) *
        ((p : Complex) + Complex.I * (p : Complex)) * correctionAmplitude) := by
  have firstTwo := ContactMatching.observable_coefficients_determine_contact_matching
    phase contact p inverseLength (k 1) (g 0) (g 1) observable couplings inverseAmplitude
  have firstJet :=
    (ContactMatching.finite_inverse_amplitude_jet_iff_matching g k 1 p inverseLength).mpr
      ⟨firstTwo.1, by
        intro n retained
        have : n = 0 := by omega
        subst n
        simpa using firstTwo.2⟩
  have inverseAmplitudeJet : forall n, n <= last ->
      PowerSeries.coeff n
        (PowerSeries.mk g * (PowerSeries.C (inverseLength - p) -
          PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
        PowerSeries.coeff n (1 : PowerSeries Real) := by
    intro n retained
    by_cases first : n <= 1
    · exact firstJet n first
    · exact higherInverseAmplitudeJet n (by omega) retained
  obtain ⟨leading, matching⟩ :=
    (ContactMatching.finite_inverse_amplitude_jet_iff_matching g k last p inverseLength).mp
      inverseAmplitudeJet
  have cutoffPositive : 0 < cutoff := positive.trans_le belowCutoff
  have boundNonnegative : 0 <= bound :=
    (abs_nonneg _).trans (natural 1 (by omega) firstCorrectionRetained)
  have rangeBound : |cutoff * k 1| <= bound := by
    simpa using natural 1 (by omega) firstCorrectionRetained
  have firstOrder := observable_matching_separates_loop_and_derivative_expansions
    phase contact (g 0) (g 1) (k 1) p cutoff inverseLength rho bound
    leadingAmplitude correctionAmplitude positive belowCutoff window ratioBelowOne
    observable couplings inverseAmplitude rangeBound localEquations
  rcases firstOrder with ⟨loopErrors, leadingValue, correctionValue, relative, small, residual, _⟩
  refine ⟨matching_bounds_every_retained_chain g k last p cutoff inverseLength rho bound
    positive cutoffPositive belowCutoff window ratioBelowOne boundNonnegative leading matching natural,
    ?_, ?_, leadingValue, correctionValue, relative, small, residual⟩
  · intro loopCut
    simpa only [leading_chain_is_geometric_term] using loopErrors loopCut
  · intro vertices nonempty
    have selection := ContactPowerCounting.through_first_correction_iff_leading_or_single_insertion
      vertices nonempty
    rw [ContactPowerCounting.enhanced_order_counts_derivatives_not_leading_bubbles
      vertices nonempty] at selection
    exact (by omega : vertices.sum <= 1 <-> (vertices.sum : Int) - 1 <= 0).trans selection

/-- The complete value argument with its jet-scoped shared treatment API.
The exact API readback proves that it adds no physical condition beyond the
already established strict correction bound. Source: author TeX labels
6, 8, 9, 11 and 14. Unsupplied higher contacts remain outside this client. -/
theorem matching_derives_first_order_treatment_and_amplitudes
    (g k : Nat -> Real) (last : Nat) (phase contact : Real -> Real)
    (p cutoff inverseLength rho bound : Real)
    (leadingAmplitude correctionAmplitude : Complex)
    (firstCorrectionRetained : 1 <= last)
    (positive : 0 < p) (belowCutoff : p <= cutoff)
    (window : |inverseLength| <= rho * p) (ratioBelowOne : rho < 1)
    (observable : PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
      phase (-inverseLength) (k 1))
    (couplings : PhysicsLogic.Framework.EffectiveRangeExpansion.HasFirstTwoCoefficients
      contact (g 0) (g 1))
    (inverseAmplitude : Filter.Eventually
      (fun q => (phase q + p) * contact q = -1)
      PhysicsLogic.Framework.EffectiveRangeExpansion.approach)
    (higherInverseAmplitudeJet : forall n, 2 <= n -> n <= last ->
      PowerSeries.coeff n
        (PowerSeries.mk g * (PowerSeries.C (inverseLength - p) -
          PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
        PowerSeries.coeff n (1 : PowerSeries Real))
    (natural : forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound)
    (localEquations :
      leadingAmplitude + (g 0 : Complex) * ((p : Complex) + Complex.I * (p : Complex)) *
        leadingAmplitude = -(g 0 : Complex) /\
      correctionAmplitude + (g 0 : Complex) * ((p : Complex) + Complex.I * (p : Complex)) *
        correctionAmplitude = -(g 1 : Complex) * (p : Complex) ^ 2 *
          (1 + ((p : Complex) + Complex.I * (p : Complex)) * leadingAmplitude)) :
    ((forall vertices : List Nat, Ne vertices [] -> (forall n, n ∈ vertices -> n <= last) ->
      p * ‖amplitude g p p vertices‖ <=
        ‖(1 : Complex) + Complex.I‖ ^ (vertices.length - 1) * (1 / (1 - rho)) ^ vertices.length *
          ((1 + bound / (1 - rho)) * p / cutoff) ^ vertices.sum) /\
    (forall loopCut : Nat,
      ‖(Finset.range (loopCut + 1)).sum (fun loops =>
          amplitude g p p (List.replicate (loops + 1) 0)) - leadingAmplitude‖ =
        (‖(1 : Complex) + Complex.I‖ * |p * g 0|) ^ (loopCut + 1) * ‖leadingAmplitude‖ /\
      (1 + rho <= ‖(1 : Complex) + Complex.I‖ ->
        ‖leadingAmplitude‖ <=
          ‖(Finset.range (loopCut + 1)).sum (fun loops =>
            amplitude g p p (List.replicate (loops + 1) 0)) - leadingAmplitude‖)) /\
    (forall vertices : List Nat, Ne vertices [] ->
      (vertices.sum <= 1 <-> vertices = List.replicate vertices.length 0 ∨
        exists left right : Nat, vertices = List.replicate left 0 ++ [1] ++ List.replicate right 0)) /\
    leadingAmplitude = (-(inverseLength : Complex) - Complex.I * (p : Complex))⁻¹ /\
    correctionAmplitude = -((k 1 * p ^ 2 : Real) : Complex) * leadingAmplitude ^ 2 /\
    ‖correctionAmplitude‖ <= (bound * p / cutoff) * ‖leadingAmplitude‖ /\
    (bound * p < cutoff -> ‖correctionAmplitude‖ < ‖leadingAmplitude‖) /\
    (forall parameter : Real,
      (leadingAmplitude + (parameter : Complex) * correctionAmplitude) +
        ((g 0 + parameter * (g 1 * p ^ 2) : Real) : Complex) *
          ((p : Complex) + Complex.I * (p : Complex)) *
            (leadingAmplitude + (parameter : Complex) * correctionAmplitude) +
        ((g 0 + parameter * (g 1 * p ^ 2) : Real) : Complex) =
      (parameter : Complex) ^ 2 * ((g 1 * p ^ 2 : Real) : Complex) *
        ((p : Complex) + Complex.I * (p : Complex)) * correctionAmplitude)) ∧
    (let context := firstOrderCountingContext last leadingAmplitude correctionAmplitude
     context.HasResummedLeadingSector () (-1) ∧
       ¬context.UniformlyPerturbativeThrough () 0 ∧
       context.TreatmentsAreSeparatedAt () 0 ∧
       (forall n, context.retainedThrough n 0 ↔ n <= 1) ∧
       (bound * p < cutoff -> context.NonvacuousSoundAt ())) := by
  have values := matching_and_local_equations_control_the_pionless_expansion
    g k last phase contact p cutoff inverseLength rho bound leadingAmplitude correctionAmplitude
    firstCorrectionRetained positive belowCutoff window ratioBelowOne observable couplings
    inverseAmplitude higherInverseAmplitudeJet natural localEquations
  exact ⟨values, (first_order_treatment_contract_iff_numerical_suppression
    last leadingAmplitude correctionAmplitude p cutoff bound firstCorrectionRetained).mpr
      values.2.2.2.2.2.2.1⟩

end PhysicsLogic.Papers.KaplanSavageWise1998.ContactChains
