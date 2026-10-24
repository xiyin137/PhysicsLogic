import PhysicsLogic.Framework.LowEnergyEffectiveRangeReduction
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Effective-Range Matching and Enhanced Contact Counting

The original author TeX, labels 6, 8, 9 and the discussion after label 11,
relates the contact series to the effective-range series by
`g(z) * (1/a - mu - sum_(j>=1) k_j z^j) = 1`, with
`g_n = M C_(2n)/(4 pi)` and `k_1 = r_0/2`.

Only finite coefficient equations are used below. At positive mu and Lambda,
write `b_n = Lambda^n mu^(n+1) g_n`,
`h_j = Lambda^(2j-1) k_j`, `epsilon = mu/Lambda`, and `eta = 1/(a mu)`.
Matching then reads `(eta-1)b_0 = 1` and
`(eta-1)b_(n+1) = sum_(j=0)^n h_(n+1-j) epsilon^(n-j) b_j`.

Natural size of the effective-range coefficients is an explicit bound, not
a consequence of large scattering length. The conclusion is an upper bound
at each retained order, not a nonzero leading coefficient, convergence of
an infinite series, or a physical truncation-error estimate. The numerical
constants below are our sufficient bounds, not constants quoted by KSW.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching

open Filter PhysicsLogic.Framework.EffectiveRangeExpansion
open scoped Topology

/-- In the source's positive-threshold domain, the quadratic coefficient
limit already determines the constant coefficient. This is an exact logical
characterization, not an extra regularity or physical naturalness assumption. -/
theorem first_two_coefficients_iff_quadratic_limit
    (phase : Real -> Real) (constant quadratic : Real) :
    (Tendsto phase approach (𝓝 constant) ∧
      Tendsto (fun q => (phase q - constant) / q ^ 2) approach (𝓝 quadratic)) ↔
      Tendsto (fun q => (phase q - constant) / q ^ 2) approach (𝓝 quadratic) := by
  exact (first_two_coefficients_iff_explicit_limits phase constant quadratic).symm

/-- The source ERE is a coefficient statement, not an arbitrary decomposition
with a free remainder. Only R/p^2 -> 0 along positive momenta is needed for
the first two coefficients. A quartic bound is sufficient but not required. -/
theorem negligible_remainder_identifies_observable_coefficients
    (phase remainder : Real -> Real) (inverseLength rangeCoefficient : Real)
    (expansion : ∀ᶠ p in approach,
      phase p = -inverseLength + rangeCoefficient * p ^ 2 + remainder p)
    (negligible : Tendsto (fun p => remainder p / p ^ 2) approach (𝓝 0)) :
    HasFirstTwoCoefficients phase (-inverseLength) rangeCoefficient := by
  have positive : ∀ᶠ p in approach, 0 < p := self_mem_nhdsWithin
  have equal : (fun p => rangeCoefficient + remainder p / p ^ 2) =ᶠ[approach]
      (fun p => (phase p - -inverseLength) / p ^ 2) := by
    filter_upwards [positive, expansion] with p hp he
    rw [he]
    field_simp [ne_of_gt hp]
    ring
  simpa [HasFirstTwoCoefficients] using (negligible.const_add rangeCoefficient).congr' equal

/-- Fixed-scale source identity (K+mu)G=-1 transfers the actual observable
coefficients to the same normalized contact family. The positive approach
excludes a single-point fit and does not assume values at p=0 or analyticity. -/
theorem observable_coefficients_determine_contact_matching
    (phase contact : Real -> Real) (mu inverseLength rangeCoefficient g0 g1 : Real)
    (observable : HasFirstTwoCoefficients phase (-inverseLength) rangeCoefficient)
    (couplings : HasFirstTwoCoefficients contact g0 g1)
    (inverseAmplitude : ∀ᶠ p in approach, (phase p + mu) * contact p = -1) :
    (inverseLength - mu) * g0 = 1 ∧
      (inverseLength - mu) * g1 = rangeCoefficient * g0 := by
  letI : approach.NeBot := the_positive_energy_approach_is_nontrivial
  have productLimit := (observable.constant_limit.add_const mu).mul couplings.constant_limit
  have constant : (-inverseLength + mu) * g0 = -1 :=
    tendsto_nhds_unique productLimit
      (tendsto_const_nhds.congr' (inverseAmplitude.mono (fun _ h => h.symm)))
  have difference : Tendsto
      (fun p => (phase p - -inverseLength) / p ^ 2 * contact p +
        (-inverseLength + mu) * ((contact p - g0) / p ^ 2))
      approach (𝓝 (rangeCoefficient * g0 + (-inverseLength + mu) * g1)) :=
    (observable.mul couplings.constant_limit).add (couplings.const_mul (-inverseLength + mu))
  have zero : (fun p => (phase p - -inverseLength) / p ^ 2 * contact p +
      (-inverseLength + mu) * ((contact p - g0) / p ^ 2)) =ᶠ[approach] (fun _ => 0) := by
    have positive : ∀ᶠ p in approach, 0 < p := self_mem_nhdsWithin
    filter_upwards [positive, inverseAmplitude] with p hp identity
    field_simp [ne_of_gt hp]
    nlinarith [identity, constant]
  have quadratic : rangeCoefficient * g0 + (-inverseLength + mu) * g1 = 0 :=
    tendsto_nhds_unique difference (tendsto_const_nhds.congr' zero.symm)
  constructor <;> nlinarith

/-- The imported inverse-amplitude identity uniquely fixes the contact
near threshold, not its value at zero or at arbitrary prediction momenta.
The nonzero denominator follows from the identity and is not supplied. -/
theorem inverse_amplitude_identity_fixes_contact_germ
    (phase contact : Real -> Real) (mu : Real)
    (inverseAmplitude : ∀ᶠ p in approach, (phase p + mu) * contact p = -1) :
    (∀ᶠ p in approach, phase p + mu ≠ 0) ∧
      contact =ᶠ[approach] (fun p => -1 / (phase p + mu)) := by
  have nonzero : ∀ᶠ p in approach, phase p + mu ≠ 0 := by
    filter_upwards [inverseAmplitude] with p identity
    intro zero
    rw [zero, zero_mul] at identity
    norm_num at identity
  refine ⟨nonzero, ?_⟩
  filter_upwards [inverseAmplitude, nonzero] with p identity hn
  exact (eq_div_iff hn).mpr (by simpa [mul_comm] using identity)

/-- The inverse-amplitude relation has no independent contact-germ choice.
This equivalence preserves arbitrary threshold neighborhoods and does not
identify the functions at zero or away from threshold. -/
theorem inverse_amplitude_contact_coefficients_iff_germ
    (phase : Real -> Real) (mu g0 g1 : Real) :
    (HasFirstTwoCoefficients (fun q => -1 / (phase q + mu)) g0 g1 ∧
      ∀ᶠ q in approach, phase q + mu ≠ 0) ↔
    ∃ contact : Real -> Real, HasFirstTwoCoefficients contact g0 g1 ∧
      ∀ᶠ q in approach, (phase q + mu) * contact q = -1 := by
  constructor
  · rintro ⟨coefficients, nonzero⟩
    refine ⟨fun q => -1 / (phase q + mu), coefficients, ?_⟩
    filter_upwards [nonzero] with q hn
    field_simp
  · rintro ⟨contact, coefficients, identity⟩
    have germ := inverse_amplitude_identity_fixes_contact_germ phase contact mu identity
    refine ⟨?_, germ.1⟩
    exact coefficients.congr' (germ.2.mono (fun q equal => by rw [equal]))

/-- The source relation `p cot(delta) = -1/G - mu`, together with its
effective-range jet, gives `G * (1/a - mu - sum k_j z^j) = 1` through the
retained order in `z = p^2`, with mu fixed during coefficient extraction.
Formal series here only collect coefficients:
no evaluation at a momentum, convergence, or bound on a remainder is asserted.
The shift leaves k_0 unused. The equivalence includes last=0 and does not
independently assume a nonzero denominator. -/
theorem finite_inverse_amplitude_jet_iff_matching
    (g k : Nat -> Real) (last : Nat) (mu inverseLength : Real) :
    (forall n, n <= last ->
      PowerSeries.coeff n
        (PowerSeries.mk g * (PowerSeries.C (inverseLength - mu) -
          PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
        PowerSeries.coeff n (1 : PowerSeries Real)) ↔
    ((inverseLength - mu) * g 0 = 1 ∧
      forall n, n < last -> (inverseLength - mu) * g (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) := by
  have reshape : PowerSeries.mk g * (PowerSeries.C (inverseLength - mu) -
      PowerSeries.X * PowerSeries.mk (fun j => k (j + 1))) =
      PowerSeries.mk g * PowerSeries.C (inverseLength - mu) -
        (PowerSeries.mk g * PowerSeries.mk (fun j => k (j + 1))) * PowerSeries.X := by
    ring
  have constant : PowerSeries.coeff 0
      (PowerSeries.mk g * (PowerSeries.C (inverseLength - mu) -
        PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
      (inverseLength - mu) * g 0 := by
    rw [reshape]
    simp [mul_comm]
  have successor : forall n, PowerSeries.coeff (n + 1)
      (PowerSeries.mk g * (PowerSeries.C (inverseLength - mu) -
        PowerSeries.X * PowerSeries.mk (fun j => k (j + 1)))) =
      (inverseLength - mu) * g (n + 1) -
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j) := by
    intro n
    rw [reshape, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j member
      have smaller := Finset.mem_range.mp member
      rw [show n - j + 1 = n + 1 - j by omega]
      ring
  constructor
  · intro jet
    refine ⟨?_, ?_⟩
    · simpa only [constant, PowerSeries.coeff_zero_one] using jet 0 (Nat.zero_le _)
    · intro n retained
      have next := jet (n + 1) (by omega)
      rw [successor] at next
      simpa using (sub_eq_zero.mp (by simpa using next))
  · rintro ⟨leading, matching⟩ n retained
    cases n with
    | zero => simpa only [constant, PowerSeries.coeff_zero_one] using leading
    | succ n => rw [successor, matching n (by omega)]; simp

/-- A finite matching jet and a finite naturalness bound control every retained
normalized contact. No exponent assignment for those contacts is assumed. -/
theorem finite_matching_jet_bounds_normalized_contacts
    (b h : Nat -> Real) (last : Nat) (epsilon eta rho bound : Real)
    (epsilonNonnegative : 0 <= epsilon) (epsilonAtMostOne : epsilon <= 1)
    (inverseLengthWindow : |eta| <= rho) (ratioBelowOne : rho < 1)
    (boundNonnegative : 0 <= bound)
    (leading : (eta - 1) * b 0 = 1)
    (matching : forall n, n < last ->
      (eta - 1) * b (n + 1) =
        (Finset.range (n + 1)).sum (fun j => h (n + 1 - j) * epsilon ^ (n - j) * b j))
    (natural : forall j, 0 < j -> j <= last -> |h j| <= bound) :
    forall n, n <= last ->
      |b n| <= (1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ n := by
  have etaUpper := (abs_le.mp inverseLengthWindow).2
  have denominatorPositive : 0 < 1 - eta := by linarith
  have marginPositive : 0 < 1 - rho := sub_pos.mpr ratioBelowOne
  have denominatorLower : 1 - rho <= 1 - eta := by linarith
  have denominatorAbs : |eta - 1| = 1 - eta := by
    rw [abs_of_neg (by linarith : eta - 1 < 0)]
    ring
  have growthNonnegative : 0 <= 1 + bound / (1 - rho) := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro retained
    cases n with
    | zero =>
      simp only [pow_zero, mul_one]
      apply (le_div_iff₀ marginPositive).2
      have absolute := congrArg abs leading
      rw [abs_mul, denominatorAbs, abs_one] at absolute
      nlinarith [abs_nonneg (b 0)]
    | succ n =>
      have matched := congrArg abs (matching n (by omega))
      rw [abs_mul, denominatorAbs] at matched
      have termBound : forall j, j < n + 1 ->
          |h (n + 1 - j) * epsilon ^ (n - j) * b j| <=
            bound * ((1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ j) := by
        intro j smaller
        have coefficient := natural (n + 1 - j) (by omega) (by omega)
        have prior := ih j (by omega) (by omega)
        have epsilonPower : |epsilon ^ (n - j)| <= 1 := by
          rw [abs_of_nonneg (pow_nonneg epsilonNonnegative _)]
          exact pow_le_one₀ epsilonNonnegative epsilonAtMostOne
        rw [abs_mul, abs_mul]
        exact mul_le_mul
          (by simpa using mul_le_mul coefficient epsilonPower (abs_nonneg _) boundNonnegative)
          prior (abs_nonneg _) boundNonnegative
      have summed := (Finset.abs_sum_le_sum_abs
        (fun j => h (n + 1 - j) * epsilon ^ (n - j) * b j)
        (Finset.range (n + 1))).trans (Finset.sum_le_sum
          (fun j member => termBound j (Finset.mem_range.mp member)))
      have geometric := geom_sum_mul (1 + bound / (1 - rho)) (n + 1)
      have sumIdentity :
          (Finset.range (n + 1)).sum
            (fun j => bound * ((1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ j)) =
          (1 + bound / (1 - rho)) ^ (n + 1) - 1 := by
        rw [show (fun j => bound * ((1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ j)) =
          (fun j => (1 + bound / (1 - rho)) ^ j * (bound / (1 - rho))) from by
            funext j; ring]
        rw [<- Finset.sum_mul]
        simpa using geometric
      rw [sumIdentity, <- matched] at summed
      have final : (1 - rho) * |b (n + 1)| <=
          (1 + bound / (1 - rho)) ^ (n + 1) := by
        nlinarith [abs_nonneg (b (n + 1))]
      simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ marginPositive).2
        (show |b (n + 1)| * (1 - rho) <=
          (1 + bound / (1 - rho)) ^ (n + 1) by nlinarith)

/-- The change to dimensionless coefficients is checked against the original
finite matching equations. Here g contains M/(4 pi), while k contains the
coefficients of p cot(delta); its first entry is r0/2, not C2. -/
theorem matching_rescales_to_dimensionless_recurrence
    (g k : Nat -> Real) (last : Nat) (mu cutoff inverseLength : Real)
    (muNonzero : Ne mu 0) (cutoffNonzero : Ne cutoff 0)
    (leading : (inverseLength - mu) * g 0 = 1)
    (matching : forall n, n < last ->
      (inverseLength - mu) * g (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) :
    (inverseLength / mu - 1) * (cutoff ^ 0 * mu ^ 1 * g 0) = 1 /\
      forall n, n < last ->
        (inverseLength / mu - 1) * (cutoff ^ (n + 1) * mu ^ (n + 2) * g (n + 1)) =
          (Finset.range (n + 1)).sum (fun j =>
            (cutoff ^ (2 * (n + 1 - j) - 1) * k (n + 1 - j)) *
              (mu / cutoff) ^ (n - j) * (cutoff ^ j * mu ^ (j + 1) * g j)) := by
  constructor
  · convert leading using 1
    field_simp
  · intro n retained
    calc
      _ = cutoff ^ (n + 1) * mu ^ (n + 1) * ((inverseLength - mu) * g (n + 1)) := by
        rw [show n + 2 = (n + 1) + 1 from by omega, pow_succ]
        field_simp
        ring
      _ = (Finset.range (n + 1)).sum (fun j =>
          cutoff ^ (n + 1) * mu ^ (n + 1) * (k (n + 1 - j) * g j)) := by
        rw [matching n retained, Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j member
        have smaller : j <= n := by have := Finset.mem_range.mp member; omega
        obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le smaller
        have index : j + offset + 1 - j = offset + 1 := by omega
        have degree : 2 * (offset + 1) - 1 = offset + offset + 1 := by omega
        simp only [index, degree, Nat.add_sub_cancel_left, pow_add, pow_one, div_pow]
        field_simp

/-- All retained dimensional contacts have the enhanced upper power count,
provided their effective-range matching coefficients obey the stated bound.
The cutoff is the short-distance momentum scale, not a loop regulator here.
The order-dependent prefactor is explicit and no lower bound is asserted. -/
theorem finite_matching_jet_derives_enhanced_contact_bounds
    (g k : Nat -> Real) (last : Nat) (mu cutoff inverseLength rho bound : Real)
    (muPositive : 0 < mu) (cutoffPositive : 0 < cutoff) (belowCutoff : mu <= cutoff)
    (inverseLengthWindow : |inverseLength| <= rho * mu) (ratioBelowOne : rho < 1)
    (boundNonnegative : 0 <= bound)
    (leading : (inverseLength - mu) * g 0 = 1)
    (matching : forall n, n < last ->
      (inverseLength - mu) * g (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j))
    (natural : forall j, 0 < j -> j <= last ->
      |cutoff ^ (2 * j - 1) * k j| <= bound) :
    forall n, n <= last ->
      |cutoff ^ n * mu ^ (n + 1) * g n| <=
        (1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ n := by
  have normalized := matching_rescales_to_dimensionless_recurrence g k last mu cutoff
    inverseLength (ne_of_gt muPositive) (ne_of_gt cutoffPositive) leading matching
  apply finite_matching_jet_bounds_normalized_contacts
    (fun n => cutoff ^ n * mu ^ (n + 1) * g n)
    (fun j => cutoff ^ (2 * j - 1) * k j) last (mu / cutoff) (inverseLength / mu)
    rho bound (by positivity) ((div_le_one cutoffPositive).2 belowCutoff) ?_
    ratioBelowOne boundNonnegative normalized.1 normalized.2 natural
  rw [abs_div, abs_of_pos muPositive]
  exact (div_le_iff₀ muPositive).2 inverseLengthWindow

/-- One fixed effective-range jet and naturalness constant control a whole
nonempty scale window. The coupling family may run with mu; the physical
matching coefficients, rho and bound may not be chosen again at each scale.
This is still a finite-jet upper estimate, not a convergence assertion. -/
theorem a_fixed_matching_jet_controls_a_nonempty_scale_window
    (g : Real -> Nat -> Real) (k : Nat -> Real) (last : Nat)
    (cutoff inverseLength rho bound : Real)
    (cutoffPositive : 0 < cutoff) (windowFeasible : |inverseLength| <= rho * cutoff)
    (ratioBelowOne : rho < 1) (boundNonnegative : 0 <= bound)
    (natural : forall j, 0 < j -> j <= last -> |cutoff ^ (2 * j - 1) * k j| <= bound)
    (leading : forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
      (inverseLength - mu) * g mu 0 = 1)
    (matching : forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
      forall n, n < last -> (inverseLength - mu) * g mu (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g mu j)) :
    (exists mu : Real, 0 < mu /\ mu <= cutoff /\ |inverseLength| <= rho * mu) /\
      forall mu, 0 < mu -> mu <= cutoff -> |inverseLength| <= rho * mu ->
        forall n, n <= last -> |cutoff ^ n * mu ^ (n + 1) * g mu n| <=
          (1 / (1 - rho)) * (1 + bound / (1 - rho)) ^ n := by
  refine ⟨⟨cutoff, cutoffPositive, le_rfl, windowFeasible⟩, ?_⟩
  intro mu positive belowCutoff window
  exact finite_matching_jet_derives_enhanced_contact_bounds (g mu) k last mu cutoff
    inverseLength rho bound positive cutoffPositive belowCutoff window ratioBelowOne
    boundNonnegative (leading mu positive belowCutoff window)
    (matching mu positive belowCutoff window) natural

/-- The first two coefficient equations uniquely recover the two normalized
contacts printed in equation (11). Nonpole is the necessary algebraic domain. -/
theorem first_two_matching_equations_iff_values
    (denominator rangeCoefficient g0 g1 : Real) (nonpole : Ne denominator 0) :
    (denominator * g0 = 1 /\ denominator * g1 = rangeCoefficient * g0) <->
      (g0 = 1 / denominator /\ g1 = rangeCoefficient / denominator ^ 2) := by
  simp only [one_div]
  constructor
  · rintro ⟨leading, correction⟩
    have first : g0 = denominator⁻¹ := by
      apply (mul_left_cancel₀ nonpole)
      simpa [nonpole] using leading
    refine ⟨first, ?_⟩
    apply (mul_left_cancel₀ nonpole)
    rw [correction, first]
    field_simp
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp

/-- With the observable ERE fixed, coefficient extraction from the canonical
contact germ imposes exactly two algebraic identifications. It adds no
analyticity or separate contact regularity assumption. This is a local
threshold statement at a nonpole scale, not a formula for the full physical
amplitude or a bound on its omitted terms. Source: author TeX labels 8--11. -/
theorem canonical_contact_coefficients_iff_values
    (phase : Real -> Real) (mu inverseLength rangeCoefficient g0 g1 : Real)
    (observable : HasFirstTwoCoefficients phase (-inverseLength) rangeCoefficient)
    (nonpole : inverseLength - mu ≠ 0) :
    HasFirstTwoCoefficients (fun q => -1 / (phase q + mu)) g0 g1 ↔
      g0 = 1 / (inverseLength - mu) ∧
        g1 = rangeCoefficient / (inverseLength - mu) ^ 2 := by
  have limitNonzero : -inverseLength + mu ≠ 0 := by
    intro zero
    apply nonpole
    linarith
  have nonzero := (observable.constant_limit.add_const mu).eventually_ne limitNonzero
  constructor
  · intro coefficients
    have identity : ∀ᶠ q in approach,
        (phase q + mu) * (-1 / (phase q + mu)) = -1 := by
      filter_upwards [nonzero] with q hn
      field_simp
    exact (first_two_matching_equations_iff_values _ _ _ _ nonpole).mp
      (observable_coefficients_determine_contact_matching phase
        (fun q => -1 / (phase q + mu)) mu inverseLength rangeCoefficient g0 g1
        observable coefficients identity)
  · rintro ⟨rfl, rfl⟩
    have denominator : Tendsto (fun q => -(phase q + mu) * (inverseLength - mu))
        approach (𝓝 ((inverseLength - mu) ^ 2)) := by
      have equal : -(-inverseLength + mu) * (inverseLength - mu) =
          (inverseLength - mu) ^ 2 := by ring
      simpa only [equal] using
        (observable.constant_limit.add_const mu).neg.mul_const (inverseLength - mu)
    have quotient := observable.div denominator (pow_ne_zero 2 nonpole)
    apply quotient.congr'
    have positive : ∀ᶠ q in approach, 0 < q := self_mem_nhdsWithin
    filter_upwards [positive, nonzero] with q hq hn
    dsimp
    field_simp [ne_of_gt hq, nonpole, hn]
    ring

/-- Fixing C0 and C2 does not bound C4 without the next effective-range
coefficient. This finite-a matching family is an algebraic diagnostic, not
a fitted nuclear potential or a violation of the naturalness premise. -/
theorem first_two_contacts_do_not_bound_the_next_contact
    (bound : Real) (nonnegative : 0 <= bound) :
    exists g k : Nat -> Real,
      g 0 = -2 /\ g 1 = 2 /\ k 1 = 1 / 2 /\
      (-1 / 2 : Real) * g 0 = 1 /\
      (forall n, n < 2 -> (-1 / 2 : Real) * g (n + 1) =
        (Finset.range (n + 1)).sum (fun j => k (n + 1 - j) * g j)) /\
      bound < |g 2| := by
  refine ⟨(fun n => if n = 0 then -2 else if n = 1 then 2 else bound + 1),
    (fun n => if n = 1 then 1 / 2 else (bound + 3) / 4),
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro n retained
    interval_cases n <;> norm_num [Finset.sum_range_succ]
    ring
  · simp [abs_of_pos (by linarith : 0 < bound + 1)]

end PhysicsLogic.Papers.KaplanSavageWise1998.ContactMatching
