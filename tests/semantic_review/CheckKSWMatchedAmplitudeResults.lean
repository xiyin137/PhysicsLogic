import PhysicsLogic.Framework.LargeScatteringLengthResummation

set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Framework.ElasticSWave

example : forall (g0 g1 inverseLength k1 mu p : Real),
    (inverseLength - mu) * g0 = 1 -> (inverseLength - mu) * g1 = k1 * g0 ->
    contactAmplitude g0 mu p = reducedAmplitude (-inverseLength) p /\
      contactInsertionAmplitude g0 (g1 * p ^ 2) mu p =
        inverseRangeCorrection (k1 * p ^ 2) (reducedAmplitude (-inverseLength) p) :=
  PhysicsLogic.Framework.ElasticSWave.matched_contacts_recover_the_two_effective_range_terms

example : forall (g0 g1 inverseLength k1 mu p cutoff bound : Real),
    0 < p -> 0 < cutoff -> (inverseLength - mu) * g0 = 1 ->
    (inverseLength - mu) * g1 = k1 * g0 -> |cutoff * k1| <= bound ->
    ‖contactInsertionAmplitude g0 (g1 * p ^ 2) mu p‖ <=
      (bound * p / cutoff) * ‖contactAmplitude g0 mu p‖ :=
  PhysicsLogic.Framework.ElasticSWave.matched_contacts_bound_the_relative_range_insertion

-- Zero and either sign of r0/2 are admitted by the matching equations.
example (k1 : Real) :
    (-1 / 2 : Real) * (-2) = 1 /\ (-1 / 2 : Real) * (4 * k1) = k1 * (-2) := by
  constructor <;> ring

example (g0 mu p : Real) : contactInsertionAmplitude g0 0 mu p = 0 := by
  simp [contactInsertionAmplitude]

-- Matching, positive momentum, and a large a*Lambda do not imply a small
-- first correction without the effective-range naturalness condition.
example :
    |(1 / 2 : Real)| <= (1 / 2) * 1 /\ (1 : Real) / 100 < 1 / 10 /\
    ((1 / 2 : Real) - 1) * (-2) = 1 /\
    ((1 / 2 : Real) - 1) * 8 = 2 * (-2) /\
    ‖contactAmplitude (-2) 1 1‖ < ‖contactInsertionAmplitude (-2) 8 1 1‖ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have leading : contactAmplitude (-2) 1 1 = (-2 + 4 * Complex.I) / 5 := by
    norm_num [contactAmplitude, contactDenominator, div_eq_mul_inv, Complex.inv_def,
      Complex.normSq_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  have correction : contactInsertionAmplitude (-2) 8 1 1 = (24 + 32 * Complex.I) / 25 := by
    norm_num [contactInsertionAmplitude, contactDenominator, div_eq_mul_inv, Complex.inv_def,
      Complex.normSq_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im, pow_two]
  rw [leading, correction]
  have comparison : Complex.normSq ((-2 + 4 * Complex.I) / 5) <
      Complex.normSq ((24 + 32 * Complex.I) / 25) := by
    norm_num [Complex.normSq_apply, div_eq_mul_inv, Complex.inv_def,
      Complex.mul_re, Complex.mul_im]
  rw [← Complex.norm_mul_self_eq_normSq, ← Complex.norm_mul_self_eq_normSq] at comparison
  nlinarith [norm_nonneg ((-2 + 4 * Complex.I) / 5),
    norm_nonneg ((24 + 32 * Complex.I) / 25)]

#print axioms PhysicsLogic.Framework.ElasticSWave.matched_contacts_bound_the_relative_range_insertion
