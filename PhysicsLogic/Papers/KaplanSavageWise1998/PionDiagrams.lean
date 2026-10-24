import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# KSW Pion Diagrams and Retained Nominal Running

Printed equation (15), author-TeX label 17, and beta equations (17)-(18)
in the original 1998 arXiv v2 paper.
The nominal retained flow is not an all-orders physical flow or a graded
coefficient model. Graph IV/V allow nonpole threshold momentum zero.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KaplanSavageWise1998

inductive PionInclusiveContact where
  | c0 | c2 | d2
deriving DecidableEq, Repr

/-- Running couplings in the retained pion-inclusive calculation. These are
not identified with an all-orders physical flow. -/
structure PionInclusiveRGFlow where
  mass : Real
  axialCoupling : Real
  pionDecayConstant : Real
  c0 : Real -> Real
  c2 : Real -> Real
  d2 : Real -> Real

namespace PionInclusiveRGFlow
noncomputable section
set_option backward.isDefEq.respectTransparency false

def PhysicalAt (flow : PionInclusiveRGFlow) : Prop :=
  0 < flow.mass ∧ 0 < flow.pionDecayConstant

/-- The common C0 dressing in printed equation (15), with the paper's PDS sign. -/
def pionDiagramDenominator (flow : PionInclusiveRGFlow) (mu p : Real) : Complex :=
  1 + ((flow.c0 mu * flow.mass / (4 * Real.pi) : Real) : Complex) *
    ((mu : Complex) + Complex.I * (p : Complex))

def pionDiagramLeadingAmplitude (flow : PionInclusiveRGFlow) (mu p : Real) : Complex :=
  -(flow.c0 mu : Complex) / flow.pionDiagramDenominator mu p

/-- Finite, massive-pion formula domain. Threshold p=0 is allowed when
the dressed denominator is nonzero; the chiral limit needs a separate limit. -/
def PionDiagramDomainAt (flow : PionInclusiveRGFlow) (mPi mu p : Real) : Prop :=
  flow.PhysicalAt ∧ 0 < mPi ∧ 0 < mu ∧ 0 <= p ∧
    flow.pionDiagramDenominator mu p ≠ 0

def pionLogPrefactor (flow : PionInclusiveRGFlow) (mPi mu p : Real) : Complex :=
  ((flow.axialCoupling ^ 2 / (2 * flow.pionDecayConstant ^ 2) : Real) : Complex) *
    (((mPi * flow.mass : Real) : Complex) * flow.pionDiagramLeadingAmplitude mu p /
      ((4 * Real.pi : Real) : Complex)) ^ 2

/-- The two-loop pion graph A_0^(IV), including its finite PDS convention.
This formula is not an assertion that an arbitrary loop readout equals it. -/
def twoLoopPionAmplitude (flow : PionInclusiveRGFlow) (mPi mu p : Real) : Complex :=
  flow.pionLogPrefactor mPi mu p *
    (-((((mu : Complex) + Complex.I * (p : Complex)) / (mPi : Complex)) ^ 2) +
      Complex.I * (Real.arctan (2 * p / mPi) : Complex) -
      (1 / 2 : Complex) * (Real.log ((mPi ^ 2 + 4 * p ^ 2) / mu ^ 2) : Complex) + 1)

/-- The dressed mass insertion A_0^(V), with its coupling value exposed
so its response to a counterterm shift can be checked. -/
def dressedMassInsertion (flow : PionInclusiveRGFlow) (mPi mu p d2 : Real) : Complex :=
  -((d2 * mPi ^ 2 : Real) : Complex) / flow.pionDiagramDenominator mu p ^ 2

def pionLogCountertermSlope (flow : PionInclusiveRGFlow) (mu : Real) : Real :=
  flow.mass ^ 2 * flow.axialCoupling ^ 2 /
    (32 * Real.pi ^ 2 * flow.pionDecayConstant ^ 2) * flow.c0 mu ^ 2

/-- Reality of the contact and positive momentum exclude a zero complex
dressing. The separate threshold case does not have this guarantee. -/
theorem real_dressing_cannot_vanish_at_positive_momentum
    (flow : PionInclusiveRGFlow) (mu p : Real) (positive : 0 < p) :
    flow.pionDiagramDenominator mu p ≠ 0 := by
  intro vanishes
  let g := flow.c0 mu * flow.mass / (4 * Real.pi)
  change 1 + (g : Complex) * ((mu : Complex) + Complex.I * (p : Complex)) = 0 at vanishes
  have imaginary : g * p = 0 := by
    simpa only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
      zero_mul, mul_zero, one_mul, zero_add, add_zero] using congrArg Complex.im vanishes
  have realPart : 1 + g * mu = 0 := by
    simpa only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero] using congrArg Complex.re vanishes
  have zero : g = 0 := by
    exact (mul_eq_zero.mp imaginary).resolve_right (ne_of_gt positive)
  simp [zero] at realPart

theorem pion_log_prefactor_is_dressed_mass_slope
    (flow : PionInclusiveRGFlow) (mPi mu p : Real) :
    flow.pionLogPrefactor mPi mu p =
      ((mPi ^ 2 * flow.pionLogCountertermSlope mu : Real) : Complex) /
        flow.pionDiagramDenominator mu p ^ 2 := by
  simp only [pionLogPrefactor, pionDiagramLeadingAmplitude, pionLogCountertermSlope]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, neg_sq, inv_pow]
  ring

/-- On the finite massive domain, a logarithmic term is present exactly when
both interactions entering its prefactor are nonzero. -/
theorem pion_log_prefactor_nonzero_iff
    (flow : PionInclusiveRGFlow) (mPi mu p : Real)
    (domain : flow.PionDiagramDomainAt mPi mu p) :
    flow.pionLogPrefactor mPi mu p ≠ 0 ↔
      flow.axialCoupling ≠ 0 ∧ flow.c0 mu ≠ 0 := by
  simp [pionLogPrefactor, pionDiagramLeadingAmplitude,
    ne_of_gt domain.1.1, ne_of_gt domain.1.2, ne_of_gt domain.2.1,
    domain.2.2.2.2, Real.pi_ne_zero]

/-- Response of the explicit log term alone. The prefactor is evaluated at
mu and held fixed; this is not the total derivative of the running graph. -/
theorem explicit_pion_log_response_at_fixed_dressing
    (flow : PionInclusiveRGFlow) (mPi mu p : Real) (positive : 0 < mu) :
    HasDerivAt
      (fun v : Real => flow.pionLogPrefactor mPi mu p * (Real.log v : Complex))
      (flow.pionLogPrefactor mPi mu p / (mu : Complex)) mu := by
  simpa only [Complex.ofReal_inv, div_eq_mul_inv] using
    ((Real.hasDerivAt_log (ne_of_gt positive)).ofReal_comp.const_mul
      (flow.pionLogPrefactor mPi mu p))

/-- Cancellation of the explicit logarithm by the mass insertion at fixed
C0 dressing. Other scale-dependent terms and running of that dressing are
separate parts of the full RG calculation. -/
theorem pion_log_counterterm_shift_cancels
    (flow : PionInclusiveRGFlow) (mPi mu p d2 shift : Real) :
    flow.pionLogPrefactor mPi mu p * (shift : Complex) +
      flow.dressedMassInsertion mPi mu p (d2 + flow.pionLogCountertermSlope mu * shift) =
    flow.dressedMassInsertion mPi mu p d2 := by
  rw [flow.pion_log_prefactor_is_dressed_mass_slope]
  simp only [dressedMassInsertion]
  push_cast
  ring

theorem pion_log_kernel_at_positive_scale (mPi mu p : Real)
    (massive : 0 < mPi) (positive : 0 < mu) :
    Real.log ((mPi ^ 2 + 4 * p ^ 2) / mu ^ 2) =
      Real.log (mPi ^ 2 + 4 * p ^ 2) - 2 * Real.log mu := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  norm_num

theorem two_loop_formula_exposes_log_scale
    (flow : PionInclusiveRGFlow) (mPi mu p : Real)
    (massive : 0 < mPi) (positive : 0 < mu) :
    flow.twoLoopPionAmplitude mPi mu p =
      flow.pionLogPrefactor mPi mu p *
        (-((((mu : Complex) + Complex.I * (p : Complex)) / (mPi : Complex)) ^ 2) +
          Complex.I * (Real.arctan (2 * p / mPi) : Complex) -
          (1 / 2 : Complex) * (Real.log (mPi ^ 2 + 4 * p ^ 2) : Complex) + 1) +
        flow.pionLogPrefactor mPi mu p * (Real.log mu : Complex) := by
  rw [twoLoopPionAmplitude, pion_log_kernel_at_positive_scale mPi mu p massive positive]
  push_cast
  ring

def coupling (flow : PionInclusiveRGFlow) : PionInclusiveContact -> Real -> Real
  | .c0 => flow.c0
  | .c2 => flow.c2
  | .d2 => flow.d2

def beta (flow : PionInclusiveRGFlow) (contact : PionInclusiveContact) (mu : Real) : Real :=
  match contact with
  | .c0 => flow.mass / (4 * Real.pi) *
      (flow.c0 mu ^ 2 + flow.c0 mu * flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2) * mu
  | .c2 => flow.mass / (2 * Real.pi) * flow.c0 mu * flow.c2 mu * mu
  | .d2 => flow.mass / (2 * Real.pi) * flow.d2 mu * flow.c0 mu * mu +
      flow.mass ^ 2 * flow.axialCoupling ^ 2 / (32 * Real.pi ^ 2 * flow.pionDecayConstant ^ 2) *
        flow.c0 mu ^ 2

theorem pion_log_slope_is_the_inhomogeneous_beta
    (flow : PionInclusiveRGFlow) (mu : Real) :
    flow.beta .d2 mu =
      flow.mass / (2 * Real.pi) * flow.d2 mu * flow.c0 mu * mu +
        flow.pionLogCountertermSlope mu := rfl

/-- Literal beta equations for the retained model, at positive subtraction
scale. No bound or equality for omitted beta contributions is asserted. -/
def RetainedBetaEquationsAt (flow : PionInclusiveRGFlow) (mu : Real) : Prop :=
  0 < mu ∧ ∀ contact,
    HasDerivAt (flow.coupling contact) (flow.beta contact mu / mu) mu

/-- The C2 equation is homogeneous. Setting C2 to zero preserves all three
retained equations without changing the C0 or D2 family, the mass, or either
pion parameter. Thus those equations do not require every coupling to vary. -/
theorem zero_derivative_contact_preserves_the_retained_rg_system
    (flow : PionInclusiveRGFlow) (mu : Real)
    (equations : flow.RetainedBetaEquationsAt mu) :
    ({ flow with c2 := fun _ => 0 } : PionInclusiveRGFlow).RetainedBetaEquationsAt mu := by
  refine ⟨equations.1, ?_⟩
  intro contact
  cases contact with
  | c0 => simpa [coupling, beta] using equations.2 .c0
  | c2 => simpa [coupling, beta] using hasDerivAt_const mu (0 : Real)
  | d2 => simpa [coupling, beta] using equations.2 .d2

theorem retained_derivatives_give_the_printed_weighted_equations
    (flow : PionInclusiveRGFlow) (mu : Real)
    (equations : flow.RetainedBetaEquationsAt mu) :
    ∀ contact, mu * deriv (flow.coupling contact) mu = flow.beta contact mu := by
  intro contact
  rw [(equations.2 contact).deriv]
  field_simp [ne_of_gt equations.1]

theorem the_c0_pion_correction_is_not_the_pionless_beta
    (flow : PionInclusiveRGFlow) (mu : Real)
    (physical : flow.PhysicalAt) (positive : 0 < mu)
    (axial : flow.axialCoupling ≠ 0) (contact : flow.c0 mu ≠ 0) :
    flow.beta .c0 mu ≠ flow.mass / (4 * Real.pi) * flow.c0 mu ^ 2 * mu := by
  intro equal
  have correction : flow.mass / (4 * Real.pi) *
      (flow.c0 mu * flow.axialCoupling ^ 2 / flow.pionDecayConstant ^ 2) * mu ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (ne_of_gt physical.1)
      (mul_ne_zero (by norm_num) Real.pi_ne_zero))
      (div_ne_zero (mul_ne_zero contact (pow_ne_zero _ axial))
        (pow_ne_zero _ (ne_of_gt physical.2)))) (ne_of_gt positive)
  apply correction
  dsimp [beta] at equal
  nlinarith [equal]

theorem a_vanishing_d2_is_generated_by_the_inhomogeneous_term
    (flow : PionInclusiveRGFlow) (mu : Real)
    (physical : flow.PhysicalAt) (axial : flow.axialCoupling ≠ 0)
    (contact : flow.c0 mu ≠ 0) (absent : flow.d2 mu = 0) :
    0 < flow.beta .d2 mu := by
  dsimp [beta]
  rw [absent]
  simp only [mul_zero, zero_mul, zero_add]
  exact mul_pos (div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt physical.1))
    (sq_pos_of_ne_zero axial)) (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_ne_zero Real.pi_ne_zero))
      (sq_pos_of_ne_zero (ne_of_gt physical.2)))) (sq_pos_of_ne_zero contact)

theorem the_zero_scale_endpoint_cannot_satisfy_the_weighted_d2_equation
    (flow : PionInclusiveRGFlow) (physical : flow.PhysicalAt)
    (axial : flow.axialCoupling ≠ 0) (contact : flow.c0 0 ≠ 0) :
    ¬(0 * deriv flow.d2 0 = flow.beta .d2 0) := by
  have positive : 0 < flow.beta .d2 0 := by
    dsimp [beta]
    simp only [mul_zero, zero_add]
    exact mul_pos (div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt physical.1))
      (sq_pos_of_ne_zero axial)) (mul_pos (mul_pos (by norm_num)
        (sq_pos_of_ne_zero Real.pi_ne_zero))
        (sq_pos_of_ne_zero (ne_of_gt physical.2)))) (sq_pos_of_ne_zero contact)
  simpa using ne_of_lt positive

namespace Countermodels

def nonzeroPionJet : PionInclusiveRGFlow :=
  ⟨4 * Real.pi, 1, 1, fun mu => 1 + 2 * (mu - 1),
    fun mu => 1 + 2 * (mu - 1), fun mu => (mu - 1) / 2⟩

theorem the_retained_jet_has_actual_nonzero_pion_beta_equations :
    nonzeroPionJet.PhysicalAt ∧ nonzeroPionJet.RetainedBetaEquationsAt 1 := by
  refine ⟨⟨by dsimp [nonzeroPionJet]; positivity, by norm_num [nonzeroPionJet]⟩,
    by norm_num, ?_⟩
  intro kind
  have linear := ((hasDerivAt_id (1 : Real)).sub_const 1).const_mul 2
  have half := ((hasDerivAt_id (1 : Real)).sub_const 1).div_const 2
  cases kind <;> dsimp [coupling, beta, nonzeroPionJet]
  · convert linear.const_add 1 using 1
    norm_num
  · convert linear.const_add 1 using 1
    norm_num
    field_simp
    norm_num
  · convert half using 1
    norm_num
    field_simp
    ring

theorem actual_pion_derivatives_do_not_satisfy_the_pionless_c0_equation :
    nonzeroPionJet.RetainedBetaEquationsAt 1 ∧
      ¬(1 * deriv nonzeroPionJet.c0 1 =
        nonzeroPionJet.mass / (4 * Real.pi) * nonzeroPionJet.c0 1 ^ 2 * 1) := by
  have equations := the_retained_jet_has_actual_nonzero_pion_beta_equations
  refine ⟨equations.2, ?_⟩
  have weighted := nonzeroPionJet.retained_derivatives_give_the_printed_weighted_equations 1 equations.2 .c0
  dsimp [coupling] at weighted
  rw [weighted]
  exact nonzeroPionJet.the_c0_pion_correction_is_not_the_pionless_beta 1 equations.1
    (by norm_num) (by norm_num [nonzeroPionJet]) (by norm_num [nonzeroPionJet])

theorem zero_d2_does_not_mean_zero_d2_running :
    (nonzeroPionJet.PhysicalAt ∧ nonzeroPionJet.RetainedBetaEquationsAt 1 ∧
      nonzeroPionJet.d2 1 = 0) ∧ ¬(deriv nonzeroPionJet.d2 1 = 0) := by
  have equations := the_retained_jet_has_actual_nonzero_pion_beta_equations
  refine ⟨⟨equations.1, equations.2, by norm_num [nonzeroPionJet]⟩, ?_⟩
  have derivative : deriv nonzeroPionJet.d2 1 = nonzeroPionJet.beta .d2 1 := by
    simpa [coupling] using (equations.2.2 .d2).deriv
  have positive := nonzeroPionJet.a_vanishing_d2_is_generated_by_the_inhomogeneous_term
    1 equations.1 (by norm_num [nonzeroPionJet]) (by norm_num [nonzeroPionJet])
    (by norm_num [nonzeroPionJet])
  rw [derivative]
  exact ne_of_gt positive

end Countermodels
end
end PionInclusiveRGFlow

end PhysicsLogic.Papers.KaplanSavageWise1998

