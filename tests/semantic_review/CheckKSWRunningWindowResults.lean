import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example : ∀ (f : PionlessRGFlow), f.EquationElevenAt →
    (∃ left right : Real, 0 < left ∧ 0 < right ∧
      f.NonpoleAt left ∧ f.NonpoleAt right ∧ f.c0 left ≠ f.c0 right) ∧
    ((∃ left right : Real, 0 < left ∧ 0 < right ∧
      f.NonpoleAt left ∧ f.NonpoleAt right ∧ f.c2 left ≠ f.c2 right) ↔
      f.effectiveRange ≠ 0) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.equation_eleven_classifies_nonconstant_couplings

-- A zero-range solution has the actual beta derivatives at every non-pole
-- scale. An arbitrary C2 value at the excluded pole must not fake running.
example (poleValue : Real) :
    let f : PionlessRGFlow := ⟨4 * Real.pi, 1, 0,
      fun mu => (-mu + 1)⁻¹, fun mu => if mu = 1 then poleValue else 0⟩
    f.EquationElevenAt ∧ f.c2 1 = poleValue ∧
      (∀ mu, f.NonpoleAt mu → f.ExactBetaDerivativesAt mu) ∧
      ¬(∃ left right : Real, 0 < left ∧ 0 < right ∧
        f.NonpoleAt left ∧ f.NonpoleAt right ∧ f.c2 left ≠ f.c2 right) := by
  dsimp only
  let f : PionlessRGFlow := ⟨4 * Real.pi, 1, 0,
    fun mu => (-mu + 1)⁻¹, fun mu => if mu = 1 then poleValue else 0⟩
  have values : f.EquationElevenAt := by
    refine ⟨by dsimp [PionlessRGFlow.PhysicalAt, f]; positivity, ?_⟩
    intro mu nonpole
    have notPole : mu ≠ 1 := by
      intro atPole
      subst mu
      simp [PionlessRGFlow.NonpoleAt, f] at nonpole
    simp [f, PionlessRGFlow.c0Solution, PionlessRGFlow.c2Solution,
      notPole, Real.pi_ne_zero]
  refine ⟨values, by simp, fun mu nonpole =>
    f.equation_eleven_derives_actual_beta_derivatives values mu nonpole, ?_⟩
  rintro ⟨left, right, _, _, leftNonpole, rightNonpole, different⟩
  apply different
  change f.c2 left = f.c2 right
  rw [(values.2 left leftNonpole).2, (values.2 right rightNonpole).2]
  simp [PionlessRGFlow.c2Solution, f]

example : forall (f : PionlessRGFlow), f.EquationElevenAt ↔
    f.PhysicalAt ∧ ∀ mu, f.NonpoleAt mu ->
      (-mu + f.inverseScatteringLength) * (f.mass / (4 * Real.pi) * f.c0 mu) = 1 ∧
      (-mu + f.inverseScatteringLength) * (f.mass / (4 * Real.pi) * f.c2 mu) =
        (f.effectiveRange / 2) * (f.mass / (4 * Real.pi) * f.c0 mu) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.equation_eleven_iff_first_two_matching_equations

example : ∀ (f : PionlessRGFlow), f.EquationElevenAt →
    ∀ (mu rho : Real), 0 < mu → rho < 1 →
    |f.inverseScatteringLength| ≤ rho * mu →
    f.NonpoleAt mu ∧
      1 / (1 + rho) ≤ -mu * (f.mass / (4 * Real.pi)) * f.c0 mu ∧
      -mu * (f.mass / (4 * Real.pi)) * f.c0 mu ≤ 1 / (1 - rho) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.scale_window_derives_leading_contact_bounds

example : ∀ (f : PionlessRGFlow), f.EquationElevenAt →
    ∀ (mu rho : Real), 0 < mu → rho < 1 →
    |f.inverseScatteringLength| ≤ rho * mu →
    f.NonpoleAt mu ∧
      (1 / (1 + rho) ≤ -mu * (f.mass / (4 * Real.pi)) * f.c0 mu ∧
        -mu * (f.mass / (4 * Real.pi)) * f.c0 mu ≤ 1 / (1 - rho)) ∧
      (|f.effectiveRange| / 2 * (1 / (1 + rho)) ^ 2 ≤
          |mu ^ 2 * (f.mass / (4 * Real.pi)) * f.c2 mu| ∧
        |mu ^ 2 * (f.mass / (4 * Real.pi)) * f.c2 mu| ≤
          |f.effectiveRange| / 2 * (1 / (1 - rho)) ^ 2) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.scale_window_derives_first_two_contact_bounds

-- Removing the redundant premise leaves exactly the same admitted windows.
example (inverseLength mu rho : Real) :
    (0 < mu ∧ rho < 1 ∧ |inverseLength| ≤ rho * mu) ↔
      (0 < mu ∧ 0 ≤ rho ∧ rho < 1 ∧ |inverseLength| ≤ rho * mu) := by
  constructor
  · rintro ⟨positive, belowOne, window⟩
    exact ⟨positive, by nlinarith [abs_nonneg inverseLength], belowOne, window⟩
  · rintro ⟨positive, _, belowOne, window⟩
    exact ⟨positive, belowOne, window⟩

example : ∀ (f : PionlessRGFlow), f.EquationElevenAt →
    ∀ (mu : Real), f.NonpoleAt mu →
    mu ^ 2 * (f.mass / (4 * Real.pi)) * f.c2 mu =
      f.effectiveRange / 2 * (-mu * (f.mass / (4 * Real.pi)) * f.c0 mu) ^ 2 :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.equation_eleven_derives_normalized_derivative_contact

example : ∀ (f : PionlessRGFlow), 0 < f.inverseScatteringLength →
    0 < f.inverseScatteringLength ∧ ¬f.NonpoleAt f.inverseScatteringLength :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.Countermodels.positive_comparable_scale_can_hit_the_contact_pole

example : ∀ (f : PionlessRGFlow), f.inverseScatteringLength ≠ 0 →
    ∀ (rho : Real), 0 ≤ rho →
    ∃ p : Real, 0 < p ∧ ¬ |f.inverseScatteringLength| ≤ rho * p :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.Countermodels.fixed_scattering_length_does_not_allow_the_window_at_all_momenta

-- These literal expressions independently retain the two pre-consolidation formulas.
example {Channel Scale Momentum Coupling Term Order Regime Fit : Type} : ∀
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale),
    f.equationElevenC0RunningValueAt channel scale =
        (4 * Real.pi / f.nucleonMassValue) *
          (1 / (-f.subtractionScaleValueAt scale + (f.scatteringLength channel)⁻¹)) ∧
      f.equationElevenC2RunningValueAt channel scale =
        (2 * Real.pi / f.nucleonMassValue) *
          (1 / (-f.subtractionScaleValueAt scale + (f.scatteringLength channel)⁻¹)) ^ 2 *
            f.effectiveRange channel :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.sampled_equation_eleven_formulas_unchanged

-- The source fixes no contact value at its pole. Consolidation must not
-- silently replace an off-pole family by a totalized rational function.
example (x y r inverseLength : Real) :
    let f : PionlessRGFlow := ⟨4 * Real.pi, inverseLength, r,
      fun mu => if mu = inverseLength then x else (-mu + inverseLength)⁻¹,
      fun mu => if mu = inverseLength then y else (1 / 2) * (-mu + inverseLength)⁻¹ ^ 2 * r⟩
    f.EquationElevenAt ∧ f.c0 inverseLength = x ∧ f.c2 inverseLength = y := by
  dsimp [PionlessRGFlow.EquationElevenAt, PionlessRGFlow.PhysicalAt,
    PionlessRGFlow.NonpoleAt, PionlessRGFlow.c0Solution, PionlessRGFlow.c2Solution]
  refine ⟨⟨by positivity, ?_⟩, by norm_num, by norm_num⟩
  intro mu nonpole
  have notPole : mu ≠ inverseLength := by
    intro atPole
    subst mu
    norm_num at nonpole
  simp only [if_neg notPole]
  constructor
  · field_simp
  · field_simp
    ring

-- The zero-scale formulas require finite nonzero scattering length; the
-- excluded pole values above remain arbitrary also when inverseLength = 0.
example : ∀ (f : PionlessRGFlow), f.EquationElevenAt -> f.inverseScatteringLength ≠ 0 ->
    f.c0 0 = (4 * Real.pi / f.mass) * f.inverseScatteringLength⁻¹ ∧
    f.c2 0 = (2 * Real.pi / f.mass) * f.inverseScatteringLength⁻¹ ^ 2 * f.effectiveRange :=
  PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.equation_eleven_retains_zero_scale_boundary_data

-- Both endpoints are realized, for every signed effective range (including zero).
example (r : Real) :
    let f : PionlessRGFlow := ⟨4 * Real.pi, 1 / 2, r,
      fun mu => (-mu + 1 / 2)⁻¹, fun mu => (1 / 2) * (-mu + 1 / 2)⁻¹ ^ 2 * r⟩
    f.EquationElevenAt ∧ |f.inverseScatteringLength| ≤ (1 / 2 : Real) * 1 ∧
      -f.c0 1 = 2 ∧ |f.c2 1| = 2 * |r| := by
  have normalization : (2 * Real.pi) / (4 * Real.pi) = (1 / 2 : Real) := by
    field_simp
    ring
  dsimp
  norm_num [PionlessRGFlow.EquationElevenAt, PionlessRGFlow.PhysicalAt,
    PionlessRGFlow.c0Solution, PionlessRGFlow.c2Solution, Real.pi_pos,
    Real.pi_ne_zero, normalization, abs_mul]
  exact Or.inl (abs_of_pos (show (0 : Real) < 2 by norm_num))

example (r : Real) :
    let f : PionlessRGFlow := ⟨4 * Real.pi, -1 / 2, r,
      fun mu => (-mu - 1 / 2)⁻¹, fun mu => (1 / 2) * (-mu - 1 / 2)⁻¹ ^ 2 * r⟩
    f.EquationElevenAt ∧ |f.inverseScatteringLength| ≤ (1 / 2 : Real) * 1 ∧
      -f.c0 1 = 2 / 3 ∧ |f.c2 1| = (2 / 9) * |r| := by
  have normalization : (2 * Real.pi) / (4 * Real.pi) = (1 / 2 : Real) := by
    field_simp
    ring
  dsimp
  norm_num [PionlessRGFlow.EquationElevenAt, PionlessRGFlow.PhysicalAt,
    PionlessRGFlow.c0Solution, PionlessRGFlow.c2Solution, Real.pi_pos,
    Real.pi_ne_zero, normalization, abs_mul, sub_eq_add_neg]

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.scale_window_derives_first_two_contact_bounds
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.PionlessRGFlow.equation_eleven_classifies_nonconstant_couplings
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.sampled_equation_eleven_formulas_unchanged
