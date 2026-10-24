import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example (f : PionlessRGFlow) : f.PhysicalAt ↔ 0 < f.mass := Iff.rfl

example (f : PionlessRGFlow) (mu : Real) :
    f.NonpoleAt mu ↔ -mu + f.inverseScatteringLength ≠ 0 := Iff.rfl

example (f : PionlessRGFlow) (mu : Real) :
    f.c0Solution mu = (4 * Real.pi / f.mass) * (-mu + f.inverseScatteringLength)⁻¹ := rfl

example (f : PionlessRGFlow) (mu : Real) :
    f.c2Solution mu = (2 * Real.pi / f.mass) * (-mu + f.inverseScatteringLength)⁻¹ ^ 2 *
      f.effectiveRange := rfl

example (f : PionlessRGFlow) :
    f.EquationElevenAt ↔ (0 < f.mass) ∧
      ∀ mu, -mu + f.inverseScatteringLength ≠ 0 →
        f.c0 mu = (4 * Real.pi / f.mass) * (-mu + f.inverseScatteringLength)⁻¹ ∧
        f.c2 mu = (2 * Real.pi / f.mass) * (-mu + f.inverseScatteringLength)⁻¹ ^ 2 *
          f.effectiveRange := Iff.rfl
