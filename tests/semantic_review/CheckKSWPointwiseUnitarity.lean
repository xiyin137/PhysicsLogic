import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998
open PhysicsLogic.Papers.KaplanSavageWise1998.PionlessPDSFormulaReadout

example : ∀ (mass scale momentum : Real) (contact amplitude : Complex),
    0 < mass → 0 ≤ momentum → contact.im = 0 →
    1 + (mass : Complex) * contact *
      ((scale : Complex) + Complex.I * (momentum : Complex)) /
        (4 * Real.pi : Real) ≠ 0 →
    Complex.I * amplitude = (-Complex.I * contact) /
      (1 + (mass : Complex) * contact *
        ((scale : Complex) + Complex.I * (momentum : Complex)) /
          (4 * Real.pi : Real)) →
    Complex.normSq
      (1 + Complex.I * (momentum * mass / (2 * Real.pi) : Real) * amplitude) = 1 :=
  real_contact_bubble_formula_has_unitary_source_normalization

example : ∀ {Channel Scale Momentum : Type}
    (readout : PionlessPDSFormulaReadout Channel Scale Momentum)
    (channel : Channel) (scale : Scale) (momentum : Momentum),
    readout.EquationSixPDSAmplitudeAt →
    readout.ElasticContactDomainAt channel scale momentum →
    Complex.normSq (readout.elasticSMatrixValueAt channel scale momentum) = 1 :=
  equation_six_with_real_contact_proves_elastic_unitarity

#print axioms real_contact_bubble_formula_has_unitary_source_normalization
#print axioms equation_six_with_real_contact_proves_elastic_unitarity
