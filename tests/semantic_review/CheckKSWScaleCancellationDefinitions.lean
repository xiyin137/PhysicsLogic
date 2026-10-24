import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    f.pionAmplitudeScaleExpansion channel momentum =
      { retained := fun scale n => f.amplitudeExpansionCoefficient
          (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale momentum) n
        omitted := fun scale n => f.amplitudeExpansionCoefficient
            (f.fullAmplitudeValueAt channel scale momentum) n -
          f.amplitudeExpansionCoefficient
            (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact channel scale momentum) n
        full := fun scale n => f.amplitudeExpansionCoefficient
          (f.fullAmplitudeValueAt channel scale momentum) n } := rfl

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    f.ScaleCancellationCalculation channel scale momentum =
      (f.pionInclusiveRGControlledCouplings ->
        f.subleadingAmplitudeComplete channel scale momentum ->
          f.fullAmplitudeScaleIndependent channel momentum) := rfl

example {C S P G T O R F : Type} (f : NuclearScatteringFramework C S P G T O R F)
    (c : C) (s : S) (p : P) :
    f.subleadingAmplitudeComplete c s p =
      (∀ t n, n ≤ 1 ->
        f.amplitudeExpansionCoefficient (f.fullAmplitudeValueAt c t p) n =
        f.amplitudeExpansionCoefficient (f.truncatedAmplitudeValueWithTermAt f.quarkMassContact c t p) n) := rfl

example {C S P G T O R F : Type} (f : NuclearScatteringFramework C S P G T O R F)
    (c : C) (p : P) :
    f.radiationPionsAbsentAtSubleadingOrder c p =
      (∀ s n, n ≤ 1 -> f.radiationPionAmplitudeCoefficientAt c s p n = 0) := rfl
