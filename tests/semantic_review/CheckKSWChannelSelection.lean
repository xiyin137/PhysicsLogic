import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) :
    (f.pionlessRGFlow channel).c0 = f.pionlessCouplingValueAt channel f.c0 ∧
      (f.pionlessRGFlow channel).c2 = f.pionlessCouplingValueAt channel f.c2 := ⟨rfl, rfl⟩

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    (f.pionlessContactExpansionReadoutAt channel scale momentum).leadingCoupling =
      f.pionlessCouplingValueAt channel f.c0 (f.subtractionScaleValueAt scale) ∧
    (f.pionlessContactExpansionReadoutAt channel scale momentum).derivativeCoupling =
      f.pionlessCouplingValueAt channel f.c2 (f.subtractionScaleValueAt scale) := ⟨rfl, rfl⟩
