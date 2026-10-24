import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (a b : f.AmplitudeValue) (degree : Nat) :
    f.amplitudesAgreeThrough a b degree ↔
      ∀ n, n <= degree -> f.amplitudeExpansionCoefficient a n =
        f.amplitudeExpansionCoefficient b n := Iff.rfl
