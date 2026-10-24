import PhysicsLogic.Papers.KaplanSavageWise1998

open Filter PhysicsLogic.Papers.KaplanSavageWise1998

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit) :
    f.pionInclusiveRGControlledCouplings ↔
      (0 < f.pionInclusiveRetainedFlow.mass ∧ 0 < f.pionInclusiveRetainedFlow.pionDecayConstant) ∧
      (∃ scale, 0 < f.subtractionScaleValueAt scale) ∧
      (∀ scale, 0 < f.subtractionScaleValueAt scale ->
        ∀ᶠ mu in nhds (f.subtractionScaleValueAt scale),
          f.pionInclusiveRetainedFlow.RetainedBetaEquationsAt mu) ∧
      f.PionInclusiveRetainedFlowRepresentsAt := Iff.rfl

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (noPositiveScale : ∀ scale, f.subtractionScaleValueAt scale <= 0) :
    ¬f.pionInclusiveRGControlledCouplings := by
  intro controlled
  obtain ⟨scale, positive⟩ := controlled.2.1
  exact (not_lt_of_ge (noPositiveScale scale)) positive

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (contact : PionInclusiveContact) :
    f.pionInclusiveRetainedBetaFunction contact ↔
      ∀ scale, 0 < f.subtractionScaleValueAt scale ->
        f.subtractionScaleValueAt scale *
            deriv (f.pionInclusiveRetainedFlow.coupling contact) (f.subtractionScaleValueAt scale) =
          f.pionInclusiveRetainedFlow.beta contact (f.subtractionScaleValueAt scale) := Iff.rfl

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit) :
    f.PionInclusiveRetainedFlowRepresentsAt ↔
      ∀ kind scale, 0 < f.subtractionScaleValueAt scale ->
          f.couplingValueAsReal (f.pionInclusiveCouplingValueAt (f.pionInclusiveContact kind) scale) =
            f.pionInclusiveRetainedFlow.coupling kind (f.subtractionScaleValueAt scale) := Iff.rfl

example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit) :
    f.SampledPionParameterVariation ↔
      ∃ contact : PionInclusiveContact, ∃ left right : Scale,
        0 < f.subtractionScaleValueAt left ∧ 0 < f.subtractionScaleValueAt right ∧
        f.pionInclusiveRetainedFlow.coupling contact (f.subtractionScaleValueAt left) ≠
          f.pionInclusiveRetainedFlow.coupling contact (f.subtractionScaleValueAt right) := Iff.rfl

example {Channel Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Unit Momentum Coupling Term Order Regime Fit) :
    ¬f.SampledPionParameterVariation := by
  rintro ⟨contact, left, right, _, _, different⟩
  cases left
  cases right
  exact different rfl
