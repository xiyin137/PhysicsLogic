import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998

universe uC uS uP uK uT uO uR uF
variable {Channel : Type uC} {Scale : Type uS} {Momentum : Type uP}
  {Coupling : Type uK} {Term : Type uT} {Order : Type uO}
  {Regime : Type uR} {Fit : Type uF}

example (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (c : Channel) (s : Scale) (p : Momentum) :
    f.pionlessLeadingContactOrderAt c s p = f.pionlessContactOrderAt c s p 0 := rfl

example (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (s : Scale) (p : Momentum) :
    f.loopHasOrderMomentum s p ↔ f.pionlessBubbleLoopOrderAt s p = 1 := Iff.rfl

example (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (c : Channel) (s : Scale) (p : Momentum) :
    f.couplingScalingEstablished c s p ↔
      (∀ n, f.pionlessContactOrderAt c s p n = -((n : Int) + 1)) := Iff.rfl

example (framework : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum) :
    framework.bubbleChainRequired channel scale momentum ↔
      (forall cutoff : Nat, exists loops : Nat, cutoff < loops ∧
        ContactPowerCounting.momentumOrder
          (fun _ => framework.pionlessLeadingContactOrderAt channel scale momentum)
          (framework.pionlessBubbleLoopOrderAt scale momentum)
          (List.replicate (loops + 1) 0) = -1) := Iff.rfl
