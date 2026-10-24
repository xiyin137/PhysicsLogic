import PhysicsLogic.Papers.KaplanSavageWise1998

set_option autoImplicit false
open PhysicsLogic.Papers.KaplanSavageWise1998

universe uC uS uP uK uT uO uR uF
variable {Channel : Type uC} {Scale : Type uS} {Momentum : Type uP}
  {Coupling : Type uK} {Term : Type uT} {Order : Type uO}
  {Regime : Type uR} {Fit : Type uF}

example : forall (framework : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum),
    framework.bubbleChainRequired channel scale momentum ↔
      (framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
        framework.pionlessBubbleLoopOrderAt scale momentum = 1) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.bubble_chain_required_iff_source_orders

example : forall (f : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (c : Channel) (s : Scale) (p : Momentum),
    f.couplingScalingEstablished c s p → f.loopHasOrderMomentum s p →
    f.bubbleChainRequired c s p ∧
      (∀ v : List Nat, v ≠ [] →
        (ContactPowerCounting.momentumOrder (f.pionlessContactOrderAt c s p)
          (f.pionlessBubbleLoopOrderAt s p) v ≤ 0 ↔
          v = List.replicate v.length 0 ∨
            ∃ left right : Nat, v = List.replicate left 0 ++ [1] ++ List.replicate right 0)) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.enhanced_scaling_selects_the_resummed_sector

-- The source's enhanced assignment can no longer coexist with natural C0
-- counting in the resummation route at the same channel, scale and momentum.
example (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (c : Channel) (s : Scale) (p : Momentum)
    (scaling : f.couplingScalingEstablished c s p) :
    f.pionlessLeadingContactOrderAt c s p ≠ 0 := by
  have h := scaling 0
  change f.pionlessContactOrderAt c s p 0 ≠ 0
  norm_num at h ⊢
  omega

example : forall (framework : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (scale : Scale) (momentum : Momentum),
    (framework.pionlessLeadingContactOrderAt channel scale momentum = -1 ∧
      framework.pionlessBubbleLoopOrderAt scale momentum = 1) ->
    (framework.toLargeScatteringLengthResummationContext channel scale momentum).ResummationRequirementCalculationAt
      (NuclearScatteringFramework.selectedPionlessPDSSystem channel scale) momentum
      (framework.regimeOf channel scale momentum)
      (framework.pionlessPDSFormulaReadout.pdsAmplitudeValueAt channel scale momentum) :=
  PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.bubble_chain_realizes_shared_resummation_requirement

-- The technical model selects the actual amplitude and its computed target.
example (f : NuclearScatteringFramework
    Channel Scale Momentum Coupling Term Order Regime Fit)
    (c : Channel) (s : Scale) (p : Momentum) :
    (f.toLargeScatteringLengthResummationContext c s p).selectedResummedDescription =
        f.pionlessPDSFormulaReadout.pdsAmplitudeValueAt c s p ∧
      (f.toLargeScatteringLengthResummationContext c s p).selectedLowEnergyTarget =
        -f.pionlessPDSFormulaReadout.contactPolynomialValueAt c s p /
          f.pionlessPDSFormulaReadout.bubbleDenominatorValueAt c s p := ⟨rfl, rfl⟩

#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.bubble_chain_required_iff_source_orders
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.enhanced_scaling_selects_the_resummed_sector
#print axioms PhysicsLogic.Papers.KaplanSavageWise1998.NuclearScatteringFramework.bubble_chain_realizes_shared_resummation_requirement
