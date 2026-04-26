import PhysicsLogic.ClassicalFieldTheory.Electromagnetic
import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Bundles
import PhysicsLogic.Units

namespace PhysicsLogic.ClassicalFieldTheory

open PhysicsLogic.PaperLogic
open PhysicsLogic.ClassicalFieldTheory.GaugeTheory

universe u v w x y z a b

/-- Structure for Yang-Mills gauge theory -/
structure YangMillsTheory where
  /-- Gauge group, including global form and center metadata when known. -/
  gaugeGroup : GaugeGroupData.{u, v, w, x}
  /-- Connection/gauge-field configurations. -/
  YMField : Type y
  /-- Curvature/field-strength object. -/
  Curvature : Type z
  /-- Gauge transformations are their own type, not spacetime-indexed gauge fields. -/
  GaugeTransformation : Type a
  /-- Yang-Mills action value. -/
  ActionValue : Type b
  /-- Local action-density expression before spacetime integration. -/
  ActionDensity : Type u
  /-- Field strength/curvature of a connection. -/
  ymFieldStrength : YMField → Curvature
  /-- Curvature-squared density, schematically `Tr(F ∧ *F)`. -/
  curvatureQuadraticDensity : Curvature -> ActionDensity
  /-- Integration/evaluation map from density data to the action value. -/
  integrateActionDensity : ActionDensity -> ActionValue
  /-- Bare classical action functional. -/
  actionFunctional : YMField → ActionValue
  /-- The action is the integrated curvature-squared density. -/
  actionFormula :
    ∀ field : YMField,
      actionFunctional field =
        integrateActionDensity (curvatureQuadraticDensity (ymFieldStrength field))
  /-- Gauge action on connections. -/
  gaugeTransform : GaugeTransformation → YMField → YMField
  /-- Gauge equivalence relation on fields. -/
  gaugeEquivalent : YMField → YMField → Prop
  gaugeEquivalent_refl : ∀ field, gaugeEquivalent field field
  gaugeEquivalent_symm :
    ∀ field field', gaugeEquivalent field field' -> gaugeEquivalent field' field
  gaugeEquivalent_trans :
    ∀ field₁ field₂ field₃,
      gaugeEquivalent field₁ field₂ ->
      gaugeEquivalent field₂ field₃ ->
        gaugeEquivalent field₁ field₃
  gaugeEquivalent_of_transform :
    ∀ transformation field,
      gaugeEquivalent field (gaugeTransform transformation field)
  /-- Action is constant on gauge-equivalence classes. -/
  actionGaugeInvariant :
    ∀ field field' : YMField,
      gaugeEquivalent field field' -> actionFunctional field = actionFunctional field'
  /-- Support for the gauge invariance of the classical action. -/
  actionGaugeInvariantSupport : SupportId
  /-- Yang-Mills equations, including source-free/source-coupled variants as needed. -/
  yangMillsEquations : YMField → SpaceTimePoint → Prop
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

/-- Structure for topological aspects of Yang-Mills theory -/
structure YMTopology (ymt : YangMillsTheory) where
  /-- Instanton/self-dual sector predicate. -/
  instantonSector : ymt.YMField → Prop
  /-- Topological charge (Pontryagin index): Q = ∫ Tr(F ∧ F) -/
  topologicalCharge : ymt.YMField → ℤ
  /-- θ-vacuum sector predicate. -/
  thetaVacuumSector : ThetaAngle → ymt.YMField → Prop
  chargeSupport : SupportId
  notes : String := ""

end PhysicsLogic.ClassicalFieldTheory
