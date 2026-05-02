import PhysicsLogic.ClassicalFieldTheory.Electromagnetic
import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Bundles
import PhysicsLogic.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace PhysicsLogic.ClassicalFieldTheory

open PhysicsLogic.PaperLogic
open PhysicsLogic.ClassicalFieldTheory.GaugeTheory
open PhysicsLogic.SpaceTime

universe u v w x

/-- Gauge transformations acting on a field configuration space.

The orbit relation is derived from these transformations, so gauge equivalence
is not supplied as an independent predicate. -/
structure GaugeActionData (Field : Type u) where
  GaugeTransformation : Type u
  identity : GaugeTransformation
  compose : GaugeTransformation → GaugeTransformation → GaugeTransformation
  inverse : GaugeTransformation → GaugeTransformation
  transform : GaugeTransformation → Field → Field
  identity_transform : ∀ field : Field, transform identity field = field
  compose_transform :
    ∀ (transformation₂ transformation₁ : GaugeTransformation) (field : Field),
      transform (compose transformation₂ transformation₁) field =
        transform transformation₂ (transform transformation₁ field)
  inverse_transform :
    ∀ (transformation : GaugeTransformation) (field : Field),
      transform (inverse transformation) (transform transformation field) = field
  /-- Gauge-orbit equivalence relation on fields. -/
  orbitSetoid : Setoid Field
  /-- The orbit relation is exactly existence of a gauge transformation. -/
  orbit_eq_transform :
    ∀ field field' : Field,
      orbitSetoid.r field field' ↔
        ∃ transformation : GaugeTransformation, transform transformation field = field'

/-- Local Yang-Mills equation data as a residual equation.

The equation is not an arbitrary predicate: a field solves the equations when
the selected residual vanishes at every spacetime point. -/
structure YangMillsEquationData (Field : Type u) where
  Residual : Type v
  zeroResidual : Residual
  residual : Field → SpaceTimePoint → Residual

/-- Structure for Yang-Mills gauge theory -/
structure YangMillsTheory where
  /-- Gauge group, including global form and center metadata when known. -/
  gaugeGroup : GaugeGroupData.{u, v, w, x}
  /-- Connection/gauge-field configurations. -/
  YMField : Type u
  /-- Curvature/field-strength object. -/
  Curvature : Type u
  /-- Yang-Mills action value. -/
  ActionValue : Type v
  /-- Local action-density expression before spacetime integration. -/
  ActionDensity : Type v
  /-- Local equation residual, e.g. `D_μ F^{μν}` or its source-coupled version. -/
  equationData : YangMillsEquationData.{u, v} YMField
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
  gaugeAction : GaugeActionData YMField
  /-- Action is invariant under every gauge transformation. -/
  actionGaugeInvariant :
    ∀ (transformation : gaugeAction.GaugeTransformation) (field : YMField),
      actionFunctional (gaugeAction.transform transformation field) = actionFunctional field
  /-- Support for the gauge invariance of the classical action. -/
  actionGaugeInvariantSupport : SupportId
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

/-- Structure for topological aspects of Yang-Mills theory -/
structure YMTopology (ymt : YangMillsTheory) where
  /-- Hodge star on curvature data. -/
  hodgeStarCurvature : ymt.Curvature → ymt.Curvature
  /-- Topological charge (Pontryagin index): Q = ∫ Tr(F ∧ F) -/
  topologicalCharge : ymt.YMField → ℤ
  /-- Explicit instanton representatives rather than a raw sector predicate. -/
  InstantonRepresentative : Type u
  /-- The gauge field carried by an instanton representative. -/
  instantonField : InstantonRepresentative → ymt.YMField
  /-- Instanton representatives have self-dual curvature. -/
  instanton_self_dual :
    ∀ instanton : InstantonRepresentative,
      hodgeStarCurvature (ymt.ymFieldStrength (instantonField instanton)) =
        ymt.ymFieldStrength (instantonField instanton)
  /-- Instanton representatives carry nonzero Pontryagin charge. -/
  instanton_charge_nonzero :
    ∀ instanton : InstantonRepresentative,
      topologicalCharge (instantonField instanton) ≠ 0
  /-- θ-vacuum charge-sector weight. -/
  thetaVacuumWeight : ThetaAngle → ℤ → ComplexDimensionless
  /-- The θ angle is `2π` periodic in each charge sector. -/
  thetaVacuumWeight_periodic :
    ∀ (theta : ThetaAngle) (charge : ℤ),
      thetaVacuumWeight (theta + 2 * Real.pi) charge =
        thetaVacuumWeight theta charge
  chargeSupport : SupportId
  thetaVacuumSupport : SupportId
  notes : String := ""

end PhysicsLogic.ClassicalFieldTheory
