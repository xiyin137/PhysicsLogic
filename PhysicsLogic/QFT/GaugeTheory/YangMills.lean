import PhysicsLogic.ClassicalFieldTheory.GaugeTheory
import PhysicsLogic.QFT.GaugeTheory.GlobalForms

/-!
# Yang-Mills QFT Data

Yang-Mills theories are represented with typed field configurations and
action functionals. Counterterms, gauge fixing, and regulators are additional
framework data; they are not hidden inside a prose label.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.PaperLogic
open PhysicsLogic.ClassicalFieldTheory.GaugeTheory

universe u v w x y z

structure YangMillsTheoryData where
  id : String
  gaugeGroup : GaugeGroupData.{u, v, w, x}
  FieldConfiguration : Type y
  Curvature : Type u
  ActionDensity : Type v
  ActionValue : Type z
  curvatureOf : FieldConfiguration -> Curvature
  curvatureQuadraticDensity : Curvature -> ActionDensity
  integrateActionDensity : ActionDensity -> ActionValue
  actionFunctional : FieldConfiguration -> ActionValue
  yangMillsActionFormula :
    ∀ cfg : FieldConfiguration,
      actionFunctional cfg =
        integrateActionDensity (curvatureQuadraticDensity (curvatureOf cfg))
  gaugeEquivalence : FieldConfiguration -> FieldConfiguration -> Prop
  actionGaugeInvariant :
    ∀ cfg cfg' : FieldConfiguration,
      gaugeEquivalence cfg cfg' -> actionFunctional cfg = actionFunctional cfg'
  actionGaugeInvariantSupport : SupportId
  spacetimeDimension : Nat
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

def YangMillsTheoryData.GaugeInvariantAction
    (theory : YangMillsTheoryData.{u, v, w, x, y, z}) : Prop :=
  ∀ cfg cfg' : theory.FieldConfiguration,
    theory.gaugeEquivalence cfg cfg' -> theory.actionFunctional cfg = theory.actionFunctional cfg'

def YangMillsTheoryData.ActionHasCurvatureSquaredForm
    (theory : YangMillsTheoryData.{u, v, w, x, y, z}) : Prop :=
  ∀ cfg : theory.FieldConfiguration,
    theory.actionFunctional cfg =
      theory.integrateActionDensity
        (theory.curvatureQuadraticDensity (theory.curvatureOf cfg))

structure PureYangMillsData where
  theory : YangMillsTheoryData.{u, v, w, x, y, z}
  MatterField : Type u
  matterFields : List MatterField
  matterContentAbsent : matterFields = []
  pureGaugeSupport : SupportId
  notes : String := ""

structure GaugeObservableData
    (theory : YangMillsTheoryData.{u, v, w, x, y, z}) where
  Observable : Type u
  valueType : Type v
  evaluate : Observable -> theory.FieldConfiguration -> valueType
  gaugeInvariant : Observable -> Prop
  gaugeInvariant_sound :
    ∀ observable cfg cfg',
      gaugeInvariant observable ->
      theory.gaugeEquivalence cfg cfg' ->
        evaluate observable cfg = evaluate observable cfg'
  support : SupportId
  notes : String := ""

structure GaugeTheoryRegulator
    (theory : YangMillsTheoryData.{u, v, w, x, y, z}) where
  id : String
  Regulator : Type u
  regulator : Regulator
  regulatedFieldConfiguration : Type v
  regulatorProjection : regulatedFieldConfiguration -> theory.FieldConfiguration
  regulatedGaugeEquivalence : regulatedFieldConfiguration -> regulatedFieldConfiguration -> Prop
  preservesGaugeSymmetry :
    ∀ cfg cfg' : regulatedFieldConfiguration,
      regulatedGaugeEquivalence cfg cfg' ->
        theory.gaugeEquivalence (regulatorProjection cfg) (regulatorProjection cfg')
  gaugeSymmetrySupport : SupportId
  relationToBareTheory : SupportId
  caveats : List String
  notes : String := ""

end PhysicsLogic.QFT.GaugeTheory
