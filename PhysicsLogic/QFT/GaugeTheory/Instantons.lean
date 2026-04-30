import PhysicsLogic.QFT.GaugeTheory.YangMills

/-!
# Instanton Sectors

Instanton data records topological sectors and semiclassical supports without
proving the relevant differential geometry inside PhysicsLogic.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v w x

/-- A Yang-Mills field configuration used as an instanton representative.

Finite action is represented by a named action value for the configuration,
while self-duality is tied to the curvature through a selected Hodge star.
The analytic argument that this representative belongs to a semiclassical
instanton sector is carried by the surrounding support fields. -/
structure InstantonRepresentativeData
    (theory : YangMillsTheoryData.{u, v, w, x}) where
  configuration : theory.FieldConfiguration
  hodgeStarCurvature : theory.Curvature -> theory.Curvature
  finiteActionValue : theory.ActionValue
  action_eq_finiteActionValue :
    theory.actionFunctional configuration = finiteActionValue
  selfDualCurvature :
    hodgeStarCurvature (theory.curvatureOf configuration) =
      theory.curvatureOf configuration

structure InstantonSectorData
    (theory : YangMillsTheoryData.{u, v, w, x}) where
  Sector : Type x
  instantonNumber : Sector -> Int
  representative : Sector -> InstantonRepresentativeData theory
  classificationSupport : SupportId
  semiclassicalSupport : SupportId
  notes : String := ""

structure InstantonMeasureSupport
    {theory : YangMillsTheoryData.{u, v, w, x}}
    (sectors : InstantonSectorData theory) where
  collectiveCoordinates : SupportId
  determinantSupport : SupportId
  zeroModeSupport : SupportId
  notes : String := ""
deriving Repr

end PhysicsLogic.QFT.GaugeTheory
