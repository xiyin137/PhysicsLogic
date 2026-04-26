import PhysicsLogic.QFT.GaugeTheory.YangMills

/-!
# Instanton Sectors

Instanton data records topological sectors and semiclassical supports without
proving the relevant differential geometry inside PhysicsLogic.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v w x y z a

structure InstantonSectorData
    (theory : YangMillsTheoryData.{u, v, w, x, y, z}) where
  Sector : Type a
  instantonNumber : Sector -> Int
  representativeConfiguration : Sector -> theory.FieldConfiguration
  finiteActionConfiguration : theory.FieldConfiguration -> Prop
  selfDualConfiguration : theory.FieldConfiguration -> Prop
  finiteAction : Sector -> Prop
  finiteAction_iff_representative :
    ∀ sector,
      finiteAction sector ↔
        finiteActionConfiguration (representativeConfiguration sector)
  selfDualityEquation : Sector -> Prop
  selfDuality_iff_representative :
    ∀ sector,
      selfDualityEquation sector ↔
        selfDualConfiguration (representativeConfiguration sector)
  classificationSupport : SupportId
  semiclassicalSupport : SupportId
  notes : String := ""

def InstantonSectorData.HasSectorWithNumber
    {theory : YangMillsTheoryData.{u, v, w, x, y, z}}
    (data : InstantonSectorData theory) (k : Int) : Prop :=
  ∃ sector, data.instantonNumber sector = k

structure InstantonMeasureSupport
    {theory : YangMillsTheoryData.{u, v, w, x, y, z}}
    (sectors : InstantonSectorData theory) where
  collectiveCoordinates : SupportId
  determinantSupport : SupportId
  zeroModeSupport : SupportId
  notes : String := ""
deriving Repr

end PhysicsLogic.QFT.GaugeTheory
