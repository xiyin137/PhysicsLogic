import PhysicsLogic.MathSupport.Basic

/-!
# Torus Support

Metadata for facts about tori, spin structures, flat bundles, and cohomological
labels that physics papers often use without reproving.
-/

set_option autoImplicit false

namespace PhysicsLogic.MathSupport

open PhysicsLogic.PaperLogic

universe u

structure TorusData where
  dimension : Nat
  name : String
  coordinateConvention : Option String := none
  notes : String := ""
deriving Repr

def threeTorus : TorusData :=
  { dimension := 3
    name := "T^3" }

structure SpinStructureSupport (M : Type u) where
  id : SupportId
  spinStructure : M -> Prop
  classificationSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

structure CohomologyLabelData (M Label : Type u) where
  labelOf : M -> Label
  classificationSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

structure FlatBundleClassificationSupport (Base BundleLabel : Type u) where
  baseName : String
  labelOfFlatBundle : Base -> BundleLabel
  flatnessSupport : SupportId
  quotientSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

structure TorusCompactificationSupport where
  torus : TorusData
  compactificationSupport : SupportId
  finiteVolumeSupport : SupportId
  boundaryConditionSupport : SupportId
  notes : String := ""
deriving Repr

end PhysicsLogic.MathSupport
