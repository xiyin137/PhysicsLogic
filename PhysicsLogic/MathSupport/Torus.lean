import PhysicsLogic.PaperLogic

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
  SpinStructure : Type u
  baseOf : SpinStructure -> M
  classificationSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

namespace SpinStructureSupport

variable {M : Type u}

/-- Derived view: a base object is represented by one of the supported spin
structure witnesses. -/
def supportsBase (support : SpinStructureSupport M) (base : M) : Prop :=
  ∃ spin : support.SpinStructure, support.baseOf spin = base

end SpinStructureSupport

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
