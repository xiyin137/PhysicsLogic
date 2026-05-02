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

/-- Data witnessing that a base object is represented by one of the supported
spin-structure witnesses. -/
structure SupportsBaseWitness (support : SpinStructureSupport M) (base : M) where
  /-- A supported spin structure whose base object is `base`. -/
  spin : support.SpinStructure
  /-- The selected spin structure lies over the requested base object. -/
  base_eq : support.baseOf spin = base

/-- Derived predicate view: a base is supported when it has a typed
spin-structure witness. -/
abbrev supportsBase (support : SpinStructureSupport M) (base : M) :=
  Nonempty (SupportsBaseWitness support base)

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
