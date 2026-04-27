import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tori

Typed torus carriers used by compactification and finite-volume regulator
interfaces.  A torus is not represented by a paper-specific label: it is the
Mathlib unit additive circle in each coordinate, with inherited topology,
compactness, additive group structure, and continuous addition.
-/

set_option autoImplicit false

namespace PhysicsLogic.SpaceTime

/-- The unit `n`-torus as a product of unit additive circles. -/
abbrev Torus (n : ℕ) : Type :=
  Fin n -> UnitAddCircle

/-- The spatial three-torus used in finite-volume QFT regulators. -/
abbrev T3 : Type :=
  Torus 3

example : TopologicalSpace T3 := inferInstance
example : AddCommGroup T3 := inferInstance
example : CompactSpace T3 := inferInstance
example : ContinuousAdd T3 := inferInstance
example : IsTopologicalAddGroup T3 := inferInstance

end PhysicsLogic.SpaceTime
