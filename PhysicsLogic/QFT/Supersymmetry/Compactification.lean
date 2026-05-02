import PhysicsLogic.QFT.Supersymmetry.BoundaryConditions

/-!
# Supersymmetric Compactification Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w x y z η

structure SupersymmetricCompactification where
  id : String
  SourceTheory : Type u
  CompactManifold : Type v
  Regulator : Type w
  sourceTheory : SourceTheory
  compactManifold : CompactManifold
  sourceTheoryLabel : String
  compactManifoldLabel : String
  boundaryCondition : SUSYBoundaryConditionData.{v, x, y, z, η}
  boundaryManifoldToCompactManifold :
    boundaryCondition.SpacetimeOrManifold -> CompactManifold
  boundaryConditionTargetsCompactManifold :
    boundaryManifoldToCompactManifold boundaryCondition.spacetimeOrManifold =
      compactManifold
  boundaryConditionPreservesSupersymmetry :
    Nonempty boundaryCondition.preservedSuperchargeWitness
  finiteVolumeRegulator : Regulator
  regulatorSupport : SupportId
  notes : String := ""

end PhysicsLogic.QFT.Supersymmetry
