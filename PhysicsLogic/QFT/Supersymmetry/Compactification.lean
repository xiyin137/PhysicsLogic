import PhysicsLogic.QFT.Supersymmetry.BoundaryConditions

/-!
# Supersymmetric Compactification Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w

structure SupersymmetricCompactification where
  id : String
  SourceTheory : Type u
  CompactManifold : Type v
  Regulator : Type w
  sourceTheory : SourceTheory
  compactManifold : CompactManifold
  sourceTheoryLabel : String
  compactManifoldLabel : String
  boundaryCondition : SUSYBoundaryConditionData.{v}
  boundaryManifoldToCompactManifold :
    boundaryCondition.SpacetimeOrManifold -> CompactManifold
  boundaryConditionTargetsCompactManifold :
    boundaryManifoldToCompactManifold boundaryCondition.spacetimeOrManifold =
      compactManifold
  boundaryConditionPreservesSupersymmetry :
    boundaryCondition.preservedSupercharges ≠ []
  finiteVolumeRegulator : Regulator
  regulatorSupport : SupportId
  notes : String := ""

end PhysicsLogic.QFT.Supersymmetry
