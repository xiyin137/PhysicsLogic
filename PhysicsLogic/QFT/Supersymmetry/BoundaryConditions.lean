import PhysicsLogic.QFT.Supersymmetry.Basic

/-!
# Supersymmetry-Preserving Boundary Conditions
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w x y

structure SUSYBoundaryConditionData where
  id : String
  SpacetimeOrManifold : Type u
  BoundaryCondition : Type v
  SuperchargeLabel : Type w
  SpinStructure : Type x
  GaugeTwist : Type y
  spacetimeOrManifold : SpacetimeOrManifold
  spacetimeOrManifoldLabel : String
  condition : BoundaryCondition
  spinStructure : SpinStructure
  gaugeTwist : GaugeTwist
  /-- Boundary action on candidate supercharges. A supercharge is preserved
      only when this action fixes it. -/
  boundaryActionOnSupercharge : BoundaryCondition -> SuperchargeLabel -> SuperchargeLabel
  /-- Typed witnesses for the supercharges fixed by the selected boundary
      condition. -/
  preservedSuperchargeWitness : Type w
  preservedSuperchargeLabel : preservedSuperchargeWitness -> SuperchargeLabel
  preservedSupercharge_fixed :
    ∀ q : preservedSuperchargeWitness,
      boundaryActionOnSupercharge condition (preservedSuperchargeLabel q) =
        preservedSuperchargeLabel q
  preservesSomeSupercharge : Nonempty preservedSuperchargeWitness
  preservedSupercharges_complete :
    ∀ q,
      boundaryActionOnSupercharge condition q = q ->
        ∃ witness, preservedSuperchargeLabel witness = q
  preservationSupport : SupportId
  caveats : List String := []
  notes : String := ""

end PhysicsLogic.QFT.Supersymmetry
