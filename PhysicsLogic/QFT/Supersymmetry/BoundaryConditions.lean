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
  preservedSupercharge : SuperchargeLabel -> Prop :=
    fun q => boundaryActionOnSupercharge condition q = q
  preservedSupercharges : List SuperchargeLabel
  preservesSomeSupercharge : preservedSupercharges ≠ []
  preservedSupercharges_sound :
    ∀ q, q ∈ preservedSupercharges -> preservedSupercharge q
  preservedSupercharges_complete :
    ∀ q, preservedSupercharge q -> q ∈ preservedSupercharges
  preservationSupport : SupportId
  caveats : List String := []
  notes : String := ""

end PhysicsLogic.QFT.Supersymmetry
