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

/-- A finite paper-facing enumeration of the supercharges fixed by a selected
supersymmetric boundary condition.  The list is useful only together with the
displayed fixed-point and completeness laws tying it back to the boundary
action. -/
structure PreservedSuperchargeEnumeration
    (boundaryCondition : SUSYBoundaryConditionData.{u, v, w, x, y}) where
  labels : List boundaryCondition.SuperchargeLabel
  listed_fixed :
    ∀ q : boundaryCondition.SuperchargeLabel,
      q ∈ labels ->
        boundaryCondition.boundaryActionOnSupercharge
          boundaryCondition.condition q = q
  complete :
    ∀ q : boundaryCondition.SuperchargeLabel,
      boundaryCondition.boundaryActionOnSupercharge
        boundaryCondition.condition q = q ->
        q ∈ labels

end PhysicsLogic.QFT.Supersymmetry
