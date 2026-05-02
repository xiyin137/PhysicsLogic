import PhysicsLogic.QFT.Supersymmetry.Basic

/-!
# Supersymmetry-Preserving Boundary Conditions
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w x y

/-- A periodic spin structure on a selected family of spatial cycles, displayed
as zero spin holonomy on every cycle. -/
structure PeriodicSpinStructureData
    (Cycle : Type u) (SpinHolonomy : Type v) [Zero SpinHolonomy] where
  spinHolonomy : Cycle -> SpinHolonomy
  spinHolonomy_periodic : ∀ cycle, spinHolonomy cycle = 0

/-- A trivial gauge twist on a selected family of spatial cycles, displayed as
zero gauge holonomy on every cycle. -/
structure TrivialGaugeTwistData
    (Cycle : Type u) (GaugeHolonomy : Type v) [Zero GaugeHolonomy] where
  gaugeHolonomy : Cycle -> GaugeHolonomy
  gaugeHolonomy_trivial : ∀ cycle, gaugeHolonomy cycle = 0

/-- Periodic spatial SUSY boundary data: periodic spin structure, trivial gauge
twist, and the induced boundary action fixing every selected supercharge. -/
structure PeriodicSpatialSUSYBoundaryActionData
    (Cycle : Type u) (SpinHolonomy : Type v) (GaugeHolonomy : Type w)
    (SuperchargeLabel : Type x)
    [Zero SpinHolonomy] [Zero GaugeHolonomy] where
  spinStructure : PeriodicSpinStructureData Cycle SpinHolonomy
  gaugeTwist : TrivialGaugeTwistData Cycle GaugeHolonomy
  actionOnSupercharge : SuperchargeLabel -> SuperchargeLabel
  actionOnSupercharge_fixed :
    ∀ supercharge, actionOnSupercharge supercharge = supercharge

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
  selectedPreservedSupercharge : preservedSuperchargeWitness
  preservedSupercharges_complete :
    ∀ q,
      boundaryActionOnSupercharge condition q = q ->
        ∃ witness, preservedSuperchargeLabel witness = q
  preservationSupport : SupportId
  caveats : List String := []
  notes : String := ""

namespace SUSYBoundaryConditionData

theorem preservesSomeSupercharge
    (boundaryCondition : SUSYBoundaryConditionData.{u, v, w, x, y}) :
    Nonempty boundaryCondition.preservedSuperchargeWitness :=
  ⟨boundaryCondition.selectedPreservedSupercharge⟩

theorem selectedPreservedSupercharge_fixed
    (boundaryCondition : SUSYBoundaryConditionData.{u, v, w, x, y}) :
    boundaryCondition.boundaryActionOnSupercharge
      boundaryCondition.condition
      (boundaryCondition.preservedSuperchargeLabel
        boundaryCondition.selectedPreservedSupercharge) =
      boundaryCondition.preservedSuperchargeLabel
        boundaryCondition.selectedPreservedSupercharge :=
  boundaryCondition.preservedSupercharge_fixed
    boundaryCondition.selectedPreservedSupercharge

end SUSYBoundaryConditionData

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
