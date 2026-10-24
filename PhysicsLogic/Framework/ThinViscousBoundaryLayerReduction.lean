import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thin Viscous Boundary-Layer Reduction

Prandtl 1904 and Blasius 1908 separately realize this narrow technical
contract, with Blasius explicitly importing Prandtl's small-friction program.
A small-friction flow obeys wall adherence in a thin transition
layer. Tangential wall matching, thickness and normal-velocity scaling,
negligible transverse pressure variation, and pressure inherited from the
outer flow form the physical setup. A separate implication-valued calculation
must then yield reduced tangential momentum and continuity equations and show
that they govern the selected layer flow together.

The established endpoint is output-led: it stores the selected physical setup
and all three reduced-equation outputs directly, not the implication-valued
calculation route. Theory/model/world grounding requires the complete selected
setup but none of those reduction outputs.

The shared route deliberately excludes curvature treatment, streamwise
marching, wall singularities, flat-plate similarity, numerical drag,
separation, unsteady starts, and singular-limit interpretation. Those claims
differ between the source papers and remain paper-local. A separate
source-valued countermodel audit retains their distinct printed consequences
without adding them to the shared route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence

universe u uDerivation

/-- The selected full-flow side of one boundary-layer reduction. -/
structure FullViscousFlowDescription
    (Fluid Flow Boundary Equation Friction Regime : Type u) where
  fluid : Fluid
  flow : Flow
  boundary : Boundary
  momentumEquation : Equation
  incompressibilityEquation : Equation
  friction : Friction
  regime : Regime

/-- The selected reduced layer, equations, and boundary data. -/
structure ReducedBoundaryLayerDescription
    (Flow Layer Equation PressureProfile VelocityProfile Thickness Regime :
      Type u) where
  flow : Flow
  layer : Layer
  momentumEquation : Equation
  continuityEquation : Equation
  outerPressure : PressureProfile
  wallVelocity : VelocityProfile
  scaledNormalVelocity : VelocityProfile
  thickness : Thickness
  regime : Regime

/-- The coupled reduced equations acting on the selected layer flow. -/
structure CoupledBoundaryLayerBehavior
    (Flow Equation : Type u) where
  momentumEquation : Equation
  continuityEquation : Equation
  flow : Flow

/--
Proof-free ordinary structure for one boundary-layer reduction. It retains
the selected full and reduced descriptions, but no equation-reduction,
coupling, or paper-local derivation output.
-/
structure ThinBoundaryLayerReductionConstraint
    (Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
      Friction Thickness Regime : Type u) where
  fullDescription :
    FullViscousFlowDescription
      Fluid Flow Boundary Equation Friction Regime
  reducedDescription :
    ReducedBoundaryLayerDescription
      Flow Layer Equation PressureProfile VelocityProfile Thickness Regime

/--
Source-sensitive refinement of the ordinary boundary-layer constraint. It
retains one typed paper-local derivation and its realization relation without
making provenance part of ordinary physical explanation.
-/
structure ThinBoundaryLayerReductionSourceConstraint
    (Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
      Friction Thickness Regime : Type u)
    (Derivation : Type uDerivation) where
  boundaryLayerConstraint :
    ThinBoundaryLayerReductionConstraint
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected reduced equations and their coupled action on the layer flow,
separated from the source derivation that explains them.
-/
structure CoupledBoundaryLayerReductionPhenomenon
    (Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
      Friction Thickness Regime : Type u) where
  fullDescription :
    FullViscousFlowDescription
      Fluid Flow Boundary Equation Friction Regime
  reducedDescription :
    ReducedBoundaryLayerDescription
      Flow Layer Equation PressureProfile VelocityProfile Thickness Regime
  behavior : CoupledBoundaryLayerBehavior Flow Equation

/-- Proof-free selected objects and context-owned relation families. -/
structure ThinViscousBoundaryLayerReductionModel
    (Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
      Friction Thickness Regime : Type u) where
  fluid : Fluid
  fullFlow : Flow
  layerFlow : Flow
  boundary : Boundary
  layer : Layer
  fullMomentumEquation : Equation
  incompressibilityEquation : Equation
  reducedMomentumEquation : Equation
  reducedContinuityEquation : Equation
  outerPressure : PressureProfile
  wallVelocity : VelocityProfile
  scaledNormalVelocity : VelocityProfile
  friction : Friction
  thickness : Thickness
  regime : Regime
  fullMomentumEquationGovernsFlowAt : Equation -> Flow -> Regime -> Prop
  fluidAdheresToBoundaryAt : Fluid -> Boundary -> Regime -> Prop
  tangentialVelocityMatchesWallAt :
    VelocityProfile -> Boundary -> Regime -> Prop
  transitionLayerThinAt :
    Layer -> Boundary -> Thickness -> Regime -> Prop
  thicknessScalesWithFrictionAt : Thickness -> Friction -> Regime -> Prop
  normalVelocityLowerOrderAt : VelocityProfile -> Friction -> Regime -> Prop
  transversePressureDifferenceNegligibleAt : Layer -> Regime -> Prop
  outerPressureImposedOnLayerAt :
    PressureProfile -> Layer -> Regime -> Prop
  reductionYieldsMomentumEquationAt :
    Equation -> Equation -> Layer -> Regime -> Prop
  reductionYieldsContinuityEquationAt :
    Equation -> Equation -> Layer -> Regime -> Prop
  reducedEquationsCoupledAt :
    Equation -> Equation -> Flow -> Regime -> Prop

/--
Value-level velocity data for the common physical boundary problem. The wall
may move, as explicitly allowed by Prandtl, while Blasius's stationary wall
is a separately checked specialization.
-/
structure BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue : Real -> Real -> Real
  normalVelocityValue : Real -> Real -> Real
  wallTangentialVelocityValue : Real -> Real
  wallNormalVelocityValue : Real -> Real
  outerTangentialVelocityValue : Real -> Real

namespace BoundaryLayerVelocityMatchingReadout

/-- No tangential slip relative to the selected, possibly moving wall. -/
def HasWallTangentialMatchingAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  ∀ coordinate,
    readout.tangentialVelocityValue coordinate 0 =
      readout.wallTangentialVelocityValue coordinate

/-- The fluid's normal velocity follows the actual wall's normal velocity. -/
def HasWallNormalMatchingAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  ∀ coordinate,
    readout.normalVelocityValue coordinate 0 =
      readout.wallNormalVelocityValue coordinate

/-- The transition layer recovers the selected outer-flow velocity. -/
def HasOuterTangentialMatchingAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  ∀ coordinate,
    Filter.Tendsto
      (fun normalCoordinate =>
        readout.tangentialVelocityValue coordinate normalCoordinate)
      Filter.atTop
      (nhds (readout.outerTangentialVelocityValue coordinate))

/-- Both physical wall components and the independent outer-flow matching. -/
def HasVelocityBoundaryConditionsAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  readout.HasWallTangentialMatchingAt ∧
    readout.HasWallNormalMatchingAt ∧
      readout.HasOuterTangentialMatchingAt

/-- Blasius's selected solid boundary is stationary in both directions. -/
def HasStationaryWallAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  ∀ coordinate,
    readout.wallTangentialVelocityValue coordinate = 0 ∧
      readout.wallNormalVelocityValue coordinate = 0

/-- Original Blasius p. 4: `u(x,0)=v(x,0)=0` and `u(x,infty)=U(x)`. -/
def HasStationaryNoSlipAndOuterMatchingAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  readout.HasStationaryWallAt ∧
    readout.HasVelocityBoundaryConditionsAt

theorem stationary_boundary_conditions_expose_no_slip_no_penetration_and_outer_matching
    (readout : BoundaryLayerVelocityMatchingReadout)
    (conditions : readout.HasStationaryNoSlipAndOuterMatchingAt) :
    (∀ coordinate,
      readout.tangentialVelocityValue coordinate 0 = 0 ∧
        readout.normalVelocityValue coordinate 0 = 0) ∧
      readout.HasOuterTangentialMatchingAt := by
  obtain ⟨stationary, tangential, normal, outer⟩ := conditions
  refine ⟨?_, outer⟩
  intro coordinate
  exact
    ⟨(tangential coordinate).trans (stationary coordinate).1,
      (normal coordinate).trans (stationary coordinate).2⟩

namespace Countermodels

noncomputable def stationaryWallWithOuterRecovery :
    BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue :=
    fun _coordinate normalCoordinate =>
      if normalCoordinate = 0 then 0 else 1
  normalVelocityValue := fun _coordinate _normalCoordinate => 0
  wallTangentialVelocityValue := fun _coordinate => 0
  wallNormalVelocityValue := fun _coordinate => 0
  outerTangentialVelocityValue := fun _coordinate => 1

theorem stationary_wall_outer_recovery_is_nonvacuous :
    stationaryWallWithOuterRecovery.HasStationaryNoSlipAndOuterMatchingAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro coordinate
    exact ⟨rfl, rfl⟩
  · intro coordinate
    simp [stationaryWallWithOuterRecovery]
  · intro coordinate
    rfl
  · intro coordinate
    have eventuallyEqual :
        Filter.EventuallyEq Filter.atTop
          (fun normalCoordinate : Real =>
            if normalCoordinate = 0 then 0 else 1)
          (fun _normalCoordinate => (1 : Real)) := by
      refine Filter.eventually_atTop.2 ⟨1, ?_⟩
      intro normalCoordinate positive
      have nonzero : normalCoordinate ≠ 0 := by linarith
      simp [nonzero]
    exact
      (Filter.tendsto_congr' eventuallyEqual).2 tendsto_const_nhds

def wallMatchedWithoutOuterRecovery : BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue := fun _coordinate _normalCoordinate => 0
  normalVelocityValue := fun _coordinate _normalCoordinate => 0
  wallTangentialVelocityValue := fun _coordinate => 0
  wallNormalVelocityValue := fun _coordinate => 0
  outerTangentialVelocityValue := fun _coordinate => 1

theorem wall_velocity_matching_does_not_supply_outer_flow_recovery :
    wallMatchedWithoutOuterRecovery.HasWallTangentialMatchingAt ∧
      wallMatchedWithoutOuterRecovery.HasWallNormalMatchingAt ∧
        ¬wallMatchedWithoutOuterRecovery.HasOuterTangentialMatchingAt := by
  refine ⟨fun _coordinate => rfl, fun _coordinate => rfl, ?_⟩
  intro outer
  have incompatible : (0 : Real) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds (outer 0)
  norm_num at incompatible

noncomputable def tangentiallyMatchedWallWithPenetration :
    BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue :=
    stationaryWallWithOuterRecovery.tangentialVelocityValue
  normalVelocityValue := fun _coordinate _normalCoordinate => 1
  wallTangentialVelocityValue := fun _coordinate => 0
  wallNormalVelocityValue := fun _coordinate => 0
  outerTangentialVelocityValue := fun _coordinate => 1

theorem tangential_wall_matching_and_outer_recovery_do_not_prevent_penetration :
    tangentiallyMatchedWallWithPenetration.HasWallTangentialMatchingAt ∧
      tangentiallyMatchedWallWithPenetration.HasOuterTangentialMatchingAt ∧
        ¬tangentiallyMatchedWallWithPenetration.HasWallNormalMatchingAt := by
  refine ⟨?_, ?_, ?_⟩
  · exact stationary_wall_outer_recovery_is_nonvacuous.2.1
  · exact stationary_wall_outer_recovery_is_nonvacuous.2.2.2
  · intro normal
    have incompatible := normal 0
    norm_num [tangentiallyMatchedWallWithPenetration] at incompatible

def outerMatchedImpermeableWallWithSlip :
    BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue := fun _coordinate _normalCoordinate => 1
  normalVelocityValue := fun _coordinate _normalCoordinate => 0
  wallTangentialVelocityValue := fun _coordinate => 0
  wallNormalVelocityValue := fun _coordinate => 0
  outerTangentialVelocityValue := fun _coordinate => 1

theorem impermeability_and_outer_recovery_do_not_prevent_tangential_slip :
    outerMatchedImpermeableWallWithSlip.HasWallNormalMatchingAt ∧
      outerMatchedImpermeableWallWithSlip.HasOuterTangentialMatchingAt ∧
        ¬outerMatchedImpermeableWallWithSlip.HasWallTangentialMatchingAt := by
  refine ⟨fun _coordinate => rfl, fun _coordinate => tendsto_const_nhds, ?_⟩
  intro tangential
  have incompatible := tangential 0
  norm_num [outerMatchedImpermeableWallWithSlip] at incompatible

def movingWallWithOuterRecovery : BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue := fun _coordinate _normalCoordinate => 1
  normalVelocityValue := fun _coordinate _normalCoordinate => 0
  wallTangentialVelocityValue := fun _coordinate => 1
  wallNormalVelocityValue := fun _coordinate => 0
  outerTangentialVelocityValue := fun _coordinate => 1

theorem moving_wall_matching_does_not_require_a_stationary_wall :
    movingWallWithOuterRecovery.HasVelocityBoundaryConditionsAt ∧
      ¬movingWallWithOuterRecovery.HasStationaryWallAt := by
  refine
    ⟨⟨fun _coordinate => rfl, fun _coordinate => rfl,
      fun _coordinate => tendsto_const_nhds⟩, ?_⟩
  intro stationary
  have incompatible := (stationary 0).1
  norm_num [movingWallWithOuterRecovery] at incompatible

end Countermodels

end BoundaryLayerVelocityMatchingReadout

/--
The common small-friction boundary contrast in Prandtl and Blasius. The
outer viscous scale is proportional to the friction coefficient, whereas a
nonzero wall-velocity jump across a thickness with `delta^2 = friction`
leaves an order-one wall contribution.
-/
structure BoundaryLayerFrictionContrastReadout where
  frictionValue : Real
  layerThicknessValue : Real
  wallVelocityJumpValue : Real
  outerSecondDerivativeValue : Real
  outerViscousEffectValue : Real
  wallViscousEffectValue : Real
  negligibilityToleranceValue : Real
  globalFlowDifferenceValue : Real

namespace BoundaryLayerFrictionContrastReadout

def HasFrictionThicknessBalanceAt
    (readout : BoundaryLayerFrictionContrastReadout) : Prop :=
  0 < readout.frictionValue /\ readout.frictionValue < 1 /\
    0 < readout.layerThicknessValue /\
      readout.layerThicknessValue < 1 /\
        readout.layerThicknessValue ^ 2 = readout.frictionValue /\
          readout.wallVelocityJumpValue ≠ 0 /\
            readout.outerViscousEffectValue =
              readout.frictionValue * readout.outerSecondDerivativeValue /\
              readout.wallViscousEffectValue *
                  readout.layerThicknessValue ^ 2 =
                readout.frictionValue * readout.wallVelocityJumpValue

def HasOuterViscousNegligibilityAt
    (readout : BoundaryLayerFrictionContrastReadout) : Prop :=
  0 ≤ readout.negligibilityToleranceValue /\
    |readout.outerViscousEffectValue| ≤ readout.negligibilityToleranceValue

def HasWallViscousSignificanceAt
    (readout : BoundaryLayerFrictionContrastReadout) : Prop :=
  readout.negligibilityToleranceValue <
    |readout.wallViscousEffectValue|

def HasSmallFrictionLayerContrastAt
    (readout : BoundaryLayerFrictionContrastReadout) : Prop :=
  readout.HasFrictionThicknessBalanceAt /\
    readout.HasOuterViscousNegligibilityAt /\
      readout.HasWallViscousSignificanceAt

def HasGloballyNegligibleFrictionAt
    (readout : BoundaryLayerFrictionContrastReadout) : Prop :=
  readout.globalFlowDifferenceValue = 0

end BoundaryLayerFrictionContrastReadout

/-- A paper-local theory containing the exact selected model. -/
structure ThinViscousBoundaryLayerReductionTheory
    (Theory Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
      Friction Thickness Regime : Type u) where
  theory : Theory
  model :
    ThinViscousBoundaryLayerReductionModel
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime

/-- A represented physical situation remains distinct from model and theory. -/
structure ThinViscousBoundaryLayerReductionWorld
    (World Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
      Friction Thickness Regime : Type u) where
  world : World
  model :
    ThinViscousBoundaryLayerReductionModel
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime

inductive ThinViscousBoundaryLayerReductionClaim where
  | selectedSemantics
  | physicalSetup
  | momentumReduction
  | continuityReduction
  | coupledEquations
  | calculationBridge
  | routeApplicable
  | establishedReduction
deriving DecidableEq, Repr

structure ThinViscousBoundaryLayerReductionInterpretation
    (Theory World Fluid Flow Boundary Layer Equation PressureProfile
      VelocityProfile Friction Thickness Regime : Type u) where
  theoryUsesModel :
    Theory ->
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime -> Prop
  modelRepresentsWorld :
    ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime ->
      ThinViscousBoundaryLayerReductionClaim -> Prop
  physicalClaim :
    World ->
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime ->
      ThinViscousBoundaryLayerReductionClaim -> Prop

/-- Paper-local relation families and one explicitly selected reduction. -/
structure ThinViscousBoundaryLayerReductionContext
    (Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
      Friction Thickness Regime : Type u) where
  selectedFluid : Fluid
  selectedFullFlow : Flow
  selectedLayerFlow : Flow
  selectedBoundary : Boundary
  selectedLayer : Layer
  selectedFullMomentumEquation : Equation
  selectedIncompressibilityEquation : Equation
  selectedReducedMomentumEquation : Equation
  selectedReducedContinuityEquation : Equation
  selectedOuterPressure : PressureProfile
  selectedWallVelocity : VelocityProfile
  selectedScaledNormalVelocity : VelocityProfile
  selectedFriction : Friction
  selectedThickness : Thickness
  selectedRegime : Regime
  fullMomentumEquationGovernsFlowAt : Equation -> Flow -> Regime -> Prop
  fluidAdheresToBoundaryAt : Fluid -> Boundary -> Regime -> Prop
  tangentialVelocityMatchesWallAt :
    VelocityProfile -> Boundary -> Regime -> Prop
  transitionLayerThinAt :
    Layer -> Boundary -> Thickness -> Regime -> Prop
  thicknessScalesWithFrictionAt : Thickness -> Friction -> Regime -> Prop
  normalVelocityLowerOrderAt : VelocityProfile -> Friction -> Regime -> Prop
  transversePressureDifferenceNegligibleAt : Layer -> Regime -> Prop
  outerPressureImposedOnLayerAt :
    PressureProfile -> Layer -> Regime -> Prop
  reductionYieldsMomentumEquationAt :
    Equation -> Equation -> Layer -> Regime -> Prop
  reductionYieldsContinuityEquationAt :
    Equation -> Equation -> Layer -> Regime -> Prop
  reducedEquationsCoupledAt :
    Equation -> Equation -> Flow -> Regime -> Prop

namespace ThinViscousBoundaryLayerReductionModel

variable
  {Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
    Friction Thickness Regime : Type u}
  (model :
    ThinViscousBoundaryLayerReductionModel
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime)

def PhysicalSetup : Prop :=
  model.fullMomentumEquationGovernsFlowAt
      model.fullMomentumEquation model.fullFlow model.regime ∧
    model.fluidAdheresToBoundaryAt model.fluid model.boundary model.regime ∧
    model.tangentialVelocityMatchesWallAt
        model.wallVelocity model.boundary model.regime ∧
      model.transitionLayerThinAt
          model.layer model.boundary model.thickness model.regime ∧
        model.thicknessScalesWithFrictionAt
            model.thickness model.friction model.regime ∧
          model.normalVelocityLowerOrderAt
              model.scaledNormalVelocity model.friction model.regime ∧
            model.transversePressureDifferenceNegligibleAt
                model.layer model.regime ∧
              model.outerPressureImposedOnLayerAt
                model.outerPressure model.layer model.regime

def MomentumReduction : Prop :=
  model.reductionYieldsMomentumEquationAt
    model.fullMomentumEquation model.reducedMomentumEquation
      model.layer model.regime

def ContinuityReduction : Prop :=
  model.reductionYieldsContinuityEquationAt
    model.incompressibilityEquation model.reducedContinuityEquation
      model.layer model.regime

def CoupledEquations : Prop :=
  model.reducedEquationsCoupledAt
    model.reducedMomentumEquation model.reducedContinuityEquation
      model.layerFlow model.regime

/-- The full selected route stated directly on every route-used relation. -/
def NonvacuousThinViscousBoundaryLayerReductionAt : Prop :=
  model.fullMomentumEquationGovernsFlowAt
      model.fullMomentumEquation model.fullFlow model.regime ∧
    model.fluidAdheresToBoundaryAt model.fluid model.boundary model.regime ∧
      model.tangentialVelocityMatchesWallAt
          model.wallVelocity model.boundary model.regime ∧
        model.transitionLayerThinAt
            model.layer model.boundary model.thickness model.regime ∧
          model.thicknessScalesWithFrictionAt
              model.thickness model.friction model.regime ∧
            model.normalVelocityLowerOrderAt
                model.scaledNormalVelocity model.friction model.regime ∧
              model.transversePressureDifferenceNegligibleAt
                  model.layer model.regime ∧
                model.outerPressureImposedOnLayerAt
                    model.outerPressure model.layer model.regime ∧
                  model.reductionYieldsMomentumEquationAt
                      model.fullMomentumEquation
                        model.reducedMomentumEquation model.layer model.regime ∧
                    model.reductionYieldsContinuityEquationAt
                        model.incompressibilityEquation
                          model.reducedContinuityEquation model.layer
                            model.regime ∧
                      model.reducedEquationsCoupledAt
                        model.reducedMomentumEquation
                          model.reducedContinuityEquation model.layerFlow
                            model.regime

/-- An actual reduced equation pair together with both physical velocity
boundaries. This refinement does not assume the selected wall is stationary. -/
def VelocityMatchedBoundaryLayerReductionAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  model.NonvacuousThinViscousBoundaryLayerReductionAt ∧
    readout.HasVelocityBoundaryConditionsAt

/-- Blasius's stronger stationary-wall specialization of the shared route. -/
def StationaryWallVelocityMatchedBoundaryLayerReductionAt
    (readout : BoundaryLayerVelocityMatchingReadout) : Prop :=
  model.NonvacuousThinViscousBoundaryLayerReductionAt ∧
    readout.HasStationaryNoSlipAndOuterMatchingAt

theorem stationary_wall_reduction_entails_velocity_matched_reduction
    (readout : BoundaryLayerVelocityMatchingReadout)
    (result :
      model.StationaryWallVelocityMatchedBoundaryLayerReductionAt readout) :
    model.VelocityMatchedBoundaryLayerReductionAt readout :=
  ⟨result.1, result.2.2⟩

/-- The exact selected full-flow description. -/
def selectedFullViscousFlowDescription :
    FullViscousFlowDescription
      Fluid Flow Boundary Equation Friction Regime where
  fluid := model.fluid
  flow := model.fullFlow
  boundary := model.boundary
  momentumEquation := model.fullMomentumEquation
  incompressibilityEquation := model.incompressibilityEquation
  friction := model.friction
  regime := model.regime

/-- The exact selected reduced boundary-layer description. -/
def selectedReducedBoundaryLayerDescription :
    ReducedBoundaryLayerDescription
      Flow Layer Equation PressureProfile VelocityProfile Thickness Regime where
  flow := model.layerFlow
  layer := model.layer
  momentumEquation := model.reducedMomentumEquation
  continuityEquation := model.reducedContinuityEquation
  outerPressure := model.outerPressure
  wallVelocity := model.wallVelocity
  scaledNormalVelocity := model.scaledNormalVelocity
  thickness := model.thickness
  regime := model.regime

/-- The selected coupled reduced-equation behavior. -/
def selectedCoupledBoundaryLayerBehavior :
    CoupledBoundaryLayerBehavior Flow Equation where
  momentumEquation := model.reducedMomentumEquation
  continuityEquation := model.reducedContinuityEquation
  flow := model.layerFlow

/-- The exact ordinary explanatory constraint selected by one model. -/
def selectedThinBoundaryLayerReductionConstraint :
    ThinBoundaryLayerReductionConstraint
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime where
  fullDescription := model.selectedFullViscousFlowDescription
  reducedDescription := model.selectedReducedBoundaryLayerDescription

/-- The exact source-sensitive constraint selected by one reduction model. -/
def selectedThinBoundaryLayerReductionSourceConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ThinBoundaryLayerReductionSourceConstraint
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime Derivation where
  boundaryLayerConstraint := model.selectedThinBoundaryLayerReductionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side coupled reduction selected by one model. -/
def selectedCoupledBoundaryLayerReductionPhenomenon :
    CoupledBoundaryLayerReductionPhenomenon
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime where
  fullDescription := model.selectedFullViscousFlowDescription
  reducedDescription := model.selectedReducedBoundaryLayerDescription
  behavior := model.selectedCoupledBoundaryLayerBehavior

/--
Scoped derivational semantics for the thin-layer reduction. Realization keeps
the physical low-friction boundary-layer setup. Micro support requires both
explicit equation-reduction outputs. Macro exhibition requires the reduced
momentum and continuity equations to be coupled on the selected layer flow.
-/
def toDerivationalReductionContext :
    RealizationContext
      (FullViscousFlowDescription
        Fluid Flow Boundary Equation Friction Regime)
      (ReducedBoundaryLayerDescription
        Flow Layer Equation PressureProfile VelocityProfile Thickness Regime)
      (CoupledBoundaryLayerBehavior Flow Equation) where
  realizes := fun micro macroDescription =>
    micro = model.selectedFullViscousFlowDescription ∧
      macroDescription = model.selectedReducedBoundaryLayerDescription ∧
        model.PhysicalSetup
  microSupports := fun micro behavior =>
    micro = model.selectedFullViscousFlowDescription ∧
      behavior = model.selectedCoupledBoundaryLayerBehavior ∧
        model.MomentumReduction ∧
          model.ContinuityReduction
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedReducedBoundaryLayerDescription ∧
      behavior = model.selectedCoupledBoundaryLayerBehavior ∧
        model.CoupledEquations

/--
One actual full/reduced pair, the universal bridge, both reduction outputs,
and the exhibited coupled layer equations.
-/
def DirectBoundaryLayerDerivationalReductionAt : Prop :=
  model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedFullViscousFlowDescription
          model.selectedReducedBoundaryLayerDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedFullViscousFlowDescription
            model.selectedCoupledBoundaryLayerBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
          model.selectedReducedBoundaryLayerDescription
            model.selectedCoupledBoundaryLayerBehavior

/-!
The source-sensitive projection reuses
`ThinBoundaryLayerReductionSourceConstraint` as the micro side. It retains
one typed paper-local derivation and its realization relation while leaving
the selected reduced description and coupled behavior unchanged. Common
boundary-layer equations therefore do not identify Prandtl's original
thin-wall-layer omission argument with Blasius's imported-program order
counting.
-/
def toSourceSensitiveDerivationalReductionContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (ThinBoundaryLayerReductionSourceConstraint
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime Derivation)
      (ReducedBoundaryLayerDescription
        Flow Layer Equation PressureProfile VelocityProfile Thickness Regime)
      (CoupledBoundaryLayerBehavior Flow Equation) where
  realizes := fun source macroDescription =>
    source =
        model.selectedThinBoundaryLayerReductionSourceConstraint
          sourceDerivation derivationObtains ∧
      macroDescription = model.selectedReducedBoundaryLayerDescription ∧
        model.PhysicalSetup
  microSupports := fun source behavior =>
    source =
        model.selectedThinBoundaryLayerReductionSourceConstraint
          sourceDerivation derivationObtains ∧
      behavior = model.selectedCoupledBoundaryLayerBehavior ∧
        derivationObtains sourceDerivation ∧
          model.MomentumReduction ∧
            model.ContinuityReduction
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedReducedBoundaryLayerDescription ∧
      behavior = model.selectedCoupledBoundaryLayerBehavior ∧
        model.CoupledEquations

/-- One source-sensitive thin-boundary-layer derivational reduction. -/
def DirectSourceBoundaryLayerDerivationalReductionAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedThinBoundaryLayerReductionSourceConstraint
          sourceDerivation derivationObtains)
        model.selectedReducedBoundaryLayerDescription ∧
      sourceContext.microSupports
          (model.selectedThinBoundaryLayerReductionSourceConstraint
            sourceDerivation derivationObtains)
          model.selectedCoupledBoundaryLayerBehavior ∧
        sourceContext.macroExhibits
          model.selectedReducedBoundaryLayerDescription
            model.selectedCoupledBoundaryLayerBehavior

theorem
    nonvacuous_boundary_layer_reduction_realizes_derivational_reduction
    (result : model.NonvacuousThinViscousBoundaryLayerReductionAt) :
    model.DirectBoundaryLayerDerivationalReductionAt := by
  rcases result with
    ⟨governs, adheres, wallMatch, thin, scales, normalLower,
      pressureNegligible, pressureImposed, momentum, continuity, coupled⟩
  have setup : model.PhysicalSetup :=
    ⟨governs, adheres, wallMatch, thin, scales, normalLower,
      pressureNegligible, pressureImposed⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, coupled⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, momentum, continuity⟩
  · exact ⟨rfl, rfl, coupled⟩

/-- Exact mathematical reduction remains a theorem parameter. -/
def ReductionCalculation : Prop :=
  model.PhysicalSetup ->
    model.MomentumReduction ∧
      model.ContinuityReduction ∧
        model.CoupledEquations

def TechnicalRouteApplicable : Prop :=
  model.PhysicalSetup ∧ model.ReductionCalculation

def EstablishedReduction : Prop :=
  model.NonvacuousThinViscousBoundaryLayerReductionAt

end ThinViscousBoundaryLayerReductionModel

namespace ThinViscousBoundaryLayerReductionContext

variable
  {Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
    Friction Thickness Regime : Type u}
  (context :
    ThinViscousBoundaryLayerReductionContext
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime)

def modelAt
    (fluid : Fluid) (fullFlow layerFlow : Flow) (boundary : Boundary)
    (layer : Layer) (fullMomentum incompressibility reducedMomentum
      reducedContinuity : Equation)
    (outerPressure : PressureProfile)
    (wallVelocity scaledNormalVelocity : VelocityProfile)
    (friction : Friction) (thickness : Thickness) (regime : Regime) :
    ThinViscousBoundaryLayerReductionModel
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime where
  fluid := fluid
  fullFlow := fullFlow
  layerFlow := layerFlow
  boundary := boundary
  layer := layer
  fullMomentumEquation := fullMomentum
  incompressibilityEquation := incompressibility
  reducedMomentumEquation := reducedMomentum
  reducedContinuityEquation := reducedContinuity
  outerPressure := outerPressure
  wallVelocity := wallVelocity
  scaledNormalVelocity := scaledNormalVelocity
  friction := friction
  thickness := thickness
  regime := regime
  fullMomentumEquationGovernsFlowAt :=
    context.fullMomentumEquationGovernsFlowAt
  fluidAdheresToBoundaryAt := context.fluidAdheresToBoundaryAt
  tangentialVelocityMatchesWallAt := context.tangentialVelocityMatchesWallAt
  transitionLayerThinAt := context.transitionLayerThinAt
  thicknessScalesWithFrictionAt := context.thicknessScalesWithFrictionAt
  normalVelocityLowerOrderAt := context.normalVelocityLowerOrderAt
  transversePressureDifferenceNegligibleAt :=
    context.transversePressureDifferenceNegligibleAt
  outerPressureImposedOnLayerAt := context.outerPressureImposedOnLayerAt
  reductionYieldsMomentumEquationAt :=
    context.reductionYieldsMomentumEquationAt
  reductionYieldsContinuityEquationAt :=
    context.reductionYieldsContinuityEquationAt
  reducedEquationsCoupledAt := context.reducedEquationsCoupledAt

def selectedModel :
    ThinViscousBoundaryLayerReductionModel
      Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime :=
  context.modelAt
    context.selectedFluid context.selectedFullFlow context.selectedLayerFlow
      context.selectedBoundary context.selectedLayer
        context.selectedFullMomentumEquation
          context.selectedIncompressibilityEquation
            context.selectedReducedMomentumEquation
              context.selectedReducedContinuityEquation
                context.selectedOuterPressure context.selectedWallVelocity
                  context.selectedScaledNormalVelocity context.selectedFriction
                    context.selectedThickness context.selectedRegime

/-- Equality to this model retains every selected index and relation family. -/
def SelectedSemanticsAt
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  model = context.selectedModel

/--
The complete selected input boundary for grounding the boundary-layer model.
It fixes the exact context-owned model and requires the governing equation,
wall adherence, thin-layer scaling, and pressure inheritance. The reduced
momentum equation, reduced continuity equation, and their coupling remain
outside this setup.
-/
def SelectedBoundaryLayerReductionSetupAt
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  context.SelectedSemanticsAt model ∧ model.PhysicalSetup

def RouteApplicableAt
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  context.SelectedSemanticsAt model ∧ model.TechnicalRouteApplicable

/-- Direct occurrence of both reduced equations and their coupled behavior. -/
def SelectedCoupledBoundaryLayerReductionPhenomenonAt
    (_context :
      ThinViscousBoundaryLayerReductionContext
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  model.MomentumReduction ∧
    model.ContinuityReduction ∧
      model.CoupledEquations

/--
The complete physical reduction route is the ordinary explanatory constraint.
The reduced-equation and coupling outputs are not; paper provenance is
retained only by the source-sensitive refinement below.
-/
def toStructuralExplanationContext
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) :
    StructuralExplanationContext
      (ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
      (ThinBoundaryLayerReductionConstraint
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
      (CoupledBoundaryLayerReductionPhenomenon
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedThinBoundaryLayerReductionConstraint ∧
        regime = model.regime ∧
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedCoupledBoundaryLayerReductionPhenomenon ∧
        regime = model.regime ∧
          context.SelectedCoupledBoundaryLayerReductionPhenomenonAt candidate

/-- Ordinary route explanation of the coupled layer equations. -/
def DirectStructuralCoupledBoundaryLayerReductionExplanationAt
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedCoupledBoundaryLayerReductionPhenomenon model.regime

def toSourceSensitiveStructuralExplanationContext
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
      (ThinBoundaryLayerReductionSourceConstraint
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime Derivation)
      (CoupledBoundaryLayerReductionPhenomenon
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedThinBoundaryLayerReductionSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedThinBoundaryLayerReductionConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation of the coupled layer equations. -/
def DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedCoupledBoundaryLayerReductionPhenomenon model.regime

def EstablishedReductionAt
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  context.SelectedSemanticsAt model ∧
    model.NonvacuousThinViscousBoundaryLayerReductionAt

theorem established_reduction_iff_selected_and_nonvacuous
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime} :
    context.EstablishedReductionAt model ↔
      context.SelectedSemanticsAt model ∧
        model.NonvacuousThinViscousBoundaryLayerReductionAt := by
  rfl

def ClaimHoldsAt
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) :
    ThinViscousBoundaryLayerReductionClaim -> Prop
  | .selectedSemantics => context.SelectedSemanticsAt model
  | .physicalSetup => model.PhysicalSetup
  | .momentumReduction => model.MomentumReduction
  | .continuityReduction => model.ContinuityReduction
  | .coupledEquations => model.CoupledEquations
  | .calculationBridge => model.ReductionCalculation
  | .routeApplicable => context.RouteApplicableAt model
  | .establishedReduction => context.EstablishedReductionAt model

def reductionTheoryAt
    {Theory : Type u} (theory : Theory)
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) :
    ThinViscousBoundaryLayerReductionTheory
      Theory Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime :=
  ⟨theory, model⟩

def reductionWorldAt
    {World : Type u} (world : World)
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) :
    ThinViscousBoundaryLayerReductionWorld
      World Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
        Friction Thickness Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory World : Type u}
    (interpretation :
      ThinViscousBoundaryLayerReductionInterpretation
        Theory World Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime) :
    TheoryModelContext
      (ThinViscousBoundaryLayerReductionWorld
        World Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime)
      (ThinViscousBoundaryLayerReductionTheory
        Theory Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime)
      (ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
      ThinViscousBoundaryLayerReductionClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedSemanticsAt model ∧
        context.SelectedBoundaryLayerReductionSetupAt model ∧
          interpretation.theoryUsesModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedSemanticsAt model ∧
        context.SelectedBoundaryLayerReductionSetupAt model ∧
          interpretation.modelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedSemanticsAt model ∧ context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.modelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory World : Type u}
    (interpretation :
      ThinViscousBoundaryLayerReductionInterpretation
        Theory World Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime)
    (theory : Theory) (world : World)
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (reductionTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (reductionWorldAt world model) ()

def TheoryModelGroundedReductionAt
    {Theory World : Type u}
    (interpretation :
      ThinViscousBoundaryLayerReductionInterpretation
        Theory World Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime)
    (theory : Theory) (world : World)
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime) : Prop :=
  context.EstablishedReductionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_route_applicable
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (selected : context.SelectedSemanticsAt model)
    (setup : model.PhysicalSetup)
    (calculation : model.ReductionCalculation) :
    context.RouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

/--
The applicable source route directly exhibits both reduced equations and
their coupling without passing through the established output-led endpoint.
-/
theorem applicable_route_exhibits_coupled_boundary_layer_reduction_phenomenon
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (route : context.RouteApplicableAt model) :
    context.SelectedCoupledBoundaryLayerReductionPhenomenonAt model := by
  rcases route with ⟨_selected, setup, calculation⟩
  exact calculation setup

/-- The complete physical route realizes ordinary structural explanation. -/
theorem
    applicable_route_realizes_structural_boundary_layer_reduction
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    (route : context.RouteApplicableAt model) :
    context.DirectStructuralCoupledBoundaryLayerReductionExplanationAt
      model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedThinBoundaryLayerReductionConstraint
      model.selectedCoupledBoundaryLayerReductionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_coupled_boundary_layer_reduction_phenomenon
            candidateRoute⟩

/--
A realized paper-local derivation and complete physical route
source-sensitively explain the selected coupled boundary-layer equations.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_boundary_layer_reduction
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.RouteApplicableAt model) :
    context.DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedThinBoundaryLayerReductionSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedCoupledBoundaryLayerReductionPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _sourceConstraint, _sourceRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_coupled_boundary_layer_reduction_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_boundary_layer_reduction_explanation_exposes_derivation
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_boundary_layer_reduction_explanation_entails_ordinary_explanation
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralCoupledBoundaryLayerReductionExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedThinBoundaryLayerReductionConstraint
      model.selectedCoupledBoundaryLayerReductionPhenomenon model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨selectedCandidate, _constraint, _regime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_coupled_boundary_layer_reduction_phenomenon
            candidateRoute⟩

/-- Structural explanation entails the selected coupled reduction outputs. -/
theorem
    structural_explanation_entails_coupled_boundary_layer_reduction_phenomenon
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    (explanation :
      context.DirectStructuralCoupledBoundaryLayerReductionExplanationAt
        model) :
    context.SelectedCoupledBoundaryLayerReductionPhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedCoupledBoundaryLayerReductionPhenomenon
        model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_reduced_equations
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (route : context.RouteApplicableAt model) :
    context.EstablishedReductionAt model := by
  rcases route with ⟨selected, setup, calculation⟩
  rcases setup with
    ⟨governs, adheres, wallMatch, thin, scales, normalLower,
      pressureNegligible, pressureImposed⟩
  rcases calculation
      ⟨governs, adheres, wallMatch, thin, scales, normalLower,
        pressureNegligible, pressureImposed⟩ with
    ⟨momentum, continuity, coupled⟩
  exact
    ⟨selected,
      governs, adheres, wallMatch, thin, scales, normalLower,
      pressureNegligible, pressureImposed, momentum, continuity, coupled⟩

/--
The selected physical setup and source calculation realize derivational
reduction directly. This proof applies the reduction calculation and builds
the realization, support, and exhibition relations before any output-led
`EstablishedReductionAt` result is formed.
-/
theorem applicable_route_realizes_boundary_layer_derivational_reduction
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (route : context.RouteApplicableAt model) :
    model.DirectBoundaryLayerDerivationalReductionAt := by
  rcases route with ⟨_selected, setup, calculation⟩
  rcases calculation setup with ⟨momentum, continuity, coupled⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, coupled⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, momentum, continuity⟩
  · exact ⟨rfl, rfl, coupled⟩

/--
A realized paper-local derivation and complete raw reduction route establish
the source-sensitive derivational reduction without consuming the ordinary
reduction, structural explanation, or output-led established endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_boundary_layer_derivational_reduction
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.RouteApplicableAt model) :
    model.DirectSourceBoundaryLayerDerivationalReductionAt
      sourceDerivation derivationObtains := by
  rcases route with ⟨_selected, setup, calculation⟩
  rcases calculation setup with ⟨momentum, continuity, coupled⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro source macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, coupled⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, sourceRealized, momentum, continuity⟩
  · exact ⟨rfl, rfl, coupled⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_boundary_layer_derivational_reduction_exposes_source_derivation
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction : model.DirectSourceBoundaryLayerDerivationalReductionAt
      sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
boundary-layer derivational reduction.
-/
theorem
    source_boundary_layer_derivational_reduction_entails_ordinary_reduction
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      model.DirectSourceBoundaryLayerDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectBoundaryLayerDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, setup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized, momentum,
      continuity⟩
  refine
    ⟨?_, ⟨rfl, rfl, setup⟩,
      ⟨rfl, rfl, momentum, continuity⟩, sourceExhibits⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, candidateMomentum,
      candidateContinuity⟩
  exact
    sourceBridge
      (model.selectedThinBoundaryLayerReductionSourceConstraint
        sourceDerivation derivationObtains)
      macroDescription behavior
      ⟨rfl, targetEq, candidateSetup⟩
      ⟨rfl, behaviorEq, sourceRealized, candidateMomentum,
        candidateContinuity⟩

/-- A source-sensitive reduction exposes both reductions and their coupling. -/
theorem source_boundary_layer_derivational_reduction_exposes_coupled_reduction
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourced : model.DirectSourceBoundaryLayerDerivationalReductionAt
      sourceDerivation derivationObtains) :
    context.SelectedCoupledBoundaryLayerReductionPhenomenonAt model := by
  exact ⟨sourced.2.2.1.2.2.2.1, sourced.2.2.1.2.2.2.2,
    sourced.2.2.2.2.2⟩

theorem established_reduction_exposes_selected_semantics
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (established : context.EstablishedReductionAt model) :
    context.SelectedSemanticsAt model :=
  established.1

theorem established_reduction_exposes_setup
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (established : context.EstablishedReductionAt model) :
    model.PhysicalSetup := by
  rcases established.2 with
    ⟨governs, adheres, wallMatch, thin, scales, normalLower,
      pressureNegligible, pressureImposed, _momentum, _continuity, _coupled⟩
  exact
    ⟨governs, adheres, wallMatch, thin, scales, normalLower,
      pressureNegligible, pressureImposed⟩

theorem established_reduction_exposes_complete_technical_route
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (established : context.EstablishedReductionAt model) :
    context.RouteApplicableAt model := by
  rcases established with
    ⟨selected,
      ⟨governs, adheres, wallMatch, thin, scales, normalLower,
        pressureNegligible, pressureImposed, momentum, continuity, coupled⟩⟩
  have setup : model.PhysicalSetup :=
    ⟨governs, adheres, wallMatch, thin, scales, normalLower,
      pressureNegligible, pressureImposed⟩
  have calculation : model.ReductionCalculation :=
    fun _setup => ⟨momentum, continuity, coupled⟩
  exact ⟨selected, setup, calculation⟩

theorem established_reduction_exhibits_nonvacuous_boundary_layer_route
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (established : context.EstablishedReductionAt model) :
    model.NonvacuousThinViscousBoundaryLayerReductionAt :=
  established.2

/--
An established technical reduction also realizes the scoped derivational
relation between the selected full flow and coupled layer equations.
-/
theorem established_boundary_layer_reduction_realizes_derivational_reduction
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (established : context.EstablishedReductionAt model) :
    model.DirectBoundaryLayerDerivationalReductionAt :=
  model.nonvacuous_boundary_layer_reduction_realizes_derivational_reduction
    established.2

theorem established_reduction_realizes_every_shared_claim
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (established : context.EstablishedReductionAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have route :=
    context.established_reduction_exposes_complete_technical_route established
  rcases established with
    ⟨selected,
      ⟨governs, adheres, wallMatch, thin, scales, normalLower,
        pressureNegligible, pressureImposed, momentum, continuity, coupled⟩⟩
  intro claim
  cases claim with
  | selectedSemantics => exact selected
  | physicalSetup =>
      exact
        ⟨governs, adheres, wallMatch, thin, scales, normalLower,
          pressureNegligible, pressureImposed⟩
  | momentumReduction => exact momentum
  | continuityReduction => exact continuity
  | coupledEquations => exact coupled
  | calculationBridge => exact route.2.2
  | routeApplicable => exact route
  | establishedReduction =>
      exact
        ⟨selected,
          governs, adheres, wallMatch, thin, scales, normalLower,
          pressureNegligible, pressureImposed, momentum, continuity, coupled⟩

theorem theory_model_inputs_establish_grounding
    {Theory World : Type u}
    (interpretation :
      ThinViscousBoundaryLayerReductionInterpretation
        Theory World Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime)
    (theory : Theory) (world : World)
    (model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime)
    (selected : context.SelectedSemanticsAt model)
    (setup : context.SelectedBoundaryLayerReductionSetupAt model)
    (theoryUses : interpretation.theoryUsesModel theory model)
    (represents : interpretation.modelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim, context.ClaimHoldsAt model claim ->
        interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim, context.ClaimHoldsAt model claim ->
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_reduction_and_grounding_establish_grounded_result
    {Theory World : Type u}
    {interpretation :
      ThinViscousBoundaryLayerReductionInterpretation
        Theory World Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime}
    {theory : Theory} {world : World}
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (established : context.EstablishedReductionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedReductionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_reduction_transfers_all_claims
    {Theory World : Type u}
    {interpretation :
      ThinViscousBoundaryLayerReductionInterpretation
        Theory World Fluid Flow Boundary Layer Equation PressureProfile
          VelocityProfile Friction Thickness Regime}
    {theory : Theory} {world : World}
    {model :
      ThinViscousBoundaryLayerReductionModel
        Fluid Flow Boundary Layer Equation PressureProfile VelocityProfile
          Friction Thickness Regime}
    (grounded :
      context.TheoryModelGroundedReductionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails (reductionTheoryAt theory model) claim ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn (reductionWorldAt world model) claim ()) := by
  intro claim
  have claimHolds :=
    context.established_reduction_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, claimHolds⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

namespace Countermodels

def testContext
    (governs adheres wallMatch thin scales normalLower pressureNegligible
      pressureImposed momentum continuity coupled : Prop) :
    ThinViscousBoundaryLayerReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedFluid := ()
  selectedFullFlow := ()
  selectedLayerFlow := ()
  selectedBoundary := ()
  selectedLayer := ()
  selectedFullMomentumEquation := ()
  selectedIncompressibilityEquation := ()
  selectedReducedMomentumEquation := ()
  selectedReducedContinuityEquation := ()
  selectedOuterPressure := ()
  selectedWallVelocity := ()
  selectedScaledNormalVelocity := ()
  selectedFriction := ()
  selectedThickness := ()
  selectedRegime := ()
  fullMomentumEquationGovernsFlowAt := fun _ _ _ => governs
  fluidAdheresToBoundaryAt := fun _ _ _ => adheres
  tangentialVelocityMatchesWallAt := fun _ _ _ => wallMatch
  transitionLayerThinAt := fun _ _ _ _ => thin
  thicknessScalesWithFrictionAt := fun _ _ _ => scales
  normalVelocityLowerOrderAt := fun _ _ _ => normalLower
  transversePressureDifferenceNegligibleAt := fun _ _ => pressureNegligible
  outerPressureImposedOnLayerAt := fun _ _ _ => pressureImposed
  reductionYieldsMomentumEquationAt := fun _ _ _ _ => momentum
  reductionYieldsContinuityEquationAt := fun _ _ _ _ => continuity
  reducedEquationsCoupledAt := fun _ _ _ _ => coupled

def setupWithoutReduction :=
  testContext True True True True True True True True False False False

theorem physical_setup_does_not_perform_equation_reduction :
    setupWithoutReduction.selectedModel.PhysicalSetup ∧
      ¬setupWithoutReduction.selectedModel.ReductionCalculation := by
  refine
    ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      ?_⟩
  intro calculation
  exact (calculation
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩).1

/--
A complete physical setup realizes the selected full/reduced descriptions but
does not support a derivational reduction without the equation reductions.
-/
theorem
    physical_setup_without_equation_reductions_does_not_realize_derivational_reduction :
    setupWithoutReduction.selectedModel.toDerivationalReductionContext.realizes
        setupWithoutReduction.selectedModel.selectedFullViscousFlowDescription
          setupWithoutReduction.selectedModel.selectedReducedBoundaryLayerDescription ∧
      ¬setupWithoutReduction.selectedModel.DirectBoundaryLayerDerivationalReductionAt := by
  refine
    ⟨⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩, ?_⟩
  intro reduction
  exact reduction.2.2.1.2.2.1

def momentumOnly :=
  testContext True True True True True True True True True False False

theorem momentum_reduction_does_not_supply_continuity_or_coupling :
    momentumOnly.selectedModel.MomentumReduction ∧
      ¬momentumOnly.selectedModel.ContinuityReduction ∧
        ¬momentumOnly.selectedModel.CoupledEquations :=
  ⟨trivial, id, id⟩

def uncoupledReduction :=
  testContext True True True True True True True True True True False

/--
Both equation reductions can support the selected behavior while the reduced
description still fails to exhibit it because the equations are not coupled.
-/
theorem
    uncoupled_reduced_equations_do_not_exhibit_boundary_layer_reduction :
    uncoupledReduction.selectedModel.toDerivationalReductionContext.realizes
        uncoupledReduction.selectedModel.selectedFullViscousFlowDescription
          uncoupledReduction.selectedModel.selectedReducedBoundaryLayerDescription ∧
      uncoupledReduction.selectedModel.toDerivationalReductionContext.microSupports
          uncoupledReduction.selectedModel.selectedFullViscousFlowDescription
            uncoupledReduction.selectedModel.selectedCoupledBoundaryLayerBehavior ∧
        ¬(uncoupledReduction.selectedModel.toDerivationalReductionContext.macroExhibits
            uncoupledReduction.selectedModel.selectedReducedBoundaryLayerDescription
              uncoupledReduction.selectedModel.selectedCoupledBoundaryLayerBehavior) ∧
          ¬uncoupledReduction.selectedModel.DirectBoundaryLayerDerivationalReductionAt := by
  have realizes :
      uncoupledReduction.selectedModel.toDerivationalReductionContext.realizes
        uncoupledReduction.selectedModel.selectedFullViscousFlowDescription
          uncoupledReduction.selectedModel.selectedReducedBoundaryLayerDescription :=
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial⟩
  have supports :
      uncoupledReduction.selectedModel.toDerivationalReductionContext.microSupports
        uncoupledReduction.selectedModel.selectedFullViscousFlowDescription
          uncoupledReduction.selectedModel.selectedCoupledBoundaryLayerBehavior :=
    ⟨rfl, rfl, trivial, trivial⟩
  have noExhibition :
      ¬(uncoupledReduction.selectedModel.toDerivationalReductionContext.macroExhibits
        uncoupledReduction.selectedModel.selectedReducedBoundaryLayerDescription
          uncoupledReduction.selectedModel.selectedCoupledBoundaryLayerBehavior) := by
    intro exhibited
    exact exhibited.2.2
  exact
    ⟨realizes, supports, noExhibition,
      fun reduction => noExhibition reduction.2.2.2⟩

def vacuousCalculation :=
  testContext False False False False False False False False False False False

theorem implication_valued_calculation_without_setup_is_not_applicable :
    vacuousCalculation.selectedModel.ReductionCalculation ∧
      ¬vacuousCalculation.RouteApplicableAt
        vacuousCalculation.selectedModel ∧
      ¬(vacuousCalculation.selectedModel
        |>.NonvacuousThinViscousBoundaryLayerReductionAt) ∧
      ¬vacuousCalculation.EstablishedReductionAt
        vacuousCalculation.selectedModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro route
    exact route.2.1.1
  · intro direct
    exact direct.1
  · intro established
    exact established.2.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeContext :=
  testContext True True True True True True True True True True True

def completeModel := completeContext.selectedModel

def completeResult : completeContext.EstablishedReductionAt completeModel := by
  exact
    ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩

inductive BoundaryLayerFluid where
  | viscous
  | control

inductive BoundaryLayerFlow where
  | fullNavierStokes
  | reducedShearFlow
  | controlFull
  | controlReduced

inductive BoundaryLayerWall where
  | solid
  | control

inductive BoundaryLayerProfile where
  | thinShear
  | control

inductive BoundaryLayerEquation where
  | fullMomentum
  | incompressibility
  | reducedMomentum
  | reducedContinuity
  | controlFullMomentum
  | controlIncompressibility
  | controlReducedMomentum
  | controlReducedContinuity

inductive BoundaryLayerPressure where
  | outerFlow
  | control

inductive BoundaryLayerVelocity where
  | wallTangential
  | scaledNormal
  | controlWall
  | controlNormal

inductive BoundaryLayerFriction where
  | small
  | control

inductive BoundaryLayerThickness where
  | thin
  | control

inductive BoundaryLayerRegime where
  | highReynolds
  | control

def physicalBoundaryLayerContext :
    ThinViscousBoundaryLayerReductionContext
      BoundaryLayerFluid BoundaryLayerFlow BoundaryLayerWall
        BoundaryLayerProfile BoundaryLayerEquation BoundaryLayerPressure
          BoundaryLayerVelocity BoundaryLayerFriction BoundaryLayerThickness
            BoundaryLayerRegime where
  selectedFluid := .viscous
  selectedFullFlow := .fullNavierStokes
  selectedLayerFlow := .reducedShearFlow
  selectedBoundary := .solid
  selectedLayer := .thinShear
  selectedFullMomentumEquation := .fullMomentum
  selectedIncompressibilityEquation := .incompressibility
  selectedReducedMomentumEquation := .reducedMomentum
  selectedReducedContinuityEquation := .reducedContinuity
  selectedOuterPressure := .outerFlow
  selectedWallVelocity := .wallTangential
  selectedScaledNormalVelocity := .scaledNormal
  selectedFriction := .small
  selectedThickness := .thin
  selectedRegime := .highReynolds
  fullMomentumEquationGovernsFlowAt
    | .fullMomentum, .fullNavierStokes, .highReynolds => True
    | .controlFullMomentum, .controlFull, .control => True
    | _, _, _ => False
  fluidAdheresToBoundaryAt
    | .viscous, .solid, .highReynolds => True
    | .control, .control, .control => True
    | _, _, _ => False
  tangentialVelocityMatchesWallAt
    | .wallTangential, .solid, .highReynolds => True
    | .controlWall, .control, .control => True
    | _, _, _ => False
  transitionLayerThinAt
    | .thinShear, .solid, .thin, .highReynolds => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  thicknessScalesWithFrictionAt
    | .thin, .small, .highReynolds => True
    | .control, .control, .control => True
    | _, _, _ => False
  normalVelocityLowerOrderAt
    | .scaledNormal, .small, .highReynolds => True
    | .controlNormal, .control, .control => True
    | _, _, _ => False
  transversePressureDifferenceNegligibleAt
    | .thinShear, .highReynolds => True
    | .control, .control => True
    | _, _ => False
  outerPressureImposedOnLayerAt
    | .outerFlow, .thinShear, .highReynolds => True
    | .control, .control, .control => True
    | _, _, _ => False
  reductionYieldsMomentumEquationAt
    | .fullMomentum, .reducedMomentum, .thinShear, .highReynolds => True
    | .controlFullMomentum, .controlReducedMomentum, .control, .control => True
    | _, _, _, _ => False
  reductionYieldsContinuityEquationAt
    | .incompressibility, .reducedContinuity, .thinShear, .highReynolds => True
    | .controlIncompressibility, .controlReducedContinuity, .control,
        .control => True
    | _, _, _, _ => False
  reducedEquationsCoupledAt
    | .reducedMomentum, .reducedContinuity, .reducedShearFlow,
        .highReynolds => True
    | .controlReducedMomentum, .controlReducedContinuity, .controlReduced,
        .control => True
    | _, _, _, _ => False

def physicalBoundaryLayerModel := physicalBoundaryLayerContext.selectedModel

def physicalMomentumWithoutContinuityContext :=
  { physicalBoundaryLayerContext with
      reductionYieldsContinuityEquationAt :=
        fun
          | .controlIncompressibility, .controlReducedContinuity, .control,
              .control => True
          | _, _, _, _ => False }

def physicalMomentumWithoutContinuityModel :=
  physicalMomentumWithoutContinuityContext.selectedModel

def physicalUncoupledBoundaryLayerContext :=
  { physicalBoundaryLayerContext with
      reducedEquationsCoupledAt :=
        fun
          | .controlReducedMomentum, .controlReducedContinuity,
              .controlReduced, .control => True
          | _, _, _, _ => False }

def physicalUncoupledBoundaryLayerModel :=
  physicalUncoupledBoundaryLayerContext.selectedModel

def controlBoundaryLayerContext :
    ThinViscousBoundaryLayerReductionContext
      BoundaryLayerFluid BoundaryLayerFlow BoundaryLayerWall
        BoundaryLayerProfile BoundaryLayerEquation BoundaryLayerPressure
          BoundaryLayerVelocity BoundaryLayerFriction BoundaryLayerThickness
            BoundaryLayerRegime :=
  { physicalBoundaryLayerContext with
      selectedFluid := .control
      selectedFullFlow := .controlFull
      selectedLayerFlow := .controlReduced
      selectedBoundary := .control
      selectedLayer := .control
      selectedFullMomentumEquation := .controlFullMomentum
      selectedIncompressibilityEquation := .controlIncompressibility
      selectedReducedMomentumEquation := .controlReducedMomentum
      selectedReducedContinuityEquation := .controlReducedContinuity
      selectedOuterPressure := .control
      selectedWallVelocity := .controlWall
      selectedScaledNormalVelocity := .controlNormal
      selectedFriction := .control
      selectedThickness := .control
      selectedRegime := .control }

def controlBoundaryLayerModel := controlBoundaryLayerContext.selectedModel

theorem boundary_layer_distinguishes_full_flow_reduced_equations_velocities_and_controls :
    physicalBoundaryLayerModel.fullFlow ≠
        physicalBoundaryLayerModel.layerFlow ∧
      physicalBoundaryLayerModel.fullMomentumEquation ≠
          physicalBoundaryLayerModel.reducedMomentumEquation ∧
        physicalBoundaryLayerModel.reducedMomentumEquation ≠
            physicalBoundaryLayerModel.reducedContinuityEquation ∧
          physicalBoundaryLayerModel.wallVelocity ≠
              physicalBoundaryLayerModel.scaledNormalVelocity ∧
            physicalMomentumWithoutContinuityModel.PhysicalSetup ∧
              physicalMomentumWithoutContinuityModel.MomentumReduction ∧
                ¬physicalMomentumWithoutContinuityModel.ContinuityReduction ∧
                  physicalUncoupledBoundaryLayerModel.MomentumReduction ∧
                    physicalUncoupledBoundaryLayerModel.ContinuityReduction ∧
                      ¬physicalUncoupledBoundaryLayerModel.CoupledEquations ∧
                        physicalBoundaryLayerContext.EstablishedReductionAt
                            physicalBoundaryLayerModel ∧
                          controlBoundaryLayerContext.EstablishedReductionAt
                            controlBoundaryLayerModel := by
  simp [physicalBoundaryLayerModel, physicalBoundaryLayerContext,
    physicalMomentumWithoutContinuityModel,
    physicalMomentumWithoutContinuityContext,
    physicalUncoupledBoundaryLayerModel, physicalUncoupledBoundaryLayerContext,
    controlBoundaryLayerModel, controlBoundaryLayerContext,
    ThinViscousBoundaryLayerReductionContext.EstablishedReductionAt,
    ThinViscousBoundaryLayerReductionContext.SelectedSemanticsAt,
    ThinViscousBoundaryLayerReductionModel.PhysicalSetup,
    ThinViscousBoundaryLayerReductionModel.MomentumReduction,
    ThinViscousBoundaryLayerReductionModel.ContinuityReduction,
    ThinViscousBoundaryLayerReductionModel.CoupledEquations,
    ThinViscousBoundaryLayerReductionModel.NonvacuousThinViscousBoundaryLayerReductionAt,
    selectedModel, modelAt]

/--
The complete output-led result and ordinary explanation do not reconstruct a
missing paper-local source derivation.
-/
theorem
    complete_boundary_layer_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completeContext.EstablishedReductionAt completeModel ∧
      (completeContext
        |>.DirectStructuralCoupledBoundaryLayerReductionExplanationAt
          completeModel) ∧
        ¬(completeContext
          |>.DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt
            completeModel () (fun _ : Unit => False)) := by
  have route : completeContext.RouteApplicableAt completeModel :=
    completeContext.established_reduction_exposes_complete_technical_route
      completeResult
  have ordinary :=
    completeContext
      |>.applicable_route_realizes_structural_boundary_layer_reduction
        completeModel route
  refine ⟨completeResult, ordinary, ?_⟩
  intro sourceExplanation
  exact
    completeContext
      |>.source_structural_boundary_layer_reduction_explanation_exposes_derivation
        completeModel sourceExplanation

/--
The same completed route realizes the ordinary derivational reduction but
cannot manufacture a paper-local source derivation.
-/
theorem
    complete_boundary_layer_outputs_and_route_without_source_derivation_have_no_source_derivational_reduction :
    completeContext.EstablishedReductionAt completeModel ∧
      completeContext.RouteApplicableAt completeModel ∧
        completeModel.DirectBoundaryLayerDerivationalReductionAt ∧
          ¬completeModel.DirectSourceBoundaryLayerDerivationalReductionAt
            () (fun _ : Unit => False) := by
  have route : completeContext.RouteApplicableAt completeModel :=
    completeContext.established_reduction_exposes_complete_technical_route
      completeResult
  have ordinary :=
    completeContext
      |>.applicable_route_realizes_boundary_layer_derivational_reduction route
  refine ⟨completeResult, route, ordinary, ?_⟩
  intro sourced
  exact sourced.2.2.1.2.2.1

def rejectingInterpretation :
    ThinViscousBoundaryLayerReductionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesModel := fun _ _ => True
  modelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim => claim ≠ .coupledEquations
  physicalClaim := fun _ _ _ => True

theorem completed_reduction_does_not_supply_theory_model_grounding :
    completeContext.EstablishedReductionAt completeModel ∧
      ¬completeContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected completeModel := by
  refine ⟨completeResult, ?_⟩
  intro grounding
  have modelConclusion :
      (completeContext.toTheoryModelContext rejectingInterpretation
        |>.modelEntails completeModel .coupledEquations ()) :=
    ⟨completeResult.1, trivial⟩
  have theoryConclusion := grounding.1.2 .coupledEquations modelConclusion
  exact theoryConclusion.2 rfl

def allClaimsTrue :
    ThinViscousBoundaryLayerReductionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesModel := fun _ _ => True
  modelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundedIncomplete :
    setupWithoutReduction.TheoryModelGroundingAt
      allClaimsTrue .selected .selected setupWithoutReduction.selectedModel := by
  apply setupWithoutReduction.theory_model_inputs_establish_grounding
      allClaimsTrue .selected .selected setupWithoutReduction.selectedModel
  · rfl
  · exact
      ⟨rfl,
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _holds
    trivial
  · intro _claim _holds
    trivial

theorem theory_model_grounding_does_not_supply_technical_reduction :
    setupWithoutReduction.TheoryModelGroundingAt
        allClaimsTrue .selected .selected setupWithoutReduction.selectedModel ∧
      ¬setupWithoutReduction.EstablishedReductionAt
        setupWithoutReduction.selectedModel := by
  refine ⟨groundedIncomplete, ?_⟩
  intro established
  rcases established.2 with
    ⟨_governs, _adheres, _wallMatch, _thin, _scales, _normalLower,
      _pressureNegligible, _pressureImposed, momentum, _continuity, _coupled⟩
  exact momentum

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_boundary_layer_reduction :
    setupWithoutReduction.TheoryModelGroundingAt
        allClaimsTrue .selected .selected setupWithoutReduction.selectedModel ∧
      ¬(setupWithoutReduction.selectedModel
        |>.NonvacuousThinViscousBoundaryLayerReductionAt) ∧
      ¬setupWithoutReduction.EstablishedReductionAt
        setupWithoutReduction.selectedModel := by
  refine ⟨groundedIncomplete, ?_⟩
  have noDirect :
      ¬(setupWithoutReduction.selectedModel
        |>.NonvacuousThinViscousBoundaryLayerReductionAt) := by
    intro direct
    rcases direct with
      ⟨_governs, _adheres, _wallMatch, _thin, _scales, _normalLower,
        _pressureNegligible, _pressureImposed, momentum, _continuity,
        _coupled⟩
    exact momentum
  exact ⟨noDirect, fun established => noDirect established.2⟩

end Countermodels

namespace ModelSensitivity

def selectedContext :
    ThinViscousBoundaryLayerReductionContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedFluid := false
  selectedFullFlow := false
  selectedLayerFlow := true
  selectedBoundary := false
  selectedLayer := true
  selectedFullMomentumEquation := false
  selectedIncompressibilityEquation := false
  selectedReducedMomentumEquation := true
  selectedReducedContinuityEquation := true
  selectedOuterPressure := false
  selectedWallVelocity := false
  selectedScaledNormalVelocity := true
  selectedFriction := false
  selectedThickness := true
  selectedRegime := false
  fullMomentumEquationGovernsFlowAt := fun equation flow regime =>
    equation = false ∧ flow = false ∧ regime = false
  fluidAdheresToBoundaryAt := fun fluid boundary regime =>
    fluid = false ∧ boundary = false ∧ regime = false
  tangentialVelocityMatchesWallAt := fun velocity boundary regime =>
    velocity = false ∧ boundary = false ∧ regime = false
  transitionLayerThinAt := fun layer boundary thickness regime =>
    layer = true ∧ boundary = false ∧ thickness = true ∧ regime = false
  thicknessScalesWithFrictionAt := fun thickness friction regime =>
    thickness = true ∧ friction = false ∧ regime = false
  normalVelocityLowerOrderAt := fun velocity friction regime =>
    velocity = true ∧ friction = false ∧ regime = false
  transversePressureDifferenceNegligibleAt := fun layer regime =>
    layer = true ∧ regime = false
  outerPressureImposedOnLayerAt := fun pressure layer regime =>
    pressure = false ∧ layer = true ∧ regime = false
  reductionYieldsMomentumEquationAt :=
    fun fullEquation reducedEquation layer regime =>
      fullEquation = false ∧ reducedEquation = true ∧ layer = true ∧
        regime = false
  reductionYieldsContinuityEquationAt :=
    fun incompressibility reducedEquation layer regime =>
      incompressibility = false ∧ reducedEquation = true ∧ layer = true ∧
        regime = false
  reducedEquationsCoupledAt := fun momentum continuity flow regime =>
    momentum = true ∧ continuity = true ∧ flow = true ∧ regime = false

def selectedModel := selectedContext.selectedModel

inductive SelectedDataComponent where
  | fluid
  | fullFlow
  | layerFlow
  | boundary
  | layer
  | fullMomentumEquation
  | incompressibilityEquation
  | reducedMomentumEquation
  | reducedContinuityEquation
  | outerPressure
  | wallVelocity
  | scaledNormalVelocity
  | friction
  | thickness
  | regime
deriving DecidableEq, Repr

def changedFluid := { selectedModel with fluid := true }
def changedFullFlow := { selectedModel with fullFlow := true }
def changedLayerFlow := { selectedModel with layerFlow := false }
def changedBoundary := { selectedModel with boundary := true }
def changedLayer := { selectedModel with layer := false }
def changedFullMomentum := { selectedModel with fullMomentumEquation := true }
def changedIncompressibility :=
  { selectedModel with incompressibilityEquation := true }
def changedReducedMomentum :=
  { selectedModel with reducedMomentumEquation := false }
def changedReducedContinuity :=
  { selectedModel with reducedContinuityEquation := false }
def changedOuterPressure := { selectedModel with outerPressure := true }
def changedWallVelocity := { selectedModel with wallVelocity := true }
def changedNormalVelocity := { selectedModel with scaledNormalVelocity := false }
def changedFriction := { selectedModel with friction := true }
def changedThickness := { selectedModel with thickness := false }
def changedRegime := { selectedModel with regime := true }
def changedGoverningEquation :=
  { selectedModel with
    fullMomentumEquationGovernsFlowAt := fun _ _ _ => False }
def changedAdherence :=
  { selectedModel with fluidAdheresToBoundaryAt := fun _ _ _ => False }
def changedWallMatch :=
  { selectedModel with
    tangentialVelocityMatchesWallAt := fun _ _ _ => False }
def changedThinness :=
  { selectedModel with transitionLayerThinAt := fun _ _ _ _ => False }
def changedScaling :=
  { selectedModel with thicknessScalesWithFrictionAt := fun _ _ _ => False }
def changedNormalOrder :=
  { selectedModel with normalVelocityLowerOrderAt := fun _ _ _ => False }
def changedPressureNegligibility :=
  { selectedModel with
    transversePressureDifferenceNegligibleAt := fun _ _ => False }
def changedPressureInheritance :=
  { selectedModel with outerPressureImposedOnLayerAt := fun _ _ _ => False }
def changedMomentumReduction :=
  { selectedModel with
    reductionYieldsMomentumEquationAt := fun _ _ _ _ => False }
def changedContinuityReduction :=
  { selectedModel with
    reductionYieldsContinuityEquationAt := fun _ _ _ _ => False }
def changedCoupling :=
  { selectedModel with reducedEquationsCoupledAt := fun _ _ _ _ => False }

def mutateSelectedData : SelectedDataComponent ->
    ThinViscousBoundaryLayerReductionModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .fluid => changedFluid
  | .fullFlow => changedFullFlow
  | .layerFlow => changedLayerFlow
  | .boundary => changedBoundary
  | .layer => changedLayer
  | .fullMomentumEquation => changedFullMomentum
  | .incompressibilityEquation => changedIncompressibility
  | .reducedMomentumEquation => changedReducedMomentum
  | .reducedContinuityEquation => changedReducedContinuity
  | .outerPressure => changedOuterPressure
  | .wallVelocity => changedWallVelocity
  | .scaledNormalVelocity => changedNormalVelocity
  | .friction => changedFriction
  | .thickness => changedThickness
  | .regime => changedRegime

inductive RelationFamily where
  | governingEquation
  | adherence
  | wallMatch
  | thinness
  | thicknessScaling
  | normalVelocityOrder
  | transversePressure
  | outerPressure
  | momentumReduction
  | continuityReduction
  | coupling
deriving DecidableEq, Repr

def mutateRelation : RelationFamily ->
    ThinViscousBoundaryLayerReductionModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .governingEquation => changedGoverningEquation
  | .adherence => changedAdherence
  | .wallMatch => changedWallMatch
  | .thinness => changedThinness
  | .thicknessScaling => changedScaling
  | .normalVelocityOrder => changedNormalOrder
  | .transversePressure => changedPressureNegligibility
  | .outerPressure => changedPressureInheritance
  | .momentumReduction => changedMomentumReduction
  | .continuityReduction => changedContinuityReduction
  | .coupling => changedCoupling

theorem all_twenty_six_model_components_are_observable :
    selectedContext.SelectedSemanticsAt selectedModel ∧
      (∀ component,
        ¬selectedContext.SelectedSemanticsAt
          (mutateSelectedData component)) ∧
      ∀ relation,
        ¬selectedContext.SelectedSemanticsAt (mutateRelation relation) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro component
    cases component <;>
      simp [ThinViscousBoundaryLayerReductionContext.SelectedSemanticsAt,
        mutateSelectedData, changedFluid, changedFullFlow, changedLayerFlow,
        changedBoundary, changedLayer, changedFullMomentum,
        changedIncompressibility, changedReducedMomentum,
        changedReducedContinuity, changedOuterPressure, changedWallVelocity,
        changedNormalVelocity, changedFriction, changedThickness, changedRegime,
        selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt]
  · intro relation
    cases relation
    · intro selected
      have changed := congrArg
        (fun model =>
          model.fullMomentumEquationGovernsFlowAt false false false) selected
      simp [mutateRelation, changedGoverningEquation, selectedModel,
        selectedContext, ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model => model.fluidAdheresToBoundaryAt false false false) selected
      simp [mutateRelation, changedAdherence, selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model =>
          model.tangentialVelocityMatchesWallAt false false false) selected
      simp [mutateRelation, changedWallMatch, selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model => model.transitionLayerThinAt true false true false) selected
      simp [mutateRelation, changedThinness, selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model =>
          model.thicknessScalesWithFrictionAt true false false) selected
      simp [mutateRelation, changedScaling, selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model => model.normalVelocityLowerOrderAt true false false) selected
      simp [mutateRelation, changedNormalOrder, selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model =>
          model.transversePressureDifferenceNegligibleAt true false) selected
      simp [mutateRelation, changedPressureNegligibility, selectedModel,
        selectedContext, ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model => model.outerPressureImposedOnLayerAt false true false)
          selected
      simp [mutateRelation, changedPressureInheritance, selectedModel,
        selectedContext, ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model =>
          model.reductionYieldsMomentumEquationAt false true true false)
            selected
      simp [mutateRelation, changedMomentumReduction, selectedModel,
        selectedContext, ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model =>
          model.reductionYieldsContinuityEquationAt false true true false)
            selected
      simp [mutateRelation, changedContinuityReduction, selectedModel,
        selectedContext, ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed
    · intro selected
      have changed := congrArg
        (fun model => model.reducedEquationsCoupledAt true true true false)
          selected
      simp [mutateRelation, changedCoupling, selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt] at changed

theorem selected_model_realizes_nonvacuous_boundary_layer_reduction :
    selectedContext.EstablishedReductionAt selectedModel ∧
      selectedModel.NonvacuousThinViscousBoundaryLayerReductionAt ∧
        selectedModel.fullFlow ≠ selectedModel.layerFlow ∧
          selectedModel.fullMomentumEquation ≠
              selectedModel.reducedMomentumEquation ∧
            selectedModel.incompressibilityEquation ≠
                selectedModel.reducedContinuityEquation ∧
              selectedModel.wallVelocity ≠
                selectedModel.scaledNormalVelocity := by
  have established : selectedContext.EstablishedReductionAt selectedModel := by
    simp [ThinViscousBoundaryLayerReductionContext.EstablishedReductionAt,
      ThinViscousBoundaryLayerReductionContext.SelectedSemanticsAt,
      ThinViscousBoundaryLayerReductionModel.NonvacuousThinViscousBoundaryLayerReductionAt,
      selectedModel, selectedContext,
      ThinViscousBoundaryLayerReductionContext.selectedModel,
      ThinViscousBoundaryLayerReductionContext.modelAt]
  exact
    ⟨established,
      selectedContext
        |>.established_reduction_exhibits_nonvacuous_boundary_layer_route
          established,
      by simp [selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt],
      by simp [selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt],
      by simp [selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt],
      by simp [selectedModel, selectedContext,
        ThinViscousBoundaryLayerReductionContext.selectedModel,
        ThinViscousBoundaryLayerReductionContext.modelAt]⟩

theorem all_fifteen_selected_boundary_layer_data_change_route_used_semantics
    (component : SelectedDataComponent) :
    selectedModel.NonvacuousThinViscousBoundaryLayerReductionAt ∧
      ¬(mutateSelectedData component
        |>.NonvacuousThinViscousBoundaryLayerReductionAt) := by
  refine
    ⟨selected_model_realizes_nonvacuous_boundary_layer_reduction.2.1, ?_⟩
  cases component <;>
    simp [ThinViscousBoundaryLayerReductionModel.NonvacuousThinViscousBoundaryLayerReductionAt,
      mutateSelectedData, changedFluid, changedFullFlow, changedLayerFlow,
      changedBoundary, changedLayer, changedFullMomentum,
      changedIncompressibility, changedReducedMomentum,
      changedReducedContinuity, changedOuterPressure, changedWallVelocity,
      changedNormalVelocity, changedFriction, changedThickness, changedRegime,
      selectedModel, selectedContext,
      ThinViscousBoundaryLayerReductionContext.selectedModel,
      ThinViscousBoundaryLayerReductionContext.modelAt]

theorem all_eleven_boundary_layer_relations_change_route_used_semantics
    (relation : RelationFamily) :
    selectedModel.NonvacuousThinViscousBoundaryLayerReductionAt ∧
      ¬(mutateRelation relation
        |>.NonvacuousThinViscousBoundaryLayerReductionAt) := by
  refine
    ⟨selected_model_realizes_nonvacuous_boundary_layer_reduction.2.1, ?_⟩
  cases relation <;>
    simp [ThinViscousBoundaryLayerReductionModel.NonvacuousThinViscousBoundaryLayerReductionAt,
      mutateRelation, changedGoverningEquation, changedAdherence,
      changedWallMatch, changedThinness, changedScaling, changedNormalOrder,
      changedPressureNegligibility, changedPressureInheritance,
      changedMomentumReduction, changedContinuityReduction, changedCoupling,
      selectedModel, selectedContext,
      ThinViscousBoundaryLayerReductionContext.selectedModel,
      ThinViscousBoundaryLayerReductionContext.modelAt]

end ModelSensitivity

namespace Countermodels

noncomputable def smallFrictionWithWallContrast :
    BoundaryLayerFrictionContrastReadout where
  frictionValue := 1 / 100
  layerThicknessValue := 1 / 10
  wallVelocityJumpValue := 1
  outerSecondDerivativeValue := 1
  outerViscousEffectValue := 1 / 100
  wallViscousEffectValue := 1
  negligibilityToleranceValue := 1 / 100
  globalFlowDifferenceValue := 1

theorem small_friction_can_be_outer_negligible_but_wall_significant :
    smallFrictionWithWallContrast.HasSmallFrictionLayerContrastAt /\
      ¬smallFrictionWithWallContrast.HasGloballyNegligibleFrictionAt := by
  norm_num [smallFrictionWithWallContrast,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalBoundaryLayerSource where
  | prandtl1904
  | blasius1908
deriving DecidableEq, Repr

inductive PhysicalBoundaryLayerSourceDerivation where
  | originalShortWallSystematicOmission
  | importedPrandtlProgramAndIndependentOrderCounting
deriving DecidableEq, Repr

inductive PhysicalBoundaryLayerSourceBranch where
  | prandtlSteadyPlanarReduction
  | prandtlAdversePressureSeparation
  | prandtlLocalCylinderSuction
  | blasiusImportedThinLayerOrderCounting
  | blasiusFlatPlateSimilarity
  | blasiusMatchedProfileTwoSidedDrag
  | blasiusTruncatedSeparationEstimate
  | blasiusImpulsiveStart
  | blasiusUniformlyAcceleratedStart
deriving DecidableEq, Repr

inductive PhysicalBoundaryLayerScopeClaim where
  | prandtlQualifiedSteadyPlanarReduction
  | prandtlAdversePressureNecessaryForSeparation
  | prandtlLocalSuctionSuppressesCylinderSeparation
  | blasiusImportedThinLayerOrderCounting
  | blasiusNormalizedFlatPlateSimilarity
  | blasiusRoundedTwoSidedFlatPlateDrag
  | blasiusQualitativeTruncatedSeparationEstimate
  | blasiusDistinctImpulsiveAndAcceleratedStarts
  | improvedSeparationApproximation
  | rigorousUniformZeroViscosityLimit
  | globallyInviscidFlowAtZeroFriction
  | adversePressureSufficientForSeparation
  | suctionSuppressesSeparationAtEveryBoundary
  | identicalNormalCurvatureTreatment
  | roundedDragCoefficientIsExactProfileConstant
  | dragLawForEveryBodyGeometry
  | exactSeparatedWakePrediction
  | universalConvergenceOfAllMatchedSeries
  | universalTwelvePercentSeparationOffset
  | viscosityIndependentThicknessAndDrag
deriving DecidableEq, Repr

/-- Source-valued fluid-mechanics audit data outside the common reduction. -/
structure PhysicalBoundaryLayerSourceReadout where
  source : PhysicalBoundaryLayerSource
  derivation : PhysicalBoundaryLayerSourceDerivation
  branch : PhysicalBoundaryLayerSourceBranch
  model :
    ThinViscousBoundaryLayerReductionModel
      BoundaryLayerFluid BoundaryLayerFlow BoundaryLayerWall
        BoundaryLayerProfile BoundaryLayerEquation BoundaryLayerPressure
          BoundaryLayerVelocity BoundaryLayerFriction BoundaryLayerThickness
            BoundaryLayerRegime
  frictionContrast : BoundaryLayerFrictionContrastReadout
  densityValue : Real
  viscosityValue : Real
  thicknessValue : Real
  wallTangentialVelocityValue : Real
  outerTangentialVelocityValue : Real
  tangentialVelocityValue : Real
  streamwiseTangentialDerivativeValue : Real
  normalVelocityValue : Real
  normalTangentialDerivativeValue : Real
  secondNormalTangentialDerivativeValue : Real
  normalNormalVelocityDerivativeValue : Real
  streamwisePressureDerivativeValue : Real
  transversePressureDifferenceValue : Real
  surfacePathLengthValue : Real
  admittedSurfacePathLengthValue : Real
  normalCurvatureContributionValue : Real
  initialVorticityValue : Real
  boundaryGeneratedVorticityValue : Real
  finalVorticityValue : Real
  adversePressureRiseValue : Real
  wallShearValue : Real
  cylinderWallShearAfterSuctionValue : Real
  outerWallShearAfterSuctionValue : Real
  removedFluidFractionValue : Real
  limitingLayerThicknessValue : Real
  profileValueAtWall : Real
  firstProfileDerivativeAtWall : Real
  farFieldProfileDerivativeValue : Real
  interiorProfileValue : Real
  interiorSecondProfileDerivativeValue : Real
  interiorThirdProfileDerivativeValue : Real
  profileConstantValue : Real
  plateWidthValue : Real
  plateLengthValue : Real
  freeStreamSpeedValue : Real
  positiveWallCoordinateValue : Real
  localWallStressValue : Real
  oneFaceDragValue : Real
  exactTwoFaceDragValue : Real
  reportedRoundedTwoFaceDragValue : Real
  pressureExpansionMaximumOrderValue : Nat
  reducedSeparationRootValue : Real
  separationOffsetFractionValue : Real
  initialBodySpeedValue : Real
  finalBodySpeedValue : Real
  startDurationValue : Real
  bodyAccelerationValue : Real
  originalSystematicOmissionPerformed : Bool
  importedPrandtlProgramRetained : Bool
  independentThinLayerOrderCountingPerformed : Bool
  streamlineCurvatureNeglected : Bool
  normalCurvatureContributionRetained : Bool
  streamwiseViscousDiffusionOmitted : Bool
  outerPressureInherited : Bool
  adversePressureNecessityRetained : Bool
  adversePressureSufficiencyClaimed : Bool
  suctionInterventionAvailable : Bool
  suctionInterventionPerformed : Bool
  globallySuppressedSeparationClaimed : Bool
  zeroPressureGradientFlatPlateAssumed : Bool
  nearWallPowerSeriesRetained : Bool
  farFieldAsymptoticSeriesRetained : Bool
  expansionsMatchedThroughSecondDerivative : Bool
  matchedProfileErrorBoundRetained : Bool
  firstAndThirdPressureTermsRetained : Bool
  quantitativeSeparationAccuracyEstablished : Bool
  universalSeriesConvergenceEstablished : Bool
  impulsiveInitialVelocityJump : Bool
  uniformlyAcceleratedStartRetained : Bool

def PhysicalBoundaryLayerSourceContrastAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  readout.model = physicalBoundaryLayerModel ∧
    readout.frictionContrast.HasSmallFrictionLayerContrastAt ∧
      ¬readout.frictionContrast.HasGloballyNegligibleFrictionAt ∧
        readout.viscosityValue = readout.frictionContrast.frictionValue ∧
          readout.thicknessValue =
            readout.frictionContrast.layerThicknessValue

def PhysicalPrandtlSteadyPlanarReductionAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  readout.source = .prandtl1904 ∧
    readout.derivation = .originalShortWallSystematicOmission ∧
      readout.branch = .prandtlSteadyPlanarReduction ∧
        PhysicalBoundaryLayerSourceContrastAt readout ∧
          0 < readout.densityValue ∧
            readout.wallTangentialVelocityValue = 0 ∧
              0 < readout.outerTangentialVelocityValue ∧
                readout.surfacePathLengthValue ≤
                    readout.admittedSurfacePathLengthValue ∧
                  readout.transversePressureDifferenceValue = 0 ∧
                    readout.outerPressureInherited = true ∧
                      readout.originalSystematicOmissionPerformed = true ∧
                        readout.streamlineCurvatureNeglected = true ∧
                          readout.normalCurvatureContributionRetained = false ∧
                            readout.densityValue *
                                  (readout.tangentialVelocityValue *
                                      readout.streamwiseTangentialDerivativeValue +
                                    readout.normalVelocityValue *
                                      readout.normalTangentialDerivativeValue) +
                                readout.streamwisePressureDerivativeValue =
                              readout.viscosityValue *
                                readout.secondNormalTangentialDerivativeValue ∧
                              readout.streamwiseTangentialDerivativeValue +
                                  readout.normalNormalVelocityDerivativeValue = 0

def PhysicalPrandtlQualifiedSeparationAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  readout.source = .prandtl1904 ∧
    readout.derivation = .originalShortWallSystematicOmission ∧
      readout.branch = .prandtlAdversePressureSeparation ∧
        PhysicalBoundaryLayerSourceContrastAt readout ∧
          readout.initialVorticityValue = 0 ∧
            0 < readout.boundaryGeneratedVorticityValue ∧
              0 < readout.finalVorticityValue ∧
                0 < readout.adversePressureRiseValue ∧
                  readout.wallShearValue = 0 ∧
                    readout.adversePressureNecessityRetained = true ∧
                      readout.adversePressureSufficiencyClaimed = false ∧
                        readout.limitingLayerThicknessValue = 0 ∧
                          0 < readout.frictionContrast.globalFlowDifferenceValue

def PhysicalPrandtlLocalSuctionAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  readout.source = .prandtl1904 ∧
    readout.derivation = .originalShortWallSystematicOmission ∧
      readout.branch = .prandtlLocalCylinderSuction ∧
        PhysicalBoundaryLayerSourceContrastAt readout ∧
          readout.suctionInterventionAvailable = true ∧
            readout.suctionInterventionPerformed = true ∧
              0 < readout.removedFluidFractionValue ∧
                readout.removedFluidFractionValue < 1 ∧
                  readout.cylinderWallShearAfterSuctionValue ≠ 0 ∧
                    readout.outerWallShearAfterSuctionValue = 0 ∧
                      readout.globallySuppressedSeparationClaimed = false

def PhysicalBlasiusImportedOrderPremisesAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  readout.source = .blasius1908 ∧
    readout.derivation =
        .importedPrandtlProgramAndIndependentOrderCounting ∧
      PhysicalBoundaryLayerSourceContrastAt readout ∧
        readout.importedPrandtlProgramRetained = true ∧
          readout.independentThinLayerOrderCountingPerformed = true ∧
            readout.streamwiseViscousDiffusionOmitted = true ∧
              readout.outerPressureInherited = true ∧
                readout.streamlineCurvatureNeglected = false ∧
                  readout.normalCurvatureContributionRetained = true ∧
                    readout.normalCurvatureContributionValue ≠ 0

def PhysicalBlasiusThinLayerOrderCountingAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  PhysicalBlasiusImportedOrderPremisesAt readout ∧
    readout.branch = .blasiusImportedThinLayerOrderCounting ∧
      readout.wallTangentialVelocityValue = 0 ∧
        readout.normalVelocityValue = readout.thicknessValue ∧
          readout.transversePressureDifferenceValue = 0

def PhysicalBlasiusFlatPlateSimilarityAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  PhysicalBlasiusImportedOrderPremisesAt readout ∧
    readout.branch = .blasiusFlatPlateSimilarity ∧
      readout.zeroPressureGradientFlatPlateAssumed = true ∧
        readout.streamwisePressureDerivativeValue = 0 ∧
          readout.profileValueAtWall = 0 ∧
            readout.firstProfileDerivativeAtWall = 0 ∧
              readout.farFieldProfileDerivativeValue = 2 ∧
                readout.interiorProfileValue *
                    readout.interiorSecondProfileDerivativeValue =
                  -readout.interiorThirdProfileDerivativeValue ∧
                  readout.nearWallPowerSeriesRetained = true ∧
                    readout.farFieldAsymptoticSeriesRetained = true ∧
                      readout.expansionsMatchedThroughSecondDerivative = true

def PhysicalBlasiusMatchedFlatPlateDragAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  PhysicalBlasiusImportedOrderPremisesAt readout ∧
    readout.branch = .blasiusMatchedProfileTwoSidedDrag ∧
      readout.zeroPressureGradientFlatPlateAssumed = true ∧
        readout.expansionsMatchedThroughSecondDerivative = true ∧
          readout.matchedProfileErrorBoundRetained = true ∧
            (1326 : Real) / 1000 ≤ readout.profileConstantValue ∧
              readout.profileConstantValue ≤ (1327 : Real) / 1000 ∧
                0 < readout.densityValue ∧
                  0 < readout.freeStreamSpeedValue ∧
                    0 < readout.plateWidthValue ∧
                      0 < readout.plateLengthValue ∧
                        0 < readout.positiveWallCoordinateValue ∧
                          readout.localWallStressValue =
                              readout.profileConstantValue / 4 *
                                Real.sqrt
                                  (readout.viscosityValue * readout.densityValue *
                                    readout.freeStreamSpeedValue ^ 3) /
                                  Real.sqrt readout.positiveWallCoordinateValue ∧
                            readout.oneFaceDragValue =
                                readout.profileConstantValue / 2 *
                                  readout.plateWidthValue *
                                    Real.sqrt
                                      (readout.viscosityValue *
                                        readout.densityValue *
                                          readout.plateLengthValue *
                                            readout.freeStreamSpeedValue ^ 3) ∧
                              readout.exactTwoFaceDragValue =
                                  2 * readout.oneFaceDragValue ∧
                                readout.reportedRoundedTwoFaceDragValue =
                                    (1327 : Real) / 1000 *
                                      readout.plateWidthValue *
                                        Real.sqrt
                                          (readout.viscosityValue *
                                            readout.densityValue *
                                              readout.plateLengthValue *
                                                readout.freeStreamSpeedValue ^ 3) ∧
                                  readout.exactTwoFaceDragValue <
                                    readout.reportedRoundedTwoFaceDragValue

def PhysicalBlasiusQualifiedSeparationEstimateAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  PhysicalBlasiusImportedOrderPremisesAt readout ∧
    readout.branch = .blasiusTruncatedSeparationEstimate ∧
      readout.firstAndThirdPressureTermsRetained = true ∧
        readout.pressureExpansionMaximumOrderValue = 3 ∧
          readout.reducedSeparationRootValue = 13 / 20 ∧
            (11 : Real) / 100 ≤ readout.separationOffsetFractionValue ∧
              readout.separationOffsetFractionValue ≤ (12 : Real) / 100 ∧
                readout.quantitativeSeparationAccuracyEstablished = false ∧
                  readout.universalSeriesConvergenceEstablished = false

def PhysicalBlasiusImpulsiveStartAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  PhysicalBlasiusImportedOrderPremisesAt readout ∧
    readout.branch = .blasiusImpulsiveStart ∧
      readout.initialBodySpeedValue = 0 ∧
        0 < readout.finalBodySpeedValue ∧
          readout.startDurationValue = 0 ∧
            readout.impulsiveInitialVelocityJump = true ∧
              readout.uniformlyAcceleratedStartRetained = false

def PhysicalBlasiusUniformlyAcceleratedStartAt
    (readout : PhysicalBoundaryLayerSourceReadout) : Prop :=
  PhysicalBlasiusImportedOrderPremisesAt readout ∧
    readout.branch = .blasiusUniformlyAcceleratedStart ∧
      readout.initialBodySpeedValue = 0 ∧
        0 < readout.startDurationValue ∧
          0 < readout.bodyAccelerationValue ∧
            readout.finalBodySpeedValue =
                readout.bodyAccelerationValue * readout.startDurationValue ∧
              readout.impulsiveInitialVelocityJump = false ∧
                readout.uniformlyAcceleratedStartRetained = true

def physicalPrandtlSteadyPlanarReadout : PhysicalBoundaryLayerSourceReadout where
  source := .prandtl1904
  derivation := .originalShortWallSystematicOmission
  branch := .prandtlSteadyPlanarReduction
  model := physicalBoundaryLayerModel
  frictionContrast := smallFrictionWithWallContrast
  densityValue := 1
  viscosityValue := 1 / 100
  thicknessValue := 1 / 10
  wallTangentialVelocityValue := 0
  outerTangentialVelocityValue := 1
  tangentialVelocityValue := 1
  streamwiseTangentialDerivativeValue := 1
  normalVelocityValue := 1 / 10
  normalTangentialDerivativeValue := 10
  secondNormalTangentialDerivativeValue := 300
  normalNormalVelocityDerivativeValue := -1
  streamwisePressureDerivativeValue := 1
  transversePressureDifferenceValue := 0
  surfacePathLengthValue := 1 / 2
  admittedSurfacePathLengthValue := 1
  normalCurvatureContributionValue := 0
  initialVorticityValue := 0
  boundaryGeneratedVorticityValue := 1
  finalVorticityValue := 1
  adversePressureRiseValue := 1
  wallShearValue := 0
  cylinderWallShearAfterSuctionValue := 1
  outerWallShearAfterSuctionValue := 0
  removedFluidFractionValue := 1 / 10
  limitingLayerThicknessValue := 0
  profileValueAtWall := 0
  firstProfileDerivativeAtWall := 0
  farFieldProfileDerivativeValue := 2
  interiorProfileValue := 1
  interiorSecondProfileDerivativeValue := 1
  interiorThirdProfileDerivativeValue := -1
  profileConstantValue := 6633 / 5000
  plateWidthValue := 1
  plateLengthValue := 1
  freeStreamSpeedValue := 1
  positiveWallCoordinateValue := 1
  localWallStressValue := 6633 / 400000
  oneFaceDragValue := 6633 / 200000
  exactTwoFaceDragValue := 6633 / 100000
  reportedRoundedTwoFaceDragValue := 1327 / 20000
  pressureExpansionMaximumOrderValue := 3
  reducedSeparationRootValue := 13 / 20
  separationOffsetFractionValue := 3 / 25
  initialBodySpeedValue := 0
  finalBodySpeedValue := 1
  startDurationValue := 0
  bodyAccelerationValue := 0
  originalSystematicOmissionPerformed := true
  importedPrandtlProgramRetained := false
  independentThinLayerOrderCountingPerformed := false
  streamlineCurvatureNeglected := true
  normalCurvatureContributionRetained := false
  streamwiseViscousDiffusionOmitted := true
  outerPressureInherited := true
  adversePressureNecessityRetained := true
  adversePressureSufficiencyClaimed := false
  suctionInterventionAvailable := true
  suctionInterventionPerformed := false
  globallySuppressedSeparationClaimed := false
  zeroPressureGradientFlatPlateAssumed := false
  nearWallPowerSeriesRetained := false
  farFieldAsymptoticSeriesRetained := false
  expansionsMatchedThroughSecondDerivative := false
  matchedProfileErrorBoundRetained := false
  firstAndThirdPressureTermsRetained := false
  quantitativeSeparationAccuracyEstablished := false
  universalSeriesConvergenceEstablished := false
  impulsiveInitialVelocityJump := false
  uniformlyAcceleratedStartRetained := false

def physicalPrandtlSeparationReadout :=
  { physicalPrandtlSteadyPlanarReadout with
    branch := .prandtlAdversePressureSeparation }

def physicalPrandtlSuctionReadout :=
  { physicalPrandtlSteadyPlanarReadout with
    branch := .prandtlLocalCylinderSuction
    suctionInterventionPerformed := true }

def physicalBlasiusFrictionContrast : BoundaryLayerFrictionContrastReadout where
  frictionValue := 1 / 400
  layerThicknessValue := 1 / 20
  wallVelocityJumpValue := 2
  outerSecondDerivativeValue := 1
  outerViscousEffectValue := 1 / 400
  wallViscousEffectValue := 2
  negligibilityToleranceValue := 1 / 200
  globalFlowDifferenceValue := 2

def physicalBlasiusOrderCountingReadout :=
  { physicalPrandtlSteadyPlanarReadout with
    source := .blasius1908
    derivation := .importedPrandtlProgramAndIndependentOrderCounting
    branch := .blasiusImportedThinLayerOrderCounting
    frictionContrast := physicalBlasiusFrictionContrast
    viscosityValue := 1 / 400
    thicknessValue := 1 / 20
    normalVelocityValue := 1 / 20
    normalCurvatureContributionValue := 1
    importedPrandtlProgramRetained := true
    independentThinLayerOrderCountingPerformed := true
    streamlineCurvatureNeglected := false
    normalCurvatureContributionRetained := true }

def physicalBlasiusSimilarityReadout :=
  { physicalBlasiusOrderCountingReadout with
    branch := .blasiusFlatPlateSimilarity
    streamwisePressureDerivativeValue := 0
    zeroPressureGradientFlatPlateAssumed := true
    nearWallPowerSeriesRetained := true
    farFieldAsymptoticSeriesRetained := true
    expansionsMatchedThroughSecondDerivative := true }

def physicalBlasiusDragReadout :=
  { physicalBlasiusSimilarityReadout with
    branch := .blasiusMatchedProfileTwoSidedDrag
    matchedProfileErrorBoundRetained := true }

def physicalBlasiusAlternateFrictionContrast :
    BoundaryLayerFrictionContrastReadout where
  frictionValue := 1 / 100
  layerThicknessValue := 1 / 10
  wallVelocityJumpValue := 2
  outerSecondDerivativeValue := 1
  outerViscousEffectValue := 1 / 100
  wallViscousEffectValue := 2
  negligibilityToleranceValue := 1 / 50
  globalFlowDifferenceValue := 2

def physicalBlasiusAlternateViscosityDragReadout :=
  { physicalBlasiusDragReadout with
    frictionContrast := physicalBlasiusAlternateFrictionContrast
    viscosityValue := 1 / 100
    thicknessValue := 1 / 10
    localWallStressValue := 6633 / 200000
    oneFaceDragValue := 6633 / 100000
    exactTwoFaceDragValue := 6633 / 50000
    reportedRoundedTwoFaceDragValue := 1327 / 10000 }

def physicalBlasiusSeparationReadout :=
  { physicalBlasiusOrderCountingReadout with
    branch := .blasiusTruncatedSeparationEstimate
    firstAndThirdPressureTermsRetained := true }

def physicalBlasiusImpulsiveStartReadout :=
  { physicalBlasiusOrderCountingReadout with
    branch := .blasiusImpulsiveStart
    impulsiveInitialVelocityJump := true }

def physicalBlasiusAcceleratedStartReadout :=
  { physicalBlasiusOrderCountingReadout with
    branch := .blasiusUniformlyAcceleratedStart
    startDurationValue := 1
    bodyAccelerationValue := 1
    uniformlyAcceleratedStartRetained := true }

def physicalPrandtlWallAdherenceErasedControl :=
  { physicalPrandtlSteadyPlanarReadout with
    wallTangentialVelocityValue := 1 }

def physicalPrandtlShortWallPathErasedControl :=
  { physicalPrandtlSteadyPlanarReadout with
    surfacePathLengthValue := 2 }

def physicalPrandtlSystematicOmissionErasedControl :=
  { physicalPrandtlSteadyPlanarReadout with
    originalSystematicOmissionPerformed := false }

def physicalPrandtlOuterPressureInheritanceErasedControl :=
  { physicalPrandtlSteadyPlanarReadout with outerPressureInherited := false }

def physicalPrandtlTangentialMomentumErasedControl :=
  { physicalPrandtlSteadyPlanarReadout with
    secondNormalTangentialDerivativeValue := 200 }

def physicalPrandtlContinuityErasedControl :=
  { physicalPrandtlSteadyPlanarReadout with
    normalNormalVelocityDerivativeValue := 0 }

def physicalPrandtlCurvatureTreatmentConflatedControl :=
  { physicalPrandtlSteadyPlanarReadout with
    streamlineCurvatureNeglected := false
    normalCurvatureContributionRetained := true }

def physicalPrandtlBoundaryVorticityErasedControl :=
  { physicalPrandtlSeparationReadout with
    boundaryGeneratedVorticityValue := 0 }

def physicalPrandtlAdversePressureErasedControl :=
  { physicalPrandtlSeparationReadout with adversePressureRiseValue := 0 }

def physicalPrandtlAdversePressureSufficiencyClaimedControl :=
  { physicalPrandtlSeparationReadout with
    adversePressureSufficiencyClaimed := true }

def physicalPrandtlWallShearOnsetErasedControl :=
  { physicalPrandtlSeparationReadout with wallShearValue := 1 }

def physicalPrandtlGlobalFlowChangeErasedControl :=
  { physicalPrandtlSeparationReadout with
    frictionContrast :=
      { smallFrictionWithWallContrast with globalFlowDifferenceValue := 0 } }

def physicalPrandtlSuctionPerformanceErasedControl :=
  { physicalPrandtlSuctionReadout with suctionInterventionPerformed := false }

def physicalPrandtlSuctionRemovalErasedControl :=
  { physicalPrandtlSuctionReadout with removedFluidFractionValue := 0 }

def physicalPrandtlOuterWallSeparationErasedControl :=
  { physicalPrandtlSuctionReadout with
    outerWallShearAfterSuctionValue := 1 }

def physicalPrandtlGlobalSuctionSuppressionClaimedControl :=
  { physicalPrandtlSuctionReadout with
    globallySuppressedSeparationClaimed := true }

def physicalBlasiusImportedProgramErasedControl :=
  { physicalBlasiusOrderCountingReadout with
    importedPrandtlProgramRetained := false }

def physicalBlasiusIndependentOrderCountingErasedControl :=
  { physicalBlasiusOrderCountingReadout with
    independentThinLayerOrderCountingPerformed := false }

def physicalBlasiusCurvatureContributionErasedControl :=
  { physicalBlasiusOrderCountingReadout with
    normalCurvatureContributionValue := 0 }

def physicalBlasiusLowerOrderNormalVelocityErasedControl :=
  { physicalBlasiusOrderCountingReadout with normalVelocityValue := 1 }

def physicalBlasiusFlatPlatePressureGradientErasedControl :=
  { physicalBlasiusSimilarityReadout with
    streamwisePressureDerivativeValue := 1 }

def physicalBlasiusProfileEquationErasedControl :=
  { physicalBlasiusSimilarityReadout with
    interiorThirdProfileDerivativeValue := 0 }

def physicalBlasiusFarFieldNormalizationConflatedControl :=
  { physicalBlasiusSimilarityReadout with
    farFieldProfileDerivativeValue := 1 }

def physicalBlasiusNearWallSeriesErasedControl :=
  { physicalBlasiusSimilarityReadout with nearWallPowerSeriesRetained := false }

def physicalBlasiusFarFieldSeriesErasedControl :=
  { physicalBlasiusSimilarityReadout with
    farFieldAsymptoticSeriesRetained := false }

def physicalBlasiusSecondDerivativeMatchingErasedControl :=
  { physicalBlasiusSimilarityReadout with
    expansionsMatchedThroughSecondDerivative := false }

def physicalBlasiusProfileConstantBracketErasedControl :=
  { physicalBlasiusDragReadout with profileConstantValue := 13 / 10 }

def physicalBlasiusMatchedErrorBoundErasedControl :=
  { physicalBlasiusDragReadout with matchedProfileErrorBoundRetained := false }

def physicalBlasiusWallStressCoefficientErasedControl :=
  { physicalBlasiusDragReadout with localWallStressValue := 0 }

def physicalBlasiusOneFaceDragErasedControl :=
  { physicalBlasiusDragReadout with oneFaceDragValue := 0 }

def physicalBlasiusTwoFacesConflatedControl :=
  { physicalBlasiusDragReadout with
    exactTwoFaceDragValue := 6633 / 200000 }

def physicalBlasiusRoundedDragClaimedExactControl :=
  { physicalBlasiusDragReadout with
    reportedRoundedTwoFaceDragValue := 6633 / 100000 }

def physicalBlasiusPressureTruncationErasedControl :=
  { physicalBlasiusSeparationReadout with
    firstAndThirdPressureTermsRetained := false }

def physicalBlasiusSeparationRootErasedControl :=
  { physicalBlasiusSeparationReadout with reducedSeparationRootValue := 1 }

def physicalBlasiusSeparationAccuracyClaimedControl :=
  { physicalBlasiusSeparationReadout with
    quantitativeSeparationAccuracyEstablished := true }

def physicalBlasiusUniversalConvergenceClaimedControl :=
  { physicalBlasiusSeparationReadout with
    universalSeriesConvergenceEstablished := true }

def physicalBlasiusImpulsiveDurationConflatedControl :=
  { physicalBlasiusImpulsiveStartReadout with startDurationValue := 1 }

def physicalBlasiusUniformAccelerationErasedControl :=
  { physicalBlasiusAcceleratedStartReadout with bodyAccelerationValue := 0 }

def physicalBoundaryLayerPossibility :
    PossibilityStatusContext
      PhysicalBoundaryLayerScopeClaim PhysicalBoundaryLayerSource where
  consideredPossibleAt
    | .improvedSeparationApproximation, .blasius1908 => True
    | .rigorousUniformZeroViscosityLimit, .prandtl1904 => True
    | .rigorousUniformZeroViscosityLimit, .blasius1908 => True
    | _, _ => False

def physicalBoundaryLayerEstablishment :
    EstablishmentStatusContext
      PhysicalBoundaryLayerScopeClaim PhysicalBoundaryLayerSource where
  establishedAt
    | .prandtlQualifiedSteadyPlanarReduction, .prandtl1904 => True
    | .prandtlAdversePressureNecessaryForSeparation, .prandtl1904 => True
    | .prandtlLocalSuctionSuppressesCylinderSeparation,
        .prandtl1904 => True
    | .blasiusImportedThinLayerOrderCounting, .blasius1908 => True
    | .blasiusNormalizedFlatPlateSimilarity, .blasius1908 => True
    | .blasiusRoundedTwoSidedFlatPlateDrag, .blasius1908 => True
    | .blasiusQualitativeTruncatedSeparationEstimate, .blasius1908 => True
    | .blasiusDistinctImpulsiveAndAcceleratedStarts, .blasius1908 => True
    | _, _ => False

theorem physical_prandtl_steady_planar_wall_layer_and_equations_are_nonvacuous :
    PhysicalPrandtlSteadyPlanarReductionAt physicalPrandtlSteadyPlanarReadout ∧
      physicalPrandtlSteadyPlanarReadout.viscosityValue = 1 / 100 ∧
        physicalPrandtlSteadyPlanarReadout.thicknessValue = 1 / 10 ∧
          physicalPrandtlSteadyPlanarReadout.streamwisePressureDerivativeValue = 1 := by
  norm_num [PhysicalPrandtlSteadyPlanarReductionAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalPrandtlSteadyPlanarReadout,
    smallFrictionWithWallContrast,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]
  all_goals rfl

theorem physical_prandtl_separation_retains_vorticity_and_singular_global_effect :
    PhysicalPrandtlQualifiedSeparationAt physicalPrandtlSeparationReadout ∧
      physicalPrandtlSeparationReadout.initialVorticityValue = 0 ∧
        physicalPrandtlSeparationReadout.finalVorticityValue = 1 ∧
          physicalPrandtlSeparationReadout.limitingLayerThicknessValue = 0 ∧
            physicalPrandtlSeparationReadout.frictionContrast.globalFlowDifferenceValue = 1 := by
  norm_num [PhysicalPrandtlQualifiedSeparationAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalPrandtlSeparationReadout,
    physicalPrandtlSteadyPlanarReadout, smallFrictionWithWallContrast,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem physical_prandtl_suction_suppresses_one_boundary_but_not_the_other :
    PhysicalPrandtlLocalSuctionAt physicalPrandtlSuctionReadout ∧
      physicalPrandtlSuctionReadout.removedFluidFractionValue = 1 / 10 ∧
        physicalPrandtlSuctionReadout.cylinderWallShearAfterSuctionValue = 1 ∧
          physicalPrandtlSuctionReadout.outerWallShearAfterSuctionValue = 0 := by
  norm_num [PhysicalPrandtlLocalSuctionAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalPrandtlSuctionReadout,
    physicalPrandtlSteadyPlanarReadout, smallFrictionWithWallContrast,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem physical_blasius_imported_program_and_retained_curvature_are_nonvacuous :
    PhysicalBlasiusThinLayerOrderCountingAt physicalBlasiusOrderCountingReadout ∧
      physicalBlasiusOrderCountingReadout.viscosityValue = 1 / 400 ∧
        physicalBlasiusOrderCountingReadout.thicknessValue = 1 / 20 ∧
          physicalBlasiusOrderCountingReadout.normalCurvatureContributionValue = 1 := by
  norm_num [PhysicalBlasiusThinLayerOrderCountingAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalBlasiusOrderCountingReadout,
    physicalBlasiusFrictionContrast, physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem physical_blasius_similarity_retains_its_original_far_field_normalization :
    PhysicalBlasiusFlatPlateSimilarityAt physicalBlasiusSimilarityReadout ∧
      physicalBlasiusSimilarityReadout.profileValueAtWall = 0 ∧
        physicalBlasiusSimilarityReadout.firstProfileDerivativeAtWall = 0 ∧
          physicalBlasiusSimilarityReadout.farFieldProfileDerivativeValue = 2 := by
  norm_num [PhysicalBlasiusFlatPlateSimilarityAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalBlasiusSimilarityReadout,
    physicalBlasiusOrderCountingReadout, physicalBlasiusFrictionContrast,
    physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem physical_blasius_matched_drag_distinguishes_exact_and_rounded_two_faces :
    PhysicalBlasiusMatchedFlatPlateDragAt physicalBlasiusDragReadout ∧
      physicalBlasiusDragReadout.profileConstantValue = 6633 / 5000 ∧
        physicalBlasiusDragReadout.exactTwoFaceDragValue =
            2 * physicalBlasiusDragReadout.oneFaceDragValue ∧
          physicalBlasiusDragReadout.exactTwoFaceDragValue <
            physicalBlasiusDragReadout.reportedRoundedTwoFaceDragValue := by
  have squareRootFourHundred : Real.sqrt (400 : Real) = 20 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [PhysicalBlasiusMatchedFlatPlateDragAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalBlasiusDragReadout,
    physicalBlasiusSimilarityReadout, physicalBlasiusOrderCountingReadout,
    physicalBlasiusFrictionContrast, physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt,
    squareRootFourHundred]

theorem physical_blasius_separation_root_and_offset_are_explicitly_approximate :
    PhysicalBlasiusQualifiedSeparationEstimateAt
        physicalBlasiusSeparationReadout ∧
      physicalBlasiusSeparationReadout.reducedSeparationRootValue = 13 / 20 ∧
        physicalBlasiusSeparationReadout.separationOffsetFractionValue = 3 / 25 ∧
          physicalBlasiusSeparationReadout.quantitativeSeparationAccuracyEstablished =
            false := by
  norm_num [PhysicalBlasiusQualifiedSeparationEstimateAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalBlasiusSeparationReadout,
    physicalBlasiusOrderCountingReadout, physicalBlasiusFrictionContrast,
    physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem physical_blasius_impulsive_and_accelerated_starts_are_distinct :
    PhysicalBlasiusImpulsiveStartAt physicalBlasiusImpulsiveStartReadout ∧
      PhysicalBlasiusUniformlyAcceleratedStartAt
          physicalBlasiusAcceleratedStartReadout ∧
        physicalBlasiusImpulsiveStartReadout.startDurationValue = 0 ∧
          physicalBlasiusAcceleratedStartReadout.startDurationValue = 1 := by
  norm_num [PhysicalBlasiusImpulsiveStartAt,
    PhysicalBlasiusUniformlyAcceleratedStartAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt, physicalBlasiusImpulsiveStartReadout,
    physicalBlasiusAcceleratedStartReadout, physicalBlasiusOrderCountingReadout,
    physicalBlasiusFrictionContrast, physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem physical_blasius_reduced_onset_does_not_erase_viscosity_dependent_drag :
    PhysicalBlasiusMatchedFlatPlateDragAt physicalBlasiusDragReadout ∧
      PhysicalBlasiusMatchedFlatPlateDragAt
          physicalBlasiusAlternateViscosityDragReadout ∧
        physicalBlasiusDragReadout.reducedSeparationRootValue =
            physicalBlasiusAlternateViscosityDragReadout.reducedSeparationRootValue ∧
          physicalBlasiusDragReadout.thicknessValue ≠
              physicalBlasiusAlternateViscosityDragReadout.thicknessValue ∧
            physicalBlasiusDragReadout.exactTwoFaceDragValue ≠
              physicalBlasiusAlternateViscosityDragReadout.exactTwoFaceDragValue := by
  have squareRootFourHundred : Real.sqrt (400 : Real) = 20 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have squareRootOneHundred : Real.sqrt (100 : Real) = 10 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [PhysicalBlasiusMatchedFlatPlateDragAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalBlasiusAlternateViscosityDragReadout,
    physicalBlasiusAlternateFrictionContrast,
    physicalBlasiusDragReadout, physicalBlasiusSimilarityReadout,
    physicalBlasiusOrderCountingReadout, physicalBlasiusFrictionContrast,
    physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt,
    squareRootFourHundred, squareRootOneHundred]

theorem prandtl_wall_path_pressure_equations_and_curvature_are_independent :
    PhysicalPrandtlSteadyPlanarReductionAt physicalPrandtlSteadyPlanarReadout ∧
      ¬PhysicalPrandtlSteadyPlanarReductionAt
          physicalPrandtlWallAdherenceErasedControl ∧
        ¬PhysicalPrandtlSteadyPlanarReductionAt
            physicalPrandtlShortWallPathErasedControl ∧
          ¬PhysicalPrandtlSteadyPlanarReductionAt
              physicalPrandtlSystematicOmissionErasedControl ∧
            ¬PhysicalPrandtlSteadyPlanarReductionAt
                physicalPrandtlOuterPressureInheritanceErasedControl ∧
              ¬PhysicalPrandtlSteadyPlanarReductionAt
                  physicalPrandtlTangentialMomentumErasedControl ∧
                ¬PhysicalPrandtlSteadyPlanarReductionAt
                    physicalPrandtlContinuityErasedControl ∧
                  ¬PhysicalPrandtlSteadyPlanarReductionAt
                    physicalPrandtlCurvatureTreatmentConflatedControl := by
  norm_num [PhysicalPrandtlSteadyPlanarReductionAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalPrandtlWallAdherenceErasedControl,
    physicalPrandtlShortWallPathErasedControl,
    physicalPrandtlSystematicOmissionErasedControl,
    physicalPrandtlOuterPressureInheritanceErasedControl,
    physicalPrandtlTangentialMomentumErasedControl,
    physicalPrandtlContinuityErasedControl,
    physicalPrandtlCurvatureTreatmentConflatedControl,
    physicalPrandtlSteadyPlanarReadout, smallFrictionWithWallContrast,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]
  constructor
  · rfl
  · change (3 : Real) ≠ 2
    norm_num

theorem prandtl_vorticity_pressure_necessity_and_global_limit_are_independent :
    PhysicalPrandtlQualifiedSeparationAt physicalPrandtlSeparationReadout ∧
      ¬PhysicalPrandtlQualifiedSeparationAt
          physicalPrandtlBoundaryVorticityErasedControl ∧
        ¬PhysicalPrandtlQualifiedSeparationAt
            physicalPrandtlAdversePressureErasedControl ∧
          ¬PhysicalPrandtlQualifiedSeparationAt
              physicalPrandtlAdversePressureSufficiencyClaimedControl ∧
            ¬PhysicalPrandtlQualifiedSeparationAt
                physicalPrandtlWallShearOnsetErasedControl ∧
              ¬PhysicalPrandtlQualifiedSeparationAt
                physicalPrandtlGlobalFlowChangeErasedControl := by
  norm_num [PhysicalPrandtlQualifiedSeparationAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalPrandtlBoundaryVorticityErasedControl,
    physicalPrandtlAdversePressureErasedControl,
    physicalPrandtlAdversePressureSufficiencyClaimedControl,
    physicalPrandtlWallShearOnsetErasedControl,
    physicalPrandtlGlobalFlowChangeErasedControl,
    physicalPrandtlSeparationReadout, physicalPrandtlSteadyPlanarReadout,
    smallFrictionWithWallContrast,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem prandtl_suction_performance_and_local_boundary_scope_are_independent :
    PhysicalPrandtlLocalSuctionAt physicalPrandtlSuctionReadout ∧
      ¬PhysicalPrandtlLocalSuctionAt
          physicalPrandtlSuctionPerformanceErasedControl ∧
        ¬PhysicalPrandtlLocalSuctionAt
            physicalPrandtlSuctionRemovalErasedControl ∧
          ¬PhysicalPrandtlLocalSuctionAt
              physicalPrandtlOuterWallSeparationErasedControl ∧
            ¬PhysicalPrandtlLocalSuctionAt
              physicalPrandtlGlobalSuctionSuppressionClaimedControl := by
  norm_num [PhysicalPrandtlLocalSuctionAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalPrandtlSuctionPerformanceErasedControl,
    physicalPrandtlSuctionRemovalErasedControl,
    physicalPrandtlOuterWallSeparationErasedControl,
    physicalPrandtlGlobalSuctionSuppressionClaimedControl,
    physicalPrandtlSuctionReadout, physicalPrandtlSteadyPlanarReadout,
    smallFrictionWithWallContrast,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem blasius_imported_program_order_counting_and_curvature_are_independent :
    PhysicalBlasiusThinLayerOrderCountingAt physicalBlasiusOrderCountingReadout ∧
      ¬PhysicalBlasiusThinLayerOrderCountingAt
          physicalBlasiusImportedProgramErasedControl ∧
        ¬PhysicalBlasiusThinLayerOrderCountingAt
            physicalBlasiusIndependentOrderCountingErasedControl ∧
          ¬PhysicalBlasiusThinLayerOrderCountingAt
              physicalBlasiusCurvatureContributionErasedControl ∧
            ¬PhysicalBlasiusThinLayerOrderCountingAt
              physicalBlasiusLowerOrderNormalVelocityErasedControl := by
  norm_num [PhysicalBlasiusThinLayerOrderCountingAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalBlasiusImportedProgramErasedControl,
    physicalBlasiusIndependentOrderCountingErasedControl,
    physicalBlasiusCurvatureContributionErasedControl,
    physicalBlasiusLowerOrderNormalVelocityErasedControl,
    physicalBlasiusOrderCountingReadout, physicalBlasiusFrictionContrast,
    physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem blasius_similarity_equation_normalization_and_matched_series_are_independent :
    PhysicalBlasiusFlatPlateSimilarityAt physicalBlasiusSimilarityReadout ∧
      ¬PhysicalBlasiusFlatPlateSimilarityAt
          physicalBlasiusFlatPlatePressureGradientErasedControl ∧
        ¬PhysicalBlasiusFlatPlateSimilarityAt
            physicalBlasiusProfileEquationErasedControl ∧
          ¬PhysicalBlasiusFlatPlateSimilarityAt
              physicalBlasiusFarFieldNormalizationConflatedControl ∧
            ¬PhysicalBlasiusFlatPlateSimilarityAt
                physicalBlasiusNearWallSeriesErasedControl ∧
              ¬PhysicalBlasiusFlatPlateSimilarityAt
                  physicalBlasiusFarFieldSeriesErasedControl ∧
                ¬PhysicalBlasiusFlatPlateSimilarityAt
                  physicalBlasiusSecondDerivativeMatchingErasedControl := by
  norm_num [PhysicalBlasiusFlatPlateSimilarityAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalBlasiusFlatPlatePressureGradientErasedControl,
    physicalBlasiusProfileEquationErasedControl,
    physicalBlasiusFarFieldNormalizationConflatedControl,
    physicalBlasiusNearWallSeriesErasedControl,
    physicalBlasiusFarFieldSeriesErasedControl,
    physicalBlasiusSecondDerivativeMatchingErasedControl,
    physicalBlasiusSimilarityReadout, physicalBlasiusOrderCountingReadout,
    physicalBlasiusFrictionContrast, physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem blasius_constant_bracket_wall_stress_face_count_and_rounding_are_independent :
    PhysicalBlasiusMatchedFlatPlateDragAt physicalBlasiusDragReadout ∧
      ¬PhysicalBlasiusMatchedFlatPlateDragAt
          physicalBlasiusProfileConstantBracketErasedControl ∧
        ¬PhysicalBlasiusMatchedFlatPlateDragAt
            physicalBlasiusMatchedErrorBoundErasedControl ∧
          ¬PhysicalBlasiusMatchedFlatPlateDragAt
              physicalBlasiusWallStressCoefficientErasedControl ∧
            ¬PhysicalBlasiusMatchedFlatPlateDragAt
                physicalBlasiusOneFaceDragErasedControl ∧
              ¬PhysicalBlasiusMatchedFlatPlateDragAt
                  physicalBlasiusTwoFacesConflatedControl ∧
                ¬PhysicalBlasiusMatchedFlatPlateDragAt
                  physicalBlasiusRoundedDragClaimedExactControl := by
  have squareRootFourHundred : Real.sqrt (400 : Real) = 20 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [PhysicalBlasiusMatchedFlatPlateDragAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalBlasiusProfileConstantBracketErasedControl,
    physicalBlasiusMatchedErrorBoundErasedControl,
    physicalBlasiusWallStressCoefficientErasedControl,
    physicalBlasiusOneFaceDragErasedControl,
    physicalBlasiusTwoFacesConflatedControl,
    physicalBlasiusRoundedDragClaimedExactControl,
    physicalBlasiusDragReadout, physicalBlasiusSimilarityReadout,
    physicalBlasiusOrderCountingReadout, physicalBlasiusFrictionContrast,
    physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt,
    squareRootFourHundred]

theorem blasius_truncation_separation_accuracy_and_start_protocols_are_independent :
    PhysicalBlasiusQualifiedSeparationEstimateAt
        physicalBlasiusSeparationReadout ∧
      ¬PhysicalBlasiusQualifiedSeparationEstimateAt
          physicalBlasiusPressureTruncationErasedControl ∧
        ¬PhysicalBlasiusQualifiedSeparationEstimateAt
            physicalBlasiusSeparationRootErasedControl ∧
          ¬PhysicalBlasiusQualifiedSeparationEstimateAt
              physicalBlasiusSeparationAccuracyClaimedControl ∧
            ¬PhysicalBlasiusQualifiedSeparationEstimateAt
                physicalBlasiusUniversalConvergenceClaimedControl ∧
              PhysicalBlasiusImpulsiveStartAt physicalBlasiusImpulsiveStartReadout ∧
                ¬PhysicalBlasiusImpulsiveStartAt
                    physicalBlasiusImpulsiveDurationConflatedControl ∧
                  PhysicalBlasiusUniformlyAcceleratedStartAt
                      physicalBlasiusAcceleratedStartReadout ∧
                    ¬PhysicalBlasiusUniformlyAcceleratedStartAt
                      physicalBlasiusUniformAccelerationErasedControl := by
  norm_num [PhysicalBlasiusQualifiedSeparationEstimateAt,
    PhysicalBlasiusImpulsiveStartAt,
    PhysicalBlasiusUniformlyAcceleratedStartAt,
    PhysicalBlasiusImportedOrderPremisesAt,
    PhysicalBoundaryLayerSourceContrastAt,
    physicalBlasiusPressureTruncationErasedControl,
    physicalBlasiusSeparationRootErasedControl,
    physicalBlasiusSeparationAccuracyClaimedControl,
    physicalBlasiusUniversalConvergenceClaimedControl,
    physicalBlasiusImpulsiveDurationConflatedControl,
    physicalBlasiusUniformAccelerationErasedControl,
    physicalBlasiusSeparationReadout, physicalBlasiusImpulsiveStartReadout,
    physicalBlasiusAcceleratedStartReadout, physicalBlasiusOrderCountingReadout,
    physicalBlasiusFrictionContrast, physicalPrandtlSteadyPlanarReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

theorem boundary_layer_source_overclaims_remain_epistemically_unestablished :
    ¬physicalBoundaryLayerEstablishment.establishedAt
        .globallyInviscidFlowAtZeroFriction .prandtl1904 ∧
      ¬physicalBoundaryLayerEstablishment.establishedAt
          .adversePressureSufficientForSeparation .prandtl1904 ∧
        ¬physicalBoundaryLayerEstablishment.establishedAt
            .suctionSuppressesSeparationAtEveryBoundary .prandtl1904 ∧
          ¬physicalBoundaryLayerEstablishment.establishedAt
              .identicalNormalCurvatureTreatment .blasius1908 ∧
            ¬physicalBoundaryLayerEstablishment.establishedAt
                .roundedDragCoefficientIsExactProfileConstant .blasius1908 ∧
              ¬physicalBoundaryLayerEstablishment.establishedAt
                  .dragLawForEveryBodyGeometry .blasius1908 ∧
                ¬physicalBoundaryLayerEstablishment.establishedAt
                    .exactSeparatedWakePrediction .blasius1908 ∧
                  ¬physicalBoundaryLayerEstablishment.establishedAt
                      .universalConvergenceOfAllMatchedSeries .blasius1908 ∧
                    ¬physicalBoundaryLayerEstablishment.establishedAt
                        .universalTwelvePercentSeparationOffset .blasius1908 ∧
                      ¬physicalBoundaryLayerEstablishment.establishedAt
                          .viscosityIndependentThicknessAndDrag .blasius1908 ∧
                        physicalBoundaryLayerPossibility.TentativeAt
                            physicalBoundaryLayerEstablishment
                              .improvedSeparationApproximation .blasius1908 ∧
                          physicalBoundaryLayerPossibility.TentativeAt
                            physicalBoundaryLayerEstablishment
                              .rigorousUniformZeroViscosityLimit .prandtl1904 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalBoundaryLayerPossibility, physicalBoundaryLayerEstablishment]

theorem
    boundary_layer_sources_distinguish_prandtl_vorticity_suction_blasius_curvature_similarity_drag_and_scope :
    PhysicalPrandtlSteadyPlanarReductionAt physicalPrandtlSteadyPlanarReadout ∧
      PhysicalPrandtlQualifiedSeparationAt physicalPrandtlSeparationReadout ∧
        PhysicalPrandtlLocalSuctionAt physicalPrandtlSuctionReadout ∧
          physicalPrandtlSuctionReadout.outerWallShearAfterSuctionValue = 0 ∧
            PhysicalBlasiusThinLayerOrderCountingAt
                physicalBlasiusOrderCountingReadout ∧
              physicalPrandtlSteadyPlanarReadout.normalCurvatureContributionRetained ≠
                  physicalBlasiusOrderCountingReadout.normalCurvatureContributionRetained ∧
                PhysicalBlasiusFlatPlateSimilarityAt
                    physicalBlasiusSimilarityReadout ∧
                  PhysicalBlasiusMatchedFlatPlateDragAt
                      physicalBlasiusDragReadout ∧
                    physicalBlasiusDragReadout.exactTwoFaceDragValue <
                        physicalBlasiusDragReadout.reportedRoundedTwoFaceDragValue ∧
                      PhysicalBlasiusQualifiedSeparationEstimateAt
                          physicalBlasiusSeparationReadout ∧
                        PhysicalBlasiusImpulsiveStartAt
                            physicalBlasiusImpulsiveStartReadout ∧
                          PhysicalBlasiusUniformlyAcceleratedStartAt
                              physicalBlasiusAcceleratedStartReadout ∧
                            physicalBlasiusDragReadout.exactTwoFaceDragValue ≠
                                physicalBlasiusAlternateViscosityDragReadout.exactTwoFaceDragValue ∧
                              physicalBoundaryLayerPossibility.TentativeAt
                                physicalBoundaryLayerEstablishment
                                  .improvedSeparationApproximation .blasius1908 := by
  refine
    ⟨physical_prandtl_steady_planar_wall_layer_and_equations_are_nonvacuous.1,
      physical_prandtl_separation_retains_vorticity_and_singular_global_effect.1,
      physical_prandtl_suction_suppresses_one_boundary_but_not_the_other.1,
      physical_prandtl_suction_suppresses_one_boundary_but_not_the_other.2.2.2,
      physical_blasius_imported_program_and_retained_curvature_are_nonvacuous.1,
      ?_,
      physical_blasius_similarity_retains_its_original_far_field_normalization.1,
      physical_blasius_matched_drag_distinguishes_exact_and_rounded_two_faces.1,
      physical_blasius_matched_drag_distinguishes_exact_and_rounded_two_faces.2.2.2,
      physical_blasius_separation_root_and_offset_are_explicitly_approximate.1,
      physical_blasius_impulsive_and_accelerated_starts_are_distinct.1,
      physical_blasius_impulsive_and_accelerated_starts_are_distinct.2.1,
      physical_blasius_reduced_onset_does_not_erase_viscosity_dependent_drag.2.2.2.2,
      boundary_layer_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.2.2.2.2.2.1⟩
  norm_num [physicalPrandtlSteadyPlanarReadout,
    physicalBlasiusOrderCountingReadout]

end

end Countermodels

end ThinViscousBoundaryLayerReductionContext

/-! ## Actual field residuals and controlled order counting -/

namespace BoundaryLayerFieldReduction

noncomputable section

abbrev ScalarField := Real -> Real -> Real -> Real

def dt (field : ScalarField) : ScalarField :=
  fun time x y => deriv (fun time' => field time' x y) time

def dx (field : ScalarField) : ScalarField :=
  fun time x y => deriv (fun x' => field time x' y) x

def dy (field : ScalarField) : ScalarField :=
  fun time x y => deriv (fun y' => field time x y') y

def dxx (field : ScalarField) : ScalarField := dx (dx field)
def dyy (field : ScalarField) : ScalarField := dy (dy field)

def FieldRegularAt (field : ScalarField) (time x y : Real) : Prop :=
  DifferentiableAt Real (fun time' => field time' x y) time ∧
    DifferentiableAt Real (fun x' => field time x' y) x ∧
      DifferentiableAt Real (fun y' => field time x y') y ∧
        DifferentiableAt Real (fun x' => dx field time x' y) x ∧
          DifferentiableAt Real (fun y' => dy field time x y') y

structure Data where
  density : Real
  viscosity : Real
  tangential : ScalarField
  normal : ScalarField
  pressure : ScalarField
  outerPressure : Real -> Real -> Real
  outerTangential : Real -> Real -> Real

namespace Data

def RegularAt (data : Data) (time x y : Real) : Prop :=
  FieldRegularAt data.tangential time x y ∧
    FieldRegularAt data.normal time x y ∧
      DifferentiableAt Real (fun x' => data.pressure time x' y) x ∧
        DifferentiableAt Real (fun y' => data.pressure time x y') y ∧
          DifferentiableAt Real (data.outerPressure time) x

def tangentialAcceleration (data : Data) : ScalarField :=
  fun time x y => dt data.tangential time x y +
    data.tangential time x y * dx data.tangential time x y +
      data.normal time x y * dy data.tangential time x y

def normalAcceleration (data : Data) : ScalarField :=
  fun time x y => dt data.normal time x y +
    data.tangential time x y * dx data.normal time x y +
      data.normal time x y * dy data.normal time x y

def fullTangentialResidual (data : Data) : ScalarField :=
  fun time x y => data.density * data.tangentialAcceleration time x y +
    dx data.pressure time x y -
      data.viscosity * (dxx data.tangential time x y + dyy data.tangential time x y)

def normalMechanicalResidual (data : Data) : ScalarField :=
  fun time x y => data.density * data.normalAcceleration time x y -
    data.viscosity * (dxx data.normal time x y + dyy data.normal time x y)

def fullNormalResidual (data : Data) : ScalarField :=
  fun time x y => data.normalMechanicalResidual time x y + dy data.pressure time x y

def continuityResidual (data : Data) : ScalarField :=
  fun time x y => dx data.tangential time x y + dy data.normal time x y

def retainedTangentialResidual (data : Data) : ScalarField :=
  fun time x y => data.density * data.tangentialAcceleration time x y +
    deriv (data.outerPressure time) x - data.viscosity * dyy data.tangential time x y

def steadyTangentialResidual (data : Data) : ScalarField :=
  fun time x y => data.density *
    (data.tangential time x y * dx data.tangential time x y +
      data.normal time x y * dy data.tangential time x y) +
        deriv (data.outerPressure time) x - data.viscosity * dyy data.tangential time x y

def outerAcceleration (data : Data) (time x : Real) : Real :=
  deriv (fun time' => data.outerTangential time' x) time +
    data.outerTangential time x * deriv (data.outerTangential time) x

def outerAccelerationResidual (data : Data) : ScalarField :=
  fun time x y => data.density *
    (data.tangentialAcceleration time x y - data.outerAcceleration time x) -
      data.viscosity * dyy data.tangential time x y

def OuterEulerPressureAt (data : Data) (time x : Real) : Prop :=
  DifferentiableAt Real (fun time' => data.outerTangential time' x) time ∧
    DifferentiableAt Real (data.outerTangential time) x ∧
      DifferentiableAt Real (data.outerPressure time) x ∧
        data.density * data.outerAcceleration time x +
          deriv (data.outerPressure time) x = 0

/-- Exact local Cartesian balances, with genuine derivatives and physical coefficients. -/
def FullPlanarFlowAt (data : Data) (time x y : Real) : Prop :=
  0 < data.density ∧ 0 < data.viscosity ∧ data.RegularAt time x y ∧
    data.fullTangentialResidual time x y = 0 ∧
      data.fullNormalResidual time x y = 0 ∧ data.continuityResidual time x y = 0

/-- Blasius p. 5 retains this additional normal force in its curved-coordinate order count.
This is an explicit leading-coordinate balance input, not a general curvilinear NS theorem. -/
def CurvatureResolvedNormalBalanceAt (data : Data) (curvature : ScalarField)
    (time x y : Real) : Prop :=
  data.fullNormalResidual time x y +
    data.density * curvature time x y * data.tangential time x y ^ 2 = 0

def NonvacuousControlledReductionAt (data : Data) (time x y error : Real) : Prop :=
  data.FullPlanarFlowAt time x y ∧
    data.viscosity * dyy data.tangential time x y ≠ 0 ∧
      0 ≤ error ∧ |data.retainedTangentialResidual time x y| ≤ error

theorem full_and_retained_residuals_differ_by_actual_discarded_terms
    (data : Data) (time x y : Real) :
    data.retainedTangentialResidual time x y =
      data.fullTangentialResidual time x y +
        data.viscosity * dxx data.tangential time x y +
          (deriv (data.outerPressure time) x - dx data.pressure time x y) := by
  unfold retainedTangentialResidual fullTangentialResidual
  ring

theorem retained_equation_keeps_the_actual_time_acceleration
    (data : Data) (time x y : Real) :
    data.retainedTangentialResidual time x y = data.steadyTangentialResidual time x y +
      data.density * dt data.tangential time x y := by
  unfold retainedTangentialResidual steadyTangentialResidual tangentialAcceleration
  ring

theorem outer_euler_input_equates_the_two_retained_momentum_forms
    (data : Data) {time x : Real} (outer : data.OuterEulerPressureAt time x) (y : Real) :
    data.retainedTangentialResidual time x y = data.outerAccelerationResidual time x y := by
  have pressure : deriv (data.outerPressure time) x =
      -(data.density * data.outerAcceleration time x) := by linarith [outer.2.2.2]
  unfold retainedTangentialResidual outerAccelerationResidual
  rw [pressure]
  ring

theorem exact_full_balance_bounds_the_retained_residual
    (data : Data) {time x y streamwiseBound pressureError : Real}
    (full : data.fullTangentialResidual time x y = 0)
    (streamwise : |dxx data.tangential time x y| ≤ streamwiseBound)
    (pressure : |dx data.pressure time x y - deriv (data.outerPressure time) x| ≤ pressureError) :
    |data.retainedTangentialResidual time x y| ≤
      |data.viscosity| * streamwiseBound + pressureError := by
  rw [data.full_and_retained_residuals_differ_by_actual_discarded_terms, full, zero_add]
  calc
    |data.viscosity * dxx data.tangential time x y +
        (deriv (data.outerPressure time) x - dx data.pressure time x y)| ≤
        |data.viscosity * dxx data.tangential time x y| +
          |deriv (data.outerPressure time) x - dx data.pressure time x y| := abs_add_le _ _
    _ = |data.viscosity| * |dxx data.tangential time x y| +
        |dx data.pressure time x y - deriv (data.outerPressure time) x| := by
      rw [abs_mul, abs_sub_comm]
    _ ≤ |data.viscosity| * streamwiseBound + pressureError :=
      add_le_add (mul_le_mul_of_nonneg_left streamwise (abs_nonneg _)) pressure

theorem second_order_viscosity_gives_the_actual_residual_budget
    (data : Data) {time x y epsilon viscosityScale streamwiseBound pressureError : Real}
    (scale : 0 ≤ viscosityScale)
    (viscosity : data.viscosity = epsilon ^ 2 * viscosityScale)
    (full : data.fullTangentialResidual time x y = 0)
    (streamwise : |dxx data.tangential time x y| ≤ streamwiseBound)
    (pressure : |dx data.pressure time x y - deriv (data.outerPressure time) x| ≤ pressureError) :
    |data.retainedTangentialResidual time x y| ≤
      epsilon ^ 2 * viscosityScale * streamwiseBound + pressureError := by
  have result := data.exact_full_balance_bounds_the_retained_residual full streamwise pressure
  simpa only [viscosity, abs_of_nonneg (mul_nonneg (sq_nonneg epsilon) scale)] using result

theorem primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
    (data : Data) {time x y streamwiseBound pressureError : Real}
    (full : data.FullPlanarFlowAt time x y)
    (retainedViscosity : data.viscosity * dyy data.tangential time x y ≠ 0)
    (streamwise : |dxx data.tangential time x y| ≤ streamwiseBound)
    (pressure : |dx data.pressure time x y - deriv (data.outerPressure time) x| ≤ pressureError) :
    data.NonvacuousControlledReductionAt time x y
      (|data.viscosity| * streamwiseBound + pressureError) := by
  refine ⟨full, retainedViscosity, ?_,
    data.exact_full_balance_bounds_the_retained_residual full.2.2.2.1 streamwise pressure⟩
  exact add_nonneg
    (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans streamwise))
    ((abs_nonneg _).trans pressure)

theorem controlled_reduction_retains_exact_continuity_and_a_residual_bound
    (data : Data) {time x y error : Real}
    (controlled : data.NonvacuousControlledReductionAt time x y error) :
    data.continuityResidual time x y = 0 ∧
      data.viscosity * dyy data.tangential time x y ≠ 0 ∧
        |data.retainedTangentialResidual time x y| ≤ error :=
  ⟨controlled.1.2.2.2.2.2, controlled.2.1, controlled.2.2.2⟩

theorem normal_balance_controls_actual_transverse_pressure_gradient
    (data : Data) (curvature : ScalarField)
    {time x y epsilon curvatureBound normalBound : Real}
    (balance : data.CurvatureResolvedNormalBalanceAt curvature time x y)
    (curvatureControl :
      |data.density * curvature time x y * data.tangential time x y ^ 2| ≤ curvatureBound)
    (normalControl : |data.normalMechanicalResidual time x y| ≤ epsilon * normalBound) :
    |dy data.pressure time x y| ≤ curvatureBound + epsilon * normalBound := by
  have pressure : dy data.pressure time x y =
      -(data.normalMechanicalResidual time x y +
        data.density * curvature time x y * data.tangential time x y ^ 2) := by
    unfold CurvatureResolvedNormalBalanceAt fullNormalResidual at balance
    linarith
  rw [pressure, abs_neg]
  exact (abs_add_le _ _).trans (by linarith)

end Data

/-- The short transverse distance, not a zero transverse derivative, controls the value change. -/
theorem short_normal_interval_bounds_actual_variation
    {field : Real -> Real} {thickness y bound : Real}
    (thicknessNonnegative : 0 ≤ thickness) (point : y ∈ Set.Icc 0 thickness)
    (boundNonnegative : 0 ≤ bound)
    (regular : ∀ z ∈ Set.Icc 0 thickness, DifferentiableAt Real field z)
    (control : ∀ z ∈ Set.Icc 0 thickness, |deriv field z| ≤ bound) :
    |field y - field thickness| ≤ thickness * bound := by
  have estimate := (convex_Icc (0 : Real) thickness).norm_image_sub_le_of_norm_deriv_le
    regular (by simpa only [Real.norm_eq_abs] using control)
    (Set.right_mem_Icc.mpr thicknessNonnegative) point
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr point.2)] at estimate
  calc
    |field y - field thickness| ≤ bound * -(y - thickness) := estimate
    _ ≤ thickness * bound := by nlinarith [point.1]

namespace Data

theorem source_normal_balance_bounds_pressure_variation_across_the_layer
    (data : Data) (curvature : ScalarField)
    {time x y thickness curvatureBound normalBound : Real}
    (thicknessNonnegative : 0 ≤ thickness) (point : y ∈ Set.Icc 0 thickness)
    (curvatureNonnegative : 0 ≤ curvatureBound) (normalNonnegative : 0 ≤ normalBound)
    (regular : ∀ z ∈ Set.Icc 0 thickness,
      DifferentiableAt Real (data.pressure time x) z)
    (balance : ∀ z ∈ Set.Icc 0 thickness,
      data.CurvatureResolvedNormalBalanceAt curvature time x z)
    (curvatureControl : ∀ z ∈ Set.Icc 0 thickness,
      |data.density * curvature time x z * data.tangential time x z ^ 2| ≤ curvatureBound)
    (normalControl : ∀ z ∈ Set.Icc 0 thickness,
      |data.normalMechanicalResidual time x z| ≤ thickness * normalBound) :
    |data.pressure time x y - data.pressure time x thickness| ≤
      thickness * (curvatureBound + thickness * normalBound) := by
  apply short_normal_interval_bounds_actual_variation thicknessNonnegative point
    (add_nonneg curvatureNonnegative (mul_nonneg thicknessNonnegative normalNonnegative)) regular
  intro z hz
  exact data.normal_balance_controls_actual_transverse_pressure_gradient curvature
    (balance z hz) (curvatureControl z hz) (normalControl z hz)

theorem mixed_derivative_control_bounds_streamwise_pressure_gradient_matching
    (data : Data) {time x y thickness mixedBound edgeError : Real}
    (thicknessNonnegative : 0 ≤ thickness) (point : y ∈ Set.Icc 0 thickness)
    (mixedNonnegative : 0 ≤ mixedBound)
    (regular : ∀ z ∈ Set.Icc 0 thickness,
      DifferentiableAt Real (fun z' => dx data.pressure time x z') z)
    (mixedControl : ∀ z ∈ Set.Icc 0 thickness,
      |dy (dx data.pressure) time x z| ≤ mixedBound)
    (edge : |dx data.pressure time x thickness -
      deriv (data.outerPressure time) x| ≤ edgeError) :
    |dx data.pressure time x y - deriv (data.outerPressure time) x| ≤
      thickness * mixedBound + edgeError := by
  have variation := short_normal_interval_bounds_actual_variation thicknessNonnegative point
    mixedNonnegative regular mixedControl
  calc
    |dx data.pressure time x y - deriv (data.outerPressure time) x| =
        |(dx data.pressure time x y - dx data.pressure time x thickness) +
          (dx data.pressure time x thickness - deriv (data.outerPressure time) x)| := by
      congr 1
      ring
    _ ≤ |dx data.pressure time x y - dx data.pressure time x thickness| +
        |dx data.pressure time x thickness - deriv (data.outerPressure time) x| := abs_add_le _ _
    _ ≤ thickness * mixedBound + edgeError := add_le_add variation edge

theorem source_order_and_longitudinal_control_bound_the_retained_equation
    (data : Data)
    {time x y epsilon viscosityScale streamwiseBound mixedBound edgeError : Real}
    (epsilonNonnegative : 0 ≤ epsilon) (point : y ∈ Set.Icc 0 epsilon)
    (scale : 0 ≤ viscosityScale)
    (viscosity : data.viscosity = epsilon ^ 2 * viscosityScale)
    (full : data.fullTangentialResidual time x y = 0)
    (streamwise : |dxx data.tangential time x y| ≤ streamwiseBound)
    (mixedNonnegative : 0 ≤ mixedBound)
    (regular : ∀ z ∈ Set.Icc 0 epsilon,
      DifferentiableAt Real (fun z' => dx data.pressure time x z') z)
    (mixedControl : ∀ z ∈ Set.Icc 0 epsilon,
      |dy (dx data.pressure) time x z| ≤ mixedBound)
    (edge : |dx data.pressure time x epsilon -
      deriv (data.outerPressure time) x| ≤ edgeError) :
    |data.retainedTangentialResidual time x y| ≤
      epsilon ^ 2 * viscosityScale * streamwiseBound + epsilon * mixedBound + edgeError := by
  have pressure := data.mixed_derivative_control_bounds_streamwise_pressure_gradient_matching
    epsilonNonnegative point mixedNonnegative regular mixedControl edge
  have estimate := data.second_order_viscosity_gives_the_actual_residual_budget
    scale viscosity full streamwise pressure
  simpa only [add_assoc] using estimate

end Data

/-- Vanishing equation error does not assert convergence of the velocity fields. -/
theorem vanishing_discarded_term_budgets_force_vanishing_residuals
    {Index : Type*} {limit : Filter Index} (family : Index -> Data)
    (time x y streamwiseBound pressureError : Index -> Real)
    (inputs : ∀ᶠ index in limit,
      (family index).fullTangentialResidual (time index) (x index) (y index) = 0 ∧
        |dxx (family index).tangential (time index) (x index) (y index)| ≤ streamwiseBound index ∧
          |dx (family index).pressure (time index) (x index) (y index) -
            deriv ((family index).outerPressure (time index)) (x index)| ≤ pressureError index)
    (budget : Filter.Tendsto
      (fun index => |(family index).viscosity| * streamwiseBound index + pressureError index)
      limit (nhds 0)) :
    Filter.Tendsto
      (fun index => (family index).retainedTangentialResidual (time index) (x index) (y index))
      limit (nhds 0) := by
  apply squeeze_zero_norm' ?_ budget
  filter_upwards [inputs] with index input
  simpa only [Real.norm_eq_abs] using
    (family index).exact_full_balance_bounds_the_retained_residual input.1 input.2.1 input.2.2

theorem fixed_source_order_budget_tends_to_zero
    (viscosityScale streamwiseBound curvatureGradientBound normalGradientBound : Real) :
    Filter.Tendsto
      (fun epsilon : Real => epsilon ^ 2 * viscosityScale * streamwiseBound +
        epsilon * (curvatureGradientBound + epsilon * normalGradientBound))
      (nhds 0) (nhds 0) := by
  have continuous : Continuous
      (fun epsilon : Real => epsilon ^ 2 * viscosityScale * streamwiseBound +
        epsilon * (curvatureGradientBound + epsilon * normalGradientBound)) := by fun_prop
  simpa using continuous.tendsto (0 : Real)

namespace Countermodels

/-- These are local field diagnostics, not complete wall/outer-flow matching models.
The pressure-only example is not asserted to solve the Navier-Stokes equations. -/
def pressureDrivenLayer (epsilon : Real) : Data where
  density := 1
  viscosity := epsilon ^ 2
  tangential := fun _time _x y => y ^ 2 / epsilon ^ 2
  normal := fun _time _x _y => 0
  pressure := fun _time x _y => 2 * x
  outerPressure := fun _time x => 2 * x
  outerTangential := fun _time _x => 1

theorem actual_pressure_driven_layer_derivatives (epsilon time x y : Real) :
    dt (pressureDrivenLayer epsilon).tangential time x y = 0 ∧
      dx (pressureDrivenLayer epsilon).tangential time x y = 0 ∧
        dy (pressureDrivenLayer epsilon).tangential time x y = 2 * y / epsilon ^ 2 ∧
          dxx (pressureDrivenLayer epsilon).tangential time x y = 0 ∧
            dyy (pressureDrivenLayer epsilon).tangential time x y = 2 / epsilon ^ 2 := by
  have twice (z : Real) : deriv (fun value : Real => 2 * value) z = 2 := by
    simpa using ((hasDerivAt_id' z).const_mul 2).deriv
  simp [pressureDrivenLayer, dt, dx, dy, dxx, dyy, twice]

theorem pressure_driven_layer_has_genuine_derivatives (epsilon time x y : Real) :
    (pressureDrivenLayer epsilon).RegularAt time x y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [FieldRegularAt, pressureDrivenLayer, dx, dy, deriv_div_const, deriv_const]
    exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  · simp only [FieldRegularAt, pressureDrivenLayer, dx, dy, deriv_const]
    exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  · dsimp [pressureDrivenLayer]
    fun_prop
  · dsimp [pressureDrivenLayer]
    fun_prop
  · dsimp [pressureDrivenLayer]
    fun_prop

theorem positive_viscosity_layer_keeps_nonzero_normal_diffusion
    {epsilon : Real} (positive : 0 < epsilon) (time x y : Real) :
    (pressureDrivenLayer epsilon).FullPlanarFlowAt time x y ∧
      (pressureDrivenLayer epsilon).viscosity *
        dyy (pressureDrivenLayer epsilon).tangential time x y = 2 ∧
          (pressureDrivenLayer epsilon).tangential time x 0 = 0 ∧
            (pressureDrivenLayer epsilon).normal time x 0 = 0 := by
  have square : epsilon ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt positive)
  have derivative := actual_pressure_driven_layer_derivatives epsilon time x y
  have retained : (pressureDrivenLayer epsilon).viscosity *
      dyy (pressureDrivenLayer epsilon).tangential time x y = 2 := by
    rw [derivative.2.2.2.2]
    dsimp [pressureDrivenLayer]
    field_simp
  refine ⟨⟨by norm_num [pressureDrivenLayer], by simpa [pressureDrivenLayer] using sq_pos_of_pos positive,
    pressure_driven_layer_has_genuine_derivatives epsilon time x y, ?_, ?_, ?_⟩,
    retained, ?_, rfl⟩
  · have pressureX : dx (pressureDrivenLayer epsilon).pressure time x y = 2 := by
      simpa [dx, pressureDrivenLayer] using ((hasDerivAt_id' x).const_mul 2).deriv
    simp only [Data.fullTangentialResidual, Data.tangentialAcceleration,
      derivative.1, derivative.2.1, derivative.2.2.2.1, pressureX,
      show (pressureDrivenLayer epsilon).normal time x y = 0 from rfl,
      zero_mul, mul_zero, zero_add, add_zero, retained, sub_self]
  · simp [Data.fullNormalResidual, Data.normalMechanicalResidual, Data.normalAcceleration,
      pressureDrivenLayer, dt, dx, dy, dxx, dyy]
  · simp [Data.continuityResidual, pressureDrivenLayer, dx, dy]
  · simp [pressureDrivenLayer]

theorem actual_pressure_driven_layer_realizes_the_shared_control
    {epsilon : Real} (positive : 0 < epsilon) (time x y : Real) :
    (pressureDrivenLayer epsilon).NonvacuousControlledReductionAt time x y 0 := by
  have physical := positive_viscosity_layer_keeps_nonzero_normal_diffusion positive time x y
  have streamwise : |dxx (pressureDrivenLayer epsilon).tangential time x y| ≤ 0 := by
    rw [(actual_pressure_driven_layer_derivatives epsilon time x y).2.2.2.1]
    norm_num
  have pressure :
      |dx (pressureDrivenLayer epsilon).pressure time x y -
        deriv ((pressureDrivenLayer epsilon).outerPressure time) x| ≤ 0 := by
    simp [pressureDrivenLayer, dx]
  have active : (pressureDrivenLayer epsilon).viscosity *
      dyy (pressureDrivenLayer epsilon).tangential time x y ≠ 0 := by
    rw [physical.2.1]
    norm_num
  simpa using (pressureDrivenLayer epsilon).primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
      physical.1 active streamwise pressure

def rapidStreamwiseProfile (epsilon : Real) : ScalarField :=
  fun _time x _y => x ^ 2 / epsilon ^ 2

theorem small_viscosity_does_not_control_discarded_streamwise_diffusion
    {epsilon : Real} (positive : 0 < epsilon) (small : epsilon < 1) :
    0 < epsilon ^ 2 ∧ epsilon ^ 2 < 1 ∧
      epsilon ^ 2 * dxx (rapidStreamwiseProfile epsilon) 0 0 0 = 2 := by
  refine ⟨sq_pos_of_pos positive, by nlinarith, ?_⟩
  have twice : deriv (fun value : Real => 2 * value) (0 : Real) = 2 := by
    simpa using ((hasDerivAt_id' (0 : Real)).const_mul 2).deriv
  simp [dxx, dx, rapidStreamwiseProfile, twice]
  have square : epsilon ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt positive)
  field_simp

def oscillatingPressure (epsilon : Real) : ScalarField :=
  fun _time x y => epsilon * y * Real.sin (x / epsilon ^ 2)

def oscillatingEdgePressure (epsilon : Real) (x : Real) : Real :=
  epsilon ^ 2 * Real.sin (x / epsilon ^ 2)

theorem oscillating_pressure_has_actual_normal_derivative
    (epsilon time x y : Real) :
    dy (oscillatingPressure epsilon) time x y = epsilon * Real.sin (x / epsilon ^ 2) := by
  change deriv (fun y' => epsilon * y' * Real.sin (x / epsilon ^ 2)) y = _
  simpa only [mul_one] using
    (((hasDerivAt_id' y).const_mul epsilon).mul_const (Real.sin (x / epsilon ^ 2))).deriv

theorem oscillating_pressure_has_actual_streamwise_derivative
    (epsilon time x y : Real) :
    dx (oscillatingPressure epsilon) time x y =
      epsilon * y * Real.cos (x / epsilon ^ 2) / epsilon ^ 2 := by
  have derivative := (((hasDerivAt_id' x).div_const (epsilon ^ 2)).sin.const_mul (epsilon * y)).deriv
  convert derivative using 1
  ring

theorem oscillating_edge_has_actual_streamwise_derivative
    {epsilon : Real} (positive : 0 < epsilon) (x : Real) :
    deriv (oscillatingEdgePressure epsilon) x = Real.cos (x / epsilon ^ 2) := by
  have derivative := (((hasDerivAt_id' x).div_const (epsilon ^ 2)).sin.const_mul (epsilon ^ 2)).deriv
  change deriv (fun x' => epsilon ^ 2 * Real.sin (x' / epsilon ^ 2)) x = _
  rw [derivative]
  have square : epsilon ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt positive)
  field_simp

theorem uniformly_small_pressure_variation_can_have_order_one_gradient_mismatch
    {epsilon : Real} (positive : 0 < epsilon) :
    (∀ time x y, y ∈ Set.Icc 0 epsilon ->
      |oscillatingPressure epsilon time x y - oscillatingEdgePressure epsilon x| ≤ epsilon ^ 2) ∧
      |dx (oscillatingPressure epsilon) 0 0 0 -
        deriv (oscillatingEdgePressure epsilon) 0| = 1 := by
  constructor
  · intro time x y point
    have estimate := short_normal_interval_bounds_actual_variation
      positive.le point positive.le
      (field := fun y' => oscillatingPressure epsilon time x y')
      (by intro z hz; dsimp [oscillatingPressure]; fun_prop)
      (by
        intro z hz
        change |dy (oscillatingPressure epsilon) time x z| ≤ epsilon
        rw [oscillating_pressure_has_actual_normal_derivative, abs_mul, abs_of_pos positive]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (x / epsilon ^ 2)) positive.le)
    have edge : oscillatingPressure epsilon time x epsilon = oscillatingEdgePressure epsilon x := by
      dsimp [oscillatingPressure, oscillatingEdgePressure]
      ring
    simpa [edge, pow_two] using estimate
  · rw [oscillating_pressure_has_actual_streamwise_derivative,
      oscillating_edge_has_actual_streamwise_derivative positive]
    norm_num

def harmonicPotentialFlow (epsilon : Real) : Data where
  density := 1
  viscosity := epsilon ^ 2
  tangential := fun _time x y => x ^ 2 - y ^ 2
  normal := fun _time x y => -2 * x * y
  pressure := fun _time x y => -(x ^ 2 + y ^ 2) ^ 2 / 2
  outerPressure := fun _time x => -(x ^ 2 + epsilon ^ 2) ^ 2 / 2
  outerTangential := fun _time x => x ^ 2 - epsilon ^ 2

theorem harmonic_potential_flow_has_computed_velocity_partials (epsilon : Real) :
    dt (harmonicPotentialFlow epsilon).tangential = 0 ∧
      dx (harmonicPotentialFlow epsilon).tangential = (fun _time x _y => 2 * x) ∧
        dy (harmonicPotentialFlow epsilon).tangential = (fun _time _x y => -2 * y) ∧
          dxx (harmonicPotentialFlow epsilon).tangential = (fun _time _x _y => 2) ∧
            dyy (harmonicPotentialFlow epsilon).tangential = (fun _time _x _y => -2) ∧
              dt (harmonicPotentialFlow epsilon).normal = 0 ∧
                dx (harmonicPotentialFlow epsilon).normal = (fun _time _x y => -2 * y) ∧
                  dy (harmonicPotentialFlow epsilon).normal = (fun _time x _y => -2 * x) ∧
                    dxx (harmonicPotentialFlow epsilon).normal = 0 ∧
                      dyy (harmonicPotentialFlow epsilon).normal = 0 := by
  have squareDerivative (z : Real) : HasDerivAt (fun value : Real => value ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_id' z).pow 2
  have ux : dx (harmonicPotentialFlow epsilon).tangential = (fun _time x _y => 2 * x) := by
    funext time x y
    exact ((squareDerivative x).sub_const (y ^ 2)).deriv
  have uy : dy (harmonicPotentialFlow epsilon).tangential = (fun _time _x y => -2 * y) := by
    funext time x y
    change deriv (fun value : Real => x ^ 2 - value ^ 2) y = -2 * y
    convert ((hasDerivAt_const y (x ^ 2)).sub (squareDerivative y)).deriv using 1
    ring
  have vx : dx (harmonicPotentialFlow epsilon).normal = (fun _time _x y => -2 * y) := by
    funext time x y
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (-2 : Real)).mul_const y).deriv
  have vy : dy (harmonicPotentialFlow epsilon).normal = (fun _time x _y => -2 * x) := by
    funext time x y
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (-2 * x)).deriv
  refine ⟨?_, ux, uy, ?_, ?_, ?_, vx, vy, ?_, ?_⟩
  · funext time x y
    simp [dt, harmonicPotentialFlow]
  · rw [dxx, ux]
    funext time x y
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (2 : Real)).deriv
  · rw [dyy, uy]
    funext time x y
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (-2 : Real)).deriv
  · funext time x y
    simp [dt, harmonicPotentialFlow]
  · rw [dxx, vx]
    funext time x y
    simp [dx]
  · rw [dyy, vy]
    funext time x y
    simp [dy]

theorem harmonic_potential_flow_has_computed_pressure_gradients (epsilon : Real) :
    dx (harmonicPotentialFlow epsilon).pressure =
        (fun _time x y => -2 * x * (x ^ 2 + y ^ 2)) ∧
      dy (harmonicPotentialFlow epsilon).pressure =
        (fun _time x y => -2 * y * (x ^ 2 + y ^ 2)) ∧
        ∀ time x, deriv ((harmonicPotentialFlow epsilon).outerPressure time) x =
          -2 * x * (x ^ 2 + epsilon ^ 2) := by
  have squareDerivative (z : Real) : HasDerivAt (fun value : Real => value ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_id' z).pow 2
  refine ⟨?_, ?_, ?_⟩
  · funext time x y
    convert ((((squareDerivative x).add_const (y ^ 2)).pow 2).neg.div_const 2).deriv using 1
    ring
  · funext time x y
    convert ((((hasDerivAt_const y (x ^ 2)).add (squareDerivative y)).pow 2).neg.div_const 2).deriv using 1
    simp only [Pi.add_apply]
    ring
  · intro time x
    convert ((((squareDerivative x).add_const (epsilon ^ 2)).pow 2).neg.div_const 2).deriv using 1
    ring

theorem harmonic_potential_flow_solves_both_full_momentum_equations_and_continuity
    {epsilon : Real} (positive : 0 < epsilon) (time x y : Real) :
    (harmonicPotentialFlow epsilon).FullPlanarFlowAt time x y := by
  obtain ⟨ut, ux, uy, uxx, uyy, vt, vx, vy, vxx, vyy⟩ :=
    harmonic_potential_flow_has_computed_velocity_partials epsilon
  obtain ⟨px, py, outer⟩ := harmonic_potential_flow_has_computed_pressure_gradients epsilon
  refine ⟨by norm_num [harmonicPotentialFlow],
    by simpa [harmonicPotentialFlow] using sq_pos_of_pos positive, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold FieldRegularAt
      rw [ux, uy]
      dsimp [harmonicPotentialFlow]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · unfold FieldRegularAt
      rw [vx, vy]
      dsimp [harmonicPotentialFlow]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · dsimp [harmonicPotentialFlow]
      fun_prop
    · dsimp [harmonicPotentialFlow]
      fun_prop
    · dsimp [harmonicPotentialFlow]
      fun_prop
  · simp only [Data.fullTangentialResidual, Data.tangentialAcceleration, ut, ux, uy, uxx, uyy, px]
    dsimp [harmonicPotentialFlow]
    ring
  · simp only [Data.fullNormalResidual, Data.normalMechanicalResidual, Data.normalAcceleration,
      vt, vx, vy, vxx, vyy, py]
    dsimp [harmonicPotentialFlow]
    ring
  · simp only [Data.continuityResidual, ux, vy]
    ring

theorem exact_full_flow_can_have_a_controlled_but_nonzero_reduced_residual
    {epsilon : Real} (positive : 0 < epsilon) :
    (harmonicPotentialFlow epsilon).NonvacuousControlledReductionAt
        0 0 epsilon (2 * epsilon ^ 2) ∧
      (harmonicPotentialFlow epsilon).retainedTangentialResidual 0 0 epsilon ≠ 0 := by
  have physical :=
    harmonic_potential_flow_solves_both_full_momentum_equations_and_continuity positive 0 0 epsilon
  obtain ⟨ut, ux, uy, uxx, uyy, vt, vx, vy, vxx, vyy⟩ :=
    harmonic_potential_flow_has_computed_velocity_partials epsilon
  obtain ⟨px, py, outer⟩ := harmonic_potential_flow_has_computed_pressure_gradients epsilon
  have active : (harmonicPotentialFlow epsilon).viscosity *
      dyy (harmonicPotentialFlow epsilon).tangential 0 0 epsilon ≠ 0 := by
    rw [uyy]
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt positive)) (by norm_num)
  have streamwise : |dxx (harmonicPotentialFlow epsilon).tangential 0 0 epsilon| ≤ 2 := by
    rw [uxx]
    norm_num
  have pressure : |dx (harmonicPotentialFlow epsilon).pressure 0 0 epsilon -
      deriv ((harmonicPotentialFlow epsilon).outerPressure 0) 0| ≤ 0 := by
    rw [px, outer]
    norm_num
  have controlled := (harmonicPotentialFlow epsilon).primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
    physical active streamwise pressure
  have residual : (harmonicPotentialFlow epsilon).retainedTangentialResidual 0 0 epsilon =
      2 * epsilon ^ 2 := by
    rw [Data.full_and_retained_residuals_differ_by_actual_discarded_terms, physical.2.2.2.1,
      uxx, px, outer]
    dsimp [harmonicPotentialFlow]
    ring
  refine ⟨?_, ?_⟩
  · simpa [harmonicPotentialFlow, abs_of_nonneg (sq_nonneg epsilon), mul_comm] using controlled
  · rw [residual]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (ne_of_gt positive))

def unsteadyWallLayer : Data where
  density := 1
  viscosity := 1 / 100
  tangential := fun time _x y => 1000 * y ^ 3 + 60 * time * y
  normal := fun _time _x _y => 0
  pressure := fun _time _x _y => 0
  outerPressure := fun _time _x => 0
  outerTangential := fun _time _x => 0

theorem unsteady_wall_layer_has_actual_time_and_normal_derivatives :
    dt unsteadyWallLayer.tangential = (fun _time _x y => 60 * y) ∧
      dx unsteadyWallLayer.tangential = 0 ∧
        dy unsteadyWallLayer.tangential = (fun time _x y => 3000 * y ^ 2 + 60 * time) ∧
          dxx unsteadyWallLayer.tangential = 0 ∧
            dyy unsteadyWallLayer.tangential = (fun _time _x y => 6000 * y) := by
  have ux : dx unsteadyWallLayer.tangential = 0 := by
    funext time x y
    simp [dx, unsteadyWallLayer]
  have uy : dy unsteadyWallLayer.tangential =
      (fun time _x y => 3000 * y ^ 2 + 60 * time) := by
    funext time x y
    convert ((((hasDerivAt_id' y).pow 3).const_mul 1000).add
      ((hasDerivAt_id' y).const_mul (60 * time))).deriv using 1
    ring
  refine ⟨?_, ux, uy, ?_, ?_⟩
  · funext time x y
    simpa only [zero_add, mul_one] using
      ((hasDerivAt_const time (1000 * y ^ 3)).add
        (((hasDerivAt_id' time).const_mul 60).mul_const y)).deriv
  · rw [dxx, ux]
    funext time x y
    simp [dx]
  · rw [dyy, uy]
    funext time x y
    convert ((((hasDerivAt_id' y).pow 2).const_mul 3000).add_const (60 * time)).deriv using 1
    ring

theorem unsteady_wall_layer_solves_full_equations_with_a_stationary_wall
    (time x y : Real) :
    unsteadyWallLayer.FullPlanarFlowAt time x y ∧
      unsteadyWallLayer.tangential time x 0 = 0 ∧ unsteadyWallLayer.normal time x 0 = 0 := by
  obtain ⟨ut, ux, uy, uxx, uyy⟩ := unsteady_wall_layer_has_actual_time_and_normal_derivatives
  refine ⟨⟨by norm_num [unsteadyWallLayer], by norm_num [unsteadyWallLayer],
    ?_, ?_, ?_, ?_⟩, by simp [unsteadyWallLayer], rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold FieldRegularAt
      rw [ux, uy]
      dsimp [unsteadyWallLayer]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · simp only [FieldRegularAt, unsteadyWallLayer, dx, dy, deriv_const]
      exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    · dsimp [unsteadyWallLayer]
      fun_prop
    · dsimp [unsteadyWallLayer]
      fun_prop
    · dsimp [unsteadyWallLayer]
      fun_prop
  · simp only [Data.fullTangentialResidual, Data.tangentialAcceleration, ut, ux, uxx, uyy]
    simp only [unsteadyWallLayer, dx, deriv_const, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
    ring
  · simp [Data.fullNormalResidual, Data.normalMechanicalResidual, Data.normalAcceleration,
      unsteadyWallLayer, dt, dx, dy, dxx, dyy]
  · simp only [Data.continuityResidual, ux]
    simp [dy, unsteadyWallLayer]

theorem actual_unsteady_boundary_balance_does_not_supply_a_steady_balance :
    unsteadyWallLayer.NonvacuousControlledReductionAt 0 0 (1 / 10) 0 ∧
      unsteadyWallLayer.steadyTangentialResidual 0 0 (1 / 10) ≠ 0 := by
  obtain ⟨ut, ux, uy, uxx, uyy⟩ := unsteady_wall_layer_has_actual_time_and_normal_derivatives
  have physical := (unsteady_wall_layer_solves_full_equations_with_a_stationary_wall 0 0 (1 / 10)).1
  have active : unsteadyWallLayer.viscosity * dyy unsteadyWallLayer.tangential 0 0 (1 / 10) ≠ 0 := by
    rw [uyy]
    norm_num [unsteadyWallLayer]
    change (600 : Real) ≠ 0
    norm_num
  have streamwise : |dxx unsteadyWallLayer.tangential 0 0 (1 / 10)| ≤ 0 := by
    rw [uxx]
    norm_num
  have pressure : |dx unsteadyWallLayer.pressure 0 0 (1 / 10) -
      deriv (unsteadyWallLayer.outerPressure 0) 0| ≤ 0 := by
    simp [unsteadyWallLayer, dx]
  have controlled := unsteadyWallLayer.primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
    physical active streamwise pressure
  refine ⟨by simpa using controlled, ?_⟩
  simp only [Data.steadyTangentialResidual, ux, uyy]
  norm_num [unsteadyWallLayer, dy, dx]
  change (600 : Real) ≠ 0
  norm_num

end Countermodels

end

end BoundaryLayerFieldReduction

/-!
Prandtl p. 487 and Blasius pp. 7-8, 15 both use the force on a flat wall.
This component retains Newtonian shear traction and its actual surface
integral. It does not infer a velocity profile, its momentum equation, or a
numerical coefficient from wall matching. Normal distance points into the
fluid, so positive traction is the fluid's drag on the wall. Doubling is
restricted to two identically loaded faces, not arbitrary body drag.
-/
namespace PlanarWallTraction

open MeasureTheory

noncomputable section

theorem scaled_profile_has_its_actual_one_sided_wall_derivative
    (profile : Real → Real) (regular : DifferentiableWithinAt Real profile (Set.Ici 0) 0)
    (amplitude scale : Real) (scaleNonnegative : 0 ≤ scale) :
    HasDerivWithinAt (fun y => amplitude * profile (scale * y))
      (amplitude * derivWithin profile (Set.Ici 0) 0 * scale) (Set.Ici 0) 0 := by
  have outer : HasDerivWithinAt profile (derivWithin profile (Set.Ici 0) 0)
      (Set.Ici 0) (scale * 0) := by
    simpa only [mul_zero] using regular.hasDerivWithinAt
  have inner : HasDerivWithinAt (fun y : Real => scale * y) scale (Set.Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : Real)).const_mul scale).hasDerivWithinAt
  have composed := (outer.comp 0 inner (fun y hy => mul_nonneg scaleNonnegative hy)).const_mul amplitude
  simpa only [Function.comp_def, mul_assoc] using composed

theorem scaled_profile_wall_gradient_uses_the_same_profile_derivative
    (profile : Real → Real) (regular : DifferentiableWithinAt Real profile (Set.Ici 0) 0)
    (amplitude scale : Real) (scaleNonnegative : 0 ≤ scale) :
    derivWithin (fun y => amplitude * profile (scale * y)) (Set.Ici 0) 0 =
      amplitude * derivWithin profile (Set.Ici 0) 0 * scale :=
  (scaled_profile_has_its_actual_one_sided_wall_derivative
    profile regular amplitude scale scaleNonnegative).derivWithin
      ((uniqueDiffOn_Ici (0 : Real)) 0 (by simp))

structure Data where
  dynamicViscosity : Real
  width : Real
  length : Real
  tangential : Real → Real → Real
  normal : Real → Real → Real

namespace Data

def wallNormalTangentialDerivative (data : Data) (x : Real) : Real :=
  derivWithin (data.tangential x) (Set.Ici 0) 0

def wallTangentialNormalDerivative (data : Data) (x : Real) : Real :=
  deriv (fun coordinate => data.normal coordinate 0) x

def traction (data : Data) (x : Real) : Real :=
  data.dynamicViscosity *
    (data.wallNormalTangentialDerivative x + data.wallTangentialNormalDerivative x)

def oneFaceDrag (data : Data) : Real :=
  data.width * ∫ x in (0 : Real)..data.length, data.traction x

def pairedFaceDrag (first second : Data) : Real :=
  first.oneFaceDrag + second.oneFaceDrag

def symmetricTwoFaceDrag (data : Data) : Real :=
  data.pairedFaceDrag data

def PhysicalWallAt (data : Data) : Prop :=
  0 < data.dynamicViscosity ∧ 0 < data.width ∧ 0 < data.length ∧
    (∀ x, 0 < x → data.tangential x 0 = 0 ∧ data.normal x 0 = 0) ∧
      ∀ x, 0 < x → x ≤ data.length →
        DifferentiableWithinAt Real (data.tangential x) (Set.Ici 0) 0 ∧
          DifferentiableAt Real (fun coordinate => data.normal coordinate 0) x

def SquareRootShearLawAt (data : Data) (coefficient : Real) : Prop :=
  ∀ x, 0 < x → x ≤ data.length → data.traction x = coefficient / Real.sqrt x

def NonvacuousWallDragAt (data : Data) : Prop :=
  data.PhysicalWallAt ∧ IntervalIntegrable data.traction volume 0 data.length ∧
    (∀ x, 0 < x → x ≤ data.length → 0 < data.traction x) ∧
      0 < data.oneFaceDrag ∧ 0 < data.symmetricTwoFaceDrag

theorem impermeable_wall_normal_velocity_has_zero_derivative
    (data : Data) (impermeable : ∀ x, 0 < x → data.normal x 0 = 0)
    (x : Real) (positive : 0 < x) :
    HasDerivAt (fun coordinate => data.normal coordinate 0) 0 x := by
  apply (hasDerivAt_const x (0 : Real)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds positive] with coordinate h
  exact impermeable coordinate h

theorem stationary_impermeability_removes_the_other_shear_derivative
    (data : Data) (impermeable : ∀ x, 0 < x → data.normal x 0 = 0)
    (x : Real) (positive : 0 < x) :
    data.wallTangentialNormalDerivative x = 0 := by
  have same : Set.EqOn (fun coordinate => data.normal coordinate 0)
      (fun _ : Real => (0 : Real)) (Set.Ioi 0) := fun coordinate h => impermeable coordinate h
  simpa only [wallTangentialNormalDerivative, deriv_const] using
    same.deriv isOpen_Ioi positive

theorem actual_wall_traction_is_viscosity_times_the_one_sided_velocity_gradient
    (data : Data) (physical : data.PhysicalWallAt)
    (x : Real) (positive : 0 < x) :
    data.traction x = data.dynamicViscosity * data.wallNormalTangentialDerivative x := by
  rw [traction, data.stationary_impermeability_removes_the_other_shear_derivative
    (fun coordinate h => (physical.2.2.2.1 coordinate h).2) x positive, add_zero]

theorem equal_face_loading_justifies_doubling (data : Data) :
    data.symmetricTwoFaceDrag = 2 * data.oneFaceDrag := by
  simp only [symmetricTwoFaceDrag, pairedFaceDrag]
  ring

theorem doubling_requires_the_same_force_on_the_other_face (first second : Data) :
    first.pairedFaceDrag second = first.symmetricTwoFaceDrag ↔
      second.oneFaceDrag = first.oneFaceDrag := by
  simp only [pairedFaceDrag, symmetricTwoFaceDrag, add_right_inj]

end Data

theorem inverse_square_root_is_the_integrable_real_power (x : Real) (nonnegative : 0 ≤ x) :
    1 / Real.sqrt x = x ^ (-(1 / 2 : Real)) := by
  rw [Real.rpow_neg nonnegative, ← Real.sqrt_eq_rpow, one_div]

theorem inverse_square_root_is_integrable_at_the_leading_edge
    (length : Real) (positive : 0 < length) :
    IntervalIntegrable (fun x : Real => 1 / Real.sqrt x) volume 0 length := by
  have power : IntervalIntegrable (fun x : Real => x ^ (-(1 / 2 : Real))) volume 0 length :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply power.congr
  intro x hx
  rw [Set.uIoc_of_le positive.le] at hx
  exact (inverse_square_root_is_the_integrable_real_power x hx.1.le).symm

theorem the_actual_leading_edge_integral_is_twice_the_square_root
    (length : Real) (positive : 0 < length) :
    (∫ x in (0 : Real)..length, 1 / Real.sqrt x) = 2 * Real.sqrt length := by
  have same : (∫ x in (0 : Real)..length, 1 / Real.sqrt x) =
      ∫ x in (0 : Real)..length, x ^ (-(1 / 2 : Real)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le positive.le] at hx
    exact inverse_square_root_is_the_integrable_real_power x hx.1
  rw [same, integral_rpow (Or.inl (by norm_num : (-1 : Real) < -(1 / 2 : Real)))]
  norm_num [← Real.sqrt_eq_rpow]
  ring

namespace Data

theorem the_actual_square_root_shear_is_integrable
    (data : Data) (lengthPositive : 0 < data.length) (coefficient : Real)
    (law : data.SquareRootShearLawAt coefficient) :
    IntervalIntegrable data.traction volume 0 data.length := by
  have kernel :=
    (inverse_square_root_is_integrable_at_the_leading_edge data.length lengthPositive).const_mul coefficient
  apply kernel.congr
  intro x hx
  rw [Set.uIoc_of_le lengthPositive.le] at hx
  simpa only [mul_one_div] using (law x hx.1 hx.2).symm

theorem integrating_the_actual_wall_shear_derives_one_face_drag
    (data : Data) (lengthPositive : 0 < data.length) (coefficient : Real)
    (law : data.SquareRootShearLawAt coefficient) :
    data.oneFaceDrag = 2 * data.width * coefficient * Real.sqrt data.length := by
  have same : (∫ x in (0 : Real)..data.length, data.traction x) =
      ∫ x in (0 : Real)..data.length, coefficient * (1 / Real.sqrt x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with x hx
    rw [Set.uIoc_of_le lengthPositive.le] at hx
    simpa only [mul_one_div] using law x hx.1 hx.2
  rw [oneFaceDrag, same,
    intervalIntegral.integral_const_mul coefficient (fun x : Real => 1 / Real.sqrt x),
    the_actual_leading_edge_integral_is_twice_the_square_root data.length lengthPositive]
  ring

theorem symmetric_faces_have_the_derived_total_drag
    (data : Data) (lengthPositive : 0 < data.length) (coefficient : Real)
    (law : data.SquareRootShearLawAt coefficient) :
    data.symmetricTwoFaceDrag = 4 * data.width * coefficient * Real.sqrt data.length := by
  rw [data.equal_face_loading_justifies_doubling,
    data.integrating_the_actual_wall_shear_derives_one_face_drag lengthPositive coefficient law]
  ring

theorem physical_square_root_wall_shear_realizes_nonvacuous_drag
    (data : Data) (physical : data.PhysicalWallAt) (coefficient : Real)
    (positive : 0 < coefficient) (law : data.SquareRootShearLawAt coefficient) :
    data.NonvacuousWallDragAt := by
  have lengthPositive := physical.2.2.1
  have widthPositive := physical.2.1
  have rootPositive := Real.sqrt_pos.2 lengthPositive
  have onePositive : 0 < data.oneFaceDrag := by
    rw [data.integrating_the_actual_wall_shear_derives_one_face_drag lengthPositive coefficient law]
    positivity
  refine ⟨physical, data.the_actual_square_root_shear_is_integrable lengthPositive coefficient law,
    ?_, onePositive, ?_⟩
  · intro x hx hlength
    rw [law x hx hlength]
    exact div_pos positive (Real.sqrt_pos.2 hx)
  · rw [data.equal_face_loading_justifies_doubling]
    positivity

theorem positive_drag_on_one_face_is_not_the_two_face_drag
    (data : Data) (physical : data.NonvacuousWallDragAt) :
    data.oneFaceDrag ≠ data.symmetricTwoFaceDrag := by
  rw [data.equal_face_loading_justifies_doubling]
  linarith [physical.2.2.2.1]

def reportedSymmetricDrag (data : Data) (reportedShearCoefficient : Real) : Real :=
  4 * data.width * reportedShearCoefficient * Real.sqrt data.length

theorem coefficient_error_transports_to_the_actual_force_error
    (data : Data) (physical : data.PhysicalWallAt) (coefficient report : Real)
    (law : data.SquareRootShearLawAt coefficient) :
    |data.reportedSymmetricDrag report - data.symmetricTwoFaceDrag| =
      4 * data.width * Real.sqrt data.length * |report - coefficient| := by
  rw [reportedSymmetricDrag,
    data.symmetric_faces_have_the_derived_total_drag physical.2.2.1 coefficient law]
  have widthPositive := physical.2.1
  have factor : 0 ≤ 4 * data.width * Real.sqrt data.length := by positivity
  rw [show 4 * data.width * report * Real.sqrt data.length -
      4 * data.width * coefficient * Real.sqrt data.length =
        (4 * data.width * Real.sqrt data.length) * (report - coefficient) by ring,
    abs_mul, abs_of_nonneg factor]

theorem a_calibrated_coefficient_bound_controls_the_actual_force
    (data : Data) (physical : data.PhysicalWallAt) (coefficient report error : Real)
    (law : data.SquareRootShearLawAt coefficient) (bound : |report - coefficient| ≤ error) :
    |data.reportedSymmetricDrag report - data.symmetricTwoFaceDrag| ≤
      4 * data.width * Real.sqrt data.length * error := by
  rw [data.coefficient_error_transports_to_the_actual_force_error physical coefficient report law]
  apply mul_le_mul_of_nonneg_left bound
  have widthPositive := physical.2.1
  positivity

end Data

end

end PlanarWallTraction

end PhysicsLogic.Framework
