import PhysicsLogic.Framework.ThinViscousBoundaryLayerReduction
import PhysicsLogic.Papers.Prandtl1904.SingularLayerLimit
import PhysicsLogic.Paradigm.Causality
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.Idealization
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.TheoryModel
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Prandtl 1904

This module parses Ludwig Prandtl's original paper *Ueber
Fluessigkeitsbewegung bei sehr kleiner Reibung*. The paper resolves the
apparent conflict between small viscosity and large observed drag by using an
inviscid description only in the free fluid and retaining a thin viscous layer
at a solid boundary. The layer receives its pressure distribution from the
outer flow and can alter that flow by emitting vorticity when it separates.

The displayed steady planar momentum and continuity equations are retained as
real-valued derivative formulas. Their derivation, the flat-plate numerical
result, separation calculation, limiting-flow claim, experimental readings,
and causal interpretation remain explicit theorem hypotheses. The formalization
preserves Prandtl's qualifications: adverse pressure rise is necessary rather
than sufficient, its quantitative threshold is deferred, the streamline
drawings claim no quantitative accuracy, and the kinetic-energy account is
presented as a plausible interpretation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Prandtl1904

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.Causality
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.Idealization
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Philosophy.TheoryModel

universe u

structure Prandtl1904Types where
  Fluid : Type u
  Body : Type u
  Flow : Type u
  Region : Type u
  Boundary : Type u
  Layer : Type u
  Equation : Type u
  PressureProfile : Type u
  VelocityProfile : Type u
  VorticityCarrier : Type u
  Viscosity : Type u
  Thickness : Type u
  DragValue : Type u
  Location : Type u
  Diagram : Type u
  Record : Type u
  Apparatus : Type u
  Description : Type u
  FlowPattern : Type u
  Cause : Type u
  Outcome : Type u
  Background : Type u
  Intervention : Type u
  Mechanism : Type u
  Regime : Type u

inductive PrandtlTheory where
  | incompressibleViscousHydrodynamics
deriving DecidableEq, Repr

inductive PrandtlModel where
  | coupledBoundaryLayer
  | globallyInviscidBodyFlow
deriving DecidableEq, Repr

inductive PrandtlWorld where
  | representedWaterChannel
deriving DecidableEq, Repr

/-- Prandtl's original thin-wall-layer scaling and omission derivation. -/
inductive PrandtlBoundaryLayerDerivation where
  | thinWallLayerScalingAndOmission

inductive PrandtlEvidence where
  | obstacleVisualization
  | curvedChannelVisualization
  | cylinderSuctionRecord
deriving DecidableEq, Repr

inductive PrandtlOutcome where
  | wallSeparationObserved
  | cylinderSeparationSuppressed
  | outerWallSeparationObserved
deriving DecidableEq, Repr

inductive PrandtlStatusClaim where
  | qualitativeBoundaryLayerMechanism
  | quantitativeSeparationThreshold
  | quantitativelyAccurateStreamlineSketches
deriving DecidableEq, Repr

inductive PrandtlModelClaim where
  | regimeSplit
  | boundaryGeneratedVorticity
  | reducedBoundaryEquations
  | flatPlateDrag
  | separationMechanism
  | coupledSingularLimit
  | qualitativeVisualization
  | suctionIntervention
  | qualifiedScope
deriving DecidableEq, Repr

/-!
Paper-local data and relation families. No relation field supplies a proof of
an unresolved calculation or of a desired conclusion.
-/
structure BoundaryLayerFramework (T : Prandtl1904Types) where
  selectedFluid : T.Fluid

  sphere : T.Body
  flatPlate : T.Body
  projectingWall : T.Body
  curvedObstacle : T.Body
  slottedCylinder : T.Body

  fullViscousFlow : T.Flow
  freeFluidFlow : T.Flow
  boundaryLayerFlow : T.Flow
  dirichletSphereFlow : T.Flow
  flatPlateFlow : T.Flow
  separatedFlow : T.Flow
  suctionModifiedFlow : T.Flow

  bulkRegion : T.Region
  wallLayerRegion : T.Region
  separatedWakeRegion : T.Region

  solidBoundary : T.Boundary
  plateBoundary : T.Boundary
  cylinderBoundary : T.Boundary
  outerTankWall : T.Boundary

  transitionLayer : T.Layer
  emittedVorticityLayer : T.VorticityCarrier

  fullViscousEquation : T.Equation
  incompressibilityEquation : T.Equation
  inviscidEquation : T.Equation
  reducedBoundaryMomentumEquation : T.Equation
  reducedContinuityEquation : T.Equation

  outerPressureProfile : T.PressureProfile
  initialTangentialVelocity : T.VelocityProfile
  scaledNormalVelocity : T.VelocityProfile
  flatPlateSimilarityProfile : T.VelocityProfile

  selectedPositiveViscosity : T.Viscosity
  zeroViscosity : T.Viscosity
  selectedLayerThickness : T.Thickness
  selectedFlatPlateDrag : T.DragValue
  selectedSeparationLocation : T.Location

  fluidDensityValue : ℝ
  viscosityConstantValue : T.Viscosity -> ℝ
  steadyPlanarTangentialVelocityValue : ℝ -> ℝ -> ℝ
  steadyPlanarNormalVelocityValue : ℝ -> ℝ -> ℝ
  steadyPlanarFieldDomain : Set (Real × Real)
  wallTangentialVelocityValue : ℝ -> ℝ
  wallNormalVelocityValue : ℝ -> ℝ
  outerTangentialVelocityValue : ℝ -> ℝ
  outerPressureValue : ℝ -> ℝ
  separationLocationCoordinateValueAt : T.Location -> ℝ
  selectedPressureProbeTransitTimeValue : ℝ
  flatPlateProfileValue : Real → Real
  flatPlateNormalVelocityValue : Real → Real → Real
  flatPlateWidthValue : Real
  flatPlateLengthValue : Real
  flatPlateFreeStreamSpeedValue : Real

  streamlineDiagrams : T.Diagram
  obstacleRecord : T.Record
  curvedChannelRecord : T.Record
  cylinderRecord : T.Record
  suctionRecord : T.Record
  waterChannel : T.Apparatus

  fullViscousDescription : T.Description
  freeFluidInviscidDescription : T.Description
  reducedBoundaryLayerDescription : T.Description
  zeroViscosityCompositeDescription : T.Description
  selectedSeparatedFlowPattern : T.FlowPattern

  interceptedLayerCause : T.Cause
  separationSuppressedOutcome : T.Outcome
  cylinderRunBackground : T.Background
  slotSuctionIntervention : T.Intervention
  wallVorticityMechanism : T.Mechanism

  smallViscosityRegime : T.Regime
  freeFluidRegime : T.Regime
  wallLayerRegime : T.Regime
  flatPlateRegime : T.Regime
  separationRegime : T.Regime
  visualizationRegime : T.Regime
  suctionRegime : T.Regime

  fluidIncompressibleAt : T.Fluid -> T.Regime -> Prop
  equationGovernsFlowAt : T.Equation -> T.Flow -> T.Regime -> Prop
  equationConstrainsFlowAt : T.Equation -> T.Flow -> T.Regime -> Prop
  steadyPlanarFieldsRepresentLayerFlowAt :
    (ℝ -> ℝ -> ℝ) -> (ℝ -> ℝ -> ℝ) -> (ℝ -> ℝ) ->
      T.PressureProfile -> T.Flow -> T.Regime -> Prop
  flatPlateProfileRepresentsSelectedFlowAt :
    (Real → Real) → (Real → Real → Real) → T.VelocityProfile → T.Flow → T.Regime → Prop
  boundaryVelocityValuesRepresentSelectedFlowsAt :
    BoundaryLayerVelocityMatchingReadout -> T.Flow -> T.Boundary ->
      T.Flow -> T.Regime -> Prop
  inertiaRelevantAt : T.Flow -> T.Regime -> Prop
  viscositySmallAt : T.Viscosity -> T.Flow -> T.Regime -> Prop
  descriptionRepresentsFlowAt :
    T.Description -> T.Flow -> T.Regime -> Prop
  descriptionValidAt : T.Description -> T.Regime -> Prop
  viscosityNegligibleInRegionAt :
    T.Viscosity -> T.Region -> T.Flow -> T.Regime -> Prop
  largeVelocityGradientInRegionAt :
    T.Region -> T.Flow -> T.Regime -> Prop
  viscousEffectAccumulatesAt : T.Flow -> T.Regime -> Prop
  inviscidPredictionDisagreesWithObservationAt :
    T.Flow -> T.Body -> T.Regime -> Prop
  arbitrarilySmallViscosityDisturbsFlowAt :
    T.Viscosity -> T.Flow -> T.Regime -> Prop

  irrotationalFlowAdmissibleAt : T.Flow -> T.Regime -> Prop
  irrotationalFlowPreservedAt : T.Flow -> T.Regime -> Prop
  boundaryVorticityEntersFreeFluidAt :
    T.Boundary -> T.VorticityCarrier -> T.Flow -> T.Regime -> Prop
  cyclicViscousWorkAccumulatesAt : T.Flow -> T.Regime -> Prop
  closedStreamlineVorticityConstantAt : T.Flow -> T.Regime -> Prop

  fluidAdheresToBoundaryAt :
    T.Fluid -> T.Boundary -> T.Regime -> Prop
  tangentialVelocityMatchesBoundaryAt :
    T.VelocityProfile -> T.Boundary -> T.Regime -> Prop
  surfacePathNotTooLongAt : T.Flow -> T.Boundary -> T.Regime -> Prop
  transitionLayerThinAt :
    T.Layer -> T.Boundary -> T.Thickness -> T.Regime -> Prop
  layerThicknessHasFirstOrderScalingAt :
    T.Thickness -> T.Viscosity -> T.Regime -> Prop
  normalVelocityHasFirstOrderScalingAt :
    T.VelocityProfile -> T.Viscosity -> T.Regime -> Prop
  transversePressureDifferenceNegligibleAt :
    T.Layer -> T.Regime -> Prop
  streamlineCurvatureNegligibleAt : T.Layer -> T.Regime -> Prop
  outerPressureImposedOnLayerAt :
    T.PressureProfile -> T.Layer -> T.Regime -> Prop
  systematicOmissionYieldsEquationAt :
    T.Equation -> T.Equation -> T.Layer -> T.Regime -> Prop
  reductionYieldsContinuityEquationAt :
    T.Equation -> T.Equation -> T.Layer -> T.Regime -> Prop
  reducedEquationsCoupledAt :
    T.Equation -> T.Equation -> T.Flow -> T.Regime -> Prop
  initialProfileAndPressurePermitMarchingAt :
    T.VelocityProfile -> T.PressureProfile -> T.Equation -> T.Regime -> Prop
  wallSingularitiesRemainAt : T.Boundary -> T.Equation -> T.Regime -> Prop

  similarityReductionYieldsProfileAt :
    T.Flow -> T.VelocityProfile -> T.Equation -> T.Regime -> Prop
  numericalCalculationYieldsDragAt :
    T.VelocityProfile -> T.DragValue -> T.Body -> T.Regime -> Prop

  flowSeparatesFromBoundaryAt :
    T.Flow -> T.Boundary -> T.Location -> T.Regime -> Prop
  separationLocationFixedByExternalConditionsAt :
    T.Location -> T.Flow -> T.Regime -> Prop
  separatedLayerEmitsVorticityAt :
    T.Layer -> T.VorticityCarrier -> T.Flow -> T.Regime -> Prop
  emittedVorticityAltersFreeFlowAt :
    T.VorticityCarrier -> T.Flow -> T.Regime -> Prop
  viscosityChangeOnlyChangesLayerThicknessAt :
    T.Viscosity -> T.Layer -> T.FlowPattern -> T.Regime -> Prop
  separationThresholdCalculatedAt :
    T.PressureProfile -> T.Boundary -> T.Regime -> Prop
  kineticEnergyAccountPlausibleAt :
    T.Layer -> T.PressureProfile -> T.Regime -> Prop

  freeFluidTreatedAsInviscidAt :
    T.Flow -> T.Description -> T.Regime -> Prop
  boundaryLayerGovernedByFreeFlowAt :
    T.Layer -> T.Flow -> T.Regime -> Prop
  boundaryLayerShapesFreeFlowAt :
    T.Layer -> T.Flow -> T.Regime -> Prop
  descriptionsMutuallyCoupledAt :
    T.Description -> T.Description -> T.Regime -> Prop
  descriptionHasFlowPatternAt :
    T.Description -> T.FlowPattern -> T.Regime -> Prop
  descriptionDeidealizesToAt :
    T.Description -> T.Description -> T.Regime -> Prop
  flowPatternTranslatesAt :
    T.FlowPattern -> T.FlowPattern -> T.Regime -> Prop

  apparatusOperatesAt : T.Apparatus -> T.Regime -> Prop
  apparatusPreparesNearlyVorticityFreeFlowAt :
    T.Apparatus -> T.Flow -> T.Regime -> Prop
  micaRecordObtainedAt :
    T.Apparatus -> T.Record -> T.Regime -> Prop
  recordIndicatesSeparationAt :
    T.Record -> T.Body -> T.Regime -> Prop
  diagramRepresentsFlowAt : T.Diagram -> T.Flow -> T.Regime -> Prop
  diagramQuantitativelyAccurateAt : T.Diagram -> T.Regime -> Prop

  slotInterceptsLayerAt :
    T.Intervention -> T.Layer -> T.Boundary -> T.Regime -> Prop
  removedWaterFractionNegligibleAt : T.Intervention -> T.Regime -> Prop
  separationSuppressedAt :
    T.Flow -> T.Boundary -> T.Record -> T.Regime -> Prop
  separationRelocatedToBoundaryAt :
    T.Flow -> T.Boundary -> T.Record -> T.Regime -> Prop

  causeObservedWithOutcomeAt :
    T.Cause -> T.Outcome -> T.Background -> T.Regime -> Prop
  outcomePossibleWithoutInterventionAt :
    T.Outcome -> T.Background -> T.Regime -> Prop
  interventionSetsCause : T.Intervention -> T.Cause -> Prop
  interventionAvailableAt :
    T.Intervention -> T.Background -> T.Regime -> Prop
  interventionPreservesBackgroundAt :
    T.Intervention -> T.Background -> T.Regime -> Prop
  alternativeOutcomeChannelsControlledAt :
    T.Intervention -> T.Outcome -> T.Background -> T.Regime -> Prop
  outcomePossibleUnderInterventionAt :
    T.Intervention -> T.Outcome -> T.Background -> T.Regime -> Prop
  mechanismMediatesAt :
    T.Mechanism -> T.Cause -> T.Outcome -> T.Regime -> Prop
  mechanismCausallyExplainsAt :
    T.Mechanism -> T.Cause -> T.Outcome -> T.Regime -> Prop

  modelOfTheory : PrandtlModel -> PrandtlTheory -> Prop
  evidenceAccessibleAt : PrandtlEvidence -> T.Regime -> Prop
  evidenceObtainsAt : PrandtlEvidence -> T.Regime -> Prop
  evidenceSupportsModelAt :
    PrandtlEvidence -> PrandtlModel -> T.Regime -> Prop
  evidenceRulesOutModelAt :
    PrandtlEvidence -> PrandtlModel -> T.Regime -> Prop
  evidenceIndicatesOutcomeAt :
    PrandtlEvidence -> PrandtlOutcome -> T.Regime -> Prop
  modelPredictsOutcomeAt :
    PrandtlModel -> PrandtlOutcome -> T.Regime -> Prop
  outcomePredictedBeforeEvidenceAt :
    PrandtlModel -> PrandtlOutcome -> PrandtlEvidence -> T.Regime -> Prop
  modelAdjustedAfterEvidenceAt :
    PrandtlModel -> PrandtlEvidence -> T.Regime -> Prop

  statusClaimEstablishedAt : PrandtlStatusClaim -> T.Regime -> Prop

  modelRepresentsWorldAt : PrandtlModel -> PrandtlWorld -> T.Regime -> Prop
  modelEntailsClaimAt : PrandtlModel -> PrandtlModelClaim -> T.Regime -> Prop
  theoryEntailsClaimAt :
    PrandtlTheory -> PrandtlModelClaim -> T.Regime -> Prop
  claimTrueInWorldAt :
    PrandtlWorld -> PrandtlModelClaim -> T.Regime -> Prop

namespace BoundaryLayerFramework

variable {T : Prandtl1904Types}

/-! ## Displayed steady planar boundary-layer equations -/

/-- The streamwise derivative `partial u / partial x` of Prandtl's selected
steady tangential velocity field. -/
noncomputable def tangentialStreamwiseDerivativeValueAt
    (framework : BoundaryLayerFramework T) (x y : ℝ) : ℝ :=
  deriv (fun x' => framework.steadyPlanarTangentialVelocityValue x' y) x

/-- The normal derivative `partial u / partial y` of Prandtl's selected
steady tangential velocity field. -/
noncomputable def tangentialNormalDerivativeValueAt
    (framework : BoundaryLayerFramework T) (x y : ℝ) : ℝ :=
  deriv (fun y' => framework.steadyPlanarTangentialVelocityValue x y') y

/-- The normal derivative `partial v / partial y` of Prandtl's selected
steady normal velocity field. -/
noncomputable def normalNormalDerivativeValueAt
    (framework : BoundaryLayerFramework T) (x y : ℝ) : ℝ :=
  deriv (fun y' => framework.steadyPlanarNormalVelocityValue x y') y

/-- The streamwise pressure derivative `dp / dx` imposed by the free fluid. -/
noncomputable def outerPressureStreamwiseDerivativeValueAt
    (framework : BoundaryLayerFramework T) (x : ℝ) : ℝ :=
  deriv framework.outerPressureValue x

/--
Proceedings p. 488 requires pressure increase in the direction of the actual
outer flow, not merely a positive gradient in an arbitrarily oriented chart.
The positive transit-time probe retains both the local directional derivative
and an actual pressure increase between the selected physical positions.
-/
def FlowDirectedAdversePressureRiseAt
    (framework : BoundaryLayerFramework T)
    (location : T.Location) : Prop :=
  let coordinate := framework.separationLocationCoordinateValueAt location
  let outerVelocity := framework.outerTangentialVelocityValue coordinate
  0 < framework.selectedPressureProbeTransitTimeValue ∧
    DifferentiableAt ℝ framework.outerPressureValue coordinate ∧
      0 < outerVelocity *
          framework.outerPressureStreamwiseDerivativeValueAt coordinate ∧
        framework.outerPressureValue coordinate <
          framework.outerPressureValue
            (coordinate + outerVelocity *
              framework.selectedPressureProbeTransitTimeValue)

/-- The selected adverse pressure condition fixes its physical profile and scope. -/
def adversePressureRiseAt
    (framework : BoundaryLayerFramework T)
    (profile : T.PressureProfile) (boundary : T.Boundary)
    (regime : T.Regime) : Prop :=
  profile = framework.outerPressureProfile ∧
    boundary = framework.solidBoundary ∧
      regime = framework.separationRegime ∧
        framework.FlowDirectedAdversePressureRiseAt
          framework.selectedSeparationLocation

/-- Necessity is the actual implication from separation to directed pressure rise. -/
def adversePressureRiseNecessaryForSeparationAt
    (framework : BoundaryLayerFramework T)
    (profile : T.PressureProfile) (boundary : T.Boundary)
    (regime : T.Regime) : Prop :=
  ∀ (flow : T.Flow) (location : T.Location),
    framework.flowSeparatesFromBoundaryAt flow boundary location regime ->
      framework.adversePressureRiseAt profile boundary regime

/-- The pressure gradient follows the selected flow in either chart orientation. -/
theorem flow_directed_pressure_rise_has_aligned_velocity_and_gradient
    (framework : BoundaryLayerFramework T)
    (rise : framework.FlowDirectedAdversePressureRiseAt
      framework.selectedSeparationLocation) :
    let coordinate :=
      framework.separationLocationCoordinateValueAt
        framework.selectedSeparationLocation
    (0 < framework.outerTangentialVelocityValue coordinate ∧
      0 < framework.outerPressureStreamwiseDerivativeValueAt coordinate) ∨
    (framework.outerTangentialVelocityValue coordinate < 0 ∧
      framework.outerPressureStreamwiseDerivativeValueAt coordinate < 0) := by
  exact mul_pos_iff.mp rise.2.2.1

/-- The second normal derivative `partial^2 u / partial y^2` retained on the
right-hand side of Prandtl's reduced momentum equation. -/
noncomputable def tangentialSecondNormalDerivativeValueAt
    (framework : BoundaryLayerFramework T) (x y : ℝ) : ℝ :=
  deriv (fun y' => framework.tangentialNormalDerivativeValueAt x y') y

/-- Regularity required for the displayed p. 487 derivatives to denote actual
derivatives rather than Lean's totalized `deriv` fallback. -/
def SteadyPlanarBoundaryLayerRegularityAt
    (framework : BoundaryLayerFramework T) : Prop :=
  ∀ x y, (x, y) ∈ framework.steadyPlanarFieldDomain ->
    DifferentiableAt ℝ
        (fun x' => framework.steadyPlanarTangentialVelocityValue x' y) x ∧
      DifferentiableAt ℝ
          (fun y' => framework.steadyPlanarTangentialVelocityValue x y') y ∧
        DifferentiableAt ℝ
            (fun y' => framework.steadyPlanarNormalVelocityValue x y') y ∧
          DifferentiableAt ℝ framework.outerPressureValue x ∧
            DifferentiableAt ℝ
              (fun y' => framework.tangentialNormalDerivativeValueAt x y') y

/-- Prandtl's displayed steady planar tangential-momentum equation on original
proceedings p. 487:
`rho (u partial_x u + v partial_y u) + partial_x p = k partial_y^2 u`. -/
def SteadyPlanarBoundaryMomentumFormulaAt
    (framework : BoundaryLayerFramework T) : Prop :=
  ∀ x y, (x, y) ∈ framework.steadyPlanarFieldDomain ->
    framework.fluidDensityValue *
          (framework.steadyPlanarTangentialVelocityValue x y *
              framework.tangentialStreamwiseDerivativeValueAt x y +
            framework.steadyPlanarNormalVelocityValue x y *
              framework.tangentialNormalDerivativeValueAt x y) +
        framework.outerPressureStreamwiseDerivativeValueAt x =
      framework.viscosityConstantValue framework.selectedPositiveViscosity *
        framework.tangentialSecondNormalDerivativeValueAt x y

/-- Prandtl's displayed steady planar incompressibility equation on original
proceedings p. 487: `partial_x u + partial_y v = 0`. -/
def SteadyPlanarContinuityFormulaAt
    (framework : BoundaryLayerFramework T) : Prop :=
  ∀ x y, (x, y) ∈ framework.steadyPlanarFieldDomain ->
    framework.tangentialStreamwiseDerivativeValueAt x y +
        framework.normalNormalDerivativeValueAt x y = 0

/-- The selected wall may move; its two velocity components remain separate
from the free-fluid tangential velocity reached outside the thin layer. -/
def selectedBoundaryVelocityMatchingReadout
    (framework : BoundaryLayerFramework T) :
    BoundaryLayerVelocityMatchingReadout where
  tangentialVelocityValue := framework.steadyPlanarTangentialVelocityValue
  normalVelocityValue := framework.steadyPlanarNormalVelocityValue
  wallTangentialVelocityValue := framework.wallTangentialVelocityValue
  wallNormalVelocityValue := framework.wallNormalVelocityValue
  outerTangentialVelocityValue := framework.outerTangentialVelocityValue

/-- Original pp. 486-487: fluid velocity agrees with the solid surface and
recovers the selected free-fluid tangential velocity outside the layer. -/
def SteadyPlanarBoundaryVelocityMatchingFormulaAt
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.boundaryVelocityValuesRepresentSelectedFlowsAt
      framework.selectedBoundaryVelocityMatchingReadout
        framework.boundaryLayerFlow framework.solidBoundary
          framework.freeFluidFlow framework.wallLayerRegime ∧
    BoundaryLayerVelocityMatchingReadout.HasVelocityBoundaryConditionsAt
      framework.selectedBoundaryVelocityMatchingReadout

/-- The source-level p. 487 equation pair, tied to the selected layer flow and
outer pressure profile. Positivity of density and the selected viscosity
constant keeps the physical coefficients explicit rather than hiding them in
the names of abstract equation objects. -/
def SteadyPlanarBoundaryLayerEquationFormulaAt
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.steadyPlanarFieldsRepresentLayerFlowAt
      framework.steadyPlanarTangentialVelocityValue
      framework.steadyPlanarNormalVelocityValue framework.outerPressureValue
        framework.outerPressureProfile framework.boundaryLayerFlow
          framework.wallLayerRegime ∧
    0 < framework.fluidDensityValue ∧
      0 < framework.viscosityConstantValue framework.selectedPositiveViscosity ∧
        framework.SteadyPlanarBoundaryLayerRegularityAt ∧
          framework.SteadyPlanarBoundaryMomentumFormulaAt ∧
            framework.SteadyPlanarContinuityFormulaAt ∧
              framework.SteadyPlanarBoundaryVelocityMatchingFormulaAt ∧
                framework.steadyPlanarFieldDomain.Nonempty ∧
                  ∀ point ∈ framework.steadyPlanarFieldDomain, 0 ≤ point.2

def toThinViscousBoundaryLayerReductionContext
    (framework : BoundaryLayerFramework T) :
    ThinViscousBoundaryLayerReductionContext
      T.Fluid T.Flow T.Boundary T.Layer T.Equation T.PressureProfile
        T.VelocityProfile T.Viscosity T.Thickness T.Regime where
  selectedFluid := framework.selectedFluid
  selectedFullFlow := framework.fullViscousFlow
  selectedLayerFlow := framework.boundaryLayerFlow
  selectedBoundary := framework.solidBoundary
  selectedLayer := framework.transitionLayer
  selectedFullMomentumEquation := framework.fullViscousEquation
  selectedIncompressibilityEquation := framework.incompressibilityEquation
  selectedReducedMomentumEquation :=
    framework.reducedBoundaryMomentumEquation
  selectedReducedContinuityEquation := framework.reducedContinuityEquation
  selectedOuterPressure := framework.outerPressureProfile
  selectedWallVelocity := framework.initialTangentialVelocity
  selectedScaledNormalVelocity := framework.scaledNormalVelocity
  selectedFriction := framework.selectedPositiveViscosity
  selectedThickness := framework.selectedLayerThickness
  selectedRegime := framework.wallLayerRegime
  fullMomentumEquationGovernsFlowAt := framework.equationGovernsFlowAt
  fluidAdheresToBoundaryAt := framework.fluidAdheresToBoundaryAt
  tangentialVelocityMatchesWallAt :=
    framework.tangentialVelocityMatchesBoundaryAt
  transitionLayerThinAt := framework.transitionLayerThinAt
  thicknessScalesWithFrictionAt :=
    framework.layerThicknessHasFirstOrderScalingAt
  normalVelocityLowerOrderAt := framework.normalVelocityHasFirstOrderScalingAt
  transversePressureDifferenceNegligibleAt :=
    framework.transversePressureDifferenceNegligibleAt
  outerPressureImposedOnLayerAt := framework.outerPressureImposedOnLayerAt
  reductionYieldsMomentumEquationAt :=
    framework.systematicOmissionYieldsEquationAt
  reductionYieldsContinuityEquationAt :=
    framework.reductionYieldsContinuityEquationAt
  reducedEquationsCoupledAt := framework.reducedEquationsCoupledAt

def thinViscousBoundaryLayerReductionModel
    (framework : BoundaryLayerFramework T) :=
  framework.toThinViscousBoundaryLayerReductionContext.selectedModel

def toThinViscousBoundaryLayerReductionInterpretation
    (framework : BoundaryLayerFramework T) :
    ThinViscousBoundaryLayerReductionInterpretation
      PrandtlTheory PrandtlWorld T.Fluid T.Flow T.Boundary T.Layer T.Equation
        T.PressureProfile T.VelocityProfile T.Viscosity T.Thickness T.Regime where
  theoryUsesModel := fun theory _model =>
    framework.modelOfTheory .coupledBoundaryLayer theory
  modelRepresentsWorld := fun _model world =>
    framework.modelRepresentsWorldAt
      .coupledBoundaryLayer world framework.wallLayerRegime
  theoryClaim := fun theory _model _claim =>
    framework.theoryEntailsClaimAt
      theory .reducedBoundaryEquations framework.wallLayerRegime
  physicalClaim := fun world _model _claim =>
    framework.claimTrueInWorldAt
      world .reducedBoundaryEquations framework.wallLayerRegime

theorem shared_boundary_layer_model_retains_exact_prandtl_semantics
    (framework : BoundaryLayerFramework T) :
    framework.toThinViscousBoundaryLayerReductionContext.SelectedSemanticsAt
      framework.thinViscousBoundaryLayerReductionModel :=
  rfl

/--
The source-native part of Prandtl's wall-layer argument that is shared with
Blasius: governing viscous dynamics, adherence, thin-layer scaling, and
pressure inheritance. Equation reduction and coupling are not included.
-/
def SelectedPrandtlBoundaryLayerReductionSetup
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.equationGovernsFlowAt
      framework.fullViscousEquation framework.fullViscousFlow
        framework.wallLayerRegime ∧
    framework.fluidAdheresToBoundaryAt
      framework.selectedFluid framework.solidBoundary
        framework.wallLayerRegime ∧
    framework.tangentialVelocityMatchesBoundaryAt
      framework.initialTangentialVelocity framework.solidBoundary
        framework.wallLayerRegime ∧
    framework.transitionLayerThinAt
      framework.transitionLayer framework.solidBoundary
        framework.selectedLayerThickness framework.wallLayerRegime ∧
    framework.layerThicknessHasFirstOrderScalingAt
      framework.selectedLayerThickness framework.selectedPositiveViscosity
        framework.wallLayerRegime ∧
    framework.normalVelocityHasFirstOrderScalingAt
      framework.scaledNormalVelocity framework.selectedPositiveViscosity
        framework.wallLayerRegime ∧
    framework.transversePressureDifferenceNegligibleAt
      framework.transitionLayer framework.wallLayerRegime ∧
    framework.outerPressureImposedOnLayerAt
      framework.outerPressureProfile framework.transitionLayer
        framework.wallLayerRegime

theorem paper_setup_makes_shared_selected_boundary_layer_setup
    (framework : BoundaryLayerFramework T)
    (setup : framework.SelectedPrandtlBoundaryLayerReductionSetup) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.SelectedBoundaryLayerReductionSetupAt
        framework.thinViscousBoundaryLayerReductionModel :=
  ⟨framework.shared_boundary_layer_model_retains_exact_prandtl_semantics,
    setup⟩

def toValidityContext (framework : BoundaryLayerFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.descriptionValidAt

def toTranslatedDeidealizationContext
    (framework : BoundaryLayerFramework T) :
    TranslatedDeidealizationContext
      T.Description T.Description T.FlowPattern T.FlowPattern T.Regime where
  idealHas := framework.descriptionHasFlowPatternAt
  deidealizesTo := fun ideal concrete sourceRegime targetRegime =>
    sourceRegime = targetRegime /\
      framework.descriptionDeidealizesToAt ideal concrete targetRegime
  propertyTranslation :=
    fun idealProperty concreteProperty sourceRegime targetRegime =>
      sourceRegime = targetRegime /\
        framework.flowPatternTranslatesAt
          idealProperty concreteProperty targetRegime
  concreteHas := framework.descriptionHasFlowPatternAt

def toInterventionContext
    (framework : BoundaryLayerFramework T) :
    InterventionContext T.Cause T.Outcome T.Background T.Intervention T.Regime where
  observedTogether := framework.causeObservedWithOutcomeAt
  baselinePossible := framework.outcomePossibleWithoutInterventionAt
  setsCause := framework.interventionSetsCause
  interventionAvailableAt := framework.interventionAvailableAt
  relevantBackgroundPreservedAt :=
    framework.interventionPreservesBackgroundAt
  alternativeOutcomeChannelsControlledAt :=
    framework.alternativeOutcomeChannelsControlledAt
  underInterventionPossible := framework.outcomePossibleUnderInterventionAt

def toPerformedSuctionInterventionContext
    (framework : BoundaryLayerFramework T) :
    PerformedInterventionContext
      T.Cause T.Outcome T.Background T.Intervention T.Regime where
  toInterventionContext := framework.toInterventionContext
  interventionPerformedAt := fun intervention background regime =>
    intervention = framework.slotSuctionIntervention ∧
      background = framework.cylinderRunBackground ∧
        regime = framework.suctionRegime ∧
          framework.slotInterceptsLayerAt
            intervention framework.transitionLayer
              framework.cylinderBoundary regime

def toCausalExplanationContext
    (framework : BoundaryLayerFramework T) :
    CausalExplanationContext
      T.Cause T.Outcome T.Background T.Intervention T.Regime T.Mechanism where
  intervention := framework.toInterventionContext
  mediatedBy := framework.mechanismMediatesAt
  causallyExplains := framework.mechanismCausallyExplainsAt

def toModelExclusionContext
    (framework : BoundaryLayerFramework T) :
    ModelExclusionContext PrandtlModel PrandtlEvidence T.Regime where
  modelEvidence :=
    { accessible := framework.evidenceAccessibleAt
      obtains := framework.evidenceObtainsAt
      supportsModel := framework.evidenceSupportsModelAt }
  rulesOutModel := framework.evidenceRulesOutModelAt

def toEstablishmentStatusContext
    (framework : BoundaryLayerFramework T) :
    EstablishmentStatusContext PrandtlStatusClaim T.Regime where
  establishedAt := framework.statusClaimEstablishedAt

def SmallViscosityProblemSetup
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.fluidIncompressibleAt
      framework.selectedFluid framework.smallViscosityRegime ∧
    framework.equationGovernsFlowAt
        framework.fullViscousEquation framework.fullViscousFlow
          framework.smallViscosityRegime ∧
      framework.equationConstrainsFlowAt
          framework.incompressibilityEquation framework.fullViscousFlow
            framework.smallViscosityRegime ∧
        framework.inertiaRelevantAt
            framework.fullViscousFlow framework.smallViscosityRegime ∧
          framework.viscositySmallAt
            framework.selectedPositiveViscosity framework.fullViscousFlow
              framework.smallViscosityRegime ∧
            framework.descriptionRepresentsFlowAt
              framework.fullViscousDescription framework.fullViscousFlow
                framework.smallViscosityRegime

def SmallViscosityRegimeCalculation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.SmallViscosityProblemSetup ->
    framework.descriptionValidAt
        framework.freeFluidInviscidDescription framework.freeFluidRegime ∧
      ¬framework.descriptionValidAt
        framework.freeFluidInviscidDescription framework.wallLayerRegime ∧
      framework.viscosityNegligibleInRegionAt
        framework.selectedPositiveViscosity framework.bulkRegion
          framework.freeFluidFlow framework.freeFluidRegime ∧
      framework.largeVelocityGradientInRegionAt
        framework.wallLayerRegion framework.boundaryLayerFlow
          framework.wallLayerRegime ∧
      framework.viscousEffectAccumulatesAt
        framework.fullViscousFlow framework.smallViscosityRegime ∧
      framework.inviscidPredictionDisagreesWithObservationAt
        framework.dirichletSphereFlow framework.sphere
          framework.smallViscosityRegime ∧
      framework.arbitrarilySmallViscosityDisturbsFlowAt
        framework.selectedPositiveViscosity framework.dirichletSphereFlow
          framework.smallViscosityRegime

def EstablishedRegimeSplit
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.SmallViscosityProblemSetup ∧
    framework.descriptionValidAt
        framework.freeFluidInviscidDescription framework.freeFluidRegime ∧
      ¬framework.descriptionValidAt
        framework.freeFluidInviscidDescription framework.wallLayerRegime ∧
      framework.viscosityNegligibleInRegionAt
        framework.selectedPositiveViscosity framework.bulkRegion
          framework.freeFluidFlow framework.freeFluidRegime ∧
      framework.largeVelocityGradientInRegionAt
        framework.wallLayerRegion framework.boundaryLayerFlow
          framework.wallLayerRegime ∧
      framework.viscousEffectAccumulatesAt
        framework.fullViscousFlow framework.smallViscosityRegime ∧
      framework.inviscidPredictionDisagreesWithObservationAt
        framework.dirichletSphereFlow framework.sphere
          framework.smallViscosityRegime ∧
      framework.arbitrarilySmallViscosityDisturbsFlowAt
        framework.selectedPositiveViscosity framework.dirichletSphereFlow
          framework.smallViscosityRegime

theorem small_viscosity_requires_bulk_and_boundary_regime_split
    (framework : BoundaryLayerFramework T)
    (setup : framework.SmallViscosityProblemSetup)
    (calculation : framework.SmallViscosityRegimeCalculation) :
    framework.EstablishedRegimeSplit := by
  rcases calculation setup with
    ⟨bulkValid, wallInvalid, bulkNegligible, wallGradient,
      accumulates, mismatch, disturbance⟩
  exact
    ⟨setup, bulkValid, wallInvalid, bulkNegligible, wallGradient,
      accumulates, mismatch, disturbance⟩

theorem free_fluid_inviscid_description_is_regime_restricted
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedRegimeSplit) :
    framework.toValidityContext.RegimeRestricted
      framework.freeFluidInviscidDescription := by
  exact
    ⟨framework.freeFluidRegime, framework.wallLayerRegime,
      result.2.1, result.2.2.1⟩

def VorticityAndAccumulationCalculation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedRegimeSplit ->
    framework.irrotationalFlowAdmissibleAt
        framework.freeFluidFlow framework.freeFluidRegime ∧
      framework.boundaryVorticityEntersFreeFluidAt
        framework.solidBoundary framework.emittedVorticityLayer
          framework.freeFluidFlow framework.smallViscosityRegime ∧
      framework.cyclicViscousWorkAccumulatesAt
        framework.fullViscousFlow framework.smallViscosityRegime ∧
      framework.closedStreamlineVorticityConstantAt
        framework.fullViscousFlow framework.smallViscosityRegime

def EstablishedVorticityAndAccumulation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedRegimeSplit ∧
    framework.irrotationalFlowAdmissibleAt
        framework.freeFluidFlow framework.freeFluidRegime ∧
      framework.boundaryVorticityEntersFreeFluidAt
        framework.solidBoundary framework.emittedVorticityLayer
          framework.freeFluidFlow framework.smallViscosityRegime ∧
      framework.cyclicViscousWorkAccumulatesAt
        framework.fullViscousFlow framework.smallViscosityRegime ∧
      framework.closedStreamlineVorticityConstantAt
        framework.fullViscousFlow framework.smallViscosityRegime

theorem boundary_vorticity_and_cyclic_accumulation_survive_small_viscosity
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (calculation : framework.VorticityAndAccumulationCalculation) :
    framework.EstablishedVorticityAndAccumulation := by
  rcases calculation regime with
    ⟨admissible, boundaryVorticity, accumulation, closedStreamlines⟩
  exact
    ⟨regime, admissible, boundaryVorticity, accumulation,
      closedStreamlines⟩

def BoundaryLayerSurfacePathScope
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.surfacePathNotTooLongAt
    framework.boundaryLayerFlow framework.solidBoundary
      framework.wallLayerRegime

def BoundaryLayerReductionCalculation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedRegimeSplit ->
    framework.BoundaryLayerSurfacePathScope ->
    framework.equationGovernsFlowAt
        framework.fullViscousEquation framework.fullViscousFlow
          framework.wallLayerRegime ∧
      framework.fluidAdheresToBoundaryAt
        framework.selectedFluid framework.solidBoundary
          framework.wallLayerRegime ∧
      framework.tangentialVelocityMatchesBoundaryAt
        framework.initialTangentialVelocity framework.solidBoundary
          framework.wallLayerRegime ∧
      framework.transitionLayerThinAt
        framework.transitionLayer framework.solidBoundary
          framework.selectedLayerThickness framework.wallLayerRegime ∧
      framework.layerThicknessHasFirstOrderScalingAt
        framework.selectedLayerThickness framework.selectedPositiveViscosity
          framework.wallLayerRegime ∧
      framework.normalVelocityHasFirstOrderScalingAt
        framework.scaledNormalVelocity framework.selectedPositiveViscosity
          framework.wallLayerRegime ∧
      framework.transversePressureDifferenceNegligibleAt
        framework.transitionLayer framework.wallLayerRegime ∧
      framework.streamlineCurvatureNegligibleAt
        framework.transitionLayer framework.wallLayerRegime ∧
      framework.outerPressureImposedOnLayerAt
        framework.outerPressureProfile framework.transitionLayer
          framework.wallLayerRegime ∧
      framework.systematicOmissionYieldsEquationAt
        framework.fullViscousEquation
          framework.reducedBoundaryMomentumEquation framework.transitionLayer
            framework.wallLayerRegime ∧
      framework.reductionYieldsContinuityEquationAt
        framework.incompressibilityEquation
          framework.reducedContinuityEquation framework.transitionLayer
            framework.wallLayerRegime ∧
      framework.reducedEquationsCoupledAt
        framework.reducedBoundaryMomentumEquation
          framework.reducedContinuityEquation framework.boundaryLayerFlow
            framework.wallLayerRegime ∧
      framework.SteadyPlanarBoundaryLayerEquationFormulaAt ∧
      framework.initialProfileAndPressurePermitMarchingAt
        framework.initialTangentialVelocity framework.outerPressureProfile
          framework.reducedBoundaryMomentumEquation framework.wallLayerRegime ∧
      framework.wallSingularitiesRemainAt
        framework.solidBoundary framework.reducedBoundaryMomentumEquation
          framework.wallLayerRegime

def EstablishedBoundaryLayerReduction
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedRegimeSplit ∧
    framework.BoundaryLayerSurfacePathScope ∧
      framework.equationGovernsFlowAt
        framework.fullViscousEquation framework.fullViscousFlow
          framework.wallLayerRegime ∧
      framework.fluidAdheresToBoundaryAt
        framework.selectedFluid framework.solidBoundary
          framework.wallLayerRegime ∧
      framework.tangentialVelocityMatchesBoundaryAt
        framework.initialTangentialVelocity framework.solidBoundary
          framework.wallLayerRegime ∧
      framework.transitionLayerThinAt
        framework.transitionLayer framework.solidBoundary
          framework.selectedLayerThickness framework.wallLayerRegime ∧
      framework.layerThicknessHasFirstOrderScalingAt
        framework.selectedLayerThickness framework.selectedPositiveViscosity
          framework.wallLayerRegime ∧
      framework.normalVelocityHasFirstOrderScalingAt
        framework.scaledNormalVelocity framework.selectedPositiveViscosity
          framework.wallLayerRegime ∧
      framework.transversePressureDifferenceNegligibleAt
        framework.transitionLayer framework.wallLayerRegime ∧
      framework.streamlineCurvatureNegligibleAt
        framework.transitionLayer framework.wallLayerRegime ∧
      framework.outerPressureImposedOnLayerAt
        framework.outerPressureProfile framework.transitionLayer
          framework.wallLayerRegime ∧
      framework.systematicOmissionYieldsEquationAt
        framework.fullViscousEquation
          framework.reducedBoundaryMomentumEquation framework.transitionLayer
            framework.wallLayerRegime ∧
      framework.reductionYieldsContinuityEquationAt
        framework.incompressibilityEquation
          framework.reducedContinuityEquation framework.transitionLayer
            framework.wallLayerRegime ∧
      framework.reducedEquationsCoupledAt
        framework.reducedBoundaryMomentumEquation
          framework.reducedContinuityEquation framework.boundaryLayerFlow
            framework.wallLayerRegime ∧
      framework.SteadyPlanarBoundaryLayerEquationFormulaAt ∧
      framework.initialProfileAndPressurePermitMarchingAt
        framework.initialTangentialVelocity framework.outerPressureProfile
          framework.reducedBoundaryMomentumEquation framework.wallLayerRegime ∧
      framework.wallSingularitiesRemainAt
        framework.solidBoundary framework.reducedBoundaryMomentumEquation
          framework.wallLayerRegime

theorem wall_adherence_and_scaling_yield_reduced_boundary_equations
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (scope : framework.BoundaryLayerSurfacePathScope)
    (calculation : framework.BoundaryLayerReductionCalculation) :
    framework.EstablishedBoundaryLayerReduction := by
  rcases calculation regime scope with
    ⟨governs, adheres, tangential, thin, thicknessScaling, normalScaling,
      pressureNegligible, curvatureNegligible, outerPressure, reduction,
      continuityReduction, coupledEquations, displayedFormula, marching,
      singularities⟩
  exact
    ⟨regime, scope, governs, adheres, tangential, thin, thicknessScaling,
      normalScaling, pressureNegligible, curvatureNegligible, outerPressure,
      reduction, continuityReduction, coupledEquations, displayedFormula,
      marching, singularities⟩

/--
The original source derivation retains Prandtl's regime split, short-wall-path
scope, and systematic omission calculation, but no completed reduction.
-/
def prandtlBoundaryLayerDerivationObtains
    (framework : BoundaryLayerFramework T) :
    PrandtlBoundaryLayerDerivation -> Prop
  | .thinWallLayerScalingAndOmission =>
      framework.EstablishedRegimeSplit ∧
        framework.BoundaryLayerSurfacePathScope ∧
          framework.BoundaryLayerReductionCalculation

/--
Prandtl's regime split, short-wall-path scope, and systematic omission
calculation make the shared technical route applicable before the completed
boundary-layer reduction is packaged.
-/
theorem prandtl_source_inputs_make_shared_boundary_layer_route_applicable
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (scope : framework.BoundaryLayerSurfacePathScope)
    (calculation : framework.BoundaryLayerReductionCalculation) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.RouteApplicableAt
        framework.thinViscousBoundaryLayerReductionModel := by
  rcases calculation regime scope with
    ⟨governs, adheres, wallMatch, thin, thicknessScaling, normalScaling,
      pressureNegligible, _curvatureNegligible, outerPressure, momentum,
      continuity, coupled, _displayedFormula, _marching, _singularities⟩
  have selectedSetup :=
    framework.paper_setup_makes_shared_selected_boundary_layer_setup
      ⟨governs, adheres, wallMatch, thin, thicknessScaling, normalScaling,
        pressureNegligible, outerPressure⟩
  have sharedCalculation :
      framework.thinViscousBoundaryLayerReductionModel.ReductionCalculation :=
    fun _setup => ⟨momentum, continuity, coupled⟩
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.setup_and_calculation_make_route_applicable
        selectedSetup.1 selectedSetup.2 sharedCalculation

/--
Original proceedings pp. 486-487: Prandtl's thin wall-layer scaling and
systematic omissions directly realize the shared derivational reduction. The
proof does not consume `EstablishedBoundaryLayerReduction` or the shared
output-led endpoint.
-/
theorem prandtl_source_inputs_realize_boundary_layer_derivational_reduction
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (scope : framework.BoundaryLayerSurfacePathScope)
    (calculation : framework.BoundaryLayerReductionCalculation) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.DirectBoundaryLayerDerivationalReductionAt :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.applicable_route_realizes_boundary_layer_derivational_reduction
      (framework.prandtl_source_inputs_make_shared_boundary_layer_route_applicable
        regime scope calculation)

/--
Original proceedings pp. 486-487: Prandtl's raw regime, path-scope, and
systematic-omission inputs realize the source-sensitive boundary-layer
derivational reduction without identifying this original thin-wall-layer
argument with Blasius's later imported-program order counting.
-/
theorem
    prandtl_source_inputs_realize_source_boundary_layer_derivational_reduction
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (scope : framework.BoundaryLayerSurfacePathScope)
    (calculation : framework.BoundaryLayerReductionCalculation) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.DirectSourceBoundaryLayerDerivationalReductionAt
        .thinWallLayerScalingAndOmission
        framework.prandtlBoundaryLayerDerivationObtains := by
  have route :=
    framework.prandtl_source_inputs_make_shared_boundary_layer_route_applicable
      regime scope calculation
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.source_derivation_and_applicable_route_realize_source_boundary_layer_derivational_reduction
        framework.thinViscousBoundaryLayerReductionModel
        .thinWallLayerScalingAndOmission
        framework.prandtlBoundaryLayerDerivationObtains
        ⟨regime, scope, calculation⟩ route

/--
Prandtl's raw pp. 486-487 route realizes the ordinary structural explanation
of the coupled reduced equations without consuming a completed endpoint.
-/
theorem prandtl_source_inputs_realize_structural_boundary_layer_reduction
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (scope : framework.BoundaryLayerSurfacePathScope)
    (calculation : framework.BoundaryLayerReductionCalculation) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.DirectStructuralCoupledBoundaryLayerReductionExplanationAt
        framework.thinViscousBoundaryLayerReductionModel := by
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.applicable_route_realizes_structural_boundary_layer_reduction
        framework.thinViscousBoundaryLayerReductionModel
        (framework.prandtl_source_inputs_make_shared_boundary_layer_route_applicable
          regime scope calculation)

/--
Prandtl's typed thin-wall-layer derivation refines the ordinary explanation
without identifying it with Blasius's imported-program order counting.
-/
theorem
    prandtl_source_inputs_realize_source_structural_boundary_layer_reduction
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (scope : framework.BoundaryLayerSurfacePathScope)
    (calculation : framework.BoundaryLayerReductionCalculation) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.DirectSourceStructuralCoupledBoundaryLayerReductionExplanationAt
        framework.thinViscousBoundaryLayerReductionModel
        .thinWallLayerScalingAndOmission
        framework.prandtlBoundaryLayerDerivationObtains := by
  exact
    framework.toThinViscousBoundaryLayerReductionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_boundary_layer_reduction
        framework.thinViscousBoundaryLayerReductionModel
        PrandtlBoundaryLayerDerivation.thinWallLayerScalingAndOmission
        framework.prandtlBoundaryLayerDerivationObtains
        ⟨regime, scope, calculation⟩
        (framework.prandtl_source_inputs_make_shared_boundary_layer_route_applicable
          regime scope calculation)

/-
Prandtl 1904, original proceedings p. 486: the thin transition-layer argument
is scoped to very small friction and a fluid path along the wall that is not
too long.
-/
theorem boundary_layer_reduction_retains_short_surface_path_scope
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.surfacePathNotTooLongAt
      framework.boundaryLayerFlow framework.solidBoundary
        framework.wallLayerRegime := by
  rcases result with
    ⟨_regime, shortPath, _governs, _adheres, _tangential, _thin,
      _thicknessScaling, _normalScaling, _pressureNegligible,
      _curvatureNegligible, _outerPressure, _reduction,
      _continuityReduction, _coupledEquations, _displayedFormula, _marching,
      _singularities⟩
  exact shortPath

/-
Prandtl 1904, original proceedings p. 487: the established wall-layer result
retains the displayed steady planar momentum and continuity equations, not
merely names for two reduced equation objects.
-/
theorem established_boundary_layer_reduction_retains_steady_planar_equations
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.SteadyPlanarBoundaryLayerEquationFormulaAt := by
  rcases result with
    ⟨_regime, _shortPath, _governs, _adheres, _tangential, _thin,
      _thicknessScaling, _normalScaling, _pressureNegligible,
      _curvatureNegligible, _outerPressure, _reduction,
      _continuityReduction, _coupledEquations, displayedFormula, _marching,
      _singularities⟩
  exact displayedFormula

/-- Prandtl's reduced equations are accompanied by actual matching to both
velocity components of the selected wall and to the free-fluid velocity. -/
theorem established_boundary_layer_reduction_retains_wall_and_outer_velocity_matching
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.SteadyPlanarBoundaryVelocityMatchingFormulaAt := by
  obtain ⟨_represents, _density, _viscosity, _regularity,
    _momentum, _continuity, boundary⟩ :=
    framework.established_boundary_layer_reduction_retains_steady_planar_equations
      result
  exact boundary.1

theorem established_reduction_realizes_shared_boundary_layer_model
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.EstablishedReductionAt
        framework.thinViscousBoundaryLayerReductionModel := by
  rcases result with
    ⟨_regime, _shortPath, governs, adheres, wallMatch, thin, scaling,
      normalLower, pressureNegligible, _curvatureNegligible, outerPressure,
      momentum, continuity, coupled, _displayedFormula, _marching,
      _singularities⟩
  exact
    ⟨framework.shared_boundary_layer_model_retains_exact_prandtl_semantics,
      governs, adheres, wallMatch, thin, scaling, normalLower,
      pressureNegligible, outerPressure, momentum, continuity, coupled⟩

theorem established_prandtl_reduction_exposes_selected_source_setup
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.SelectedPrandtlBoundaryLayerReductionSetup := by
  rcases result with
    ⟨_regime, _shortPath, governs, adheres, wallMatch, thin, scaling,
      normalLower, pressureNegligible, _curvatureNegligible, outerPressure,
      _momentum, _continuity, _coupled, _displayedFormula, _marching,
      _singularities⟩
  exact
    ⟨governs, adheres, wallMatch, thin, scaling, normalLower,
      pressureNegligible, outerPressure⟩

theorem established_shared_reduction_exposes_selected_prandtl_setup
    (framework : BoundaryLayerFramework T)
    (established :
      framework.toThinViscousBoundaryLayerReductionContext
        |>.EstablishedReductionAt
          framework.thinViscousBoundaryLayerReductionModel) :
    framework.SelectedPrandtlBoundaryLayerReductionSetup :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_reduction_exposes_setup established

/-
Prandtl 1904, original proceedings pp. 486-487: the full viscous equation,
wall-layer setup, scaling, pressure inheritance, and explicit omissions yield
the coupled reduced momentum and continuity equations.
-/
theorem established_prandtl_reduction_exhibits_nonvacuous_shared_boundary_layer_route
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.NonvacuousThinViscousBoundaryLayerReductionAt :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_reduction_exhibits_nonvacuous_boundary_layer_route
      (framework.established_reduction_realizes_shared_boundary_layer_model
        result)

/-- The original Prandtl source route realizes the stronger shared endpoint
without imposing the stationary-wall specialization used by Blasius. -/
theorem established_prandtl_reduction_realizes_velocity_matched_boundary_layer
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.VelocityMatchedBoundaryLayerReductionAt
        framework.selectedBoundaryVelocityMatchingReadout :=
  ⟨framework.established_prandtl_reduction_exhibits_nonvacuous_shared_boundary_layer_route
      result,
    (framework.established_boundary_layer_reduction_retains_wall_and_outer_velocity_matching
      result).2⟩

/--
Prandtl's full viscous setup, explicit equation reductions, and coupled layer
equations realize the shared scoped derivational-reduction semantics. His
separation and short-surface-path conclusions remain paper-local.
-/
theorem prandtl_boundary_layer_reduction_realizes_derivational_reduction
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.thinViscousBoundaryLayerReductionModel
      |>.DirectBoundaryLayerDerivationalReductionAt :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_boundary_layer_reduction_realizes_derivational_reduction
      (framework.established_reduction_realizes_shared_boundary_layer_model
        result)

theorem shared_boundary_layer_model_inputs_establish_prandtl_grounding
    (framework : BoundaryLayerFramework T)
    (setup : framework.SelectedPrandtlBoundaryLayerReductionSetup)
    (theoryUses :
      framework.modelOfTheory
        .coupledBoundaryLayer .incompressibleViscousHydrodynamics)
    (represents :
      framework.modelRepresentsWorldAt
        .coupledBoundaryLayer .representedWaterChannel
          framework.wallLayerRegime)
    (theoryTransfer :
      framework.theoryEntailsClaimAt
        .incompressibleViscousHydrodynamics .reducedBoundaryEquations
          framework.wallLayerRegime)
    (physicalTransfer :
      framework.claimTrueInWorldAt
        .representedWaterChannel .reducedBoundaryEquations
          framework.wallLayerRegime) :
    framework.toThinViscousBoundaryLayerReductionContext
      |>.TheoryModelGroundingAt
        framework.toThinViscousBoundaryLayerReductionInterpretation
          .incompressibleViscousHydrodynamics .representedWaterChannel
            framework.thinViscousBoundaryLayerReductionModel := by
  apply
    framework.toThinViscousBoundaryLayerReductionContext
      |>.theory_model_inputs_establish_grounding
        framework.toThinViscousBoundaryLayerReductionInterpretation
          .incompressibleViscousHydrodynamics .representedWaterChannel
            framework.thinViscousBoundaryLayerReductionModel
  · rfl
  · exact
      framework.paper_setup_makes_shared_selected_boundary_layer_setup setup
  · exact theoryUses
  · exact represents
  · intro _claim _holds
    exact theoryTransfer
  · intro _claim _holds
    exact physicalTransfer

def GroundedSharedBoundaryLayerReduction
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.TheoryModelGroundedReductionAt
      framework.toThinViscousBoundaryLayerReductionInterpretation
        PrandtlTheory.incompressibleViscousHydrodynamics
          PrandtlWorld.representedWaterChannel
            framework.thinViscousBoundaryLayerReductionModel

theorem established_prandtl_reduction_and_grounding_establish_shared_result
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedBoundaryLayerReduction)
    (grounding :
      framework.toThinViscousBoundaryLayerReductionContext
        |>.TheoryModelGroundingAt
          framework.toThinViscousBoundaryLayerReductionInterpretation
            .incompressibleViscousHydrodynamics .representedWaterChannel
              framework.thinViscousBoundaryLayerReductionModel) :
    framework.GroundedSharedBoundaryLayerReduction :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.established_reduction_and_grounding_establish_grounded_result
      (framework.established_reduction_realizes_shared_boundary_layer_model
        result) grounding

theorem grounded_prandtl_reduction_transfers_every_shared_claim
    (framework : BoundaryLayerFramework T)
    (grounded : framework.GroundedSharedBoundaryLayerReduction) :
    ∀ claim,
      (framework.toThinViscousBoundaryLayerReductionContext
        |>.toTheoryModelContext
          framework.toThinViscousBoundaryLayerReductionInterpretation
        |>.theoryEntails
          (ThinViscousBoundaryLayerReductionContext.reductionTheoryAt
            PrandtlTheory.incompressibleViscousHydrodynamics
              framework.thinViscousBoundaryLayerReductionModel)
          claim ()) ∧
      (framework.toThinViscousBoundaryLayerReductionContext
        |>.toTheoryModelContext
          framework.toThinViscousBoundaryLayerReductionInterpretation
        |>.trueIn
          (ThinViscousBoundaryLayerReductionContext.reductionWorldAt
            PrandtlWorld.representedWaterChannel
              framework.thinViscousBoundaryLayerReductionModel)
          claim ()) :=
  framework.toThinViscousBoundaryLayerReductionContext
    |>.grounded_reduction_transfers_all_claims grounded

/-! ## The actual wall force in the flat-plate calculation -/

/-- Original p. 487 uses u=f(y/sqrt(x)); it does not fix a complete decimal
value for the drag coefficient. The physical domain has x>0. -/
noncomputable def flatPlateTangentialValue
    (framework : BoundaryLayerFramework T) (x y : Real) : Real :=
  framework.flatPlateProfileValue (y / Real.sqrt x)

noncomputable def actualFlatPlateWall
    (framework : BoundaryLayerFramework T) : PlanarWallTraction.Data where
  dynamicViscosity := framework.viscosityConstantValue framework.selectedPositiveViscosity
  width := framework.flatPlateWidthValue
  length := framework.flatPlateLengthValue
  tangential := framework.flatPlateTangentialValue
  normal := framework.flatPlateNormalVelocityValue

noncomputable def actualFlatPlateFields
    (framework : BoundaryLayerFramework T) : BoundaryLayerFieldReduction.Data where
  density := framework.fluidDensityValue
  viscosity := framework.viscosityConstantValue framework.selectedPositiveViscosity
  tangential := fun _time => framework.flatPlateTangentialValue
  normal := fun _time => framework.flatPlateNormalVelocityValue
  pressure := fun _time _x _y => 0
  outerPressure := fun _time _x => 0
  outerTangential := fun _time _x => framework.flatPlateFreeStreamSpeedValue

/-- The numerical profile calculation must concern these same velocity
fields and reduced equations, not an unrelated profile token. -/
def FlatPlateFieldRealizationAt (framework : BoundaryLayerFramework T) : Prop :=
  framework.flatPlateProfileRepresentsSelectedFlowAt
      framework.flatPlateProfileValue framework.flatPlateNormalVelocityValue
      framework.flatPlateSimilarityProfile framework.flatPlateFlow framework.flatPlateRegime ∧
    0 < framework.fluidDensityValue ∧ 0 < framework.flatPlateFreeStreamSpeedValue ∧
      (∀ x, 0 < x → Filter.Tendsto (framework.flatPlateTangentialValue x)
        Filter.atTop (nhds framework.flatPlateFreeStreamSpeedValue)) ∧
        ∀ x y, 0 < x → 0 < y →
          framework.actualFlatPlateFields.RegularAt 0 x y ∧
            framework.actualFlatPlateFields.retainedTangentialResidual 0 x y = 0 ∧
              framework.actualFlatPlateFields.continuityResidual 0 x y = 0

noncomputable def flatPlateWallProfileSlope (framework : BoundaryLayerFramework T) : Real :=
  derivWithin framework.flatPlateProfileValue (Set.Ici 0) 0

noncomputable def flatPlateShearCoefficient (framework : BoundaryLayerFramework T) : Real :=
  framework.viscosityConstantValue framework.selectedPositiveViscosity *
    framework.flatPlateWallProfileSlope

/-- No drag or traction value is an input. The source calculation supplies
the actual profile, wall regularity, and a positive wall slope. -/
def FlatPlateWallInputs (framework : BoundaryLayerFramework T) : Prop :=
  framework.FlatPlateFieldRealizationAt ∧
    0 < framework.viscosityConstantValue framework.selectedPositiveViscosity ∧
      0 < framework.flatPlateWidthValue ∧ 0 < framework.flatPlateLengthValue ∧
        framework.flatPlateProfileValue 0 = 0 ∧
          DifferentiableWithinAt Real framework.flatPlateProfileValue (Set.Ici 0) 0 ∧
            0 < framework.flatPlateWallProfileSlope ∧
              ∀ x, 0 < x → framework.flatPlateNormalVelocityValue x 0 = 0

theorem flat_plate_profile_inputs_realize_a_regular_physical_wall
    (framework : BoundaryLayerFramework T) (inputs : framework.FlatPlateWallInputs) :
    framework.actualFlatPlateWall.PhysicalWallAt := by
  rcases inputs with ⟨_realization, viscosity, width, length, wall, regular, _slope, normal⟩
  refine ⟨viscosity, width, length, ?_, ?_⟩
  · intro x hx
    exact ⟨by simpa [actualFlatPlateWall, flatPlateTangentialValue] using wall, normal x hx⟩
  · intro x hx _hlength
    have derivative := PlanarWallTraction.scaled_profile_has_its_actual_one_sided_wall_derivative
      framework.flatPlateProfileValue regular 1 (1 / Real.sqrt x) (by positivity)
    constructor
    · simpa only [actualFlatPlateWall, flatPlateTangentialValue, one_mul, div_eq_mul_inv,
        mul_comm] using derivative.differentiableWithinAt
    · exact (framework.actualFlatPlateWall.impermeable_wall_normal_velocity_has_zero_derivative
        normal x hx).differentiableAt

theorem flat_plate_profile_derives_the_actual_square_root_wall_shear
    (framework : BoundaryLayerFramework T) (inputs : framework.FlatPlateWallInputs) :
    framework.actualFlatPlateWall.SquareRootShearLawAt framework.flatPlateShearCoefficient := by
  have physical := framework.flat_plate_profile_inputs_realize_a_regular_physical_wall inputs
  intro x hx _hlength
  rw [framework.actualFlatPlateWall.actual_wall_traction_is_viscosity_times_the_one_sided_velocity_gradient
    physical x hx]
  have gradient := PlanarWallTraction.scaled_profile_wall_gradient_uses_the_same_profile_derivative
    framework.flatPlateProfileValue inputs.2.2.2.2.2.1 1 (1 / Real.sqrt x) (by positivity)
  have actual : framework.actualFlatPlateWall.wallNormalTangentialDerivative x =
      framework.flatPlateWallProfileSlope / Real.sqrt x := by
    simpa only [PlanarWallTraction.Data.wallNormalTangentialDerivative, actualFlatPlateWall,
      flatPlateTangentialValue, flatPlateWallProfileSlope, one_mul, div_eq_mul_inv, mul_comm] using gradient
  rw [actual]
  dsimp [actualFlatPlateWall, flatPlateShearCoefficient]
  ring

def ActualFlatPlateDragAt (framework : BoundaryLayerFramework T) : Prop :=
  framework.FlatPlateFieldRealizationAt ∧
    framework.actualFlatPlateWall.SquareRootShearLawAt framework.flatPlateShearCoefficient ∧
      framework.actualFlatPlateWall.NonvacuousWallDragAt

theorem actual_flat_plate_profiles_establish_nonvacuous_wall_drag
    (framework : BoundaryLayerFramework T) (inputs : framework.FlatPlateWallInputs) :
    framework.ActualFlatPlateDragAt := by
  have physical := framework.flat_plate_profile_inputs_realize_a_regular_physical_wall inputs
  have shear := framework.flat_plate_profile_derives_the_actual_square_root_wall_shear inputs
  have positive : 0 < framework.flatPlateShearCoefficient :=
    mul_pos inputs.2.1 inputs.2.2.2.2.2.2.1
  exact ⟨inputs.1, shear,
    framework.actualFlatPlateWall.physical_square_root_wall_shear_realizes_nonvacuous_drag
      physical framework.flatPlateShearCoefficient positive shear⟩

def FlatPlateCalculation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedBoundaryLayerReduction ->
    framework.similarityReductionYieldsProfileAt
        framework.flatPlateFlow framework.flatPlateSimilarityProfile
          framework.reducedBoundaryMomentumEquation framework.flatPlateRegime ∧
      framework.numericalCalculationYieldsDragAt
        framework.flatPlateSimilarityProfile framework.selectedFlatPlateDrag
          framework.flatPlate framework.flatPlateRegime ∧
        framework.FlatPlateWallInputs

def EstablishedFlatPlateResult
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedBoundaryLayerReduction ∧
    framework.similarityReductionYieldsProfileAt
        framework.flatPlateFlow framework.flatPlateSimilarityProfile
          framework.reducedBoundaryMomentumEquation framework.flatPlateRegime ∧
      framework.numericalCalculationYieldsDragAt
        framework.flatPlateSimilarityProfile framework.selectedFlatPlateDrag
          framework.flatPlate framework.flatPlateRegime ∧
        framework.ActualFlatPlateDragAt

theorem similarity_reduction_and_numerical_input_establish_flat_plate_drag
    (framework : BoundaryLayerFramework T)
    (boundary : framework.EstablishedBoundaryLayerReduction)
    (calculation : framework.FlatPlateCalculation) :
    framework.EstablishedFlatPlateResult := by
  rcases calculation boundary with ⟨similarity, drag, physical⟩
  exact ⟨boundary, similarity, drag,
    framework.actual_flat_plate_profiles_establish_nonvacuous_wall_drag physical⟩

theorem the_prandtl_flat_plate_conclusion_consumes_the_actual_wall_force
    (framework : BoundaryLayerFramework T) (result : framework.EstablishedFlatPlateResult) :
    framework.actualFlatPlateWall.NonvacuousWallDragAt :=
  result.2.2.2.2.2

theorem the_prandtl_flat_plate_force_is_the_integral_of_its_profile_shear
    (framework : BoundaryLayerFramework T) (result : framework.EstablishedFlatPlateResult) :
    framework.actualFlatPlateWall.symmetricTwoFaceDrag =
      4 * framework.flatPlateWidthValue * framework.flatPlateShearCoefficient *
        Real.sqrt framework.flatPlateLengthValue := by
  have actual := result.2.2.2
  exact framework.actualFlatPlateWall.symmetric_faces_have_the_derived_total_drag
    actual.2.2.1.2.2.1 framework.flatPlateShearCoefficient actual.2.1

def SeparationCalculation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedBoundaryLayerReduction ->
    framework.EstablishedVorticityAndAccumulation ->
    framework.adversePressureRiseAt
        framework.outerPressureProfile framework.solidBoundary
          framework.separationRegime ∧
      framework.adversePressureRiseNecessaryForSeparationAt
        framework.outerPressureProfile framework.solidBoundary
          framework.separationRegime ∧
      framework.flowSeparatesFromBoundaryAt
        framework.separatedFlow framework.solidBoundary
          framework.selectedSeparationLocation framework.separationRegime ∧
      framework.separationLocationFixedByExternalConditionsAt
        framework.selectedSeparationLocation framework.separatedFlow
          framework.separationRegime ∧
      framework.separatedLayerEmitsVorticityAt
        framework.transitionLayer framework.emittedVorticityLayer
          framework.separatedFlow framework.separationRegime ∧
      framework.emittedVorticityAltersFreeFlowAt
        framework.emittedVorticityLayer framework.freeFluidFlow
          framework.separationRegime ∧
      framework.viscosityChangeOnlyChangesLayerThicknessAt
        framework.selectedPositiveViscosity framework.transitionLayer
          framework.selectedSeparatedFlowPattern framework.separationRegime

/-- The separation calculation exposes actual pressure rise before the result. -/
theorem boundary_vorticity_and_calculation_derive_flow_directed_pressure_rise
    (framework : BoundaryLayerFramework T)
    (boundary : framework.EstablishedBoundaryLayerReduction)
    (vorticity : framework.EstablishedVorticityAndAccumulation)
    (calculation : framework.SeparationCalculation) :
    framework.adversePressureRiseAt
      framework.outerPressureProfile framework.solidBoundary
        framework.separationRegime :=
  (calculation boundary vorticity).1

def SeparationEnergyInterpretation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.flowSeparatesFromBoundaryAt
      framework.separatedFlow framework.solidBoundary
        framework.selectedSeparationLocation framework.separationRegime ->
    framework.kineticEnergyAccountPlausibleAt
      framework.transitionLayer framework.outerPressureProfile
        framework.separationRegime

def SeparationThresholdScope
    (framework : BoundaryLayerFramework T) : Prop :=
  ¬framework.separationThresholdCalculatedAt
    framework.outerPressureProfile framework.solidBoundary
      framework.separationRegime

def SeparationInterpretationAndScope
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.SeparationEnergyInterpretation ∧
    framework.SeparationThresholdScope

def EstablishedSeparationResult
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedBoundaryLayerReduction ∧
    framework.EstablishedVorticityAndAccumulation ∧
      framework.adversePressureRiseAt
          framework.outerPressureProfile framework.solidBoundary
            framework.separationRegime ∧
        framework.adversePressureRiseNecessaryForSeparationAt
          framework.outerPressureProfile framework.solidBoundary
            framework.separationRegime ∧
        framework.flowSeparatesFromBoundaryAt
          framework.separatedFlow framework.solidBoundary
            framework.selectedSeparationLocation framework.separationRegime ∧
        framework.separationLocationFixedByExternalConditionsAt
          framework.selectedSeparationLocation framework.separatedFlow
            framework.separationRegime ∧
        framework.separatedLayerEmitsVorticityAt
          framework.transitionLayer framework.emittedVorticityLayer
            framework.separatedFlow framework.separationRegime ∧
        framework.emittedVorticityAltersFreeFlowAt
          framework.emittedVorticityLayer framework.freeFluidFlow
            framework.separationRegime ∧
        framework.viscosityChangeOnlyChangesLayerThicknessAt
          framework.selectedPositiveViscosity framework.transitionLayer
            framework.selectedSeparatedFlowPattern framework.separationRegime ∧
        framework.kineticEnergyAccountPlausibleAt
          framework.transitionLayer framework.outerPressureProfile
            framework.separationRegime ∧
        ¬framework.separationThresholdCalculatedAt
          framework.outerPressureProfile framework.solidBoundary
            framework.separationRegime

theorem adverse_pressure_and_boundary_vorticity_establish_qualified_separation
    (framework : BoundaryLayerFramework T)
    (boundary : framework.EstablishedBoundaryLayerReduction)
    (vorticity : framework.EstablishedVorticityAndAccumulation)
    (calculation : framework.SeparationCalculation)
    (directedPressureRise :
      framework.adversePressureRiseAt
        framework.outerPressureProfile framework.solidBoundary
          framework.separationRegime)
    (scope : framework.SeparationInterpretationAndScope) :
    framework.EstablishedSeparationResult := by
  rcases calculation boundary vorticity with
    ⟨_adverse, necessary, separates, location, emits, alters, thickness⟩
  rcases scope with ⟨interpretation, thresholdOpen⟩
  have plausible := interpretation separates
  exact
    ⟨boundary, vorticity, directedPressureRise, necessary, separates,
      location, emits, alters, thickness, plausible, thresholdOpen⟩

/-- The necessary-condition law applies to an actual selected separating flow. -/
theorem established_separation_applies_pressure_necessity_to_actual_flow
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedSeparationResult) :
    framework.FlowDirectedAdversePressureRiseAt
        framework.selectedSeparationLocation ∧
      (0 < framework.outerTangentialVelocityValue
          (framework.separationLocationCoordinateValueAt
            framework.selectedSeparationLocation) *
        framework.outerPressureStreamwiseDerivativeValueAt
          (framework.separationLocationCoordinateValueAt
            framework.selectedSeparationLocation)) ∧
        framework.outerPressureValue
            (framework.separationLocationCoordinateValueAt
              framework.selectedSeparationLocation) <
          framework.outerPressureValue
            (framework.separationLocationCoordinateValueAt
                framework.selectedSeparationLocation +
              framework.outerTangentialVelocityValue
                  (framework.separationLocationCoordinateValueAt
                    framework.selectedSeparationLocation) *
                framework.selectedPressureProbeTransitTimeValue) := by
  rcases result with
    ⟨_boundary, _vorticity, _adverse, necessary, separates, _location,
      _emits, _alters, _thickness, _plausible, _thresholdOpen⟩
  have rise := necessary framework.separatedFlow
    framework.selectedSeparationLocation separates
  exact ⟨rise.2.2.2, rise.2.2.2.2.2.1, rise.2.2.2.2.2.2⟩

theorem separation_result_retains_necessity_without_sufficiency_claim
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedSeparationResult) :
    framework.adversePressureRiseNecessaryForSeparationAt
        framework.outerPressureProfile framework.solidBoundary
          framework.separationRegime ∧
      ¬framework.separationThresholdCalculatedAt
        framework.outerPressureProfile framework.solidBoundary
          framework.separationRegime := by
  rcases result with
    ⟨_boundary, _vorticity, _adverse, necessary, _separates, _location, _emits,
      _alters, _thickness, _plausible, thresholdOpen⟩
  exact ⟨necessary, thresholdOpen⟩

def CoupledDescriptionAndLimitCalculation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedSeparationResult ->
    framework.freeFluidTreatedAsInviscidAt
        framework.freeFluidFlow framework.freeFluidInviscidDescription
          framework.freeFluidRegime ∧
      framework.boundaryLayerGovernedByFreeFlowAt
        framework.transitionLayer framework.freeFluidFlow
          framework.wallLayerRegime ∧
      framework.boundaryLayerShapesFreeFlowAt
        framework.transitionLayer framework.freeFluidFlow
          framework.separationRegime ∧
      framework.descriptionsMutuallyCoupledAt
        framework.freeFluidInviscidDescription
          framework.reducedBoundaryLayerDescription framework.separationRegime ∧
      framework.descriptionHasFlowPatternAt
        framework.zeroViscosityCompositeDescription
          framework.selectedSeparatedFlowPattern framework.separationRegime ∧
      framework.descriptionDeidealizesToAt
        framework.zeroViscosityCompositeDescription
          framework.fullViscousDescription framework.separationRegime ∧
      framework.flowPatternTranslatesAt
        framework.selectedSeparatedFlowPattern
          framework.selectedSeparatedFlowPattern framework.separationRegime ∧
      framework.descriptionHasFlowPatternAt
        framework.fullViscousDescription framework.selectedSeparatedFlowPattern
          framework.separationRegime

def SelectedSeparatedFlowTransfer
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.toTranslatedDeidealizationContext
    |>.SelectedDeidealizationTransferAt
      framework.zeroViscosityCompositeDescription
        framework.fullViscousDescription
          framework.selectedSeparatedFlowPattern
            framework.selectedSeparatedFlowPattern framework.separationRegime
              framework.separationRegime

def EstablishedCoupledDescriptionAndLimit
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedSeparationResult ∧
    framework.freeFluidTreatedAsInviscidAt
        framework.freeFluidFlow framework.freeFluidInviscidDescription
          framework.freeFluidRegime ∧
      framework.boundaryLayerGovernedByFreeFlowAt
        framework.transitionLayer framework.freeFluidFlow
          framework.wallLayerRegime ∧
      framework.boundaryLayerShapesFreeFlowAt
        framework.transitionLayer framework.freeFluidFlow
          framework.separationRegime ∧
      framework.descriptionsMutuallyCoupledAt
        framework.freeFluidInviscidDescription
          framework.reducedBoundaryLayerDescription framework.separationRegime ∧
      framework.SelectedSeparatedFlowTransfer

theorem coupled_bulk_and_layer_descriptions_retain_selected_flow_in_limit
    (framework : BoundaryLayerFramework T)
    (separation : framework.EstablishedSeparationResult)
    (calculation : framework.CoupledDescriptionAndLimitCalculation) :
    framework.EstablishedCoupledDescriptionAndLimit := by
  rcases calculation separation with
    ⟨freeInviscid, governed, shapes, coupled, idealPattern,
      deidealizes, translates, concretePattern⟩
  have transfer : framework.SelectedSeparatedFlowTransfer :=
    ⟨idealPattern, ⟨rfl, deidealizes⟩,
      ⟨rfl, translates⟩, concretePattern⟩
  exact ⟨separation, freeInviscid, governed, shapes, coupled, transfer⟩

theorem selected_limit_flow_figure_reaches_viscous_flow_through_bridge
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedCoupledDescriptionAndLimit) :
    framework.descriptionHasFlowPatternAt
      framework.fullViscousDescription framework.selectedSeparatedFlowPattern
        framework.separationRegime := by
  exact
    selected_deidealization_transfer_exposes_concrete_property
      framework.toTranslatedDeidealizationContext
        framework.zeroViscosityCompositeDescription
          framework.fullViscousDescription
            framework.selectedSeparatedFlowPattern
              framework.selectedSeparatedFlowPattern framework.separationRegime
                framework.separationRegime result.2.2.2.2.2

def VisualizationSetup
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.apparatusOperatesAt
      framework.waterChannel framework.visualizationRegime ∧
    framework.apparatusPreparesNearlyVorticityFreeFlowAt
        framework.waterChannel framework.freeFluidFlow
          framework.visualizationRegime ∧
      framework.micaRecordObtainedAt
        framework.waterChannel framework.obstacleRecord
          framework.visualizationRegime ∧
      framework.micaRecordObtainedAt
        framework.waterChannel framework.curvedChannelRecord
          framework.visualizationRegime ∧
      framework.micaRecordObtainedAt
        framework.waterChannel framework.cylinderRecord
          framework.visualizationRegime

def QualitativeVisualizationCalculation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedCoupledDescriptionAndLimit ->
    framework.VisualizationSetup ->
      framework.recordIndicatesSeparationAt
          framework.obstacleRecord framework.projectingWall
            framework.visualizationRegime ∧
        framework.recordIndicatesSeparationAt
          framework.curvedChannelRecord framework.curvedObstacle
            framework.visualizationRegime ∧
        framework.recordIndicatesSeparationAt
          framework.cylinderRecord framework.slottedCylinder
            framework.visualizationRegime ∧
        framework.diagramRepresentsFlowAt
          framework.streamlineDiagrams framework.separatedFlow
            framework.visualizationRegime

def VisualizationScopeAssessment
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.diagramRepresentsFlowAt
      framework.streamlineDiagrams framework.separatedFlow
        framework.visualizationRegime ->
    ¬framework.diagramQuantitativelyAccurateAt
      framework.streamlineDiagrams framework.visualizationRegime

def EstablishedQualitativeVisualization
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedCoupledDescriptionAndLimit ∧
    framework.VisualizationSetup ∧
      framework.recordIndicatesSeparationAt
          framework.obstacleRecord framework.projectingWall
            framework.visualizationRegime ∧
        framework.recordIndicatesSeparationAt
          framework.curvedChannelRecord framework.curvedObstacle
            framework.visualizationRegime ∧
        framework.recordIndicatesSeparationAt
          framework.cylinderRecord framework.slottedCylinder
            framework.visualizationRegime ∧
        framework.diagramRepresentsFlowAt
          framework.streamlineDiagrams framework.separatedFlow
            framework.visualizationRegime ∧
        ¬framework.diagramQuantitativelyAccurateAt
          framework.streamlineDiagrams framework.visualizationRegime

theorem water_channel_records_support_qualitative_not_quantitative_flow_picture
    (framework : BoundaryLayerFramework T)
    (coupled : framework.EstablishedCoupledDescriptionAndLimit)
    (setup : framework.VisualizationSetup)
    (calculation : framework.QualitativeVisualizationCalculation)
    (scope : framework.VisualizationScopeAssessment) :
    framework.EstablishedQualitativeVisualization := by
  rcases calculation coupled setup with
    ⟨obstacle, curved, cylinder, diagram⟩
  exact
    ⟨coupled, setup, obstacle, curved, cylinder, diagram, scope diagram⟩

def VisualizationEvidenceAssessment
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedQualitativeVisualization ->
    framework.toModelExclusionContext.SupportsModel
      .obstacleVisualization .coupledBoundaryLayer
        framework.visualizationRegime

def VisualizationModelSupport
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.toModelExclusionContext.SupportsModel
    .obstacleVisualization .coupledBoundaryLayer
      framework.visualizationRegime

theorem qualitative_visualization_supports_boundary_layer_model
    (framework : BoundaryLayerFramework T)
    (visualization : framework.EstablishedQualitativeVisualization)
    (assessment : framework.VisualizationEvidenceAssessment) :
    framework.VisualizationModelSupport :=
  assessment visualization

def ControlledSuctionObservation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.slotInterceptsLayerAt
      framework.slotSuctionIntervention framework.transitionLayer
        framework.cylinderBoundary framework.suctionRegime ∧
    framework.removedWaterFractionNegligibleAt
      framework.slotSuctionIntervention framework.suctionRegime ∧
    framework.separationSuppressedAt
      framework.suctionModifiedFlow framework.cylinderBoundary
        framework.suctionRecord framework.suctionRegime ∧
    framework.separationRelocatedToBoundaryAt
      framework.suctionModifiedFlow framework.outerTankWall
        framework.suctionRecord framework.suctionRegime ∧
    framework.toInterventionContext.setsCause
      framework.slotSuctionIntervention framework.interceptedLayerCause ∧
    framework.toInterventionContext.interventionAvailableAt
      framework.slotSuctionIntervention framework.cylinderRunBackground
        framework.suctionRegime ∧
    (framework.toInterventionContext
      |>.relevantBackgroundPreservedAt
        framework.slotSuctionIntervention framework.cylinderRunBackground
          framework.suctionRegime) ∧
    (framework.toInterventionContext
      |>.alternativeOutcomeChannelsControlledAt
        framework.slotSuctionIntervention
          framework.separationSuppressedOutcome
            framework.cylinderRunBackground framework.suctionRegime) ∧
    ¬framework.toInterventionContext.baselinePossible
      framework.separationSuppressedOutcome framework.cylinderRunBackground
        framework.suctionRegime ∧
    (framework.toInterventionContext
      |>.underInterventionPossible
        framework.slotSuctionIntervention
          framework.separationSuppressedOutcome
            framework.cylinderRunBackground framework.suctionRegime)

def EstablishedSuctionIntervention
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.slotInterceptsLayerAt
      framework.slotSuctionIntervention framework.transitionLayer
        framework.cylinderBoundary framework.suctionRegime ∧
    framework.removedWaterFractionNegligibleAt
      framework.slotSuctionIntervention framework.suctionRegime ∧
    framework.separationSuppressedAt
      framework.suctionModifiedFlow framework.cylinderBoundary
        framework.suctionRecord framework.suctionRegime ∧
    framework.separationRelocatedToBoundaryAt
      framework.suctionModifiedFlow framework.outerTankWall
        framework.suctionRecord framework.suctionRegime ∧
    (framework.toPerformedSuctionInterventionContext
      |>.PerformedInterventionallyInfluencesAt
        framework.interceptedLayerCause
          framework.separationSuppressedOutcome framework.suctionRegime) ∧
    (framework.toInterventionContext
      |>.InterventionallyInfluencesAt
        framework.interceptedLayerCause
          framework.separationSuppressedOutcome framework.suctionRegime) ∧
    framework.toCausalExplanationContext.causallyExplains
      framework.wallVorticityMechanism framework.interceptedLayerCause
        framework.separationSuppressedOutcome framework.suctionRegime

def SuctionMediation
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.toCausalExplanationContext.mediatedBy
    framework.wallVorticityMechanism framework.interceptedLayerCause
      framework.separationSuppressedOutcome framework.suctionRegime

def SuctionExplanationBridge
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.toCausalExplanationContext.MediationBridge

theorem targeted_layer_interception_establishes_causal_mechanistic_route
    (framework : BoundaryLayerFramework T)
    (observation : framework.ControlledSuctionObservation)
    (mediation : framework.SuctionMediation)
    (explanationBridge : framework.SuctionExplanationBridge) :
    framework.EstablishedSuctionIntervention := by
  rcases observation with
    ⟨intercepts, smallRemoval, suppressed, relocated, targets,
      available, preserves, controls, baselineFalse, underIntervention⟩
  have influence :=
    controlled_outcome_change_under_targeted_intervention_realizes_influence
      framework.toInterventionContext
        framework.interceptedLayerCause framework.separationSuppressedOutcome
          framework.suctionRegime framework.cylinderRunBackground
            framework.slotSuctionIntervention targets available preserves
              controls (Or.inr ⟨underIntervention, baselineFalse⟩)
  have performedInfluence :=
    performed_controlled_outcome_change_realizes_performed_influence
      framework.toPerformedSuctionInterventionContext
        framework.interceptedLayerCause framework.separationSuppressedOutcome
          framework.suctionRegime framework.cylinderRunBackground
            framework.slotSuctionIntervention targets
              ⟨rfl, rfl, rfl, intercepts⟩ available preserves controls
                (Or.inr ⟨underIntervention, baselineFalse⟩)
  have explanation :=
    intervention_and_mediation_yield_causal_explanation
      framework.toCausalExplanationContext framework.wallVorticityMechanism
        framework.interceptedLayerCause framework.separationSuppressedOutcome
          framework.suctionRegime influence mediation explanationBridge
  exact
    ⟨intercepts, smallRemoval, suppressed, relocated,
      performedInfluence, influence, explanation⟩

theorem established_suction_intervention_exposes_performed_influence
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedSuctionIntervention) :
    framework.toPerformedSuctionInterventionContext
      |>.PerformedInterventionallyInfluencesAt
        framework.interceptedLayerCause
          framework.separationSuppressedOutcome framework.suctionRegime := by
  rcases result with
    ⟨_intercepts, _smallRemoval, _suppressed, _relocated,
      performed, _influence, _explanation⟩
  exact performed

def SuctionEvidenceAssessment
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedSuctionIntervention ->
    framework.toModelExclusionContext.SupportsModel
        .cylinderSuctionRecord .coupledBoundaryLayer framework.suctionRegime ∧
      ¬framework.toModelExclusionContext.SupportsModel
        .cylinderSuctionRecord .globallyInviscidBodyFlow
          framework.suctionRegime

def SuctionModelDiscrimination
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.toModelExclusionContext.Discriminates
    .cylinderSuctionRecord .coupledBoundaryLayer .globallyInviscidBodyFlow
      framework.suctionRegime

theorem suction_record_discriminates_coupled_layer_from_global_inviscid_model
    (framework : BoundaryLayerFramework T)
    (result : framework.EstablishedSuctionIntervention)
    (assessment : framework.SuctionEvidenceAssessment) :
    framework.SuctionModelDiscrimination := by
  exact Or.inl (assessment result)

def CompletePaperResult
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.EstablishedRegimeSplit ∧
    framework.EstablishedVorticityAndAccumulation ∧
      framework.EstablishedBoundaryLayerReduction ∧
        framework.EstablishedFlatPlateResult ∧
          framework.EstablishedSeparationResult ∧
            framework.EstablishedCoupledDescriptionAndLimit ∧
              framework.EstablishedQualitativeVisualization ∧
                framework.EstablishedSuctionIntervention

theorem paper_routes_establish_complete_prandtl_argument
    (framework : BoundaryLayerFramework T)
    (regime : framework.EstablishedRegimeSplit)
    (vorticity : framework.EstablishedVorticityAndAccumulation)
    (boundary : framework.EstablishedBoundaryLayerReduction)
    (flatPlate : framework.EstablishedFlatPlateResult)
    (separation : framework.EstablishedSeparationResult)
    (coupled : framework.EstablishedCoupledDescriptionAndLimit)
    (visualization : framework.EstablishedQualitativeVisualization)
    (suction : framework.EstablishedSuctionIntervention) :
    framework.CompletePaperResult :=
  ⟨regime, vorticity, boundary, flatPlate, separation, coupled,
    visualization, suction⟩

theorem complete_result_retains_open_threshold_and_qualitative_diagrams
    (framework : BoundaryLayerFramework T)
    (result : framework.CompletePaperResult) :
    ¬framework.separationThresholdCalculatedAt
        framework.outerPressureProfile framework.solidBoundary
          framework.separationRegime ∧
      ¬framework.diagramQuantitativelyAccurateAt
        framework.streamlineDiagrams framework.visualizationRegime := by
  rcases result with
    ⟨_regime, _vorticity, _boundary, _flatPlate, separation,
      _coupled, visualization, _suction⟩
  rcases separation with
    ⟨_boundaryResult, _vorticityResult, _adverse, _necessary, _separates, _location,
      _emits, _alters, _thickness, _plausible, thresholdOpen⟩
  rcases visualization with
    ⟨_coupledResult, _setup, _obstacle, _curved, _cylinder,
      _diagram, diagramNotQuantitative⟩
  exact ⟨thresholdOpen, diagramNotQuantitative⟩

def EpistemicScopeAssessment
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.CompletePaperResult ->
    framework.toEstablishmentStatusContext.establishedAt
        .qualitativeBoundaryLayerMechanism framework.separationRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .quantitativeSeparationThreshold framework.separationRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .quantitativelyAccurateStreamlineSketches
          framework.visualizationRegime

def QualifiedCompletePaperResult
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.CompletePaperResult ∧
    framework.toEstablishmentStatusContext.establishedAt
        .qualitativeBoundaryLayerMechanism framework.separationRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .quantitativeSeparationThreshold framework.separationRegime ∧
      ¬framework.toEstablishmentStatusContext.establishedAt
        .quantitativelyAccurateStreamlineSketches
          framework.visualizationRegime

theorem complete_result_preserves_established_mechanism_and_open_quantification
    (framework : BoundaryLayerFramework T)
    (result : framework.CompletePaperResult)
    (assessment : framework.EpistemicScopeAssessment) :
    framework.QualifiedCompletePaperResult := by
  rcases assessment result with
    ⟨mechanism, thresholdOpen, sketchesOpen⟩
  exact ⟨result, mechanism, thresholdOpen, sketchesOpen⟩

def claimRegime
    (framework : BoundaryLayerFramework T) : PrandtlModelClaim -> T.Regime
  | .regimeSplit => framework.smallViscosityRegime
  | .boundaryGeneratedVorticity => framework.smallViscosityRegime
  | .reducedBoundaryEquations => framework.wallLayerRegime
  | .flatPlateDrag => framework.flatPlateRegime
  | .separationMechanism => framework.separationRegime
  | .coupledSingularLimit => framework.separationRegime
  | .qualitativeVisualization => framework.visualizationRegime
  | .suctionIntervention => framework.suctionRegime
  | .qualifiedScope => framework.separationRegime

def toTheoryModelContext
    (framework : BoundaryLayerFramework T) :
    TheoryModelContext
      PrandtlWorld PrandtlTheory PrandtlModel PrandtlModelClaim T.Regime where
  modelOf := framework.modelOfTheory
  represents := framework.modelRepresentsWorldAt
  modelEntails := framework.modelEntailsClaimAt
  theoryEntails := framework.theoryEntailsClaimAt
  trueIn := framework.claimTrueInWorldAt

def ModelClaimBridges
    (framework : BoundaryLayerFramework T) : Prop :=
  (framework.EstablishedRegimeSplit ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .regimeSplit framework.smallViscosityRegime) ∧
    (framework.EstablishedVorticityAndAccumulation ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .boundaryGeneratedVorticity framework.smallViscosityRegime) ∧
    (framework.EstablishedBoundaryLayerReduction ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .reducedBoundaryEquations framework.wallLayerRegime) ∧
    (framework.EstablishedFlatPlateResult ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .flatPlateDrag framework.flatPlateRegime) ∧
    (framework.EstablishedSeparationResult ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .separationMechanism framework.separationRegime) ∧
    (framework.EstablishedCoupledDescriptionAndLimit ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .coupledSingularLimit framework.separationRegime) ∧
    (framework.EstablishedQualitativeVisualization ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .qualitativeVisualization framework.visualizationRegime) ∧
    (framework.EstablishedSuctionIntervention ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .suctionIntervention framework.suctionRegime) ∧
    (framework.QualifiedCompletePaperResult ->
      framework.modelEntailsClaimAt .coupledBoundaryLayer
        .qualifiedScope framework.separationRegime)

def AllModelClaims
    (framework : BoundaryLayerFramework T) : Prop :=
  ∀ claim,
    framework.modelEntailsClaimAt .coupledBoundaryLayer claim
      (framework.claimRegime claim)

theorem qualified_result_realizes_every_model_claim
    (framework : BoundaryLayerFramework T)
    (result : framework.QualifiedCompletePaperResult)
    (bridges : framework.ModelClaimBridges) :
    framework.AllModelClaims := by
  rcases result.1 with
    ⟨regime, vorticity, boundary, flatPlate, separation, coupled,
      visualization, suction⟩
  rcases bridges with
    ⟨regimeBridge, vorticityBridge, boundaryBridge, flatPlateBridge,
      separationBridge, coupledBridge, visualizationBridge,
      suctionBridge, scopeBridge⟩
  intro claim
  cases claim with
  | regimeSplit => exact regimeBridge regime
  | boundaryGeneratedVorticity => exact vorticityBridge vorticity
  | reducedBoundaryEquations => exact boundaryBridge boundary
  | flatPlateDrag => exact flatPlateBridge flatPlate
  | separationMechanism => exact separationBridge separation
  | coupledSingularLimit => exact coupledBridge coupled
  | qualitativeVisualization => exact visualizationBridge visualization
  | suctionIntervention => exact suctionBridge suction
  | qualifiedScope => exact scopeBridge result

def TheoryModelGrounding
    (framework : BoundaryLayerFramework T) : Prop :=
  ∀ claim,
    framework.toTheoryModelContext.ModelConclusionsTransferToTheory
        .coupledBoundaryLayer .incompressibleViscousHydrodynamics
          (framework.claimRegime claim) ∧
      framework.toTheoryModelContext.ModelConclusionsAreWorldSound
        .coupledBoundaryLayer .representedWaterChannel
          (framework.claimRegime claim)

def GroundedQualifiedPaperResult
    (framework : BoundaryLayerFramework T) : Prop :=
  framework.QualifiedCompletePaperResult ∧
    framework.AllModelClaims ∧
      framework.TheoryModelGrounding

theorem qualified_result_and_grounding_establish_grounded_assessment
    (framework : BoundaryLayerFramework T)
    (result : framework.QualifiedCompletePaperResult)
    (bridges : framework.ModelClaimBridges)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedQualifiedPaperResult :=
  ⟨result, framework.qualified_result_realizes_every_model_claim result bridges,
    grounding⟩

theorem grounded_assessment_transfers_every_claim_to_theory_and_world
    (framework : BoundaryLayerFramework T)
    (grounded : framework.GroundedQualifiedPaperResult) :
    ∀ claim,
      framework.theoryEntailsClaimAt
          .incompressibleViscousHydrodynamics claim
            (framework.claimRegime claim) ∧
        framework.claimTrueInWorldAt .representedWaterChannel claim
          (framework.claimRegime claim) := by
  intro claim
  have modelClaim := grounded.2.1 claim
  have claimGrounding := grounded.2.2 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        framework.toTheoryModelContext .coupledBoundaryLayer
          .incompressibleViscousHydrodynamics claim
            (framework.claimRegime claim) modelClaim claimGrounding.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        framework.toTheoryModelContext .coupledBoundaryLayer
          .representedWaterChannel claim (framework.claimRegime claim)
            modelClaim claimGrounding.2⟩

/-! ## Actual local realization of the retained differential operators -/

open BoundaryLayerFieldReduction

noncomputable def selectedSteadyFieldData (framework : BoundaryLayerFramework T)
    (fullPressure : Real -> Real -> Real) : BoundaryLayerFieldReduction.Data where
  density := framework.fluidDensityValue
  viscosity := framework.viscosityConstantValue framework.selectedPositiveViscosity
  tangential := fun _time => framework.steadyPlanarTangentialVelocityValue
  normal := fun _time => framework.steadyPlanarNormalVelocityValue
  pressure := fun _time => fullPressure
  outerPressure := fun _time => framework.outerPressureValue
  outerTangential := fun _time => framework.outerTangentialVelocityValue

theorem selected_steady_fields_have_zero_actual_time_derivatives
    (framework : BoundaryLayerFramework T) (fullPressure : Real -> Real -> Real)
    (time x y : Real) :
    dt (framework.selectedSteadyFieldData fullPressure).tangential time x y = 0 ∧
      dt (framework.selectedSteadyFieldData fullPressure).normal time x y = 0 := by
  simp [dt, selectedSteadyFieldData]

theorem actual_retained_residual_is_the_printed_steady_momentum_difference
    (framework : BoundaryLayerFramework T) (fullPressure : Real -> Real -> Real)
    (time x y : Real) :
    (framework.selectedSteadyFieldData fullPressure).retainedTangentialResidual time x y =
      framework.fluidDensityValue *
        (framework.steadyPlanarTangentialVelocityValue x y *
          framework.tangentialStreamwiseDerivativeValueAt x y +
          framework.steadyPlanarNormalVelocityValue x y *
            framework.tangentialNormalDerivativeValueAt x y) +
        framework.outerPressureStreamwiseDerivativeValueAt x -
          framework.viscosityConstantValue framework.selectedPositiveViscosity *
            framework.tangentialSecondNormalDerivativeValueAt x y := by
  simp [BoundaryLayerFieldReduction.Data.retainedTangentialResidual,
    BoundaryLayerFieldReduction.Data.tangentialAcceleration, selectedSteadyFieldData,
    dt, dx, dy, dyy, tangentialStreamwiseDerivativeValueAt,
    tangentialNormalDerivativeValueAt, outerPressureStreamwiseDerivativeValueAt,
    tangentialSecondNormalDerivativeValueAt]

theorem printed_steady_equations_iff_actual_retained_balances_on_the_selected_patch
    (framework : BoundaryLayerFramework T) (fullPressure : Real -> Real -> Real) :
    (framework.SteadyPlanarBoundaryMomentumFormulaAt ∧ framework.SteadyPlanarContinuityFormulaAt) ↔
      ∀ x y, (x, y) ∈ framework.steadyPlanarFieldDomain ->
        (framework.selectedSteadyFieldData fullPressure).retainedTangentialResidual 0 x y = 0 ∧
          (framework.selectedSteadyFieldData fullPressure).continuityResidual 0 x y = 0 := by
  constructor
  · rintro ⟨momentum, continuity⟩ x y point
    constructor
    · rw [framework.actual_retained_residual_is_the_printed_steady_momentum_difference]
      exact sub_eq_zero.mpr (momentum x y point)
    · exact continuity x y point
  · intro balances
    constructor
    · intro x y point
      have momentum := (balances x y point).1
      rw [framework.actual_retained_residual_is_the_printed_steady_momentum_difference] at momentum
      exact sub_eq_zero.mp momentum
    · intro x y point
      exact (balances x y point).2

theorem established_steady_reduction_has_an_inhabited_physical_patch
    (framework : BoundaryLayerFramework T) (fullPressure : Real -> Real -> Real)
    (result : framework.EstablishedBoundaryLayerReduction) :
    framework.steadyPlanarFieldDomain.Nonempty ∧
      (∀ point ∈ framework.steadyPlanarFieldDomain, 0 ≤ point.2) ∧
        ∀ x y, (x, y) ∈ framework.steadyPlanarFieldDomain ->
          (framework.selectedSteadyFieldData fullPressure).retainedTangentialResidual 0 x y = 0 ∧
            (framework.selectedSteadyFieldData fullPressure).continuityResidual 0 x y = 0 := by
  obtain ⟨_representation, _density, _viscosity, _regular, momentum, continuity,
    _boundary, inhabited, physicalHalfPlane⟩ :=
      framework.established_boundary_layer_reduction_retains_steady_planar_equations result
  exact ⟨inhabited, physicalHalfPlane,
    (framework.printed_steady_equations_iff_actual_retained_balances_on_the_selected_patch fullPressure).mp
      ⟨momentum, continuity⟩⟩

def SourceControlledSteadyReductionAt (framework : BoundaryLayerFramework T)
    (fullPressure : Real -> Real -> Real) (x y error : Real) : Prop :=
  (x, y) ∈ framework.steadyPlanarFieldDomain ∧
    framework.steadyPlanarFieldsRepresentLayerFlowAt
      framework.steadyPlanarTangentialVelocityValue
      framework.steadyPlanarNormalVelocityValue framework.outerPressureValue
      framework.outerPressureProfile framework.boundaryLayerFlow framework.wallLayerRegime ∧
        (framework.selectedSteadyFieldData fullPressure).NonvacuousControlledReductionAt 0 x y error

theorem primitive_steady_balances_realize_nonvacuous_source_residual_control
    (framework : BoundaryLayerFramework T) (fullPressure : Real -> Real -> Real)
    {x y streamwiseBound pressureError : Real}
    (point : (x, y) ∈ framework.steadyPlanarFieldDomain)
    (representation : framework.steadyPlanarFieldsRepresentLayerFlowAt
      framework.steadyPlanarTangentialVelocityValue
      framework.steadyPlanarNormalVelocityValue framework.outerPressureValue
      framework.outerPressureProfile framework.boundaryLayerFlow framework.wallLayerRegime)
    (full : (framework.selectedSteadyFieldData fullPressure).FullPlanarFlowAt 0 x y)
    (active : (framework.selectedSteadyFieldData fullPressure).viscosity *
      dyy (framework.selectedSteadyFieldData fullPressure).tangential 0 x y ≠ 0)
    (streamwise : |dxx (framework.selectedSteadyFieldData fullPressure).tangential 0 x y| ≤ streamwiseBound)
    (pressure : |dx (framework.selectedSteadyFieldData fullPressure).pressure 0 x y -
      deriv framework.outerPressureValue x| ≤ pressureError) :
    framework.SourceControlledSteadyReductionAt fullPressure x y
      (|framework.viscosityConstantValue framework.selectedPositiveViscosity| *
        streamwiseBound + pressureError) := by
  exact ⟨point, representation,
    (framework.selectedSteadyFieldData fullPressure).primitive_balances_and_bounds_realize_nonvacuous_controlled_reduction
        full active streamwise pressure⟩

theorem steady_source_order_and_longitudinal_control_bound_the_printed_operator
    (framework : BoundaryLayerFramework T) (fullPressure : Real -> Real -> Real)
    {x y epsilon viscosityScale streamwiseBound mixedBound edgeError : Real}
    (point : (x, y) ∈ framework.steadyPlanarFieldDomain)
    (epsilonNonnegative : 0 ≤ epsilon) (normalPoint : y ∈ Set.Icc 0 epsilon)
    (scale : 0 ≤ viscosityScale)
    (viscosity : framework.viscosityConstantValue framework.selectedPositiveViscosity =
      epsilon ^ 2 * viscosityScale)
    (full : (framework.selectedSteadyFieldData fullPressure).fullTangentialResidual 0 x y = 0)
    (streamwise : |dxx (framework.selectedSteadyFieldData fullPressure).tangential 0 x y| ≤ streamwiseBound)
    (mixedNonnegative : 0 ≤ mixedBound)
    (regular : ∀ z ∈ Set.Icc 0 epsilon, DifferentiableAt Real
      (fun z' => dx (framework.selectedSteadyFieldData fullPressure).pressure 0 x z') z)
    (mixedControl : ∀ z ∈ Set.Icc 0 epsilon,
      |dy (dx (framework.selectedSteadyFieldData fullPressure).pressure) 0 x z| ≤ mixedBound)
    (edge : |dx (framework.selectedSteadyFieldData fullPressure).pressure 0 x epsilon -
      deriv framework.outerPressureValue x| ≤ edgeError) :
    (x, y) ∈ framework.steadyPlanarFieldDomain ∧
      |(framework.selectedSteadyFieldData fullPressure).retainedTangentialResidual 0 x y| ≤
        epsilon ^ 2 * viscosityScale * streamwiseBound + epsilon * mixedBound + edgeError := by
  exact ⟨point, (framework.selectedSteadyFieldData fullPressure).source_order_and_longitudinal_control_bound_the_retained_equation
      epsilonNonnegative normalPoint scale viscosity full streamwise
      mixedNonnegative regular mixedControl edge⟩

theorem planar_source_normal_balance_bounds_pressure_values_at_second_order
    (framework : BoundaryLayerFramework T) (fullPressure : Real -> Real -> Real)
    {x y epsilon normalBound : Real}
    (epsilonNonnegative : 0 ≤ epsilon) (point : y ∈ Set.Icc 0 epsilon)
    (line : ∀ z ∈ Set.Icc 0 epsilon, (x, z) ∈ framework.steadyPlanarFieldDomain)
    (normalNonnegative : 0 ≤ normalBound)
    (regular : ∀ z ∈ Set.Icc 0 epsilon, DifferentiableAt Real (fullPressure x) z)
    (balance : ∀ z ∈ Set.Icc 0 epsilon,
      (framework.selectedSteadyFieldData fullPressure).fullNormalResidual 0 x z = 0)
    (normalControl : ∀ z ∈ Set.Icc 0 epsilon,
      |(framework.selectedSteadyFieldData fullPressure).normalMechanicalResidual 0 x z| ≤
        epsilon * normalBound) :
    (x, y) ∈ framework.steadyPlanarFieldDomain ∧
      |fullPressure x y - fullPressure x epsilon| ≤ epsilon ^ 2 * normalBound := by
  have curvedBalance : ∀ z ∈ Set.Icc 0 epsilon,
      (framework.selectedSteadyFieldData fullPressure).CurvatureResolvedNormalBalanceAt
        (fun _time _x _y => 0) 0 x z := by
    intro z hz
    simpa [BoundaryLayerFieldReduction.Data.CurvatureResolvedNormalBalanceAt] using balance z hz
  have estimate := (framework.selectedSteadyFieldData fullPressure).source_normal_balance_bounds_pressure_variation_across_the_layer
      (fun _time _x _y => 0) epsilonNonnegative point (le_refl 0) normalNonnegative
      regular curvedBalance (by intro z hz; simp) normalControl
  refine ⟨line y point, ?_⟩
  simpa [selectedSteadyFieldData, pow_two, mul_assoc] using estimate

namespace Countermodels

noncomputable def prandtlTangentialWallMatchingWithPenetration :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.tangentiallyMatchedWallWithPenetration

theorem tangential_wall_adherence_does_not_prevent_normal_penetration :
    prandtlTangentialWallMatchingWithPenetration.HasWallTangentialMatchingAt ∧
      prandtlTangentialWallMatchingWithPenetration.HasOuterTangentialMatchingAt ∧
        ¬prandtlTangentialWallMatchingWithPenetration.HasWallNormalMatchingAt :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.tangential_wall_matching_and_outer_recovery_do_not_prevent_penetration

def prandtlWallMatchingWithoutOuterRecovery :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.wallMatchedWithoutOuterRecovery

theorem wall_adherence_does_not_supply_outer_velocity_recovery :
    prandtlWallMatchingWithoutOuterRecovery.HasWallTangentialMatchingAt ∧
      prandtlWallMatchingWithoutOuterRecovery.HasWallNormalMatchingAt ∧
        ¬prandtlWallMatchingWithoutOuterRecovery.HasOuterTangentialMatchingAt :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.wall_velocity_matching_does_not_supply_outer_flow_recovery

def prandtlMovingWallWithOuterRecovery :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.movingWallWithOuterRecovery

theorem prandtl_wall_matching_does_not_require_a_stationary_surface :
    prandtlMovingWallWithOuterRecovery.HasVelocityBoundaryConditionsAt ∧
      ¬prandtlMovingWallWithOuterRecovery.HasStationaryWallAt :=
  BoundaryLayerVelocityMatchingReadout.Countermodels.moving_wall_matching_does_not_require_a_stationary_wall

noncomputable def prandtlFrictionContrastReadout :
    BoundaryLayerFrictionContrastReadout where
  frictionValue := 1 / 100
  layerThicknessValue := 1 / 10
  wallVelocityJumpValue := 1
  outerSecondDerivativeValue := 1
  outerViscousEffectValue := 1 / 100
  wallViscousEffectValue := 1
  negligibilityToleranceValue := 1 / 100
  globalFlowDifferenceValue := 1

theorem small_viscosity_does_not_make_viscous_effects_globally_negligible :
    prandtlFrictionContrastReadout.HasSmallFrictionLayerContrastAt ∧
      ¬prandtlFrictionContrastReadout.HasGloballyNegligibleFrictionAt := by
  norm_num [prandtlFrictionContrastReadout,
    BoundaryLayerFrictionContrastReadout.HasSmallFrictionLayerContrastAt,
    BoundaryLayerFrictionContrastReadout.HasFrictionThicknessBalanceAt,
    BoundaryLayerFrictionContrastReadout.HasOuterViscousNegligibilityAt,
    BoundaryLayerFrictionContrastReadout.HasWallViscousSignificanceAt,
    BoundaryLayerFrictionContrastReadout.HasGloballyNegligibleFrictionAt]

structure InviscidLimitSelectionReadout where
  inviscidEquationResidualValue : Real
  wallSlipResidualValue : Real
  limitingFlowDifferenceValue : Real

def InviscidLimitSelectionReadout.SolvesInviscidEquationAt
    (readout : InviscidLimitSelectionReadout) : Prop :=
  readout.inviscidEquationResidualValue = 0

def InviscidLimitSelectionReadout.IsSelectedByZeroViscosityLimitAt
    (readout : InviscidLimitSelectionReadout) : Prop :=
  readout.wallSlipResidualValue = 0 ∧
    readout.limitingFlowDifferenceValue = 0

def inviscidSolutionWithWallSlip : InviscidLimitSelectionReadout where
  inviscidEquationResidualValue := 0
  wallSlipResidualValue := 1
  limitingFlowDifferenceValue := 1

theorem solving_inviscid_equations_does_not_select_the_viscous_limit :
    inviscidSolutionWithWallSlip.SolvesInviscidEquationAt ∧
      ¬inviscidSolutionWithWallSlip.IsSelectedByZeroViscosityLimitAt := by
  norm_num [inviscidSolutionWithWallSlip,
    InviscidLimitSelectionReadout.SolvesInviscidEquationAt,
    InviscidLimitSelectionReadout.IsSelectedByZeroViscosityLimitAt]

structure ReducedVorticityEvolutionModel where
  initialVorticityValue : Real
  boundaryVorticityFluxValue : Real
  finalVorticityValue : Real

def HasAdmissibleIrrotationalInitialFlowAt
    (model : ReducedVorticityEvolutionModel) : Prop :=
  model.initialVorticityValue = 0

def HasBoundaryGeneratedVorticityAt
    (model : ReducedVorticityEvolutionModel) : Prop :=
  model.boundaryVorticityFluxValue ≠ 0 ∧
    model.finalVorticityValue =
      model.initialVorticityValue + model.boundaryVorticityFluxValue

def PreservesIrrotationalFlowAt
    (model : ReducedVorticityEvolutionModel) : Prop :=
  model.finalVorticityValue = 0

def irrotationalFlowWithBoundaryVorticity :
    ReducedVorticityEvolutionModel where
  initialVorticityValue := 0
  boundaryVorticityFluxValue := 1
  finalVorticityValue := 1

theorem irrotational_admissibility_does_not_imply_dynamical_preservation :
    HasAdmissibleIrrotationalInitialFlowAt
        irrotationalFlowWithBoundaryVorticity ∧
      HasBoundaryGeneratedVorticityAt irrotationalFlowWithBoundaryVorticity ∧
        ¬PreservesIrrotationalFlowAt
          irrotationalFlowWithBoundaryVorticity := by
  norm_num [HasAdmissibleIrrotationalInitialFlowAt,
    HasBoundaryGeneratedVorticityAt, PreservesIrrotationalFlowAt,
    irrotationalFlowWithBoundaryVorticity]

/- The reduced component model retains the coefficients and derivative values
   of Prandtl's displayed steady planar momentum/continuity pair. -/
structure ReducedSteadyPlanarLayerModel where
  wallTangentialVelocityValue : Real
  layerThicknessValue : Real
  densityValue : Real
  viscosityValue : Real
  tangentialVelocityValue : Real
  streamwiseDerivativeValue : Real
  normalVelocityValue : Real
  normalDerivativeValue : Real
  pressureDerivativeValue : Real
  secondNormalDerivativeValue : Real
  normalNormalDerivativeValue : Real

def HasWallAdherenceAndThinLayerAt
    (model : ReducedSteadyPlanarLayerModel) : Prop :=
  model.wallTangentialVelocityValue = 0 ∧
    0 < model.layerThicknessValue ∧ model.layerThicknessValue < 1 ∧
      0 < model.densityValue ∧ 0 < model.viscosityValue

def RealizesSteadyPlanarReductionAt
    (model : ReducedSteadyPlanarLayerModel) : Prop :=
  model.densityValue *
        (model.tangentialVelocityValue * model.streamwiseDerivativeValue +
          model.normalVelocityValue * model.normalDerivativeValue) +
      model.pressureDerivativeValue =
    model.viscosityValue * model.secondNormalDerivativeValue ∧
      model.streamwiseDerivativeValue + model.normalNormalDerivativeValue = 0

noncomputable def thinAdheringLayerWithoutReduction :
    ReducedSteadyPlanarLayerModel where
  wallTangentialVelocityValue := 0
  layerThicknessValue := 1 / 10
  densityValue := 1
  viscosityValue := 1
  tangentialVelocityValue := 1
  streamwiseDerivativeValue := 1
  normalVelocityValue := 0
  normalDerivativeValue := 0
  pressureDerivativeValue := 0
  secondNormalDerivativeValue := 0
  normalNormalDerivativeValue := 0

theorem wall_adherence_and_thinness_do_not_perform_reduction :
    HasWallAdherenceAndThinLayerAt thinAdheringLayerWithoutReduction ∧
      ¬RealizesSteadyPlanarReductionAt
        thinAdheringLayerWithoutReduction := by
  norm_num [HasWallAdherenceAndThinLayerAt,
    RealizesSteadyPlanarReductionAt, thinAdheringLayerWithoutReduction]

structure AbstractReductionOutputReadout where
  momentumOutputResidualValue : Real
  continuityOutputResidualValue : Real
  displayedLayer : ReducedSteadyPlanarLayerModel

def AbstractReductionOutputReadout.HasAbstractReductionOutputsAt
    (readout : AbstractReductionOutputReadout) : Prop :=
  readout.momentumOutputResidualValue = 0 ∧
    readout.continuityOutputResidualValue = 0

def AbstractReductionOutputReadout.HasDisplayedSteadyPlanarFormulaAt
    (readout : AbstractReductionOutputReadout) : Prop :=
  RealizesSteadyPlanarReductionAt readout.displayedLayer

noncomputable def abstractReductionOutputsWithoutDisplayedFormula :
    AbstractReductionOutputReadout where
  momentumOutputResidualValue := 0
  continuityOutputResidualValue := 0
  displayedLayer := thinAdheringLayerWithoutReduction

theorem abstract_reduced_equation_outputs_do_not_supply_displayed_formula :
    AbstractReductionOutputReadout.HasAbstractReductionOutputsAt
        abstractReductionOutputsWithoutDisplayedFormula ∧
      ¬AbstractReductionOutputReadout.HasDisplayedSteadyPlanarFormulaAt
        abstractReductionOutputsWithoutDisplayedFormula := by
  norm_num [abstractReductionOutputsWithoutDisplayedFormula,
    AbstractReductionOutputReadout.HasAbstractReductionOutputsAt,
    AbstractReductionOutputReadout.HasDisplayedSteadyPlanarFormulaAt,
    RealizesSteadyPlanarReductionAt,
    thinAdheringLayerWithoutReduction]

structure ThinLayerPathScopeReadout where
  viscosityValue : Real
  wallTangentialVelocityValue : Real
  surfacePathLengthValue : Real
  maximumShortPathLengthValue : Real

def ThinLayerPathScopeReadout.HasSmallViscosityAndWallAdherenceAt
    (readout : ThinLayerPathScopeReadout) : Prop :=
  0 < readout.viscosityValue ∧ readout.viscosityValue < 1 ∧
    readout.wallTangentialVelocityValue = 0

def ThinLayerPathScopeReadout.HasShortSurfacePathScopeAt
    (readout : ThinLayerPathScopeReadout) : Prop :=
  0 < readout.maximumShortPathLengthValue ∧
    readout.surfacePathLengthValue ≤ readout.maximumShortPathLengthValue

noncomputable def smallViscosityAndWallAdherenceWithoutShortSurfacePath :
    ThinLayerPathScopeReadout where
  viscosityValue := 1 / 100
  wallTangentialVelocityValue := 0
  surfacePathLengthValue := 2
  maximumShortPathLengthValue := 1

theorem small_viscosity_and_wall_adherence_do_not_supply_short_surface_path_scope :
    ThinLayerPathScopeReadout.HasSmallViscosityAndWallAdherenceAt
        smallViscosityAndWallAdherenceWithoutShortSurfacePath ∧
      ThinLayerPathScopeReadout.surfacePathLengthValue
          smallViscosityAndWallAdherenceWithoutShortSurfacePath >
        ThinLayerPathScopeReadout.maximumShortPathLengthValue
          smallViscosityAndWallAdherenceWithoutShortSurfacePath ∧
        ¬ThinLayerPathScopeReadout.HasShortSurfacePathScopeAt
          smallViscosityAndWallAdherenceWithoutShortSurfacePath := by
  norm_num [smallViscosityAndWallAdherenceWithoutShortSurfacePath,
    ThinLayerPathScopeReadout.HasSmallViscosityAndWallAdherenceAt,
    ThinLayerPathScopeReadout.HasShortSurfacePathScopeAt]

structure DirectedPressureProbeReadout where
  streamwiseVelocityValue : Real
  streamwisePressureDerivativeValue : Real
  pressureAtProbeValue : Real
  pressureAfterFlowDirectedProbeValue : Real
  probeTransitTimeValue : Real

def HasPositiveCoordinatePressureGradientAt
    (readout : DirectedPressureProbeReadout) : Prop :=
  0 < readout.streamwisePressureDerivativeValue

def HasConsistentFlowDirectedPressureProbeAt
    (readout : DirectedPressureProbeReadout) : Prop :=
  0 < readout.probeTransitTimeValue ∧
    readout.pressureAfterFlowDirectedProbeValue =
      readout.pressureAtProbeValue +
        readout.streamwiseVelocityValue *
          readout.probeTransitTimeValue *
            readout.streamwisePressureDerivativeValue

def HasFlowDirectedAdversePressureRiseAt
    (readout : DirectedPressureProbeReadout) : Prop :=
  0 < readout.probeTransitTimeValue ∧
    0 < readout.streamwiseVelocityValue *
      readout.streamwisePressureDerivativeValue ∧
      readout.pressureAtProbeValue <
        readout.pressureAfterFlowDirectedProbeValue

def reversedFlowWithPositiveCoordinatePressureGradient :
    DirectedPressureProbeReadout where
  streamwiseVelocityValue := -1
  streamwisePressureDerivativeValue := 1
  pressureAtProbeValue := 2
  pressureAfterFlowDirectedProbeValue := 1
  probeTransitTimeValue := 1

theorem positive_coordinate_pressure_gradient_need_not_rise_along_reversed_flow :
    HasPositiveCoordinatePressureGradientAt
          reversedFlowWithPositiveCoordinatePressureGradient ∧
      HasConsistentFlowDirectedPressureProbeAt
          reversedFlowWithPositiveCoordinatePressureGradient ∧
        ¬HasFlowDirectedAdversePressureRiseAt
          reversedFlowWithPositiveCoordinatePressureGradient := by
  norm_num [HasPositiveCoordinatePressureGradientAt,
    HasConsistentFlowDirectedPressureProbeAt,
    HasFlowDirectedAdversePressureRiseAt,
    reversedFlowWithPositiveCoordinatePressureGradient]
  rfl

structure ReducedSeparationOnsetModel where
  pressureRiseValue : Real
  wallShearValue : Real

def HasAdversePressureRiseAt
    (model : ReducedSeparationOnsetModel) : Prop :=
  0 < model.pressureRiseValue

def HasZeroWallShearSeparationAt
    (model : ReducedSeparationOnsetModel) : Prop :=
  model.wallShearValue = 0

def adversePressureWithoutSeparation : ReducedSeparationOnsetModel where
  pressureRiseValue := 1
  wallShearValue := 1

theorem adverse_pressure_rise_need_not_be_sufficient_for_separation :
    HasAdversePressureRiseAt adversePressureWithoutSeparation ∧
      ¬HasZeroWallShearSeparationAt adversePressureWithoutSeparation := by
  norm_num [HasAdversePressureRiseAt, HasZeroWallShearSeparationAt,
    adversePressureWithoutSeparation]

open scoped Topology

/-- An actual suction-field diagnostic, not a construction of the source's
impermeable-wall separated wake or a proof of its flow-pattern transfer. -/
theorem vanishing_thickness_does_not_supply_uniform_inviscid_velocity :
    SingularLayerLimit.ShrinkingPhysicalLayerFamily 1 ∧
      ¬TendstoUniformlyOn (SingularLayerLimit.profile 1) (fun _ => 1)
        (𝓝[>] 0) (Set.Ioi 0) :=
  ⟨SingularLayerLimit.actual_suction_family_has_a_shrinking_physical_layer (by norm_num),
    SingularLayerLimit.shrinking_layer_does_not_converge_uniformly_on_the_positive_half_line (by norm_num)⟩

structure FlowDescriptionTransferReadout where
  idealizedPatternValue : Real
  viscousPatternValue : Real
  idealizedDragValue : Real
  viscousDragValue : Real
  idealizedVorticityValue : Real
  viscousVorticityValue : Real

def FlowDescriptionTransferReadout.HasSelectedFlowPatternTransferAt
    (readout : FlowDescriptionTransferReadout) : Prop :=
  readout.idealizedPatternValue = readout.viscousPatternValue

def FlowDescriptionTransferReadout.HasTotalDescriptionEquivalenceAt
    (readout : FlowDescriptionTransferReadout) : Prop :=
  readout.idealizedPatternValue = readout.viscousPatternValue ∧
    readout.idealizedDragValue = readout.viscousDragValue ∧
      readout.idealizedVorticityValue = readout.viscousVorticityValue

def selectedPatternWithoutTotalEquivalence : FlowDescriptionTransferReadout where
  idealizedPatternValue := 1
  viscousPatternValue := 1
  idealizedDragValue := 0
  viscousDragValue := 1
  idealizedVorticityValue := 0
  viscousVorticityValue := 1

theorem selected_flow_pattern_transfer_does_not_identify_total_descriptions :
    FlowDescriptionTransferReadout.HasSelectedFlowPatternTransferAt
        selectedPatternWithoutTotalEquivalence ∧
      ¬FlowDescriptionTransferReadout.HasTotalDescriptionEquivalenceAt
        selectedPatternWithoutTotalEquivalence := by
  norm_num [selectedPatternWithoutTotalEquivalence,
    FlowDescriptionTransferReadout.HasSelectedFlowPatternTransferAt,
    FlowDescriptionTransferReadout.HasTotalDescriptionEquivalenceAt]

structure ReducedQualitativeFlowRecord where
  observedFeatureCount : Nat
  drawnSeparationValue : Real
  measuredSeparationValue : Real
  allowedNumericalErrorValue : Real

def HasQualitativeStreamlineRecordAt
    (model : ReducedQualitativeFlowRecord) : Prop :=
  0 < model.observedFeatureCount

def IsQuantitativelyAccurateAt
    (model : ReducedQualitativeFlowRecord) : Prop :=
  |model.drawnSeparationValue - model.measuredSeparationValue| ≤
    model.allowedNumericalErrorValue

def qualitativeStreamlineWithoutNumericalAccuracy :
    ReducedQualitativeFlowRecord where
  observedFeatureCount := 1
  drawnSeparationValue := 0
  measuredSeparationValue := 1
  allowedNumericalErrorValue := 0

theorem qualitative_streamline_picture_is_not_quantitative_prediction :
    HasQualitativeStreamlineRecordAt
        qualitativeStreamlineWithoutNumericalAccuracy ∧
      ¬IsQuantitativelyAccurateAt
        qualitativeStreamlineWithoutNumericalAccuracy := by
  norm_num [HasQualitativeStreamlineRecordAt, IsQuantitativelyAccurateAt,
    qualitativeStreamlineWithoutNumericalAccuracy]

structure ReducedVisualizationSuctionModel where
  observedFrameCount : Nat
  removedWaterFractionValue : Real

def HasQualitativeVisualizationAt
    (model : ReducedVisualizationSuctionModel) : Prop :=
  0 < model.observedFrameCount

def HasPerformedSuctionAt
    (model : ReducedVisualizationSuctionModel) : Prop :=
  0 < model.removedWaterFractionValue

def visualizationWithoutSuction : ReducedVisualizationSuctionModel where
  observedFrameCount := 1
  removedWaterFractionValue := 0

theorem qualitative_visualization_does_not_supply_performed_suction :
    HasQualitativeVisualizationAt visualizationWithoutSuction ∧
      ¬HasPerformedSuctionAt visualizationWithoutSuction := by
  norm_num [HasQualitativeVisualizationAt, HasPerformedSuctionAt,
    visualizationWithoutSuction]

theorem available_suction_intervention_does_not_establish_performance :
    (PhysicsLogic.Paradigm.Causality.Countermodels.availableButUnperformed
        |>.InterventionallyInfluencesAt .selected .selected .selected) ∧
      ¬(PhysicsLogic.Paradigm.Causality.Countermodels.availableButUnperformed
        |>.PerformedInterventionallyInfluencesAt
          .selected .selected .selected) :=
  PhysicsLogic.Paradigm.Causality.Countermodels.available_influence_does_not_imply_performed_influence

theorem observed_association_without_control_does_not_establish_causal_role :
    (PhysicsLogic.Paradigm.Causality.Countermodels.associatedWithoutInfluence
      |>.ObservedAssociationAt .selected .selected .selected) ∧
      ¬(PhysicsLogic.Paradigm.Causality.Countermodels.associatedWithoutInfluence
        |>.InterventionallyInfluencesAt .selected .selected .selected) :=
  PhysicsLogic.Paradigm.Causality.Countermodels.observed_association_does_not_imply_interventionist_causation

structure SuctionSeparationReadout where
  removedWaterFractionValue : Real
  cylinderWallShearValue : Real
  outerWallShearValue : Real

def SuctionSeparationReadout.SuppressesCylinderSeparationAt
    (readout : SuctionSeparationReadout) : Prop :=
  0 < readout.removedWaterFractionValue ∧
    readout.cylinderWallShearValue ≠ 0

def SuctionSeparationReadout.HasNoSeparationAtEitherBoundary
    (readout : SuctionSeparationReadout) : Prop :=
  readout.cylinderWallShearValue ≠ 0 ∧
    readout.outerWallShearValue ≠ 0

noncomputable def cylinderSuppressedWithOuterWallSeparation :
    SuctionSeparationReadout where
  removedWaterFractionValue := 1 / 10
  cylinderWallShearValue := 1
  outerWallShearValue := 0

theorem local_suppression_does_not_establish_global_absence_of_separation :
    SuctionSeparationReadout.SuppressesCylinderSeparationAt
        cylinderSuppressedWithOuterWallSeparation ∧
      ¬SuctionSeparationReadout.HasNoSeparationAtEitherBoundary
        cylinderSuppressedWithOuterWallSeparation := by
  norm_num [cylinderSuppressedWithOuterWallSeparation,
    SuctionSeparationReadout.SuppressesCylinderSeparationAt,
    SuctionSeparationReadout.HasNoSeparationAtEitherBoundary]

def completedButUngrounded :
    TheoryModelContext Unit Unit Unit Unit Unit where
  modelOf := fun _ _ => True
  represents := fun _ _ _ => False
  modelEntails := fun _ _ _ => True
  theoryEntails := fun _ _ _ => False
  trueIn := fun _ _ _ => False

theorem completed_model_does_not_transfer_without_grounding :
    completedButUngrounded.modelEntails () () () ∧
      ¬completedButUngrounded.theoryEntails () () () ∧
      ¬completedButUngrounded.trueIn () () () :=
  ⟨trivial, id, id⟩

end Countermodels

end BoundaryLayerFramework

/-!
An actual wall-observable control: uniformly small changes in velocity need
not give small derivatives or wall forces. These smooth incompressible
velocity snapshots are not asserted to solve the steady Prandtl equation.
-/
namespace WallForceSensitivity

open MeasureTheory Filter
open scoped Topology

noncomputable section

def profile (epsilon y : Real) : Real :=
  1 - Real.exp (-y) + epsilon * Real.sin (y / epsilon ^ 2) * Real.exp (-y)

def wall (epsilon : Real) : PlanarWallTraction.Data where
  dynamicViscosity := 3
  width := 2
  length := 5
  tangential := fun _x => profile epsilon
  normal := fun _x _y => 0

def fields (epsilon : Real) : BoundaryLayerFieldReduction.Data where
  density := 2
  viscosity := 3
  tangential := fun _time _x => profile epsilon
  normal := fun _time _x _y => 0
  pressure := fun _time _x _y => 0
  outerPressure := fun _time _x => 0
  outerTangential := fun _time _x => 1

theorem the_actual_velocity_snapshots_are_incompressible (epsilon time x y : Real) :
    (fields epsilon).continuityResidual time x y = 0 := by
  simp [fields, BoundaryLayerFieldReduction.Data.continuityResidual,
    BoundaryLayerFieldReduction.dx, BoundaryLayerFieldReduction.dy]

theorem the_actual_profile_has_its_wall_derivative (epsilon : Real) :
    HasDerivAt (profile epsilon) (1 + 1 / epsilon) 0 := by
  have exponential : HasDerivAt (fun y : Real => Real.exp (-y)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : Real)).neg.exp
  by_cases zero : epsilon = 0
  · subst epsilon
    convert (hasDerivAt_const (0 : Real) (1 : Real)).sub exponential using 1 <;>
      simp [profile, funext_iff]
  · have oscillation : HasDerivAt (fun y : Real => Real.sin (y / epsilon ^ 2))
        (1 / epsilon ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : Real)).div_const (epsilon ^ 2)).sin
    have derivative := ((hasDerivAt_const (0 : Real) (1 : Real)).sub exponential).add
      ((oscillation.const_mul epsilon).mul exponential)
    convert derivative using 1
    simp only [neg_zero, Real.sin_zero, Real.exp_zero, zero_div, mul_zero, mul_one]
    field_simp
    ring

theorem the_profile_perturbation_has_an_actual_envelope (epsilon y : Real) :
    |epsilon * Real.sin (y / epsilon ^ 2) * Real.exp (-y)| ≤
      |epsilon| * Real.exp (-y) := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have sine := Real.abs_sin_le_one (y / epsilon ^ 2)
  nlinarith [abs_nonneg epsilon, Real.exp_pos (-y),
    mul_le_mul_of_nonneg_left sine (abs_nonneg epsilon)]

theorem both_actual_wall_profiles_recover_the_same_outer_velocity (epsilon : Real) :
    Tendsto (profile epsilon) atTop (nhds 1) := by
  have envelope : Tendsto (fun y : Real => |epsilon| * Real.exp (-y)) atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |epsilon|
  have absolute : Tendsto
      (fun y : Real => |epsilon * Real.sin (y / epsilon ^ 2) * Real.exp (-y)|) atTop (nhds 0) :=
    squeeze_zero (fun y => abs_nonneg _) (the_profile_perturbation_has_an_actual_envelope epsilon) envelope
  have perturbation : Tendsto
      (fun y : Real => epsilon * Real.sin (y / epsilon ^ 2) * Real.exp (-y)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using absolute)
  simpa only [profile, sub_zero, add_zero] using
    (tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero).add perturbation

theorem the_actual_velocity_error_is_uniformly_small
    (epsilon : Real) (nonnegative : 0 ≤ epsilon) (x y : Real) (aboveWall : 0 ≤ y) :
    |(wall epsilon).tangential x y - (wall 0).tangential x y| ≤ epsilon := by
  have envelope := the_profile_perturbation_has_an_actual_envelope epsilon y
  rw [abs_of_nonneg nonnegative] at envelope
  have exponential : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr aboveWall)
  have bound := envelope.trans (mul_le_of_le_one_right nonnegative exponential)
  simpa [wall, profile] using bound

theorem the_actual_wall_traction_uses_the_large_velocity_gradient (epsilon x : Real) :
    (wall epsilon).traction x = 3 * (1 + 1 / epsilon) := by
  have gradient := (the_actual_profile_has_its_wall_derivative epsilon).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Ici (0 : Real)) 0 (by simp))
  simp only [PlanarWallTraction.Data.traction,
    PlanarWallTraction.Data.wallNormalTangentialDerivative,
    PlanarWallTraction.Data.wallTangentialNormalDerivative, wall, deriv_const, add_zero]
  rw [gradient]

theorem the_actual_one_face_force_is_the_integral_of_that_traction (epsilon : Real) :
    (wall epsilon).oneFaceDrag = 30 * (1 + 1 / epsilon) := by
  have traction : (wall epsilon).traction = fun _x => 3 * (1 + 1 / epsilon) :=
    funext (the_actual_wall_traction_uses_the_large_velocity_gradient epsilon)
  rw [PlanarWallTraction.Data.oneFaceDrag, traction, intervalIntegral.integral_const]
  norm_num [wall]
  ring

theorem the_velocity_perturbations_have_nonvacuous_actual_wall_forces
    (epsilon : Real) (nonnegative : 0 ≤ epsilon) :
    (wall epsilon).NonvacuousWallDragAt := by
  have regular := the_actual_profile_has_its_wall_derivative epsilon
  have physical : (wall epsilon).PhysicalWallAt := by
    refine ⟨by norm_num [wall], by norm_num [wall], by norm_num [wall], ?_, ?_⟩
    · intro x hx
      simp [wall, profile]
    · intro x hx hlength
      exact ⟨regular.hasDerivWithinAt.differentiableWithinAt, differentiableAt_const 0⟩
  have traction : (wall epsilon).traction = fun _x => 3 * (1 + 1 / epsilon) :=
    funext (the_actual_wall_traction_uses_the_large_velocity_gradient epsilon)
  have onePositive : 0 < (wall epsilon).oneFaceDrag := by
    rw [the_actual_one_face_force_is_the_integral_of_that_traction]
    positivity
  refine ⟨physical, ?_, ?_, onePositive, ?_⟩
  · rw [traction]
    exact intervalIntegrable_const
  · intro x hx hlength
    rw [traction]
    positivity
  · rw [(wall epsilon).equal_face_loading_justifies_doubling]
    positivity

theorem a_small_uniform_velocity_error_can_have_a_large_actual_force_error
    (epsilon : Real) (positive : 0 < epsilon) :
    (∀ x y, 0 ≤ y → |(wall epsilon).tangential x y - (wall 0).tangential x y| ≤ epsilon) ∧
      |(wall epsilon).oneFaceDrag - (wall 0).oneFaceDrag| = 30 / epsilon := by
  refine ⟨fun x y hy => the_actual_velocity_error_is_uniformly_small epsilon positive.le x y hy, ?_⟩
  rw [the_actual_one_face_force_is_the_integral_of_that_traction,
    the_actual_one_face_force_is_the_integral_of_that_traction]
  have difference : 30 * (1 + 1 / epsilon) - 30 * (1 + 1 / (0 : Real)) = 30 / epsilon := by
    simp only [div_eq_mul_inv]
    ring
  rw [difference, abs_of_pos (div_pos (by norm_num) positive)]

def RetainedVelocityAccuracyControl : Prop :=
  (wall 0).NonvacuousWallDragAt ∧ (wall (1 / 100)).NonvacuousWallDragAt ∧
    (∀ epsilon time x y, (fields epsilon).continuityResidual time x y = 0) ∧
      (∀ epsilon, Tendsto (profile epsilon) atTop (nhds 1)) ∧
        ∀ x y, 0 ≤ y →
          |(wall (1 / 100)).tangential x y - (wall 0).tangential x y| ≤ 1 / 100

theorem uniform_velocity_accuracy_does_not_control_the_actual_wall_force :
    RetainedVelocityAccuracyControl ∧
      ¬ |(wall (1 / 100)).oneFaceDrag - (wall 0).oneFaceDrag| ≤ 1 := by
  have sensitivity := a_small_uniform_velocity_error_can_have_a_large_actual_force_error
    (1 / 100) (by norm_num)
  refine ⟨⟨the_velocity_perturbations_have_nonvacuous_actual_wall_forces 0 le_rfl,
    the_velocity_perturbations_have_nonvacuous_actual_wall_forces (1 / 100) (by norm_num),
    the_actual_velocity_snapshots_are_incompressible,
    both_actual_wall_profiles_recover_the_same_outer_velocity, sensitivity.1⟩, ?_⟩
  rw [sensitivity.2]
  norm_num

end

end WallForceSensitivity

end PhysicsLogic.Papers.Prandtl1904
