import PhysicsLogic.Philosophy.Covariance
import PhysicsLogic.Philosophy.Observer
import PhysicsLogic.Paradigm.CausalLocality
import PhysicsLogic.Framework.InertialFrameKinematics
import PhysicsLogic.Papers.Minkowski1908.CausalCoordinates
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Minkowski's 1908 Space and Time Lecture

This module parses the five sections of *Raum und Zeit*. Mathematical and
physical calculations are explicit hypotheses. The world postulate is kept as
a declared physical principle: the Michelson null result motivates it but does
not deductively establish it. The final gravitational analogy and expectation
of universal validity remain qualified rather than becoming consequences of
the preceding spacetime geometry.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Philosophy.Covariance
open PhysicsLogic.Framework

universe u

structure MinkowskiTypes where
  Frame : Type u
  WorldPoint : Type u
  WorldLine : Type u
  Coordinate : Type u
  Transformation : Type u
  TransformationGroup : Type u
  QuadraticForm : Type u
  LightCone : Type u
  Vector : Type u
  ProperTime : Type u
  Law : Type u
  Situation : Type u
  Body : Type u
  Length : Type u
  Velocity : Type u
  Mass : Type u
  Force : Type u
  Momentum : Type u
  Energy : Type u
  Charge : Type u
  Field : Type u
  Potential : Type u
  Regime : Type u

/-- Typed token for Minkowski's finite-c spacetime-group derivation. -/
inductive MinkowskiInertialKinematicsDerivation where
  | finiteCGroupAndWorldPostulate
deriving DecidableEq, Repr

/-- A genuinely nonidentity section-I hyperbolic transformation, including
its preserved light ray and the reciprocal rod-contraction comparison. -/
structure OriginalFiniteBoostReadout where
  lightSpeedValue : Real
  dimensionlessBoostValue : Real
  boostFactorValue : Real
  originalXValue : Real
  originalYValue : Real
  originalZValue : Real
  originalTimeValue : Real
  transformedXValue : Real
  transformedTimeValue : Real
  originalLightXValue : Real
  originalLightTimeValue : Real
  transformedLightXValue : Real
  transformedLightTimeValue : Real
  firstRestLengthValue : Real
  secondRestLengthValue : Real
  firstContractedLengthValue : Real
  secondContractedLengthValue : Real

namespace OriginalFiniteBoostReadout

def HasOriginalNontrivialSubluminalBoost
    (readout : OriginalFiniteBoostReadout) : Prop :=
  0 < readout.lightSpeedValue ∧
    0 < readout.dimensionlessBoostValue ∧
      readout.dimensionlessBoostValue < 1 ∧
        0 < readout.boostFactorValue ∧
          readout.boostFactorValue ^ 2 *
            (1 - readout.dimensionlessBoostValue ^ 2) = 1

def HasOriginalUpperHyperboloidTransformation
    (readout : OriginalFiniteBoostReadout) : Prop :=
  0 < readout.originalTimeValue ∧
    readout.lightSpeedValue ^ 2 * readout.originalTimeValue ^ 2 -
        readout.originalXValue ^ 2 - readout.originalYValue ^ 2 -
          readout.originalZValue ^ 2 = 1 ∧
      readout.transformedXValue =
        readout.boostFactorValue *
          (readout.originalXValue - readout.dimensionlessBoostValue *
            readout.lightSpeedValue * readout.originalTimeValue) ∧
        readout.transformedTimeValue =
          readout.boostFactorValue *
            (readout.originalTimeValue -
              readout.dimensionlessBoostValue * readout.originalXValue /
                readout.lightSpeedValue) ∧
          0 < readout.transformedTimeValue ∧
            readout.lightSpeedValue ^ 2 * readout.transformedTimeValue ^ 2 -
                readout.transformedXValue ^ 2 - readout.originalYValue ^ 2 -
                  readout.originalZValue ^ 2 = 1

def HasOriginalInvariantFutureLightRay
    (readout : OriginalFiniteBoostReadout) : Prop :=
  0 < readout.originalLightTimeValue ∧
    readout.lightSpeedValue ^ 2 * readout.originalLightTimeValue ^ 2 -
        readout.originalLightXValue ^ 2 = 0 ∧
      readout.transformedLightXValue =
        readout.boostFactorValue *
          (readout.originalLightXValue - readout.dimensionlessBoostValue *
            readout.lightSpeedValue * readout.originalLightTimeValue) ∧
        readout.transformedLightTimeValue =
          readout.boostFactorValue *
            (readout.originalLightTimeValue -
              readout.dimensionlessBoostValue * readout.originalLightXValue /
                readout.lightSpeedValue) ∧
          0 < readout.transformedLightTimeValue ∧
            readout.lightSpeedValue ^ 2 *
                readout.transformedLightTimeValue ^ 2 -
              readout.transformedLightXValue ^ 2 = 0

def HasOriginalReciprocalRodContraction
    (readout : OriginalFiniteBoostReadout) : Prop :=
  0 < readout.firstRestLengthValue ∧
    readout.secondRestLengthValue = readout.firstRestLengthValue ∧
      readout.firstContractedLengthValue * readout.boostFactorValue =
        readout.firstRestLengthValue ∧
        readout.secondContractedLengthValue * readout.boostFactorValue =
          readout.secondRestLengthValue ∧
          readout.firstContractedLengthValue < readout.firstRestLengthValue ∧
            readout.secondContractedLengthValue < readout.secondRestLengthValue

def RetainsOriginalBoostHyperboloidLightRayAndReciprocalContraction
    (readout : OriginalFiniteBoostReadout) : Prop :=
  readout.HasOriginalNontrivialSubluminalBoost ∧
    readout.HasOriginalUpperHyperboloidTransformation ∧
      readout.HasOriginalInvariantFutureLightRay ∧
        readout.HasOriginalReciprocalRodContraction

noncomputable def physicalThreeFifthsHyperbolicBoost :
    OriginalFiniteBoostReadout where
  lightSpeedValue := 1
  dimensionlessBoostValue := 3 / 5
  boostFactorValue := 5 / 4
  originalXValue := 3 / 4
  originalYValue := 0
  originalZValue := 0
  originalTimeValue := 5 / 4
  transformedXValue := 0
  transformedTimeValue := 1
  originalLightXValue := 1
  originalLightTimeValue := 1
  transformedLightXValue := 1 / 2
  transformedLightTimeValue := 1 / 2
  firstRestLengthValue := 5
  secondRestLengthValue := 5
  firstContractedLengthValue := 4
  secondContractedLengthValue := 4

theorem original_nonidentity_boost_preserves_upper_hyperboloid_light_and_reciprocal_rods :
    physicalThreeFifthsHyperbolicBoost
      |>.RetainsOriginalBoostHyperboloidLightRayAndReciprocalContraction := by
  norm_num [RetainsOriginalBoostHyperboloidLightRayAndReciprocalContraction,
    HasOriginalNontrivialSubluminalBoost,
    HasOriginalUpperHyperboloidTransformation,
    HasOriginalInvariantFutureLightRay,
    HasOriginalReciprocalRodContraction,
    physicalThreeFifthsHyperbolicBoost]
  exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩

end OriginalFiniteBoostReadout

/-- Section III's different invariant interval classes, actual proper time,
unit tangent, orthogonal acceleration, and frame-dependent spacelike order. -/
structure OriginalConeProperTimeReadout where
  lightSpeedValue : Real
  boostValue : Real
  boostFactorValue : Real
  timelikeTimeSeparationValue : Real
  timelikeSpaceSeparationValue : Real
  properTimeValue : Real
  fourVelocityTimeValue : Real
  fourVelocitySpaceValue : Real
  fourAccelerationTimeValue : Real
  fourAccelerationSpaceValue : Real
  futureTimeFirstFrameValue : Real
  futureTimeSecondFrameValue : Real
  futureLightTimeValue : Real
  futureLightSpaceValue : Real
  spacelikeTimeFirstFrameValue : Real
  spacelikeSpaceValue : Real
  spacelikeTimeSecondFrameValue : Real

namespace OriginalConeProperTimeReadout

def HasOriginalTimelikeNullAndSpacelikeSeparation
    (readout : OriginalConeProperTimeReadout) : Prop :=
  0 < readout.lightSpeedValue ∧
    0 < readout.lightSpeedValue ^ 2 *
        readout.timelikeTimeSeparationValue ^ 2 -
      readout.timelikeSpaceSeparationValue ^ 2 ∧
      0 < readout.futureLightTimeValue ∧
        readout.lightSpeedValue ^ 2 * readout.futureLightTimeValue ^ 2 -
          readout.futureLightSpaceValue ^ 2 = 0 ∧
          readout.lightSpeedValue ^ 2 *
              readout.spacelikeTimeFirstFrameValue ^ 2 -
            readout.spacelikeSpaceValue ^ 2 < 0

def HasOriginalProperTimeUnitTangentAndOrthogonalAcceleration
    (readout : OriginalConeProperTimeReadout) : Prop :=
  0 < readout.properTimeValue ∧
    readout.properTimeValue ^ 2 =
      readout.timelikeTimeSeparationValue ^ 2 -
        readout.timelikeSpaceSeparationValue ^ 2 /
          readout.lightSpeedValue ^ 2 ∧
      readout.fourVelocityTimeValue =
        readout.timelikeTimeSeparationValue / readout.properTimeValue ∧
        readout.fourVelocitySpaceValue =
          readout.timelikeSpaceSeparationValue / readout.properTimeValue ∧
          readout.lightSpeedValue ^ 2 * readout.fourVelocityTimeValue ^ 2 -
            readout.fourVelocitySpaceValue ^ 2 =
              readout.lightSpeedValue ^ 2 ∧
            readout.lightSpeedValue ^ 2 * readout.fourVelocityTimeValue *
                readout.fourAccelerationTimeValue -
              readout.fourVelocitySpaceValue *
                readout.fourAccelerationSpaceValue = 0

/-- The selected times must be readings of the same events under one
future-oriented subluminal Lorentz boost, not independently assigned labels. -/
def HasOriginalInvariantTimelikeAndReversedSpacelikeOrder
    (readout : OriginalConeProperTimeReadout) : Prop :=
  0 < readout.futureTimeFirstFrameValue ∧
    0 < readout.futureTimeSecondFrameValue ∧
      0 < readout.spacelikeTimeFirstFrameValue ∧
        readout.spacelikeTimeSecondFrameValue =
          readout.boostFactorValue *
            (readout.spacelikeTimeFirstFrameValue -
              readout.boostValue * readout.spacelikeSpaceValue /
                readout.lightSpeedValue) ∧
          readout.spacelikeTimeSecondFrameValue < 0
    ∧ 0 < readout.lightSpeedValue
    ∧ |readout.boostValue| < 1
    ∧ 0 < readout.boostFactorValue
    ∧ readout.boostFactorValue ^ 2 * (1 - readout.boostValue ^ 2) = 1
    ∧ readout.futureTimeFirstFrameValue = readout.timelikeTimeSeparationValue
    ∧ readout.futureTimeSecondFrameValue =
        readout.boostFactorValue *
          (readout.futureTimeFirstFrameValue -
            readout.boostValue * readout.timelikeSpaceSeparationValue /
              readout.lightSpeedValue)

def RetainsOriginalConeProperTimeAccelerationAndOrder
    (readout : OriginalConeProperTimeReadout) : Prop :=
  readout.HasOriginalTimelikeNullAndSpacelikeSeparation ∧
    readout.HasOriginalProperTimeUnitTangentAndOrthogonalAcceleration ∧
      readout.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder

noncomputable def physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder :
    OriginalConeProperTimeReadout where
  lightSpeedValue := 1
  boostValue := 3 / 5
  boostFactorValue := 5 / 4
  timelikeTimeSeparationValue := 5
  timelikeSpaceSeparationValue := 3
  properTimeValue := 4
  fourVelocityTimeValue := 5 / 4
  fourVelocitySpaceValue := 3 / 4
  fourAccelerationTimeValue := 3 / 4
  fourAccelerationSpaceValue := 5 / 4
  futureTimeFirstFrameValue := 5
  futureTimeSecondFrameValue := 4
  futureLightTimeValue := 1
  futureLightSpaceValue := 1
  spacelikeTimeFirstFrameValue := 1
  spacelikeSpaceValue := 2
  spacelikeTimeSecondFrameValue := -1 / 4

theorem original_cones_have_real_proper_time_orthogonal_acceleration_and_reversible_spacelike_order :
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder
      |>.RetainsOriginalConeProperTimeAccelerationAndOrder := by
  norm_num [RetainsOriginalConeProperTimeAccelerationAndOrder,
    HasOriginalTimelikeNullAndSpacelikeSeparation,
    HasOriginalProperTimeUnitTangentAndOrthogonalAcceleration,
    HasOriginalInvariantTimelikeAndReversedSpacelikeOrder,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  change (0 : Real) < 16
  norm_num

end OriginalConeProperTimeReadout

/-- Sections IV-V distinguish four-momentum and four-force, the null-retarded
point-charge construction, and the strictly qualified charge-mass analogy. -/
structure OriginalFourForceRetardedChargeReadout where
  lightSpeedValue : Real
  mechanicalMassValue : Real
  fourVelocityTimeValue : Real
  fourVelocitySpaceValue : Real
  fourAccelerationTimeValue : Real
  fourAccelerationSpaceValue : Real
  fourMomentumTimeValue : Real
  fourMomentumSpaceValue : Real
  fourForceTimeValue : Real
  fourForceSpaceValue : Real
  relativisticEnergyValue : Real
  retardedTimeSeparationValue : Real
  retardedXSeparationValue : Real
  retardedYSeparationValue : Real
  retardedIntersectionCountValue : Nat
  sourceChargeValue : Real
  testChargeValue : Real
  selectedDistanceValue : Real
  scalarPotentialValue : Real
  chargeProductValue : Real
  sourceMassValue : Real
  testMassValue : Real
  massProductValue : Real
  testedGravityResidualValue : Real
  untestedGravityResidualValue : Real

namespace OriginalFourForceRetardedChargeReadout

def HasOriginalFourMomentumForceAndEnergy
    (readout : OriginalFourForceRetardedChargeReadout) : Prop :=
  0 < readout.mechanicalMassValue ∧
    readout.fourMomentumTimeValue =
      readout.mechanicalMassValue * readout.fourVelocityTimeValue ∧
      readout.fourMomentumSpaceValue =
        readout.mechanicalMassValue * readout.fourVelocitySpaceValue ∧
        readout.fourForceTimeValue =
          readout.mechanicalMassValue * readout.fourAccelerationTimeValue ∧
          readout.fourForceSpaceValue =
            readout.mechanicalMassValue * readout.fourAccelerationSpaceValue ∧
            readout.lightSpeedValue ^ 2 * readout.fourVelocityTimeValue *
                readout.fourForceTimeValue -
              readout.fourVelocitySpaceValue * readout.fourForceSpaceValue = 0 ∧
              readout.relativisticEnergyValue =
                readout.lightSpeedValue ^ 2 * readout.fourMomentumTimeValue

def HasOriginalUniqueRetardedNullChargePotential
    (readout : OriginalFourForceRetardedChargeReadout) : Prop :=
  0 < readout.retardedTimeSeparationValue ∧
    readout.lightSpeedValue ^ 2 * readout.retardedTimeSeparationValue ^ 2 -
        readout.retardedXSeparationValue ^ 2 -
          readout.retardedYSeparationValue ^ 2 = 0 ∧
      readout.retardedIntersectionCountValue = 1 ∧
        0 < readout.selectedDistanceValue ∧
          readout.scalarPotentialValue =
            readout.sourceChargeValue / readout.selectedDistanceValue

def HasOriginalQualifiedChargeMassReplacement
    (readout : OriginalFourForceRetardedChargeReadout) : Prop :=
  readout.chargeProductValue =
      readout.sourceChargeValue * readout.testChargeValue ∧
    readout.massProductValue =
      readout.sourceMassValue * readout.testMassValue ∧
      readout.chargeProductValue ≠ readout.massProductValue ∧
        readout.testedGravityResidualValue = 0 ∧
          0 < readout.untestedGravityResidualValue

def RetainsOriginalFourForceRetardedChargeAndQualifiedAnalogy
    (readout : OriginalFourForceRetardedChargeReadout) : Prop :=
  readout.HasOriginalFourMomentumForceAndEnergy ∧
    readout.HasOriginalUniqueRetardedNullChargePotential ∧
      readout.HasOriginalQualifiedChargeMassReplacement

noncomputable def physicalFourForceAndThreeFourFiveRetardedCharge :
    OriginalFourForceRetardedChargeReadout where
  lightSpeedValue := 1
  mechanicalMassValue := 2
  fourVelocityTimeValue := 5 / 4
  fourVelocitySpaceValue := 3 / 4
  fourAccelerationTimeValue := 3 / 4
  fourAccelerationSpaceValue := 5 / 4
  fourMomentumTimeValue := 5 / 2
  fourMomentumSpaceValue := 3 / 2
  fourForceTimeValue := 3 / 2
  fourForceSpaceValue := 5 / 2
  relativisticEnergyValue := 5 / 2
  retardedTimeSeparationValue := 5
  retardedXSeparationValue := 3
  retardedYSeparationValue := 4
  retardedIntersectionCountValue := 1
  sourceChargeValue := 2
  testChargeValue := 3
  selectedDistanceValue := 5
  scalarPotentialValue := 2 / 5
  chargeProductValue := 6
  sourceMassValue := 2
  testMassValue := 5
  massProductValue := 10
  testedGravityResidualValue := 0
  untestedGravityResidualValue := 1

theorem original_four_force_retarded_potential_and_qualified_gravity_analogy_are_inhabited :
    physicalFourForceAndThreeFourFiveRetardedCharge
      |>.RetainsOriginalFourForceRetardedChargeAndQualifiedAnalogy := by
  norm_num [RetainsOriginalFourForceRetardedChargeAndQualifiedAnalogy,
    HasOriginalFourMomentumForceAndEnergy,
    HasOriginalUniqueRetardedNullChargePotential,
    HasOriginalQualifiedChargeMassReplacement,
    physicalFourForceAndThreeFourFiveRetardedCharge]
  change (16 : Real) - 16 = 0
  norm_num

end OriginalFourForceRetardedChargeReadout

/-- Paper-local objects and proposition-valued physical semantics. -/
structure SpacetimeContext (T : MinkowskiTypes) where
  firstFrame : T.Frame
  secondFrame : T.Frame
  selectedLaw : T.Law
  selectedSituation : T.Situation
  originPoint : T.WorldPoint
  hyperboloidPoint : T.WorldPoint
  pastPoint : T.WorldPoint
  futurePoint : T.WorldPoint
  pastLightPoint : T.WorldPoint
  futureLightPoint : T.WorldPoint
  spacelikePoint : T.WorldPoint
  fieldPoint : T.WorldPoint
  retardedSourcePoint : T.WorldPoint
  selectedWorldLine : T.WorldLine
  sourceWorldLine : T.WorldLine
  testWorldLine : T.WorldLine
  curvatureHyperbola : T.WorldLine
  firstCoordinates : T.Coordinate
  secondCoordinates : T.Coordinate
  finiteCTransformation : T.Transformation
  finiteCGroup : T.TransformationGroup
  newtonianGroup : T.TransformationGroup
  invariantForm : T.QuadraticForm
  pastCone : T.LightCone
  futureCone : T.LightCone
  timelikeVector : T.Vector
  spacelikeVector : T.Vector
  fourVelocity : T.Vector
  fourAcceleration : T.Vector
  selectedProperTime : T.ProperTime
  selectedBody : T.Body
  restLength : T.Length
  contractedLength : T.Length
  relativeVelocity : T.Velocity
  invariantLightVelocity : T.Velocity
  selectedMass : T.Mass
  sourceMass : T.Mass
  testMass : T.Mass
  selectedMomentum : T.Momentum
  motiveForce : T.Force
  motionForce : T.Force
  selectedEnergy : T.Energy
  sourceCharge : T.Charge
  testCharge : T.Charge
  fourPotential : T.Potential
  electromagneticField : T.Field
  pointChargeForce : T.Force
  proposedGravityForce : T.Force
  relativisticRegime : T.Regime
  newtonianRegime : T.Regime
  finiteCParameterValue : ℝ
  firstXCoordinateValue : ℝ
  firstYCoordinateValue : ℝ
  firstZCoordinateValue : ℝ
  firstTCoordinateValue : ℝ
  transformedXCoordinateValue : ℝ
  transformedTCoordinateValue : ℝ
  originalFiniteBoostReadout : OriginalFiniteBoostReadout
  originalConeProperTimeReadout : OriginalConeProperTimeReadout
  originalFourForceRetardedChargeReadout :
    OriginalFourForceRetardedChargeReadout

  transformationGroupAt : T.TransformationGroup -> T.Regime -> Prop
  transformationBelongsToAt :
    T.Transformation -> T.TransformationGroup -> T.Regime -> Prop
  finitePositiveInvariantSpeedAt : T.Velocity -> T.Regime -> Prop
  invariantSpeedValueAt : T.Velocity -> ℝ -> T.Regime -> Prop
  transformationPreservesQuadraticFormAt :
    T.Transformation -> T.QuadraticForm -> T.Regime -> Prop
  groupPreservesQuadraticFormAt :
    T.TransformationGroup -> T.QuadraticForm -> T.Regime -> Prop
  finiteCGroupTendsToNewtonianGroupAt :
    T.TransformationGroup -> T.Velocity -> T.TransformationGroup -> Prop
  invariantSpeedIdentifiedWithLightAt : T.Velocity -> T.Regime -> Prop
  inertialFrameAt : T.Frame -> T.Regime -> Prop

  admissibleFrameTransformationAt : T.Transformation -> T.Regime -> Prop
  transformationRelatesFramesAt :
    T.Transformation -> T.Frame -> T.Frame -> T.Regime -> Prop
  lawSatisfiedAt : T.Law -> T.Frame -> T.Regime -> Prop
  frameRepresentsSituationAt : T.Frame -> T.Situation -> T.Regime -> Prop
  coordinatesDescribeAt :
    T.Coordinate -> T.WorldPoint -> T.Frame -> T.Regime -> Prop
  coordinateQuadrupleValueAt :
    T.Coordinate -> T.WorldPoint -> ℝ -> ℝ -> ℝ -> ℝ -> Prop
  transformationMapsCoordinatesAt :
    T.Transformation -> T.Coordinate -> T.Coordinate -> T.WorldPoint -> Prop
  lightPropagationEquationInvariantUnderAt :
    T.TransformationGroup -> T.Velocity -> T.Regime -> Prop
  referenceSystemsUnderdeterminedByPhenomenaAt : T.Situation -> T.Regime -> Prop
  spaceTimeProjectionAt : T.Frame -> T.Situation -> T.Regime -> Prop
  projectionsDifferAt : T.Frame -> T.Frame -> T.Situation -> Prop
  worldLineRepresentsMaterialPointAt :
    T.WorldLine -> T.Situation -> T.Regime -> Prop
  physicalLawsExpressibleAsWorldLineRelationsAt : T.Law -> T.Regime -> Prop

  timelikeWorldLineAt : T.WorldLine -> T.Regime -> Prop
  localRestFrameForAt : T.Frame -> T.WorldLine -> T.WorldPoint -> Prop
  speedBelowAt : T.WorldLine -> T.Velocity -> T.Regime -> Prop
  rigidBodyWouldSelectTimeDirectionAt : T.Body -> T.Regime -> Prop
  orientationEffectDetectableAt : T.Body -> T.Regime -> Prop
  michelsonNullResultAt : T.Regime -> Prop
  preferredTimeDirectionNotDetectedAt : T.Regime -> Prop
  bodyAtRestIn : T.Body -> T.Frame -> Prop
  restLengthAt : T.Body -> T.Length -> T.Frame -> Prop
  measuredLengthAt : T.Body -> T.Length -> T.Frame -> Prop
  reciprocalLengthContractionAt :
    T.Body -> T.Length -> T.Length -> T.Frame -> T.Frame -> T.Regime -> Prop
  noPreferredInertialFrameAt : T.Frame -> T.Frame -> T.Regime -> Prop
  fourDimensionalWorldIndependentOfProjectionAt :
    T.Situation -> T.Regime -> Prop
  spaceAndTimeProjectionFrameRelativeAt :
    T.Frame -> T.Frame -> T.Situation -> T.Regime -> Prop

  pastLightConeAt : T.LightCone -> T.WorldPoint -> T.Regime -> Prop
  futureLightConeAt : T.LightCone -> T.WorldPoint -> T.Regime -> Prop
  insidePastConeAt : T.WorldPoint -> T.LightCone -> T.Regime -> Prop
  insideFutureConeAt : T.WorldPoint -> T.LightCone -> T.Regime -> Prop
  outsideBothConesAt : T.WorldPoint -> T.WorldPoint -> T.Regime -> Prop
  causallyReachableAt : T.WorldPoint -> T.WorldPoint -> T.Regime -> Prop
  lightSignalPossibleAt : T.WorldPoint -> T.WorldPoint -> T.Regime -> Prop
  timelikeVectorAt : T.Vector -> T.Regime -> Prop
  spacelikeVectorAt : T.Vector -> T.Regime -> Prop
  necessarilyEarlierInEveryFrameAt :
    T.WorldPoint -> T.WorldPoint -> T.Regime -> Prop
  necessarilyLaterInEveryFrameAt :
    T.WorldPoint -> T.WorldPoint -> T.Regime -> Prop
  temporalOrderCanVaryByFrameAt :
    T.WorldPoint -> T.WorldPoint -> T.Regime -> Prop
  properTimeAlongAt : T.ProperTime -> T.WorldLine -> T.Regime -> Prop
  fourVelocityAt : T.Vector -> T.WorldLine -> T.ProperTime -> Prop
  fourAccelerationAt : T.Vector -> T.WorldLine -> T.ProperTime -> Prop
  normalizedTimelikeAt : T.Vector -> T.Regime -> Prop
  orthogonalAt : T.Vector -> T.Vector -> T.QuadraticForm -> Prop
  curvatureHyperbolaAt : T.WorldLine -> T.WorldLine -> T.WorldPoint -> Prop
  accelerationMagnitudeGivenByCurvatureAt :
    T.Vector -> T.WorldLine -> T.Velocity -> T.Regime -> Prop

  constantMechanicalMassAt : T.Mass -> T.WorldLine -> T.Regime -> Prop
  motiveForceVectorAt : T.Force -> T.WorldPoint -> T.Regime -> Prop
  motiveForceOrthogonalToVelocityAt : T.Force -> T.Vector -> Prop
  momentumVectorAt : T.Momentum -> T.Mass -> T.Vector -> Prop
  motionForceVectorAt : T.Force -> T.Mass -> T.Vector -> Prop
  equationOfMotionAt : T.Force -> T.Force -> T.WorldLine -> T.Regime -> Prop
  energyConservationIsTemporalComponentAt :
    T.Force -> T.WorldLine -> T.Regime -> Prop
  relativisticEnergyAt : T.Energy -> T.Mass -> T.Vector -> T.Frame -> Prop
  newtonianEnergyLimitAt : T.Energy -> T.Mass -> T.Regime -> Prop
  energyDependsOnFrameAt : T.Energy -> T.Frame -> T.Frame -> Prop

  pointChargeWorldLineAt : T.Charge -> T.WorldLine -> T.Regime -> Prop
  pastConeIntersectsWorldLineUniquelyAt :
    T.LightCone -> T.WorldLine -> T.WorldPoint -> T.Regime -> Prop
  lienardWiechertPotentialAt :
    T.Potential -> T.Charge -> T.WorldLine -> T.WorldPoint -> T.Regime -> Prop
  fieldFromPotentialAt : T.Field -> T.Potential -> T.WorldPoint -> Prop
  electricMagneticSplitFrameRelativeAt :
    T.Field -> T.Frame -> T.Frame -> T.Regime -> Prop
  pointChargeFourForceAt :
    T.Force -> T.Charge -> T.Charge -> T.WorldLine -> T.WorldLine ->
      T.Regime -> Prop
  pointChargeForceOrthogonalToTestVelocityAt :
    T.Force -> T.Vector -> T.Regime -> Prop
  fourDimensionalFormSimplifiesElectrodynamicsAt : T.Regime -> Prop

  gravityForceObtainedByChargeMassAnalogyAt :
    T.Force -> T.Mass -> T.Mass -> T.Regime -> Prop
  zeroAccelerationWorldLineAt : T.WorldLine -> T.Regime -> Prop
  gravityCorrectionIsUnityToDeclaredOrderAt : T.Force -> T.Regime -> Prop
  keplerLawsWithProperTimeAt :
    T.Force -> T.WorldLine -> T.ProperTime -> T.Regime -> Prop
  gravityProposalMatchesNewtonianObservationsToOrderAt :
    T.Force -> T.Regime -> Prop
  gravityAnalogyPresentedAsProposalAt : T.Force -> T.Regime -> Prop
  universalGravityLawNotEstablishedAt : T.Regime -> Prop
  authorExpectsUniversalWorldPostulateAt : T.Regime -> Prop
  futureExperimentalConfirmationExpectedAt : T.Regime -> Prop
  universalWorldPostulateNotDerivedByPaperAt : T.Regime -> Prop

variable {T : MinkowskiTypes}

namespace SpacetimeContext

def toLawCovarianceContext
    (context : SpacetimeContext T) :
    LawCovarianceContext T.Frame T.Transformation T.Law where
  admissibleReexpression := fun transformation =>
    context.admissibleFrameTransformationAt
      transformation context.relativisticRegime
  reexpresses := fun transformation first second =>
    context.transformationRelatesFramesAt
      transformation first second context.relativisticRegime
  lawSatisfied := fun law frame =>
    context.lawSatisfiedAt law frame context.relativisticRegime

def NaturalLawCovariance (context : SpacetimeContext T) : Prop :=
  context.toLawCovarianceContext.LawCovariant context.selectedLaw

/-!
Minkowski's section-I worldpoint is one physical event with coordinate
descriptions in different reference systems. This is frame representation,
not observer agency.
-/

def toWorldPointFrameContext
    (context : SpacetimeContext T) :
    PhysicsLogic.Philosophy.Observer.FrameContext
      T.WorldPoint Unit T.WorldPoint T.Coordinate T.Frame where
  physicalValue := fun point _ physicalPoint => point = physicalPoint
  coordinateValue := fun frame point _ coordinate =>
    context.coordinatesDescribeAt
      coordinate point frame context.relativisticRegime
  represents := fun frame physicalPoint coordinate =>
    context.coordinatesDescribeAt
      coordinate physicalPoint frame context.relativisticRegime

/-! Section I, separate-print pp. 1-5: the finite-c group and its limit. -/

/--
Separate-print p. 3: the quadratic expression whose upper unit sheet
Minkowski uses to construct the finite-`c` transformations.
-/
def minkowskiQuadraticFormValueAt
    (c x y z t : ℝ) : ℝ :=
  c ^ 2 * t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2

/--
Separate-print p. 3: the selected point lies on the upper sheet of
`c^2 t^2 - x^2 - y^2 - z^2 = 1`.
-/
def FiniteCUpperHyperboloidFormulaAt
    (c x y z t : ℝ) : Prop :=
  0 < t ∧ minkowskiQuadraticFormValueAt c x y z t = 1

/-- Bind the nonidentity boost witness to the very coordinates retained by
Minkowski's certified section-I route rather than to unrelated sample data. -/
def OriginalSelectedFiniteBoostAt
    (context : SpacetimeContext T) : Prop :=
  (context.originalFiniteBoostReadout
      |>.RetainsOriginalBoostHyperboloidLightRayAndReciprocalContraction) ∧
    context.originalFiniteBoostReadout.lightSpeedValue =
      context.finiteCParameterValue ∧
      context.originalFiniteBoostReadout.originalXValue =
        context.firstXCoordinateValue ∧
        context.originalFiniteBoostReadout.originalYValue =
          context.firstYCoordinateValue ∧
          context.originalFiniteBoostReadout.originalZValue =
            context.firstZCoordinateValue ∧
            context.originalFiniteBoostReadout.originalTimeValue =
              context.firstTCoordinateValue ∧
              context.originalFiniteBoostReadout.transformedXValue =
                context.transformedXCoordinateValue ∧
                context.originalFiniteBoostReadout.transformedTimeValue =
                  context.transformedTCoordinateValue

/--
Separate-print p. 3: the paper chooses a positive `c`, describes one
selected point of the hyperboloid by `(x,y,z,t)`, and uses a selected transformation
`(x,y,z,t) -> (x',y,z,t')` that preserves the displayed quadratic
expression. The transformed upper-sheet equation is not assumed here; it is
deduced below from the original equation and preservation, while the printed
positive-branch condition for `t'` remains an explicit input.
-/
def FiniteCQuadraticFormulaPackageAt
    (context : SpacetimeContext T) : Prop :=
  context.invariantSpeedValueAt context.invariantLightVelocity
      context.finiteCParameterValue context.relativisticRegime /\
    0 < context.finiteCParameterValue /\
      context.coordinateQuadrupleValueAt context.firstCoordinates
          context.hyperboloidPoint context.firstXCoordinateValue
            context.firstYCoordinateValue context.firstZCoordinateValue
              context.firstTCoordinateValue /\
        context.coordinateQuadrupleValueAt context.secondCoordinates
            context.hyperboloidPoint context.transformedXCoordinateValue
              context.firstYCoordinateValue context.firstZCoordinateValue
                context.transformedTCoordinateValue /\
          context.transformationMapsCoordinatesAt context.finiteCTransformation
              context.firstCoordinates context.secondCoordinates
                context.hyperboloidPoint /\
            FiniteCUpperHyperboloidFormulaAt context.finiteCParameterValue
                context.firstXCoordinateValue context.firstYCoordinateValue
                  context.firstZCoordinateValue context.firstTCoordinateValue /\
              0 < context.transformedTCoordinateValue /\
                minkowskiQuadraticFormValueAt context.finiteCParameterValue
                    context.transformedXCoordinateValue
                      context.firstYCoordinateValue context.firstZCoordinateValue
                        context.transformedTCoordinateValue =
                  minkowskiQuadraticFormValueAt context.finiteCParameterValue
                    context.firstXCoordinateValue context.firstYCoordinateValue
                      context.firstZCoordinateValue context.firstTCoordinateValue ∧
                  context.OriginalSelectedFiniteBoostAt

/--
Together with the selected positive-branch condition for `t'`, the
printed preservation relation really carries the selected upper-sheet point
to the transformed upper sheet; this is the value-level content hidden by a
merely named `preservesQuadraticForm` predicate.
-/
theorem finite_c_quadratic_preservation_carries_selected_point_to_upper_hyperboloid
    (context : SpacetimeContext T)
    (formulas : context.FiniteCQuadraticFormulaPackageAt) :
    FiniteCUpperHyperboloidFormulaAt context.finiteCParameterValue
      context.transformedXCoordinateValue context.firstYCoordinateValue
        context.firstZCoordinateValue context.transformedTCoordinateValue := by
  rcases formulas with
    ⟨_speedValue, _positiveC, _firstCoordinates, _secondCoordinates,
      _coordinateMap, originalUpperSheet, transformedTimePositive,
      preservation, _originalBoost⟩
  exact
    ⟨transformedTimePositive,
      calc
        minkowskiQuadraticFormValueAt context.finiteCParameterValue
            context.transformedXCoordinateValue context.firstYCoordinateValue
              context.firstZCoordinateValue context.transformedTCoordinateValue =
          minkowskiQuadraticFormValueAt context.finiteCParameterValue
            context.firstXCoordinateValue context.firstYCoordinateValue
              context.firstZCoordinateValue context.firstTCoordinateValue :=
          preservation
        _ = 1 := originalUpperSheet.2⟩

def FiniteCSetup (context : SpacetimeContext T) : Prop :=
  context.transformationGroupAt context.finiteCGroup
      context.relativisticRegime /\
    context.transformationBelongsToAt context.finiteCTransformation
        context.finiteCGroup context.relativisticRegime /\
      context.inertialFrameAt context.firstFrame context.relativisticRegime /\
        context.inertialFrameAt context.secondFrame
            context.relativisticRegime /\
          context.finitePositiveInvariantSpeedAt context.invariantLightVelocity
              context.relativisticRegime /\
            context.invariantSpeedIdentifiedWithLightAt
                context.invariantLightVelocity context.relativisticRegime /\
              context.coordinatesDescribeAt context.firstCoordinates
                  context.originPoint context.firstFrame
                    context.relativisticRegime /\
                context.coordinatesDescribeAt context.secondCoordinates
                    context.originPoint context.secondFrame
                      context.relativisticRegime /\
                  context.frameRepresentsSituationAt context.firstFrame
                      context.selectedSituation context.relativisticRegime /\
                    context.frameRepresentsSituationAt context.secondFrame
                      context.selectedSituation context.relativisticRegime /\
                      context.firstFrame ≠ context.secondFrame

def EstablishedFiniteCInvariance (context : SpacetimeContext T) : Prop :=
  context.FiniteCQuadraticFormulaPackageAt /\
    context.groupPreservesQuadraticFormAt context.finiteCGroup
        context.invariantForm context.relativisticRegime /\
      context.transformationPreservesQuadraticFormAt
          context.finiteCTransformation context.invariantForm
            context.relativisticRegime /\
        context.admissibleFrameTransformationAt context.finiteCTransformation
            context.relativisticRegime /\
          context.transformationRelatesFramesAt context.finiteCTransformation
              context.firstFrame context.secondFrame context.relativisticRegime /\
            context.transformationMapsCoordinatesAt context.finiteCTransformation
                context.firstCoordinates context.secondCoordinates
                  context.originPoint /\
              context.lightPropagationEquationInvariantUnderAt
                  context.finiteCGroup context.invariantLightVelocity
                    context.relativisticRegime /\
                context.NaturalLawCovariance /\
                  context.finiteCGroupTendsToNewtonianGroupAt context.finiteCGroup
                    context.invariantLightVelocity context.newtonianGroup /\
                    context.referenceSystemsUnderdeterminedByPhenomenaAt
                        context.selectedSituation context.relativisticRegime /\
                      context.spaceTimeProjectionAt context.firstFrame
                          context.selectedSituation context.relativisticRegime /\
                        context.spaceTimeProjectionAt context.secondFrame
                          context.selectedSituation context.relativisticRegime /\
                          context.projectionsDifferAt context.firstFrame
                            context.secondFrame context.selectedSituation

/-- Exact output of Minkowski's hyperboloid-group calculation. -/
def FiniteCGroupCalculation (context : SpacetimeContext T) : Prop :=
  context.FiniteCSetup -> context.EstablishedFiniteCInvariance

theorem finite_c_group_calculation_establishes_inertial_reexpression
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup)
    (calculation : context.FiniteCGroupCalculation) :
    context.EstablishedFiniteCInvariance :=
  calculation setup

/--
The finite-c route retains the printed value-level quadratic package, so its
group-level conclusion cannot silently discard the hyperboloid construction.
-/
theorem established_finite_c_invariance_retains_printed_quadratic_formulas
    (context : SpacetimeContext T)
    (invariance : context.EstablishedFiniteCInvariance) :
    context.FiniteCQuadraticFormulaPackageAt :=
  invariance.1

/-- The established section-I route retains a nonidentity boost, an actual
preserved light ray, and the reciprocal rod-contraction comparison. -/
theorem finite_c_route_retains_original_nontrivial_boost_light_and_reciprocal_rods
    (context : SpacetimeContext T)
    (invariance : context.EstablishedFiniteCInvariance) :
    context.originalFiniteBoostReadout
      |>.RetainsOriginalBoostHyperboloidLightRayAndReciprocalContraction := by
  rcases invariance.1 with
    ⟨_speedValue, _positiveC, _firstCoordinates, _secondCoordinates,
      _coordinateMap, _originalUpperSheet, _transformedTimePositive,
      _preservation, boost⟩
  exact boost.1

/--
Consequently the route output itself proves that the selected transformed
coordinates remain on the upper unit hyperboloid.
-/
theorem established_finite_c_invariance_carries_selected_point_to_upper_hyperboloid
    (context : SpacetimeContext T)
    (invariance : context.EstablishedFiniteCInvariance) :
    FiniteCUpperHyperboloidFormulaAt context.finiteCParameterValue
      context.transformedXCoordinateValue context.firstYCoordinateValue
        context.firstZCoordinateValue context.transformedTCoordinateValue :=
  context.finite_c_quadratic_preservation_carries_selected_point_to_upper_hyperboloid
    invariance.1

/--
Minkowski 1908, separate-print pp. 1-4: natural-law covariance is exercised
by the selected finite-c transformation between the two reference systems.
The finite-c calculation supplies both admissibility and the redescription
relation, so the shared covariance claim is not true merely on an empty scope.
-/
theorem established_finite_c_invariance_realizes_nonvacuous_law_covariance
    (context : SpacetimeContext T)
    (invariance : context.EstablishedFiniteCInvariance) :
    context.toLawCovarianceContext.NonvacuousLawCovariant
      context.selectedLaw := by
  rcases invariance with
    ⟨_quadraticFormulas, _groupInvariant, _transformationInvariant,
      admissible, reexpresses, _coordinateMap, _lightEquationInvariant,
      covariance, _newtonianLimit, _underdetermination, _firstProjection,
      _secondProjection, _differentProjections⟩
  exact
    ⟨covariance,
      ⟨context.finiteCTransformation, context.firstFrame,
        context.secondFrame, admissible, reexpresses⟩⟩

/--
Minkowski 1908, separate-print pp. 1-4: the same selected worldpoint has
coordinate descriptions in both selected reference systems, while the
worldpoint itself is the frame-independent physical value.
-/
theorem finite_c_setup_realizes_same_worldpoint_in_two_frames
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup) :
    context.toWorldPointFrameContext.FrameInvariantPhysicalValueAt
          context.originPoint () context.originPoint ∧
      context.toWorldPointFrameContext.coordinateValue context.firstFrame
          context.originPoint () context.firstCoordinates ∧
        context.toWorldPointFrameContext.coordinateValue context.secondFrame
          context.originPoint () context.secondCoordinates := by
  rcases setup with
    ⟨_transformationGroup, _transformation, _firstInertial,
      _secondInertial, _finiteSpeed, _lightIdentification,
      firstCoordinates, secondCoordinates, _firstSituation,
      _secondSituation, _distinctFrames⟩
  exact
    ⟨⟨rfl, fun _frame _coordinate represented => represented⟩,
      firstCoordinates, secondCoordinates⟩

def WorldLineInterpretation (context : SpacetimeContext T) : Prop :=
  context.worldLineRepresentsMaterialPointAt context.selectedWorldLine
      context.selectedSituation context.relativisticRegime /\
    context.physicalLawsExpressibleAsWorldLineRelationsAt
      context.selectedLaw context.relativisticRegime

/-! Section II, separate-print pp. 5-8: evidence, contraction, and postulate. -/

def MichelsonEvidenceSetup (context : SpacetimeContext T) : Prop :=
  context.rigidBodyWouldSelectTimeDirectionAt context.selectedBody
      context.relativisticRegime /\
    context.orientationEffectDetectableAt context.selectedBody
        context.relativisticRegime /\
      context.michelsonNullResultAt context.relativisticRegime

def MichelsonEvidenceCalculation (context : SpacetimeContext T) : Prop :=
  context.MichelsonEvidenceSetup ->
    context.preferredTimeDirectionNotDetectedAt context.relativisticRegime

theorem michelson_null_result_counts_against_a_distinguished_time_direction
    (context : SpacetimeContext T)
    (setup : context.MichelsonEvidenceSetup)
    (calculation : context.MichelsonEvidenceCalculation) :
    context.preferredTimeDirectionNotDetectedAt context.relativisticRegime :=
  calculation setup

def WorldPostulate (context : SpacetimeContext T) : Prop :=
  context.NaturalLawCovariance /\
    context.noPreferredInertialFrameAt context.firstFrame context.secondFrame
        context.relativisticRegime /\
      context.fourDimensionalWorldIndependentOfProjectionAt
          context.selectedSituation context.relativisticRegime /\
        context.spaceAndTimeProjectionFrameRelativeAt context.firstFrame
          context.secondFrame context.selectedSituation context.relativisticRegime

def WorldLineKinematicSetup (context : SpacetimeContext T) : Prop :=
  context.WorldLineInterpretation /\
    context.timelikeWorldLineAt context.selectedWorldLine
        context.relativisticRegime /\
      context.localRestFrameForAt context.firstFrame context.selectedWorldLine
          context.originPoint /\
        context.bodyAtRestIn context.selectedBody context.secondFrame /\
          context.restLengthAt context.selectedBody context.restLength
            context.secondFrame

def ContractionAndSpeedCalculation (context : SpacetimeContext T) : Prop :=
  context.EstablishedFiniteCInvariance ->
    context.WorldLineKinematicSetup ->
      context.speedBelowAt context.selectedWorldLine
          context.invariantLightVelocity context.relativisticRegime /\
        context.measuredLengthAt context.selectedBody context.contractedLength
            context.firstFrame /\
          context.reciprocalLengthContractionAt context.selectedBody
            context.restLength context.contractedLength context.firstFrame
              context.secondFrame context.relativisticRegime

def EstablishedWorldLineKinematics (context : SpacetimeContext T) : Prop :=
  context.WorldPostulate /\
    context.speedBelowAt context.selectedWorldLine
        context.invariantLightVelocity context.relativisticRegime /\
      context.measuredLengthAt context.selectedBody context.contractedLength
          context.firstFrame /\
        context.reciprocalLengthContractionAt context.selectedBody
          context.restLength context.contractedLength context.firstFrame
            context.secondFrame context.relativisticRegime

theorem world_postulate_and_strip_calculation_establish_frame_relative_kinematics
    (context : SpacetimeContext T)
    (invariance : context.EstablishedFiniteCInvariance)
    (worldPostulate : context.WorldPostulate)
    (setup : context.WorldLineKinematicSetup)
    (calculation : context.ContractionAndSpeedCalculation) :
    context.EstablishedWorldLineKinematics :=
  ⟨worldPostulate, calculation invariance setup⟩

/-! Section III, separate-print pp. 8-10: cones, proper time, acceleration. -/

/-- The paper's selected light-exchange relations, before interpretation in
physical coordinates. -/
def toLightSignalPropagationContext
    (context : SpacetimeContext T) :
    PhysicsLogic.Paradigm.CausalLocality.PropagationContext T.WorldPoint where
  spacelike := fun left right =>
    context.outsideBothConesAt left right context.relativisticRegime
  causallyReachable := fun source target =>
    context.causallyReachableAt source target context.relativisticRegime
  signalPossible := fun source target =>
    context.lightSignalPossibleAt source target context.relativisticRegime

def toLightSignalSignallingContext
    (context : SpacetimeContext T) :
    PhysicsLogic.Paradigm.CausalLocality.SignallingContext T.WorldPoint :=
  context.toLightSignalPropagationContext.toSignallingContext

/-- Coordinates are those of the selected inertial frame, not an unrelated
numerical witness. Interior points are strictly timelike; the separately
selected direct-light endpoints lie on the null boundaries. -/
def SourceCoordinateCalibration (context : SpacetimeContext T)
    (coordinates : T.WorldPoint → CausalCoordinates.Event) : Prop :=
  (∀ point, ∃ coordinate,
    context.coordinatesDescribeAt coordinate point context.firstFrame context.relativisticRegime) ∧
  (∀ point coordinate x y z t,
    context.coordinatesDescribeAt coordinate point context.firstFrame context.relativisticRegime →
      (context.coordinateQuadrupleValueAt coordinate point x y z t ↔
        x = (coordinates point).2 0 ∧ y = (coordinates point).2 1 ∧
        z = (coordinates point).2 2 ∧ t = (coordinates point).1)) ∧
  (∀ point, context.insidePastConeAt point context.pastCone context.relativisticRegime ↔
    CausalCoordinates.FutureTimelike context.finiteCParameterValue
      (coordinates point) (coordinates context.originPoint)) ∧
  (∀ point, context.insideFutureConeAt point context.futureCone context.relativisticRegime ↔
    CausalCoordinates.FutureTimelike context.finiteCParameterValue
      (coordinates context.originPoint) (coordinates point))

/-- A global flat-spacetime interpretation of all worldpoint pairs. Device
availability is not inferred from null separation. The chart and interpretation
are explicit physical inputs of the source's geometric calculation. -/
def HasCausalCoordinateRealization (context : SpacetimeContext T) : Prop :=
  ∃ coordinates : T.WorldPoint → CausalCoordinates.Event,
    CausalCoordinates.Calibrates context.toLightSignalPropagationContext
      coordinates context.finiteCParameterValue ∧
    context.SourceCoordinateCalibration coordinates

theorem source_coordinate_calibration_determines_the_same_first_frame_chart
    (context : SpacetimeContext T)
    (first second : T.WorldPoint → CausalCoordinates.Event)
    (firstCalibrated : context.SourceCoordinateCalibration first)
    (secondCalibrated : context.SourceCoordinateCalibration second) : first = second := by
  funext point
  obtain ⟨coordinate, described⟩ := firstCalibrated.1 point
  have readout := (firstCalibrated.2.1 point coordinate
    ((first point).2 0) ((first point).2 1) ((first point).2 2) ((first point).1) described).mpr
      ⟨rfl, rfl, rfl, rfl⟩
  have agreement := (secondCalibrated.2.1 point coordinate
    ((first point).2 0) ((first point).2 1) ((first point).2 2) ((first point).1) described).mp readout
  apply Prod.ext agreement.2.2.2
  ext i
  fin_cases i
  · exact agreement.1
  · exact agreement.2.1
  · exact agreement.2.2.1

/-- Light exchange stays inside the paper's selected causal-reach relation. -/
def LightSignalsRespectCausalReach
    (context : SpacetimeContext T) : Prop :=
  ∀ source target,
    context.lightSignalPossibleAt source target context.relativisticRegime →
      context.causallyReachableAt source target context.relativisticRegime

/-- Points outside both cones are outside the paper's causal order. -/
def OutsideBothConesExcludeCausalReach
    (context : SpacetimeContext T) : Prop :=
  ∀ left right,
    context.outsideBothConesAt left right context.relativisticRegime →
      ¬context.causallyReachableAt left right context.relativisticRegime

def CausalGeometrySetup (context : SpacetimeContext T) : Prop :=
  context.pastLightConeAt context.pastCone context.originPoint
      context.relativisticRegime /\
    context.futureLightConeAt context.futureCone context.originPoint
        context.relativisticRegime /\
      context.insidePastConeAt context.pastPoint context.pastCone
          context.relativisticRegime /\
        context.insideFutureConeAt context.futurePoint context.futureCone
            context.relativisticRegime /\
          context.outsideBothConesAt context.spacelikePoint context.originPoint
              context.relativisticRegime /\
            context.timelikeVectorAt context.timelikeVector
                context.relativisticRegime /\
              context.spacelikeVectorAt context.spacelikeVector
                  context.relativisticRegime /\
                context.lightSignalPossibleAt context.pastLightPoint
                    context.originPoint context.relativisticRegime /\
                  context.lightSignalPossibleAt context.originPoint
                    context.futureLightPoint context.relativisticRegime

def EstablishedCausalProperTimeGeometry
    (context : SpacetimeContext T) : Prop :=
  context.HasCausalCoordinateRealization /\
    context.necessarilyEarlierInEveryFrameAt context.pastPoint
      context.originPoint context.relativisticRegime /\
    context.necessarilyLaterInEveryFrameAt context.futurePoint
      context.originPoint context.relativisticRegime /\
    context.temporalOrderCanVaryByFrameAt context.spacelikePoint
      context.originPoint context.relativisticRegime /\
    context.properTimeAlongAt context.selectedProperTime
      context.selectedWorldLine context.relativisticRegime /\
    context.fourVelocityAt context.fourVelocity context.selectedWorldLine
      context.selectedProperTime /\
    context.fourAccelerationAt context.fourAcceleration
      context.selectedWorldLine context.selectedProperTime /\
    context.normalizedTimelikeAt context.fourVelocity
      context.relativisticRegime /\
    context.orthogonalAt context.fourVelocity
      context.fourAcceleration context.invariantForm /\
    context.curvatureHyperbolaAt context.curvatureHyperbola
      context.selectedWorldLine context.originPoint /\
    context.accelerationMagnitudeGivenByCurvatureAt
      context.fourAcceleration context.curvatureHyperbola
        context.invariantLightVelocity context.relativisticRegime /\
    (context.originalConeProperTimeReadout
      |>.RetainsOriginalConeProperTimeAccelerationAndOrder) /\
    context.originalConeProperTimeReadout.lightSpeedValue =
      context.finiteCParameterValue

/-- Exact output of the light-cone and proper-time calculations in section III. -/
def CausalProperTimeCalculation (context : SpacetimeContext T) : Prop :=
  context.EstablishedWorldLineKinematics ->
    context.CausalGeometrySetup ->
      context.EstablishedCausalProperTimeGeometry

theorem light_cones_and_proper_time_establish_invariant_causal_geometry
    (context : SpacetimeContext T)
    (kinematics : context.EstablishedWorldLineKinematics)
    (setup : context.CausalGeometrySetup)
    (calculation : context.CausalProperTimeCalculation) :
    context.EstablishedCausalProperTimeGeometry :=
  calculation kinematics setup

/-- The actual causal route retains all three interval classes, a positive
proper-time value, normalized four-velocity, and orthogonal acceleration. -/
theorem causal_route_retains_original_cones_proper_time_and_spacelike_order
    (context : SpacetimeContext T)
    (geometry : context.EstablishedCausalProperTimeGeometry) :
    context.originalConeProperTimeReadout
      |>.RetainsOriginalConeProperTimeAccelerationAndOrder := by
  rcases geometry with
    ⟨_coordinates, _earlier, _later, _variableOrder, _properTime,
      _fourVelocity, _fourAcceleration, _normalized, _orthogonal,
      _hyperbola, _curvature, readout, _speed⟩
  exact readout

theorem invariant_light_cone_geometry_realizes_shared_signal_exclusion
    (context : SpacetimeContext T)
    (geometry : context.EstablishedCausalProperTimeGeometry) :
    context.toLightSignalPropagationContext.FinitePropagation ∧
      context.toLightSignalPropagationContext.SpacelikeExcludesCausalReach ∧
        context.toLightSignalPropagationContext.NoSuperluminalSignalling := by
  obtain ⟨coordinates, calibrated, _sourceValues⟩ := geometry.1
  have laws := CausalCoordinates.calibrated_relations_respect_the_geometric_cone
    context.toLightSignalPropagationContext coordinates context.finiteCParameterValue calibrated
  exact
    ⟨laws.1, laws.2,
      PhysicsLogic.Paradigm.CausalLocality.finite_propagation_and_causal_exclusion_forbid_spacelike_signals
        context.toLightSignalPropagationContext laws.1 laws.2⟩

theorem coordinate_realization_recovers_the_original_propagation_clauses
    (context : SpacetimeContext T) (realized : context.HasCausalCoordinateRealization) :
    context.LightSignalsRespectCausalReach ∧ context.OutsideBothConesExcludeCausalReach := by
  obtain ⟨coordinates, calibrated, _sourceValues⟩ := realized
  exact CausalCoordinates.calibrated_relations_respect_the_geometric_cone
    context.toLightSignalPropagationContext coordinates context.finiteCParameterValue calibrated

theorem the_source_setup_has_actual_timelike_null_and_spacelike_coordinates
    (context : SpacetimeContext T) (setup : context.CausalGeometrySetup)
    (geometry : context.EstablishedCausalProperTimeGeometry) :
    ∃ coordinates : T.WorldPoint → CausalCoordinates.Event,
      context.SourceCoordinateCalibration coordinates ∧
      CausalCoordinates.Calibrates context.toLightSignalPropagationContext
        coordinates context.finiteCParameterValue ∧
      CausalCoordinates.FutureTimelike context.finiteCParameterValue
        (coordinates context.pastPoint) (coordinates context.originPoint) ∧
      CausalCoordinates.FutureTimelike context.finiteCParameterValue
        (coordinates context.originPoint) (coordinates context.futurePoint) ∧
      CausalCoordinates.FutureNull context.finiteCParameterValue
        (coordinates context.pastLightPoint) (coordinates context.originPoint) ∧
      CausalCoordinates.FutureNull context.finiteCParameterValue
        (coordinates context.originPoint) (coordinates context.futureLightPoint) ∧
      CausalCoordinates.Spacelike context.finiteCParameterValue
        (coordinates context.spacelikePoint) (coordinates context.originPoint) := by
  obtain ⟨coordinates, calibrated, sourceValues⟩ := geometry.1
  rcases setup with ⟨_past, _future, insidePast, insideFuture, separated,
    _timelikeVector, _spacelikeVector, pastSignal, futureSignal⟩
  exact ⟨coordinates, sourceValues, calibrated,
    (sourceValues.2.2.1 _).mp insidePast, (sourceValues.2.2.2 _).mp insideFuture,
    calibrated.2.2.2.2 _ _ pastSignal, calibrated.2.2.2.2 _ _ futureSignal,
    (calibrated.2.2.1 _ _).mp separated⟩

theorem the_source_setup_requires_distinct_timelike_and_light_endpoints
    (context : SpacetimeContext T) (setup : context.CausalGeometrySetup)
    (geometry : context.EstablishedCausalProperTimeGeometry) :
    context.pastPoint ≠ context.pastLightPoint ∧ context.futurePoint ≠ context.futureLightPoint := by
  obtain ⟨coordinates, _sourceValues, _calibrated, past, future, pastLight, futureLight, _separated⟩ :=
    the_source_setup_has_actual_timelike_null_and_spacelike_coordinates context setup geometry
  constructor
  · intro equality
    rw [equality] at past
    exact CausalCoordinates.future_timelike_excludes_direct_null_propagation _ _ _ past pastLight
  · intro equality
    rw [equality] at future
    exact CausalCoordinates.future_timelike_excludes_direct_null_propagation _ _ _ future futureLight

theorem source_light_signals_have_the_actual_speed_in_the_unique_first_frame_chart
    (context : SpacetimeContext T) (realized : context.HasCausalCoordinateRealization)
    (source target : T.WorldPoint)
    (signal : context.lightSignalPossibleAt source target context.relativisticRegime) :
    ∃ coordinates : T.WorldPoint → CausalCoordinates.Event,
      context.SourceCoordinateCalibration coordinates ∧
      (∀ other, context.SourceCoordinateCalibration other → coordinates = other) ∧
      0 < (coordinates target).1 - (coordinates source).1 ∧
      dist (coordinates source).2 (coordinates target).2 /
        ((coordinates target).1 - (coordinates source).1) = context.finiteCParameterValue := by
  obtain ⟨coordinates, calibrated, sourceValues⟩ := realized
  exact ⟨coordinates, sourceValues,
    fun other otherValues => source_coordinate_calibration_determines_the_same_first_frame_chart
      context coordinates other sourceValues otherValues,
    CausalCoordinates.every_calibrated_signal_has_positive_time_and_the_actual_light_speed
      context.toLightSignalPropagationContext coordinates context.finiteCParameterValue
      calibrated source target signal⟩

/--
Minkowski's section-III setup makes the shared causal laws substantive. The
past light-cone instance witnesses an actual light signal, while the selected
point between the cones witnesses the spacelike scope. The calculated
geometry supplies the universal propagation and causal-exclusion laws.
-/
theorem causal_setup_and_geometry_realize_nonvacuous_shared_signal_exclusion
    (context : SpacetimeContext T)
    (setup : context.CausalGeometrySetup)
    (geometry : context.EstablishedCausalProperTimeGeometry) :
    context.toLightSignalPropagationContext.NonvacuousFinitePropagation ∧
      (context.toLightSignalPropagationContext
        |>.NonvacuousSpacelikeExcludesCausalReach) ∧
        (context.toLightSignalPropagationContext
          |>.NonvacuousNoSuperluminalSignalling) := by
  rcases setup with
    ⟨_pastCone, _futureCone, _insidePast, _insideFuture,
      outsideBothCones, _timelikeVector, _spacelikeVector,
      pastSignal, _futureSignal⟩
  have shared :=
    context.invariant_light_cone_geometry_realizes_shared_signal_exclusion
      geometry
  have finite :
      context.toLightSignalPropagationContext.NonvacuousFinitePropagation :=
    ⟨shared.1, ⟨context.pastLightPoint, context.originPoint, pastSignal⟩⟩
  have exclusion :
      (context.toLightSignalPropagationContext
        |>.NonvacuousSpacelikeExcludesCausalReach) :=
    ⟨shared.2.1,
      ⟨context.spacelikePoint, context.originPoint, outsideBothCones⟩⟩
  exact
    ⟨finite, exclusion,
      PhysicsLogic.Paradigm.CausalLocality.nonvacuous_propagation_and_causal_exclusion_forbid_spacelike_signals
        context.toLightSignalPropagationContext finite exclusion⟩

theorem minkowski_light_cones_realize_shared_operational_signal_exclusion
    (context : SpacetimeContext T)
    (setup : context.CausalGeometrySetup)
    (geometry : context.EstablishedCausalProperTimeGeometry) :
    context.toLightSignalSignallingContext
      |>.NonvacuousNoSuperluminalSignalling := by
  exact
    (context
      |>.causal_setup_and_geometry_realize_nonvacuous_shared_signal_exclusion
        setup geometry).2.2

/-! Section IV, separate-print pp. 10-11: four-force mechanics. -/

def DynamicsSetup (context : SpacetimeContext T) : Prop :=
  context.constantMechanicalMassAt context.selectedMass
      context.selectedWorldLine context.relativisticRegime /\
    context.motiveForceVectorAt context.motiveForce context.originPoint
      context.relativisticRegime

def EstablishedFourDimensionalDynamics
    (context : SpacetimeContext T) : Prop :=
  context.motiveForceOrthogonalToVelocityAt context.motiveForce
      context.fourVelocity /\
    context.momentumVectorAt context.selectedMomentum context.selectedMass
        context.fourVelocity /\
      context.motionForceVectorAt context.motionForce context.selectedMass
          context.fourAcceleration /\
        context.equationOfMotionAt context.motionForce context.motiveForce
            context.selectedWorldLine context.relativisticRegime /\
          context.energyConservationIsTemporalComponentAt context.motiveForce
              context.selectedWorldLine context.relativisticRegime /\
            context.relativisticEnergyAt context.selectedEnergy
                context.selectedMass context.fourVelocity context.firstFrame /\
              context.energyDependsOnFrameAt context.selectedEnergy
                  context.firstFrame context.secondFrame /\
                context.newtonianEnergyLimitAt context.selectedEnergy
                  context.selectedMass context.newtonianRegime /\
                  (context.originalFourForceRetardedChargeReadout
                    |>.HasOriginalFourMomentumForceAndEnergy)

/-- Imported force-transformation and energy calculation from section IV. -/
def FourDimensionalDynamicsCalculation
    (context : SpacetimeContext T) : Prop :=
  context.EstablishedCausalProperTimeGeometry ->
    context.DynamicsSetup ->
      context.EstablishedFourDimensionalDynamics

theorem transformed_motive_force_yields_four_dimensional_point_mechanics
    (context : SpacetimeContext T)
    (geometry : context.EstablishedCausalProperTimeGeometry)
    (setup : context.DynamicsSetup)
    (calculation : context.FourDimensionalDynamicsCalculation) :
    context.EstablishedFourDimensionalDynamics :=
  calculation geometry setup

/-- Section IV retains the actual component relations `p = m u`, `f = m a`,
force orthogonality, and the temporal energy component. -/
theorem dynamics_route_retains_original_four_momentum_force_and_energy
    (context : SpacetimeContext T)
    (dynamics : context.EstablishedFourDimensionalDynamics) :
    context.originalFourForceRetardedChargeReadout
      |>.HasOriginalFourMomentumForceAndEnergy := by
  rcases dynamics with
    ⟨_orthogonal, _momentum, _motionForce, _equation, _temporalEnergy,
      _energy, _frameDependence, _newtonianLimit, readout⟩
  exact readout

/-! Section V, separate-print pp. 11-14: point-charge electrodynamics. -/

def PointChargeSetup (context : SpacetimeContext T) : Prop :=
  context.pointChargeWorldLineAt context.sourceCharge context.sourceWorldLine
      context.relativisticRegime /\
    context.pointChargeWorldLineAt context.testCharge context.testWorldLine
        context.relativisticRegime /\
      context.timelikeWorldLineAt context.sourceWorldLine
          context.relativisticRegime /\
        context.timelikeWorldLineAt context.testWorldLine
          context.relativisticRegime

def EstablishedPointChargeElectrodynamics
    (context : SpacetimeContext T) : Prop :=
  context.pastConeIntersectsWorldLineUniquelyAt context.pastCone
      context.sourceWorldLine context.retardedSourcePoint
        context.relativisticRegime /\
    context.lienardWiechertPotentialAt context.fourPotential
        context.sourceCharge context.sourceWorldLine context.fieldPoint
          context.relativisticRegime /\
      context.fieldFromPotentialAt context.electromagneticField
          context.fourPotential context.fieldPoint /\
        context.electricMagneticSplitFrameRelativeAt
            context.electromagneticField context.firstFrame context.secondFrame
              context.relativisticRegime /\
          context.pointChargeFourForceAt context.pointChargeForce
              context.sourceCharge context.testCharge context.sourceWorldLine
                context.testWorldLine context.relativisticRegime /\
            context.pointChargeForceOrthogonalToTestVelocityAt
                context.pointChargeForce context.fourVelocity
                  context.relativisticRegime /\
              context.fourDimensionalFormSimplifiesElectrodynamicsAt
                context.relativisticRegime /\
                (context.originalFourForceRetardedChargeReadout
                  |>.HasOriginalUniqueRetardedNullChargePotential)

/-- Imported Lienard-Wiechert and point-charge force calculation. -/
def PointChargeElectrodynamicsCalculation
    (context : SpacetimeContext T) : Prop :=
  context.EstablishedCausalProperTimeGeometry ->
    context.PointChargeSetup ->
      context.EstablishedPointChargeElectrodynamics

theorem retarded_worldline_geometry_yields_point_charge_electrodynamics
    (context : SpacetimeContext T)
    (geometry : context.EstablishedCausalProperTimeGeometry)
    (setup : context.PointChargeSetup)
    (calculation : context.PointChargeElectrodynamicsCalculation) :
    context.EstablishedPointChargeElectrodynamics :=
  calculation geometry setup

/-- The point-charge result carries a unique past-cone intersection and the
selected `e/r` scalar potential rather than just a named retarded field. -/
theorem point_charge_route_retains_original_unique_retarded_null_potential
    (context : SpacetimeContext T)
    (electromagnetism : context.EstablishedPointChargeElectrodynamics) :
    context.originalFourForceRetardedChargeReadout
      |>.HasOriginalUniqueRetardedNullChargePotential := by
  rcases electromagnetism with
    ⟨_intersection, _potential, _field, _split, _force, _orthogonal,
      _simplification, readout⟩
  exact readout

/-!
The closing gravitational analogy is a proposal checked in one approximation,
not a consequence establishing a universal theory of gravity.
-/

def GravityAnalogyProposal (context : SpacetimeContext T) : Prop :=
  context.gravityForceObtainedByChargeMassAnalogyAt
      context.proposedGravityForce context.sourceMass context.testMass
        context.relativisticRegime /\
    context.gravityAnalogyPresentedAsProposalAt context.proposedGravityForce
      context.relativisticRegime

def GravityApproximationCalculation
    (context : SpacetimeContext T) : Prop :=
  context.EstablishedPointChargeElectrodynamics ->
    context.GravityAnalogyProposal ->
      context.zeroAccelerationWorldLineAt context.sourceWorldLine
          context.relativisticRegime ->
        context.gravityCorrectionIsUnityToDeclaredOrderAt
            context.proposedGravityForce context.newtonianRegime /\
          context.keplerLawsWithProperTimeAt context.proposedGravityForce
              context.testWorldLine context.selectedProperTime
                context.newtonianRegime /\
            context.gravityProposalMatchesNewtonianObservationsToOrderAt
              context.proposedGravityForce context.newtonianRegime /\
              (context.originalFourForceRetardedChargeReadout
                |>.HasOriginalQualifiedChargeMassReplacement)

def EstablishedQualifiedGravityProposal
    (context : SpacetimeContext T) : Prop :=
  context.GravityAnalogyProposal /\
    context.gravityCorrectionIsUnityToDeclaredOrderAt
        context.proposedGravityForce context.newtonianRegime /\
      context.keplerLawsWithProperTimeAt context.proposedGravityForce
          context.testWorldLine context.selectedProperTime
            context.newtonianRegime /\
        context.gravityProposalMatchesNewtonianObservationsToOrderAt
            context.proposedGravityForce context.newtonianRegime /\
          context.universalGravityLawNotEstablishedAt context.relativisticRegime /\
            (context.originalFourForceRetardedChargeReadout
              |>.HasOriginalQualifiedChargeMassReplacement)

theorem charge_mass_analogy_has_only_qualified_keplerian_support
    (context : SpacetimeContext T)
    (electromagnetism : context.EstablishedPointChargeElectrodynamics)
    (proposal : context.GravityAnalogyProposal)
    (inertialSource : context.zeroAccelerationWorldLineAt
      context.sourceWorldLine context.relativisticRegime)
    (calculation : context.GravityApproximationCalculation)
    (limitation : context.universalGravityLawNotEstablishedAt
      context.relativisticRegime) :
    context.EstablishedQualifiedGravityProposal := by
  obtain ⟨correction, kepler, observations, readout⟩ :=
    calculation electromagnetism proposal inertialSource
  exact ⟨proposal, correction, kepler, observations, limitation, readout⟩

/-- The gravity route retains different charge and mass products together
with one successful check and an untested residual. -/
theorem gravity_route_retains_original_charge_mass_replacement_and_open_scope
    (context : SpacetimeContext T)
    (gravity : context.EstablishedQualifiedGravityProposal) :
    context.originalFourForceRetardedChargeReadout
      |>.HasOriginalQualifiedChargeMassReplacement := by
  rcases gravity with
    ⟨_proposal, _correction, _kepler, _observations, _limitation, readout⟩
  exact readout

def ClosingInterpretation (context : SpacetimeContext T) : Prop :=
  context.authorExpectsUniversalWorldPostulateAt context.relativisticRegime /\
    context.futureExperimentalConfirmationExpectedAt
        context.relativisticRegime /\
      context.universalWorldPostulateNotDerivedByPaperAt
        context.relativisticRegime

theorem closing_expectation_remains_distinct_from_a_derivation
    (context : SpacetimeContext T)
    (expectation : context.authorExpectsUniversalWorldPostulateAt
      context.relativisticRegime)
    (futureEvidence : context.futureExperimentalConfirmationExpectedAt
      context.relativisticRegime)
    (limitation : context.universalWorldPostulateNotDerivedByPaperAt
      context.relativisticRegime) :
    context.ClosingInterpretation :=
  ⟨expectation, futureEvidence, limitation⟩

structure PaperConclusions (context : SpacetimeContext T) : Prop where
  finiteCInvariance : context.EstablishedFiniteCInvariance
  michelsonEvidence :
    context.preferredTimeDirectionNotDetectedAt context.relativisticRegime
  worldLineKinematics : context.EstablishedWorldLineKinematics
  causalProperTimeGeometry : context.EstablishedCausalProperTimeGeometry
  fourDimensionalDynamics : context.EstablishedFourDimensionalDynamics
  pointChargeElectrodynamics : context.EstablishedPointChargeElectrodynamics
  qualifiedGravityProposal : context.EstablishedQualifiedGravityProposal
  closingInterpretation : context.ClosingInterpretation

theorem paper_conclusions_from_distinct_routes
    (context : SpacetimeContext T)
    (finiteSetup : context.FiniteCSetup)
    (finiteCalculation : context.FiniteCGroupCalculation)
    (michelsonSetup : context.MichelsonEvidenceSetup)
    (michelsonCalculation : context.MichelsonEvidenceCalculation)
    (worldPostulate : context.WorldPostulate)
    (worldLineSetup : context.WorldLineKinematicSetup)
    (contractionCalculation : context.ContractionAndSpeedCalculation)
    (causalSetup : context.CausalGeometrySetup)
    (causalCalculation : context.CausalProperTimeCalculation)
    (dynamicsSetup : context.DynamicsSetup)
    (dynamicsCalculation : context.FourDimensionalDynamicsCalculation)
    (chargeSetup : context.PointChargeSetup)
    (chargeCalculation : context.PointChargeElectrodynamicsCalculation)
    (gravityProposal : context.GravityAnalogyProposal)
    (inertialSource : context.zeroAccelerationWorldLineAt
      context.sourceWorldLine context.relativisticRegime)
    (gravityCalculation : context.GravityApproximationCalculation)
    (gravityLimitation : context.universalGravityLawNotEstablishedAt
      context.relativisticRegime)
    (expectation : context.authorExpectsUniversalWorldPostulateAt
      context.relativisticRegime)
    (futureEvidence : context.futureExperimentalConfirmationExpectedAt
      context.relativisticRegime)
    (worldPostulateLimitation :
      context.universalWorldPostulateNotDerivedByPaperAt
        context.relativisticRegime) :
    PaperConclusions context := by
  have finite :=
    context.finite_c_group_calculation_establishes_inertial_reexpression
      finiteSetup finiteCalculation
  have evidence :=
    context.michelson_null_result_counts_against_a_distinguished_time_direction
      michelsonSetup michelsonCalculation
  have kinematics :=
    context.world_postulate_and_strip_calculation_establish_frame_relative_kinematics
      finite worldPostulate worldLineSetup contractionCalculation
  have geometry :=
    context.light_cones_and_proper_time_establish_invariant_causal_geometry
      kinematics causalSetup causalCalculation
  have dynamics :=
    context.transformed_motive_force_yields_four_dimensional_point_mechanics
      geometry dynamicsSetup dynamicsCalculation
  have electromagnetism :=
    context.retarded_worldline_geometry_yields_point_charge_electrodynamics
      geometry chargeSetup chargeCalculation
  have gravity :=
    context.charge_mass_analogy_has_only_qualified_keplerian_support
      electromagnetism gravityProposal inertialSource gravityCalculation
        gravityLimitation
  have closing :=
    context.closing_expectation_remains_distinct_from_a_derivation
      expectation futureEvidence worldPostulateLimitation
  exact
    { finiteCInvariance := finite
      michelsonEvidence := evidence
      worldLineKinematics := kinematics
      causalProperTimeGeometry := geometry
      fourDimensionalDynamics := dynamics
      pointChargeElectrodynamics := electromagnetism
      qualifiedGravityProposal := gravity
      closingInterpretation := closing }

/-! Narrow shared inertial-frame semantics independently repeated by Einstein. -/

/--
Raw source premises interpreting Minkowski's inertial-kinematics token. The
finite-c group setup and calculation remain separate from the world postulate
and from the shared terminal output.
-/
def MinkowskiInertialKinematicsDerivationObtains
    (context : SpacetimeContext T) :
    MinkowskiInertialKinematicsDerivation -> Prop
  | .finiteCGroupAndWorldPostulate =>
      context.FiniteCSetup /\
        context.FiniteCGroupCalculation /\
          context.WorldPostulate

def toSharedInertialFrameContext
    (context : SpacetimeContext T) :
    InertialFrameKinematicsContext
      T.Frame T.Transformation T.Law T.Situation T.QuadraticForm T.Regime where
  selectedFirstFrame := context.firstFrame
  selectedSecondFrame := context.secondFrame
  selectedTransformation := context.finiteCTransformation
  selectedLaw := context.selectedLaw
  selectedSituation := context.selectedSituation
  selectedLightStructure := context.invariantForm
  selectedRegime := context.relativisticRegime
  inertialAt := context.inertialFrameAt
  admissibleAt := context.admissibleFrameTransformationAt
  reexpressesAt := context.transformationRelatesFramesAt
  lawSatisfiedAt := context.lawSatisfiedAt
  representsAt := context.frameRepresentsSituationAt
  finiteLightStructureAt := fun form regime =>
    form = context.invariantForm /\
      context.finitePositiveInvariantSpeedAt
          context.invariantLightVelocity regime /\
        context.invariantSpeedIdentifiedWithLightAt
          context.invariantLightVelocity regime
  preservesLightStructureAt :=
    context.transformationPreservesQuadraticFormAt
  noPreferredInertialFrameAt := context.noPreferredInertialFrameAt

def selectedInertialFrameModel (context : SpacetimeContext T) :
    InertialFrameKinematicsModel
      T.Frame T.Transformation T.Law T.Situation T.QuadraticForm T.Regime :=
  context.toSharedInertialFrameContext.modelAt

theorem shared_inertial_frame_model_retains_paper_semantics
    (context : SpacetimeContext T) :
    context.toSharedInertialFrameContext
      |>.SelectedInertialFrameSemanticsAt
        context.selectedInertialFrameModel :=
  rfl

theorem minkowski_finite_c_setup_supplies_shared_inertial_frame_setup
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup) :
    context.toSharedInertialFrameContext
      |>.InertialFrameSetupAt context.selectedInertialFrameModel := by
  obtain ⟨_group, _member, firstInertial, secondInertial,
      finiteSpeed, lightIdentification, _firstCoordinates, _secondCoordinates,
      firstRepresents, secondRepresents, distinctFrames⟩ := setup
  exact
    ⟨context.shared_inertial_frame_model_retains_paper_semantics,
      distinctFrames, firstInertial, secondInertial, firstRepresents,
      secondRepresents, rfl, finiteSpeed, lightIdentification⟩

theorem minkowski_inputs_make_shared_inertial_frame_route_applicable
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup)
    (calculation : context.FiniteCGroupCalculation)
    (worldPostulate : context.WorldPostulate) :
    context.toSharedInertialFrameContext
      |>.InertialFrameKinematicsRouteApplicableAt
        context.selectedInertialFrameModel := by
  let shared := context.toSharedInertialFrameContext
  let model := context.selectedInertialFrameModel
  have invariance := calculation setup
  obtain ⟨_quadraticFormulas, _groupPreserves, transformationPreserves,
      admissible, reexpresses, _coordinateMap, _lightEquation, covariance,
      _newtonianLimit, _underdetermination, _firstProjection,
      _secondProjection, _differentProjections⟩ := invariance
  obtain ⟨_worldCovariance, noPreferred, _worldIndependent,
      _relativeProjection⟩ := worldPostulate
  have sharedSetup : shared.InertialFrameSetupAt model := by
    exact context.minkowski_finite_c_setup_supplies_shared_inertial_frame_setup
      setup
  have transformation : shared.TransformationCalculationAt model := by
    exact ⟨admissible, reexpresses, transformationPreserves⟩
  have sharedCovariance : shared.LawCovarianceAt model := by
    change context.NaturalLawCovariance
    exact covariance
  have bridge : shared.NoPreferredFrameBridgeAt model := by
    intro _setup _transformation _covariance
    exact noPreferred
  exact shared.inputs_make_inertial_frame_route_applicable
    sharedSetup transformation sharedCovariance bridge

/-
Source: original separate print pp. 1-8. The preserved finite-c hyperboloid,
its transformation group and Newtonian limit identify the light structure;
natural-law invariance and the world postulate then exclude a preferred
selected projection while retaining the four-dimensional world.
-/
theorem
    minkowski_source_inputs_realize_source_structural_inertial_frame_kinematics_explanation
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup)
    (calculation : context.FiniteCGroupCalculation)
    (worldPostulate : context.WorldPostulate) :
    context.toSharedInertialFrameContext
      |>.SourceStructuralInertialFrameKinematicsExplanationAt
        context.selectedInertialFrameModel .finiteCGroupAndWorldPostulate
          context.MinkowskiInertialKinematicsDerivationObtains := by
  have applicable :=
    context.minkowski_inputs_make_shared_inertial_frame_route_applicable
      setup calculation worldPostulate
  exact
    context.toSharedInertialFrameContext
      |>.source_derivation_and_applicable_route_realize_structural_inertial_frame_kinematics_explanation
        .finiteCGroupAndWorldPostulate
          context.MinkowskiInertialKinematicsDerivationObtains
            ⟨setup, calculation, worldPostulate⟩ applicable

theorem minkowski_inputs_establish_shared_inertial_frame_kinematics
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup)
    (calculation : context.FiniteCGroupCalculation)
    (worldPostulate : context.WorldPostulate) :
    context.toSharedInertialFrameContext
      |>.EstablishedInertialFrameKinematicsAt
        context.selectedInertialFrameModel := by
  let shared := context.toSharedInertialFrameContext
  exact shared.applicable_route_establishes_inertial_frame_kinematics
    (context.minkowski_inputs_make_shared_inertial_frame_route_applicable
      setup calculation worldPostulate)

/--
Original separate print pp. 1-8: the finite-c transformation group, selected
light structure, invariance of natural laws under admissible reexpression,
multiple inertial projections, and world postulate exhibit one direct shared
inertial-frame kinematics model.
-/
theorem
    minkowski_inputs_exhibit_nonvacuous_shared_inertial_frame_kinematics
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup)
    (calculation : context.FiniteCGroupCalculation)
    (worldPostulate : context.WorldPostulate) :
    context.selectedInertialFrameModel
      |>.NonvacuousInertialFrameKinematicsAt :=
  context.toSharedInertialFrameContext
    |>.established_inertial_kinematics_exhibits_nonvacuous_inertial_frame_kinematics
      (context.minkowski_inputs_establish_shared_inertial_frame_kinematics
        setup calculation worldPostulate)

theorem minkowski_inertial_frame_model_inputs_establish_theory_model_grounding
    (context : SpacetimeContext T)
    (setup : context.FiniteCSetup)
    {Theory World : Type u}
    (interpretation :
      InertialFrameKinematicsInterpretation
        Theory World T.Frame T.Transformation T.Law T.Situation
          T.QuadraticForm T.Regime)
    {theory : Theory} {world : World}
    (theoryUse :
      interpretation.theoryUsesInertialFrameModel
        theory context.selectedInertialFrameModel)
    (worldRepresentation :
      interpretation.inertialFrameModelRepresentsWorld
        context.selectedInertialFrameModel world)
    (theoryTransfer :
      forall claim,
        context.toSharedInertialFrameContext.ClaimHoldsAt
            context.selectedInertialFrameModel claim ->
          interpretation.theoryClaim
            theory context.selectedInertialFrameModel claim)
    (worldTransfer :
      forall claim,
        context.toSharedInertialFrameContext.ClaimHoldsAt
            context.selectedInertialFrameModel claim ->
          interpretation.physicalClaim
            world context.selectedInertialFrameModel claim) :
    context.toSharedInertialFrameContext.TheoryModelGroundingAt
      interpretation theory world context.selectedInertialFrameModel := by
  apply
    context.toSharedInertialFrameContext.theory_model_inputs_establish_grounding
      interpretation
  · exact context.shared_inertial_frame_model_retains_paper_semantics
  · exact
      context.minkowski_finite_c_setup_supplies_shared_inertial_frame_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem minkowski_inputs_establish_grounded_shared_inertial_kinematics
    (context : SpacetimeContext T)
    {Theory World : Type u}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World T.Frame T.Transformation T.Law T.Situation
          T.QuadraticForm T.Regime}
    {theory : Theory} {world : World}
    (setup : context.FiniteCSetup)
    (calculation : context.FiniteCGroupCalculation)
    (worldPostulate : context.WorldPostulate)
    (grounding :
      context.toSharedInertialFrameContext.TheoryModelGroundingAt
        interpretation theory world context.selectedInertialFrameModel) :
    context.toSharedInertialFrameContext
      |>.TheoryModelGroundedInertialFrameKinematicsAt
        interpretation theory world context.selectedInertialFrameModel :=
  context.toSharedInertialFrameContext
    |>.established_and_grounding_establish_grounded_result
      (context.minkowski_inputs_establish_shared_inertial_frame_kinematics
        setup calculation worldPostulate)
      grounding

theorem grounded_minkowski_inertial_kinematics_transfers_every_shared_claim
    (context : SpacetimeContext T)
    {Theory World : Type u}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World T.Frame T.Transformation T.Law T.Situation
          T.QuadraticForm T.Regime}
    {theory : Theory} {world : World}
    (grounded :
      context.toSharedInertialFrameContext
        |>.TheoryModelGroundedInertialFrameKinematicsAt
          interpretation theory world context.selectedInertialFrameModel) :
    forall claim,
      (context.toSharedInertialFrameContext.toTheoryModelContext interpretation
        |>.theoryEntails
          (InertialFrameKinematicsContext.inertialFrameTheoryAt
            theory context.selectedInertialFrameModel) claim ()) /\
        (context.toSharedInertialFrameContext.toTheoryModelContext interpretation
          |>.trueIn
            (InertialFrameKinematicsContext.inertialFrameWorldAt
              world context.selectedInertialFrameModel) claim ()) :=
  context.toSharedInertialFrameContext
    |>.grounded_inertial_kinematics_transfers_all_claims grounded

end SpacetimeContext

namespace Countermodels

structure FiniteCHyperboloidReadout where
  finiteCValue : Real
  firstXValue : Real
  firstYValue : Real
  firstZValue : Real
  firstTValue : Real
  transformedXValue : Real
  transformedTValue : Real

def FiniteCHyperboloidReadout.PreservesSelectedQuadraticValue
    (readout : FiniteCHyperboloidReadout) : Prop :=
  SpacetimeContext.minkowskiQuadraticFormValueAt readout.finiteCValue
      readout.transformedXValue readout.firstYValue readout.firstZValue
        readout.transformedTValue =
    SpacetimeContext.minkowskiQuadraticFormValueAt readout.finiteCValue
      readout.firstXValue
      readout.firstYValue readout.firstZValue readout.firstTValue

def namedFiniteCGroupWithoutPrintedFormula : FiniteCHyperboloidReadout where
  finiteCValue := 1
  firstXValue := 0
  firstYValue := 0
  firstZValue := 0
  firstTValue := 2
  transformedXValue := 0
  transformedTValue := 2

theorem named_finite_c_group_preservation_does_not_supply_the_printed_formula :
    0 < namedFiniteCGroupWithoutPrintedFormula.finiteCValue /\
      namedFiniteCGroupWithoutPrintedFormula.PreservesSelectedQuadraticValue /\
        ¬SpacetimeContext.FiniteCUpperHyperboloidFormulaAt
            namedFiniteCGroupWithoutPrintedFormula.finiteCValue
              namedFiniteCGroupWithoutPrintedFormula.firstXValue
                namedFiniteCGroupWithoutPrintedFormula.firstYValue
                  namedFiniteCGroupWithoutPrintedFormula.firstZValue
                    namedFiniteCGroupWithoutPrintedFormula.firstTValue := by
  norm_num [namedFiniteCGroupWithoutPrintedFormula,
    FiniteCHyperboloidReadout.PreservesSelectedQuadraticValue,
    SpacetimeContext.FiniteCUpperHyperboloidFormulaAt,
    SpacetimeContext.minkowskiQuadraticFormValueAt]

structure MichelsonWorldPostulateReadout where
  firstOrientationShiftValue : Real
  secondOrientationShiftValue : Real
  detectionToleranceValue : Real
  materialSpeedValue : Real
  lightSpeedValue : Real

def MichelsonWorldPostulateReadout.HasMichelsonNullResult
    (readout : MichelsonWorldPostulateReadout) : Prop :=
  0 ≤ readout.detectionToleranceValue /\
    |readout.firstOrientationShiftValue -
      readout.secondOrientationShiftValue| ≤ readout.detectionToleranceValue

def MichelsonWorldPostulateReadout.HasWorldPostulateSpeedBound
    (readout : MichelsonWorldPostulateReadout) : Prop :=
  0 < readout.lightSpeedValue /\
    |readout.materialSpeedValue| < readout.lightSpeedValue

def nullResultWithoutWorldPostulate : MichelsonWorldPostulateReadout where
  firstOrientationShiftValue := 0
  secondOrientationShiftValue := 0
  detectionToleranceValue := 0
  materialSpeedValue := 2
  lightSpeedValue := 1

theorem michelson_null_result_does_not_deduce_the_world_postulate :
    nullResultWithoutWorldPostulate.HasMichelsonNullResult /\
      ¬nullResultWithoutWorldPostulate.HasWorldPostulateSpeedBound := by
  norm_num [nullResultWithoutWorldPostulate,
    MichelsonWorldPostulateReadout.HasMichelsonNullResult,
    MichelsonWorldPostulateReadout.HasWorldPostulateSpeedBound]

structure CovariantFrameReadout where
  firstLawResidualValue : Real
  secondLawResidualValue : Real
  firstSituationValue : Nat
  secondSituationValue : Nat

def CovariantFrameReadout.HasCovariantLawForm
    (readout : CovariantFrameReadout) : Prop :=
  readout.firstLawResidualValue = 0 /\
    readout.secondLawResidualValue = 0

def CovariantFrameReadout.RepresentsSamePhysicalSituation
    (readout : CovariantFrameReadout) : Prop :=
  readout.firstSituationValue = readout.secondSituationValue

def covarianceWithoutPhysicalIdentification : CovariantFrameReadout where
  firstLawResidualValue := 0
  secondLawResidualValue := 0
  firstSituationValue := 0
  secondSituationValue := 1

theorem covariance_alone_does_not_identify_frames_physically :
    covarianceWithoutPhysicalIdentification.HasCovariantLawForm /\
      ¬covarianceWithoutPhysicalIdentification.RepresentsSamePhysicalSituation := by
  norm_num [covarianceWithoutPhysicalIdentification,
    CovariantFrameReadout.HasCovariantLawForm,
    CovariantFrameReadout.RepresentsSamePhysicalSituation]

structure WorldlineDynamicsReadout where
  materialSpeedValue : Real
  lightSpeedValue : Real
  mechanicalMassValue : Real
  accelerationValue : Real
  motiveForceValue : Real

def WorldlineDynamicsReadout.HasTimelikeMaterialWorldline
    (readout : WorldlineDynamicsReadout) : Prop :=
  0 < readout.lightSpeedValue /\
    |readout.materialSpeedValue| < readout.lightSpeedValue

def WorldlineDynamicsReadout.HasPointMassForceLaw
    (readout : WorldlineDynamicsReadout) : Prop :=
  0 < readout.mechanicalMassValue /\
    readout.mechanicalMassValue * readout.accelerationValue =
      readout.motiveForceValue

def geometryWithoutDynamics : WorldlineDynamicsReadout where
  materialSpeedValue := 0
  lightSpeedValue := 1
  mechanicalMassValue := 1
  accelerationValue := 0
  motiveForceValue := 1

theorem the_world_postulate_does_not_supply_a_force_law :
    geometryWithoutDynamics.HasTimelikeMaterialWorldline /\
      ¬geometryWithoutDynamics.HasPointMassForceLaw := by
  norm_num [geometryWithoutDynamics,
    WorldlineDynamicsReadout.HasTimelikeMaterialWorldline,
    WorldlineDynamicsReadout.HasPointMassForceLaw]

structure ElectromagneticSplitReadout where
  lightSpeedValue : Real
  firstElectricTransverseValue : Real
  firstMagneticTransverseValue : Real
  secondElectricTransverseValue : Real
  secondMagneticTransverseValue : Real

def ElectromagneticSplitReadout.HasFrameRelativeElectricMagneticSplit
    (readout : ElectromagneticSplitReadout) : Prop :=
  0 < readout.lightSpeedValue /\
    readout.lightSpeedValue ^ 2 *
          readout.firstMagneticTransverseValue ^ 2 -
        readout.firstElectricTransverseValue ^ 2 =
      readout.lightSpeedValue ^ 2 *
          readout.secondMagneticTransverseValue ^ 2 -
        readout.secondElectricTransverseValue ^ 2 /\
      (readout.firstElectricTransverseValue ≠
          readout.secondElectricTransverseValue \/
        readout.firstMagneticTransverseValue ≠
          readout.secondMagneticTransverseValue)

def ElectromagneticSplitReadout.HasAbsentElectromagneticField
    (readout : ElectromagneticSplitReadout) : Prop :=
  readout.firstElectricTransverseValue = 0 /\
    readout.firstMagneticTransverseValue = 0 /\
      readout.secondElectricTransverseValue = 0 /\
        readout.secondMagneticTransverseValue = 0

def relativeSplitWithNonzeroField : ElectromagneticSplitReadout where
  lightSpeedValue := 1
  firstElectricTransverseValue := 0
  firstMagneticTransverseValue := 4
  secondElectricTransverseValue := 3
  secondMagneticTransverseValue := 5

theorem a_frame_relative_electric_magnetic_split_does_not_remove_the_field :
    relativeSplitWithNonzeroField.HasFrameRelativeElectricMagneticSplit /\
      ¬relativeSplitWithNonzeroField.HasAbsentElectromagneticField := by
  norm_num [relativeSplitWithNonzeroField,
    ElectromagneticSplitReadout.HasFrameRelativeElectricMagneticSplit,
    ElectromagneticSplitReadout.HasAbsentElectromagneticField]
  exact (by norm_num : (16 : Real) = 16)

structure GravityProposalReadout where
  declaredToleranceValue : Real
  correctionResidualValue : Real
  keplerResidualValue : Real
  testedObservationResidualValue : Real
  untestedObservationResidualValue : Real

def GravityProposalReadout.HasApproximateKeplerAgreement
    (readout : GravityProposalReadout) : Prop :=
  0 ≤ readout.declaredToleranceValue /\
    |readout.correctionResidualValue| ≤ readout.declaredToleranceValue /\
      |readout.keplerResidualValue| ≤ readout.declaredToleranceValue /\
        |readout.testedObservationResidualValue| ≤
          readout.declaredToleranceValue

def GravityProposalReadout.HasUniversalGravityAgreement
    (readout : GravityProposalReadout) : Prop :=
  readout.HasApproximateKeplerAgreement /\
    |readout.untestedObservationResidualValue| ≤
      readout.declaredToleranceValue

def qualifiedGravityProposalOnly : GravityProposalReadout where
  declaredToleranceValue := 1
  correctionResidualValue := 0
  keplerResidualValue := 0
  testedObservationResidualValue := 0
  untestedObservationResidualValue := 2

theorem approximate_kepler_agreement_does_not_establish_universal_gravity :
    qualifiedGravityProposalOnly.HasApproximateKeplerAgreement /\
      ¬qualifiedGravityProposalOnly.HasUniversalGravityAgreement := by
  norm_num [qualifiedGravityProposalOnly,
    GravityProposalReadout.HasApproximateKeplerAgreement,
    GravityProposalReadout.HasUniversalGravityAgreement]

open OriginalFiniteBoostReadout
open OriginalConeProperTimeReadout
open OriginalFourForceRetardedChargeReadout

noncomputable def positiveLightSpeedWithSuperluminalBoost :
    OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with dimensionlessBoostValue := 2 }

theorem a_positive_light_speed_does_not_make_a_selected_boost_subluminal :
    0 < positiveLightSpeedWithSuperluminalBoost.lightSpeedValue ∧
      ¬(positiveLightSpeedWithSuperluminalBoost.dimensionlessBoostValue < 1) := by
  norm_num [positiveLightSpeedWithSuperluminalBoost,
    physicalThreeFifthsHyperbolicBoost]

noncomputable def subluminalBoostWithWrongNormalization :
    OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with boostFactorValue := 1 }

theorem a_subluminal_boost_does_not_fix_its_hyperbolic_normalization :
    subluminalBoostWithWrongNormalization.dimensionlessBoostValue < 1 ∧
      ¬(subluminalBoostWithWrongNormalization.boostFactorValue ^ 2 *
        (1 - subluminalBoostWithWrongNormalization.dimensionlessBoostValue ^ 2) =
          1) := by
  norm_num [subluminalBoostWithWrongNormalization,
    physicalThreeFifthsHyperbolicBoost]

noncomputable def normalizedBoostWithWrongSpatialImage :
    OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with transformedXValue := 1 }

theorem hyperbolic_normalization_does_not_supply_the_transformed_spatial_coordinate :
    normalizedBoostWithWrongSpatialImage.boostFactorValue ^ 2 *
        (1 - normalizedBoostWithWrongSpatialImage.dimensionlessBoostValue ^ 2) =
          1 ∧
      ¬(normalizedBoostWithWrongSpatialImage.transformedXValue =
        normalizedBoostWithWrongSpatialImage.boostFactorValue *
          (normalizedBoostWithWrongSpatialImage.originalXValue -
            normalizedBoostWithWrongSpatialImage.dimensionlessBoostValue *
              normalizedBoostWithWrongSpatialImage.lightSpeedValue *
                normalizedBoostWithWrongSpatialImage.originalTimeValue)) := by
  norm_num [normalizedBoostWithWrongSpatialImage,
    physicalThreeFifthsHyperbolicBoost]
  rfl

noncomputable def correctSpatialImageWithWrongTimeImage :
    OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with transformedTimeValue := 2 }

theorem the_transformed_spatial_coordinate_does_not_fix_transformed_time :
    correctSpatialImageWithWrongTimeImage.transformedXValue =
        correctSpatialImageWithWrongTimeImage.boostFactorValue *
          (correctSpatialImageWithWrongTimeImage.originalXValue -
            correctSpatialImageWithWrongTimeImage.dimensionlessBoostValue *
              correctSpatialImageWithWrongTimeImage.lightSpeedValue *
                correctSpatialImageWithWrongTimeImage.originalTimeValue) ∧
      ¬(correctSpatialImageWithWrongTimeImage.transformedTimeValue =
        correctSpatialImageWithWrongTimeImage.boostFactorValue *
          (correctSpatialImageWithWrongTimeImage.originalTimeValue -
            correctSpatialImageWithWrongTimeImage.dimensionlessBoostValue *
              correctSpatialImageWithWrongTimeImage.originalXValue /
                correctSpatialImageWithWrongTimeImage.lightSpeedValue)) := by
  norm_num [correctSpatialImageWithWrongTimeImage,
    physicalThreeFifthsHyperbolicBoost]
  change (2 : Real) ≠ 1
  norm_num

noncomputable def preservedHyperboloidOnLowerSheet : OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with transformedTimeValue := -1 }

theorem preserving_the_quadratic_value_does_not_select_the_upper_hyperboloid_sheet :
    preservedHyperboloidOnLowerSheet.lightSpeedValue ^ 2 *
        preservedHyperboloidOnLowerSheet.transformedTimeValue ^ 2 -
      preservedHyperboloidOnLowerSheet.transformedXValue ^ 2 = 1 ∧
      ¬(0 < preservedHyperboloidOnLowerSheet.transformedTimeValue) := by
  norm_num [preservedHyperboloidOnLowerSheet,
    physicalThreeFifthsHyperbolicBoost]

noncomputable def preservedHyperboloidWithWrongLightImage :
    OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with transformedLightXValue := 1 }

theorem preserving_one_timelike_hyperboloid_point_does_not_preserve_a_selected_light_ray :
    preservedHyperboloidWithWrongLightImage.lightSpeedValue ^ 2 *
        preservedHyperboloidWithWrongLightImage.transformedTimeValue ^ 2 -
      preservedHyperboloidWithWrongLightImage.transformedXValue ^ 2 = 1 ∧
      ¬(preservedHyperboloidWithWrongLightImage.lightSpeedValue ^ 2 *
          preservedHyperboloidWithWrongLightImage.transformedLightTimeValue ^ 2 -
        preservedHyperboloidWithWrongLightImage.transformedLightXValue ^ 2 = 0) := by
  norm_num [preservedHyperboloidWithWrongLightImage,
    physicalThreeFifthsHyperbolicBoost]

noncomputable def invariantLightRayWithoutRodContraction :
    OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with firstContractedLengthValue := 5 }

theorem invariant_light_propagation_does_not_supply_the_selected_rod_contraction :
    invariantLightRayWithoutRodContraction.lightSpeedValue ^ 2 *
        invariantLightRayWithoutRodContraction.transformedLightTimeValue ^ 2 -
      invariantLightRayWithoutRodContraction.transformedLightXValue ^ 2 = 0 ∧
      ¬(invariantLightRayWithoutRodContraction.firstContractedLengthValue *
        invariantLightRayWithoutRodContraction.boostFactorValue =
          invariantLightRayWithoutRodContraction.firstRestLengthValue) := by
  norm_num [invariantLightRayWithoutRodContraction,
    physicalThreeFifthsHyperbolicBoost]

noncomputable def firstContractedRodWithoutReciprocalSecondRod :
    OriginalFiniteBoostReadout :=
  { physicalThreeFifthsHyperbolicBoost with secondContractedLengthValue := 5 }

theorem one_contracted_rod_does_not_supply_the_reciprocal_contraction :
    firstContractedRodWithoutReciprocalSecondRod.firstContractedLengthValue *
        firstContractedRodWithoutReciprocalSecondRod.boostFactorValue =
          firstContractedRodWithoutReciprocalSecondRod.firstRestLengthValue ∧
      ¬(firstContractedRodWithoutReciprocalSecondRod.secondContractedLengthValue *
        firstContractedRodWithoutReciprocalSecondRod.boostFactorValue =
          firstContractedRodWithoutReciprocalSecondRod.secondRestLengthValue) := by
  norm_num [firstContractedRodWithoutReciprocalSecondRod,
    physicalThreeFifthsHyperbolicBoost]
  rfl

noncomputable def timelikeSeparationWithWrongProperTime :
    OriginalConeProperTimeReadout :=
  { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with
    properTimeValue := 5 }

theorem a_timelike_interval_does_not_fix_an_unrelated_proper_time_value :
    0 < timelikeSeparationWithWrongProperTime.lightSpeedValue ^ 2 *
        timelikeSeparationWithWrongProperTime.timelikeTimeSeparationValue ^ 2 -
      timelikeSeparationWithWrongProperTime.timelikeSpaceSeparationValue ^ 2 ∧
      ¬(timelikeSeparationWithWrongProperTime.properTimeValue ^ 2 =
        timelikeSeparationWithWrongProperTime.timelikeTimeSeparationValue ^ 2 -
          timelikeSeparationWithWrongProperTime.timelikeSpaceSeparationValue ^ 2 /
            timelikeSeparationWithWrongProperTime.lightSpeedValue ^ 2) := by
  norm_num [timelikeSeparationWithWrongProperTime,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]
  constructor
  · change (0 : Real) < 16
    norm_num
  · change (25 : Real) ≠ 16
    norm_num

noncomputable def properTimeWithWrongFourVelocity : OriginalConeProperTimeReadout :=
  { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with
    fourVelocityTimeValue := 1 }

theorem the_proper_time_value_does_not_fix_the_four_velocity_components :
    properTimeWithWrongFourVelocity.properTimeValue ^ 2 =
        properTimeWithWrongFourVelocity.timelikeTimeSeparationValue ^ 2 -
          properTimeWithWrongFourVelocity.timelikeSpaceSeparationValue ^ 2 /
            properTimeWithWrongFourVelocity.lightSpeedValue ^ 2 ∧
      ¬(properTimeWithWrongFourVelocity.fourVelocityTimeValue =
        properTimeWithWrongFourVelocity.timelikeTimeSeparationValue /
          properTimeWithWrongFourVelocity.properTimeValue) := by
  norm_num [properTimeWithWrongFourVelocity,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]
  rfl

noncomputable def normalizedVelocityWithNonorthogonalAcceleration :
    OriginalConeProperTimeReadout :=
  { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with
    fourAccelerationTimeValue := 1 }

theorem normalized_four_velocity_does_not_make_an_independent_acceleration_orthogonal :
    normalizedVelocityWithNonorthogonalAcceleration.lightSpeedValue ^ 2 *
        normalizedVelocityWithNonorthogonalAcceleration.fourVelocityTimeValue ^ 2 -
      normalizedVelocityWithNonorthogonalAcceleration.fourVelocitySpaceValue ^ 2 =
        normalizedVelocityWithNonorthogonalAcceleration.lightSpeedValue ^ 2 ∧
      ¬(normalizedVelocityWithNonorthogonalAcceleration.lightSpeedValue ^ 2 *
          normalizedVelocityWithNonorthogonalAcceleration.fourVelocityTimeValue *
            normalizedVelocityWithNonorthogonalAcceleration.fourAccelerationTimeValue -
        normalizedVelocityWithNonorthogonalAcceleration.fourVelocitySpaceValue *
          normalizedVelocityWithNonorthogonalAcceleration.fourAccelerationSpaceValue = 0) := by
  norm_num [normalizedVelocityWithNonorthogonalAcceleration,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]
  rfl

theorem a_future_null_interval_is_not_a_timelike_interval :
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.lightSpeedValue ^ 2 *
        physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightTimeValue ^ 2 -
      physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightSpaceValue ^ 2 = 0 ∧
      ¬(0 < physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.lightSpeedValue ^ 2 *
        physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightTimeValue ^ 2 -
          physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder.futureLightSpaceValue ^ 2) := by
  norm_num [physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]

noncomputable def spacelikeIntervalWithoutReversedFrameOrder :
    OriginalConeProperTimeReadout :=
  { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with
    spacelikeTimeSecondFrameValue := 1 }

theorem a_spacelike_interval_does_not_by_itself_supply_a_reversing_frame :
    spacelikeIntervalWithoutReversedFrameOrder.lightSpeedValue ^ 2 *
        spacelikeIntervalWithoutReversedFrameOrder.spacelikeTimeFirstFrameValue ^ 2 -
      spacelikeIntervalWithoutReversedFrameOrder.spacelikeSpaceValue ^ 2 < 0 ∧
      ¬(spacelikeIntervalWithoutReversedFrameOrder.spacelikeTimeSecondFrameValue < 0) := by
  norm_num [spacelikeIntervalWithoutReversedFrameOrder,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]

noncomputable def futureEventWithPastSecondFrameLabel :
    OriginalConeProperTimeReadout :=
  { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with
    futureTimeSecondFrameValue := -1 }

theorem future_order_in_one_frame_does_not_validate_an_unconstrained_second_frame :
    0 < futureEventWithPastSecondFrameLabel.futureTimeFirstFrameValue ∧
      ¬(0 < futureEventWithPastSecondFrameLabel.futureTimeSecondFrameValue) := by
  norm_num [futureEventWithPastSecondFrameLabel,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]

theorem positive_time_labels_do_not_identify_the_same_boosted_event :
    let readout := { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with
      futureTimeSecondFrameValue := 7 }
    0 < readout.futureTimeFirstFrameValue ∧
      0 < readout.futureTimeSecondFrameValue ∧
      readout.spacelikeTimeSecondFrameValue =
        readout.boostFactorValue *
          (readout.spacelikeTimeFirstFrameValue -
            readout.boostValue * readout.spacelikeSpaceValue / readout.lightSpeedValue) ∧
      ¬readout.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder := by
  norm_num [HasOriginalInvariantTimelikeAndReversedSpacelikeOrder,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]
  intro _ equality
  change (7 : Real) = 4 at equality
  norm_num at equality

theorem a_selected_spacelike_reversal_does_not_make_a_boost_admissible :
    let readout := { physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder with
      boostValue := 2, boostFactorValue := 1 / 12 }
    0 < readout.futureTimeFirstFrameValue ∧
      0 < readout.futureTimeSecondFrameValue ∧
      readout.spacelikeTimeSecondFrameValue =
        readout.boostFactorValue *
          (readout.spacelikeTimeFirstFrameValue -
            readout.boostValue * readout.spacelikeSpaceValue / readout.lightSpeedValue) ∧
      readout.spacelikeTimeSecondFrameValue < 0 ∧
      ¬readout.HasOriginalInvariantTimelikeAndReversedSpacelikeOrder := by
  norm_num [HasOriginalInvariantTimelikeAndReversedSpacelikeOrder,
    physicalThreeFourFiveProperTimeAndReversedSpacelikeOrder]

noncomputable def positiveMassWithWrongTemporalMomentum :
    OriginalFourForceRetardedChargeReadout :=
  { physicalFourForceAndThreeFourFiveRetardedCharge with
    fourMomentumTimeValue := 2 }

theorem positive_mechanical_mass_does_not_fix_temporal_four_momentum :
    0 < positiveMassWithWrongTemporalMomentum.mechanicalMassValue ∧
      ¬(positiveMassWithWrongTemporalMomentum.fourMomentumTimeValue =
        positiveMassWithWrongTemporalMomentum.mechanicalMassValue *
          positiveMassWithWrongTemporalMomentum.fourVelocityTimeValue) := by
  norm_num [positiveMassWithWrongTemporalMomentum,
    physicalFourForceAndThreeFourFiveRetardedCharge]

noncomputable def temporalMomentumWithWrongSpatialMomentum :
    OriginalFourForceRetardedChargeReadout :=
  { physicalFourForceAndThreeFourFiveRetardedCharge with
    fourMomentumSpaceValue := 2 }

theorem temporal_four_momentum_does_not_fix_spatial_four_momentum :
    temporalMomentumWithWrongSpatialMomentum.fourMomentumTimeValue =
        temporalMomentumWithWrongSpatialMomentum.mechanicalMassValue *
          temporalMomentumWithWrongSpatialMomentum.fourVelocityTimeValue ∧
      ¬(temporalMomentumWithWrongSpatialMomentum.fourMomentumSpaceValue =
        temporalMomentumWithWrongSpatialMomentum.mechanicalMassValue *
          temporalMomentumWithWrongSpatialMomentum.fourVelocitySpaceValue) := by
  norm_num [temporalMomentumWithWrongSpatialMomentum,
    physicalFourForceAndThreeFourFiveRetardedCharge]

noncomputable def fourMomentumWithWrongTemporalForce :
    OriginalFourForceRetardedChargeReadout :=
  { physicalFourForceAndThreeFourFiveRetardedCharge with
    fourForceTimeValue := 1 }

theorem four_momentum_does_not_supply_the_temporal_four_force :
    fourMomentumWithWrongTemporalForce.fourMomentumTimeValue =
        fourMomentumWithWrongTemporalForce.mechanicalMassValue *
          fourMomentumWithWrongTemporalForce.fourVelocityTimeValue ∧
      ¬(fourMomentumWithWrongTemporalForce.fourForceTimeValue =
        fourMomentumWithWrongTemporalForce.mechanicalMassValue *
          fourMomentumWithWrongTemporalForce.fourAccelerationTimeValue) := by
  norm_num [fourMomentumWithWrongTemporalForce,
    physicalFourForceAndThreeFourFiveRetardedCharge]

noncomputable def temporalFourForceWithNonorthogonalSpatialForce :
    OriginalFourForceRetardedChargeReadout :=
  { physicalFourForceAndThreeFourFiveRetardedCharge with
    fourForceSpaceValue := 1 }

theorem the_temporal_four_force_does_not_make_an_independent_force_orthogonal :
    temporalFourForceWithNonorthogonalSpatialForce.fourForceTimeValue =
        temporalFourForceWithNonorthogonalSpatialForce.mechanicalMassValue *
          temporalFourForceWithNonorthogonalSpatialForce.fourAccelerationTimeValue ∧
      ¬(temporalFourForceWithNonorthogonalSpatialForce.lightSpeedValue ^ 2 *
          temporalFourForceWithNonorthogonalSpatialForce.fourVelocityTimeValue *
            temporalFourForceWithNonorthogonalSpatialForce.fourForceTimeValue -
        temporalFourForceWithNonorthogonalSpatialForce.fourVelocitySpaceValue *
          temporalFourForceWithNonorthogonalSpatialForce.fourForceSpaceValue = 0) := by
  norm_num [temporalFourForceWithNonorthogonalSpatialForce,
    physicalFourForceAndThreeFourFiveRetardedCharge]

noncomputable def nullRetardationWithTwoIntersections :
    OriginalFourForceRetardedChargeReadout :=
  { physicalFourForceAndThreeFourFiveRetardedCharge with
    retardedIntersectionCountValue := 2 }

theorem a_null_retarded_separation_does_not_prove_unique_source_intersection :
    nullRetardationWithTwoIntersections.lightSpeedValue ^ 2 *
        nullRetardationWithTwoIntersections.retardedTimeSeparationValue ^ 2 -
      nullRetardationWithTwoIntersections.retardedXSeparationValue ^ 2 -
        nullRetardationWithTwoIntersections.retardedYSeparationValue ^ 2 = 0 ∧
      ¬(nullRetardationWithTwoIntersections.retardedIntersectionCountValue = 1) := by
  norm_num [nullRetardationWithTwoIntersections,
    physicalFourForceAndThreeFourFiveRetardedCharge]
  change (16 : Real) - 16 = 0
  norm_num

noncomputable def uniqueRetardedIntersectionWithWrongPotential :
    OriginalFourForceRetardedChargeReadout :=
  { physicalFourForceAndThreeFourFiveRetardedCharge with
    scalarPotentialValue := 1 }

theorem a_unique_retarded_intersection_does_not_fix_the_charge_over_distance_potential :
    uniqueRetardedIntersectionWithWrongPotential.retardedIntersectionCountValue = 1 ∧
      ¬(uniqueRetardedIntersectionWithWrongPotential.scalarPotentialValue =
        uniqueRetardedIntersectionWithWrongPotential.sourceChargeValue /
          uniqueRetardedIntersectionWithWrongPotential.selectedDistanceValue) := by
  norm_num [uniqueRetardedIntersectionWithWrongPotential,
    physicalFourForceAndThreeFourFiveRetardedCharge]

noncomputable def scalarPotentialWithWrongChargeProduct :
    OriginalFourForceRetardedChargeReadout :=
  { physicalFourForceAndThreeFourFiveRetardedCharge with
    chargeProductValue := 5 }

theorem the_source_charge_potential_does_not_fix_the_two_charge_product :
    scalarPotentialWithWrongChargeProduct.scalarPotentialValue =
        scalarPotentialWithWrongChargeProduct.sourceChargeValue /
          scalarPotentialWithWrongChargeProduct.selectedDistanceValue ∧
      ¬(scalarPotentialWithWrongChargeProduct.chargeProductValue =
        scalarPotentialWithWrongChargeProduct.sourceChargeValue *
          scalarPotentialWithWrongChargeProduct.testChargeValue) := by
  norm_num [scalarPotentialWithWrongChargeProduct,
    physicalFourForceAndThreeFourFiveRetardedCharge]

theorem the_electric_charge_product_is_not_the_proposed_mass_product :
    physicalFourForceAndThreeFourFiveRetardedCharge.chargeProductValue =
        physicalFourForceAndThreeFourFiveRetardedCharge.sourceChargeValue *
          physicalFourForceAndThreeFourFiveRetardedCharge.testChargeValue ∧
      ¬(physicalFourForceAndThreeFourFiveRetardedCharge.chargeProductValue =
        physicalFourForceAndThreeFourFiveRetardedCharge.massProductValue) := by
  norm_num [physicalFourForceAndThreeFourFiveRetardedCharge]

theorem one_successful_gravity_approximation_does_not_control_an_untested_case :
    physicalFourForceAndThreeFourFiveRetardedCharge.testedGravityResidualValue = 0 ∧
      ¬(physicalFourForceAndThreeFourFiveRetardedCharge.untestedGravityResidualValue = 0) := by
  norm_num [physicalFourForceAndThreeFourFiveRetardedCharge]

end Countermodels

end PhysicsLogic.Papers.Minkowski1908
