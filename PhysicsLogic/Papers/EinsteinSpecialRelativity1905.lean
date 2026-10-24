import PhysicsLogic.Philosophy.Covariance
import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.Observer
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Framework.InertialFrameKinematics
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Einstein's 1905 Special-Relativity Paper

This module parses the logical structure of *Zur Elektrodynamik bewegter
Koerper*. Mathematical derivations are explicit hypotheses. The checked Lean
theorems preserve the order from operational synchronization and the two
postulates through inertial transformations, kinematic consequences,
electromagnetic covariance, optics, radiation, charge transport, and electron
dynamics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinSpecialRelativity1905

open PhysicsLogic.Philosophy.Covariance
open PhysicsLogic.Philosophy.Observability
open PhysicsLogic.Framework

universe u

structure EinsteinTypes where
  Frame : Type u
  Event : Type u
  Coordinate : Type u
  Place : Type u
  Clock : Type u
  LightSignal : Type u
  Transformation : Type u
  Law : Type u
  Situation : Type u
  Body : Type u
  Length : Type u
  Velocity : Type u
  FieldConfiguration : Type u
  Wave : Type u
  Frequency : Type u
  Energy : Type u
  Pressure : Type u
  Charge : Type u
  ChargeDistribution : Type u
  Particle : Type u
  Mass : Type u
  Force : Type u
  Regime : Type u

/-- Typed token for Einstein's operational inertial-kinematics derivation. -/
inductive EinsteinInertialKinematicsDerivation where
  | operationalSynchronizationAndLinearTransformation
deriving DecidableEq, Repr

/-- Paper-local objects and proposition-valued physical semantics. -/
structure SpecialRelativityContext (T : EinsteinTypes) where
  stationaryFrame : T.Frame
  movingFrame : T.Frame
  selectedLaw : T.Law
  selectedSituation : T.Situation
  emissionEvent : T.Event
  reflectionEvent : T.Event
  returnEvent : T.Event
  comparisonEvent : T.Event
  stationaryCoordinates : T.Coordinate
  movingCoordinates : T.Coordinate
  placeA : T.Place
  placeB : T.Place
  clockA : T.Clock
  clockB : T.Clock
  transportedClock : T.Clock
  selectedLightSignal : T.LightSignal
  lorentzTransformation : T.Transformation
  selectedBody : T.Body
  restLength : T.Length
  movingLength : T.Length
  relativeVelocity : T.Velocity
  secondaryVelocity : T.Velocity
  composedVelocity : T.Velocity
  invariantLightVelocity : T.Velocity
  stationaryField : T.FieldConfiguration
  movingField : T.FieldConfiguration
  selectedWave : T.Wave
  sourceFrequency : T.Frequency
  observedFrequency : T.Frequency
  stationaryLightEnergy : T.Energy
  movingLightEnergy : T.Energy
  selectedRadiationPressure : T.Pressure
  selectedCharge : T.Charge
  selectedChargeDistribution : T.ChargeDistribution
  selectedElectron : T.Particle
  electronRestMass : T.Mass
  electronKineticEnergy : T.Energy
  electronForce : T.Force
  selectedRegime : T.Regime

  coordinateTimeValueAt : T.Coordinate -> Real
  coordinateXValueAt : T.Coordinate -> Real
  coordinateYValueAt : T.Coordinate -> Real
  coordinateZValueAt : T.Coordinate -> Real
  velocityValueAt : T.Velocity -> Real
  sectionThreeScaleFactorValueAt : Real -> Real

  inertialFrameAt : T.Frame -> T.Regime -> Prop
  uniformlyRelatedAt : T.Frame -> T.Frame -> T.Velocity -> T.Regime -> Prop
  lawSatisfiedAt : T.Law -> T.Frame -> T.Regime -> Prop
  frameRepresentsSituationAt : T.Frame -> T.Situation -> T.Regime -> Prop
  admissibleFrameTransformationAt : T.Transformation -> T.Regime -> Prop
  transformationRelatesFramesAt :
    T.Transformation -> T.Frame -> T.Frame -> T.Regime -> Prop
  eventCoordinatesAt : T.Event -> T.Coordinate -> T.Frame -> Prop
  transformationMapsCoordinatesAt :
    T.Transformation -> T.Coordinate -> T.Coordinate -> T.Event -> Prop
  finiteInvariantLightStructureAt :
    T.LightSignal -> T.Velocity -> T.Regime -> Prop
  transformationPreservesLightStructureAt :
    T.Transformation -> T.LightSignal -> T.Velocity -> T.Regime -> Prop
  reciprocalInertialStatusAt : T.Frame -> T.Frame -> T.Regime -> Prop
  noPreferredInertialFrameAt : T.Frame -> T.Frame -> T.Regime -> Prop

  clockAt : T.Clock -> T.Place -> T.Frame -> Prop
  clocksOperationallyIdentical : T.Clock -> T.Clock -> Prop
  lightSignalConnectsAt :
    T.LightSignal -> T.Event -> T.Event -> T.Place -> T.Place -> Prop
  roundTripTimesSymmetricAt :
    T.Clock -> T.Clock -> T.Event -> T.Event -> T.Event -> Prop
  synchronizedAt : T.Clock -> T.Clock -> T.Frame -> Prop
  distantTimeDefinedAt : T.Place -> T.Place -> T.Frame -> Prop
  simultaneousAt : T.Event -> T.Event -> T.Frame -> Prop
  nonSimultaneousAt : T.Event -> T.Event -> T.Frame -> Prop

  bodyAtRestIn : T.Body -> T.Frame -> Prop
  restLengthAt : T.Body -> T.Length -> T.Frame -> Prop
  measuredLengthAt : T.Body -> T.Length -> T.Frame -> Prop
  longitudinalContractionAt :
    T.Body -> T.Length -> T.Length -> T.Velocity -> T.Regime -> Prop
  transportedClockLagsAt :
    T.Clock -> T.Clock -> T.Velocity -> T.Regime -> Prop
  closedClockPathLagAt : T.Clock -> T.Velocity -> T.Regime -> Prop

  velocityCompositionAt :
    T.Velocity -> T.Velocity -> T.Velocity -> T.Regime -> Prop
  subluminalAt : T.Velocity -> T.Velocity -> Prop
  invariantUnderCompositionAt :
    T.Velocity -> T.Velocity -> T.Regime -> Prop
  parallelTransformationsFormGroupAt : T.Regime -> Prop

  maxwellHertzEquationsAt :
    T.FieldConfiguration -> T.Frame -> T.Regime -> Prop
  electromagneticFieldTransformationAt :
    T.Transformation -> T.FieldConfiguration ->
      T.FieldConfiguration -> T.Regime -> Prop
  electricMagneticComponentsMixAt :
    T.FieldConfiguration -> T.FieldConfiguration -> T.Velocity -> Prop
  magnetConductorAsymmetryRemovedAt : T.Regime -> Prop
  electromotiveForceIsFrameDependentAuxiliaryAt : T.Regime -> Prop

  planeWaveAt : T.Wave -> T.FieldConfiguration -> T.Frame -> Prop
  dopplerFrequencyAt :
    T.Wave -> T.Velocity -> T.Frequency -> T.Frame -> Prop
  aberrationCalculatedAt : T.Wave -> T.Velocity -> T.Frame -> Prop
  amplitudeTransformationCalculatedAt :
    T.Wave -> T.Velocity -> T.Frame -> Prop

  lightComplexEnergyAt : T.Wave -> T.Energy -> T.Frame -> Prop
  lightEnergyTransformationAt :
    T.Wave -> T.Energy -> T.Energy -> T.Velocity -> Prop
  radiationPressureAt :
    T.Wave -> T.Pressure -> T.Velocity -> T.Regime -> Prop

  chargeDistributionAt :
    T.ChargeDistribution -> T.Frame -> T.Regime -> Prop
  convectionCurrentTransformationAt :
    T.ChargeDistribution -> T.Transformation -> T.Regime -> Prop
  totalChargeAt : T.ChargeDistribution -> T.Charge -> T.Frame -> Prop
  chargeInvariantBetweenFramesAt :
    T.ChargeDistribution -> T.Charge -> T.Frame -> T.Frame -> Prop

  slowlyAcceleratedElectronAt : T.Particle -> T.Regime -> Prop
  electronAtRestLawAt : T.Particle -> T.Mass -> T.Force -> T.Frame -> Prop
  electronMotionTransformationAt :
    T.Particle -> T.Transformation -> T.Regime -> Prop
  velocityDependentElectronDynamicsAt :
    T.Particle -> T.Mass -> T.Force -> T.Velocity -> T.Regime -> Prop
  electronKineticEnergyAt :
    T.Particle -> T.Energy -> T.Velocity -> T.Regime -> Prop
  invariantSpeedRequiresUnboundedEnergyAt :
    T.Particle -> T.Velocity -> T.Regime -> Prop
  longitudinalTransverseMassDefinitionDependentAt :
    T.Particle -> T.Velocity -> T.Regime -> Prop
  electronExperimentalRelationsAt : T.Particle -> T.Regime -> Prop

variable {T : EinsteinTypes}

namespace SpecialRelativityContext

def toLawCovarianceContext
    (context : SpecialRelativityContext T) :
    LawCovarianceContext T.Frame T.Transformation T.Law where
  admissibleReexpression := fun transformation =>
    context.admissibleFrameTransformationAt
      transformation context.selectedRegime
  reexpresses := fun transformation first second =>
    context.transformationRelatesFramesAt
      transformation first second context.selectedRegime
  lawSatisfied := fun law frame =>
    context.lawSatisfiedAt law frame context.selectedRegime

def toPhysicalRedescriptionContext
    (context : SpecialRelativityContext T) :
    PhysicalRedescriptionContext
      T.Frame T.Transformation T.Situation where
  admissibleReexpression := fun transformation =>
    context.admissibleFrameTransformationAt
      transformation context.selectedRegime
  reexpresses := fun transformation first second =>
    context.transformationRelatesFramesAt
      transformation first second context.selectedRegime
  represents := fun frame situation =>
    context.frameRepresentsSituationAt
      frame situation context.selectedRegime

/-!
Einstein 1905, Section 3: one event receives a coordinate tuple in the
stationary frame and another tuple in the uniformly moving frame. Coordinates
are mathematical representatives of the event relative to a frame; they are
not identified with the event itself.
-/

def toEventRepresentationContext
    (context : SpecialRelativityContext T) :
    PhysicsLogic.Philosophy.Representation.MathematicalRepresentationContext
      T.Situation T.Event T.Coordinate T.Frame where
  physicallyPossibleAt := fun event situation frame =>
    context.frameRepresentsSituationAt
        frame situation context.selectedRegime ∧
      ∃ coordinate, context.eventCoordinatesAt event coordinate frame
  mathematicallyAdmissibleAt := fun coordinate frame =>
    ∃ event, context.eventCoordinatesAt event coordinate frame
  representsAt := fun coordinate event situation frame =>
    context.frameRepresentsSituationAt
        frame situation context.selectedRegime ∧
      context.eventCoordinatesAt event coordinate frame

def toEventFrameContext
    (context : SpecialRelativityContext T) :
    PhysicsLogic.Philosophy.Observer.FrameContext
      T.Event Unit T.Event T.Coordinate T.Frame where
  physicalValue := fun event _ physicalEvent => event = physicalEvent
  coordinateValue := fun frame event _ coordinate =>
    context.eventCoordinatesAt event coordinate frame
  represents := fun frame physicalEvent coordinate =>
    context.eventCoordinatesAt physicalEvent coordinate frame

theorem event_coordinate_representation_is_sound
    (context : SpecialRelativityContext T)
    (situation : T.Situation) (frame : T.Frame) :
    context.toEventRepresentationContext.RepresentationSoundAt
      situation frame := by
  intro coordinate event _admissible represents
  exact ⟨represents.1, ⟨coordinate, represents.2⟩⟩

def RelativityPostulate (context : SpecialRelativityContext T) : Prop :=
  context.toLawCovarianceContext.LawCovariant context.selectedLaw

def PostulateSetup (context : SpecialRelativityContext T) : Prop :=
  context.inertialFrameAt context.stationaryFrame context.selectedRegime /\
    context.inertialFrameAt context.movingFrame context.selectedRegime /\
      context.uniformlyRelatedAt context.stationaryFrame context.movingFrame
          context.relativeVelocity context.selectedRegime /\
        context.RelativityPostulate /\
          context.finiteInvariantLightStructureAt context.selectedLightSignal
              context.invariantLightVelocity context.selectedRegime /\
            context.frameRepresentsSituationAt context.stationaryFrame
                context.selectedSituation context.selectedRegime /\
              context.frameRepresentsSituationAt context.movingFrame
                  context.selectedSituation context.selectedRegime /\
                context.eventCoordinatesAt context.comparisonEvent
                    context.stationaryCoordinates context.stationaryFrame /\
                  context.eventCoordinatesAt context.comparisonEvent
                    context.movingCoordinates context.movingFrame /\
                    context.stationaryFrame ≠ context.movingFrame

theorem postulate_setup_realizes_same_event_in_two_frames
    (context : SpecialRelativityContext T)
    (setup : context.PostulateSetup) :
    context.toEventFrameContext.FrameInvariantPhysicalValueAt
          context.comparisonEvent () context.comparisonEvent ∧
      context.toEventFrameContext.coordinateValue context.stationaryFrame
          context.comparisonEvent () context.stationaryCoordinates ∧
        context.toEventFrameContext.coordinateValue context.movingFrame
          context.comparisonEvent () context.movingCoordinates := by
  rcases setup with
    ⟨_stationaryInertial, _movingInertial, _uniform, _covariance, _light,
      _stationarySituation, _movingSituation,
      stationaryCoordinates, movingCoordinates, _distinctFrames⟩
  exact
    ⟨⟨rfl, fun _frame _coordinate represented => represented⟩,
      stationaryCoordinates, movingCoordinates⟩

theorem postulate_setup_realizes_one_event_in_two_frame_representations
    (context : SpecialRelativityContext T)
    (setup : context.PostulateSetup) :
    context.toEventRepresentationContext.PhysicallySoundRepresentationAt
          context.stationaryCoordinates context.comparisonEvent
            context.selectedSituation context.stationaryFrame ∧
      context.toEventRepresentationContext.PhysicallySoundRepresentationAt
          context.movingCoordinates context.comparisonEvent
            context.selectedSituation context.movingFrame := by
  rcases setup with
    ⟨_stationaryInertial, _movingInertial, _uniform, _covariance, _light,
      stationarySituation, movingSituation,
      stationaryCoordinates, movingCoordinates, _distinctFrames⟩
  constructor
  · exact
      PhysicsLogic.Philosophy.Representation.admissible_representation_yields_physical_possibility
        context.toEventRepresentationContext
          context.stationaryCoordinates context.comparisonEvent
            context.selectedSituation context.stationaryFrame
          ⟨context.comparisonEvent, stationaryCoordinates⟩
          ⟨stationarySituation, stationaryCoordinates⟩
          (context.event_coordinate_representation_is_sound
            context.selectedSituation context.stationaryFrame)
  · exact
      PhysicsLogic.Philosophy.Representation.admissible_representation_yields_physical_possibility
        context.toEventRepresentationContext
          context.movingCoordinates context.comparisonEvent
            context.selectedSituation context.movingFrame
          ⟨context.comparisonEvent, movingCoordinates⟩
          ⟨movingSituation, movingCoordinates⟩
          (context.event_coordinate_representation_is_sound
            context.selectedSituation context.movingFrame)

def SynchronizationSetup (context : SpecialRelativityContext T) : Prop :=
  context.clockAt context.clockA context.placeA context.stationaryFrame /\
    context.clockAt context.clockB context.placeB context.stationaryFrame /\
      context.clocksOperationallyIdentical context.clockA context.clockB /\
        context.lightSignalConnectsAt context.selectedLightSignal
            context.emissionEvent context.reflectionEvent
              context.placeA context.placeB /\
          context.lightSignalConnectsAt context.selectedLightSignal
              context.reflectionEvent context.returnEvent
                context.placeB context.placeA

/--
The selected operational semantics treats distant frame time as a physical
concept and the light-clock arrangement as its specified procedure. Exact
equalities keep the adapter scoped to Einstein's chosen clocks, places, frame,
and regime.
-/
def operationalTimeMeaningContext
    (context : SpecialRelativityContext T) :
    OperationalMeaningContext
      (T.Place × T.Place) (T.LightSignal × T.Clock × T.Clock)
        T.Frame T.Regime where
  hasPhysicalMeaningAt := fun places frame regime =>
    places = (context.placeA, context.placeB) ∧
      frame = context.stationaryFrame ∧
        regime = context.selectedRegime ∧
          context.distantTimeDefinedAt
            context.placeA context.placeB context.stationaryFrame
  procedureSpecifiedForAt := fun procedure places frame regime =>
    procedure =
        (context.selectedLightSignal, context.clockA, context.clockB) ∧
      places = (context.placeA, context.placeB) ∧
        frame = context.stationaryFrame ∧
          regime = context.selectedRegime ∧
            context.SynchronizationSetup

/--
Einstein's Section 1 necessity claim: common distant time has not been defined
unless the light-clock synchronization arrangement is specified.
-/
def SynchronizationDefinitionNecessity
    (context : SpecialRelativityContext T) : Prop :=
  context.distantTimeDefinedAt
      context.placeA context.placeB context.stationaryFrame →
    context.SynchronizationSetup

def SynchronizationCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.PostulateSetup ->
    context.SynchronizationSetup ->
      context.roundTripTimesSymmetricAt context.clockA context.clockB
          context.emissionEvent context.reflectionEvent context.returnEvent /\
        context.synchronizedAt context.clockA context.clockB
            context.stationaryFrame /\
          context.distantTimeDefinedAt context.placeA context.placeB
            context.stationaryFrame

def EstablishedSynchronizedFrameTime
    (context : SpecialRelativityContext T) : Prop :=
  context.PostulateSetup /\
    context.SynchronizationSetup /\
      context.SynchronizationDefinitionNecessity /\
        context.roundTripTimesSymmetricAt context.clockA context.clockB
            context.emissionEvent context.reflectionEvent context.returnEvent /\
          context.synchronizedAt context.clockA context.clockB
              context.stationaryFrame /\
            context.distantTimeDefinedAt context.placeA context.placeB
              context.stationaryFrame

theorem light_round_trip_defines_synchronized_distant_time
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup)
    (setup : context.SynchronizationSetup)
    (necessity : context.SynchronizationDefinitionNecessity)
    (calculation : context.SynchronizationCalculation) :
    context.EstablishedSynchronizedFrameTime := by
  exact ⟨postulates, setup, necessity, calculation postulates setup⟩

theorem synchronization_definition_realizes_meaning_necessity
    (context : SpecialRelativityContext T)
    (necessity : context.SynchronizationDefinitionNecessity) :
    context.operationalTimeMeaningContext
      |>.MeaningRequiresSpecifiedProcedure := by
  intro places frame regime meaning
  refine
    ⟨(context.selectedLightSignal, context.clockA, context.clockB),
      rfl, meaning.1, meaning.2.1, meaning.2.2.1, ?_⟩
  exact necessity meaning.2.2.2

theorem synchronized_frame_time_realizes_procedure_grounded_meaning
    (context : SpecialRelativityContext T)
    (established : context.EstablishedSynchronizedFrameTime) :
    context.operationalTimeMeaningContext.ProcedureGroundedMeaningAt
      (context.placeA, context.placeB) context.stationaryFrame
        context.selectedRegime := by
  rcases established with
    ⟨_postulates, setup, _necessity, _symmetric, _synchronized, distant⟩
  constructor
  · exact ⟨rfl, rfl, rfl, distant⟩
  · exact
      ⟨(context.selectedLightSignal, context.clockA, context.clockB),
        rfl, rfl, rfl, rfl, setup⟩

def RelativityOfSimultaneityCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedSynchronizedFrameTime ->
    context.simultaneousAt context.emissionEvent context.reflectionEvent
        context.stationaryFrame /\
      context.nonSimultaneousAt context.emissionEvent context.reflectionEvent
        context.movingFrame

def EstablishedRelativityOfSimultaneity
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedSynchronizedFrameTime /\
    context.simultaneousAt context.emissionEvent context.reflectionEvent
        context.stationaryFrame /\
      context.nonSimultaneousAt context.emissionEvent context.reflectionEvent
        context.movingFrame

theorem moving_rod_clock_comparison_establishes_relative_simultaneity
    (context : SpecialRelativityContext T)
    (synchronized : context.EstablishedSynchronizedFrameTime)
    (calculation : context.RelativityOfSimultaneityCalculation) :
    context.EstablishedRelativityOfSimultaneity :=
  ⟨synchronized, calculation synchronized⟩

/-! ## Section 3 coordinate values -/

/--
Einstein's beta on journal p. 900, written in terms of the selected relative
speed v and invariant light speed V.
-/
noncomputable def sectionThreeLorentzFactorValue
    (context : SpecialRelativityContext T) : Real :=
  let v := context.velocityValueAt context.relativeVelocity
  let V := context.velocityValueAt context.invariantLightVelocity
  1 / Real.sqrt (1 - (v / V) ^ 2)

/--
The subluminal positive-light-speed domain on which Section 3's displayed
coordinate formulas are read. The paper's V is finite and invariant; this
value-level domain keeps the denominator and square root in the intended
Lorentz regime.
-/
def SectionThreeCoordinateDomain
    (context : SpecialRelativityContext T) : Prop :=
  let v := context.velocityValueAt context.relativeVelocity
  let V := context.velocityValueAt context.invariantLightVelocity
  0 < V ∧ |v| < V

/--
Journal p. 900 before the transverse-length argument fixes the remaining
factor phi(v). These are the four coordinate equations with the common
undetermined scale kept visible.
-/
def UnfixedSectionThreeCoordinateFormulaAt
    (context : SpecialRelativityContext T)
    (stationary moving : T.Coordinate) : Prop :=
  let v := context.velocityValueAt context.relativeVelocity
  let V := context.velocityValueAt context.invariantLightVelocity
  let beta := context.sectionThreeLorentzFactorValue
  let phi := context.sectionThreeScaleFactorValueAt v
  context.SectionThreeCoordinateDomain ∧
    context.coordinateTimeValueAt moving =
        phi * beta *
          (context.coordinateTimeValueAt stationary -
            v / V ^ 2 * context.coordinateXValueAt stationary) ∧
      context.coordinateXValueAt moving =
          phi * beta *
            (context.coordinateXValueAt stationary -
              v * context.coordinateTimeValueAt stationary) ∧
        context.coordinateYValueAt moving =
            phi * context.coordinateYValueAt stationary ∧
          context.coordinateZValueAt moving =
            phi * context.coordinateZValueAt stationary

/-- Journal p. 901: composing the v and -v transformations. -/
def SectionThreeReciprocalScaleProductAt
    (context : SpecialRelativityContext T) : Prop :=
  let v := context.velocityValueAt context.relativeVelocity
  context.sectionThreeScaleFactorValueAt v *
    context.sectionThreeScaleFactorValueAt (-v) = 1

/-- Journal p. 902: transverse-length symmetry makes the scale even in v. -/
def SectionThreeTransverseScaleEvenAt
    (context : SpecialRelativityContext T) : Prop :=
  let v := context.velocityValueAt context.relativeVelocity
  context.sectionThreeScaleFactorValueAt v =
    context.sectionThreeScaleFactorValueAt (-v)

/--
The positive orientation of the transverse length scale used when the paper
identifies l / phi(v) as a measured rod length.
-/
def SectionThreePositiveScaleAt
    (context : SpecialRelativityContext T) : Prop :=
  let v := context.velocityValueAt context.relativeVelocity
  0 < context.sectionThreeScaleFactorValueAt v

/-- Journal p. 902: the selected scale is fixed to one. -/
def SectionThreeUnitScaleAt
    (context : SpecialRelativityContext T) : Prop :=
  let v := context.velocityValueAt context.relativeVelocity
  context.sectionThreeScaleFactorValueAt v = 1

/--
The complete source-level scale-fixing chain, with the reciprocal product,
transverse symmetry, positive length scale, and normalized endpoint retained
as separate propositions.
-/
def SectionThreeScaleFixingAt
    (context : SpecialRelativityContext T) : Prop :=
  context.SectionThreeReciprocalScaleProductAt ∧
    context.SectionThreeTransverseScaleEvenAt ∧
      context.SectionThreePositiveScaleAt ∧
        context.SectionThreeUnitScaleAt

/--
Journal p. 902, the final Lorentz coordinate transformation after
phi(v) = 1: tau = beta(t - vx/V^2), xi = beta(x - vt), eta = y, and
zeta = z.
-/
def LorentzCoordinateFormulaAt
    (context : SpecialRelativityContext T)
    (stationary moving : T.Coordinate) : Prop :=
  let v := context.velocityValueAt context.relativeVelocity
  let V := context.velocityValueAt context.invariantLightVelocity
  let beta := context.sectionThreeLorentzFactorValue
  context.SectionThreeCoordinateDomain ∧
    context.coordinateTimeValueAt moving =
        beta *
          (context.coordinateTimeValueAt stationary -
            v / V ^ 2 * context.coordinateXValueAt stationary) ∧
      context.coordinateXValueAt moving =
          beta *
            (context.coordinateXValueAt stationary -
              v * context.coordinateTimeValueAt stationary) ∧
        context.coordinateYValueAt moving =
            context.coordinateYValueAt stationary ∧
          context.coordinateZValueAt moving =
            context.coordinateZValueAt stationary

theorem reciprocal_scale_transverse_symmetry_and_positive_scale_fix_phi_to_one
    (context : SpecialRelativityContext T)
    (reciprocal : context.SectionThreeReciprocalScaleProductAt)
    (evenScale : context.SectionThreeTransverseScaleEvenAt)
    (positive : context.SectionThreePositiveScaleAt) :
    context.SectionThreeUnitScaleAt := by
  unfold SectionThreeReciprocalScaleProductAt at reciprocal
  unfold SectionThreeTransverseScaleEvenAt at evenScale
  unfold SectionThreePositiveScaleAt at positive
  unfold SectionThreeUnitScaleAt
  dsimp at reciprocal evenScale positive ⊢
  rw [← evenScale] at reciprocal
  nlinarith

theorem unfixed_section_three_formula_and_unit_scale_yield_final_formula
    (context : SpecialRelativityContext T)
    (unfixed :
      context.UnfixedSectionThreeCoordinateFormulaAt
        context.stationaryCoordinates context.movingCoordinates)
    (unitScale : context.SectionThreeUnitScaleAt) :
    context.LorentzCoordinateFormulaAt
      context.stationaryCoordinates context.movingCoordinates := by
  unfold UnfixedSectionThreeCoordinateFormulaAt at unfixed
  unfold LorentzCoordinateFormulaAt
  unfold SectionThreeUnitScaleAt at unitScale
  dsimp at unfixed unitScale ⊢
  rcases unfixed with
    ⟨domain, timeFormula, xFormula, yFormula, zFormula⟩
  exact
    ⟨domain, by simpa [unitScale] using timeFormula,
      by simpa [unitScale] using xFormula,
      by simpa [unitScale] using yFormula,
      by simpa [unitScale] using zFormula⟩

def KinematicTransformationCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.PostulateSetup ->
    context.admissibleFrameTransformationAt context.lorentzTransformation
        context.selectedRegime /\
      context.transformationRelatesFramesAt context.lorentzTransformation
          context.stationaryFrame context.movingFrame context.selectedRegime /\
        context.transformationMapsCoordinatesAt context.lorentzTransformation
            context.stationaryCoordinates context.movingCoordinates
              context.comparisonEvent /\
          context.UnfixedSectionThreeCoordinateFormulaAt
              context.stationaryCoordinates context.movingCoordinates /\
            context.SectionThreeReciprocalScaleProductAt /\
              context.SectionThreeTransverseScaleEvenAt /\
                context.SectionThreePositiveScaleAt /\
                  context.transformationPreservesLightStructureAt
                      context.lorentzTransformation context.selectedLightSignal
                        context.invariantLightVelocity context.selectedRegime /\
                    context.reciprocalInertialStatusAt context.stationaryFrame
                      context.movingFrame context.selectedRegime

def NoPreferredFrameBridge
    (context : SpecialRelativityContext T) : Prop :=
  context.toPhysicalRedescriptionContext.SamePhysicalSituation
      context.stationaryFrame context.movingFrame ->
    context.reciprocalInertialStatusAt context.stationaryFrame
        context.movingFrame context.selectedRegime ->
      context.noPreferredInertialFrameAt context.stationaryFrame
        context.movingFrame context.selectedRegime

def EstablishedLorentzKinematics
    (context : SpecialRelativityContext T) : Prop :=
  context.PostulateSetup /\
    context.admissibleFrameTransformationAt context.lorentzTransformation
        context.selectedRegime /\
        context.transformationRelatesFramesAt context.lorentzTransformation
          context.stationaryFrame context.movingFrame context.selectedRegime /\
        context.transformationMapsCoordinatesAt context.lorentzTransformation
            context.stationaryCoordinates context.movingCoordinates
              context.comparisonEvent /\
          context.UnfixedSectionThreeCoordinateFormulaAt
              context.stationaryCoordinates context.movingCoordinates /\
            context.SectionThreeScaleFixingAt /\
              context.LorentzCoordinateFormulaAt
                  context.stationaryCoordinates context.movingCoordinates /\
                context.transformationPreservesLightStructureAt
                    context.lorentzTransformation context.selectedLightSignal
                      context.invariantLightVelocity context.selectedRegime /\
                  context.toPhysicalRedescriptionContext.SamePhysicalSituation
                      context.stationaryFrame context.movingFrame /\
                    context.reciprocalInertialStatusAt context.stationaryFrame
                        context.movingFrame context.selectedRegime /\
                      context.noPreferredInertialFrameAt context.stationaryFrame
                        context.movingFrame context.selectedRegime

theorem postulates_and_linear_calculation_establish_lorentz_kinematics
    (context : SpecialRelativityContext T)
    (setup : context.PostulateSetup)
    (calculation : context.KinematicTransformationCalculation)
    (frameBridge : context.NoPreferredFrameBridge) :
    context.EstablishedLorentzKinematics := by
  rcases calculation setup with
    ⟨admissible, reexpresses, coordinateMap, unfixedCoordinates,
      reciprocalScale, evenScale, positiveScale, lightPreservation,
      reciprocalStatus⟩
  have unitScale :
      context.SectionThreeUnitScaleAt :=
    context.reciprocal_scale_transverse_symmetry_and_positive_scale_fix_phi_to_one
      reciprocalScale evenScale positiveScale
  have scaleFixing :
      context.SectionThreeScaleFixingAt :=
    ⟨reciprocalScale, evenScale, positiveScale, unitScale⟩
  have finalCoordinates :
      context.LorentzCoordinateFormulaAt
        context.stationaryCoordinates context.movingCoordinates :=
    context.unfixed_section_three_formula_and_unit_scale_yield_final_formula
      unfixedCoordinates unitScale
  have same :
      context.toPhysicalRedescriptionContext.SamePhysicalSituation
        context.stationaryFrame context.movingFrame :=
    ⟨context.selectedSituation, setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.1⟩
  exact
    ⟨setup, admissible, reexpresses, coordinateMap, unfixedCoordinates,
      scaleFixing, finalCoordinates, lightPreservation, same,
      reciprocalStatus, frameBridge same reciprocalStatus⟩

/--
Section 3's source-level coordinate values remain visible after the
kinematic result is packaged: light-cone preservation does not erase the
intermediate phi(v) scale-fixing argument or the final four formulas.
-/
theorem section_three_retains_scale_fixing_and_lorentz_coordinate_values
    (context : SpecialRelativityContext T)
    (kinematics : context.EstablishedLorentzKinematics) :
    context.UnfixedSectionThreeCoordinateFormulaAt
        context.stationaryCoordinates context.movingCoordinates ∧
      context.SectionThreeScaleFixingAt ∧
        context.LorentzCoordinateFormulaAt
          context.stationaryCoordinates context.movingCoordinates := by
  rcases kinematics with
    ⟨_setup, _admissible, _reexpresses, _coordinateMap,
      unfixedCoordinates, scaleFixing, finalCoordinates, _lightPreservation,
      _sameSituation, _reciprocalStatus, _noPreferredFrame⟩
  exact ⟨unfixedCoordinates, scaleFixing, finalCoordinates⟩

/--
Einstein 1905, Sections 2-3: the relativity postulate is exercised by the
selected Lorentz transformation relating the stationary and moving frames.
The universal covariance law and its concrete redescription scope remain
separate components of the result.
-/
theorem established_lorentz_kinematics_realizes_nonvacuous_law_covariance
    (context : SpecialRelativityContext T)
    (kinematics : context.EstablishedLorentzKinematics) :
    context.toLawCovarianceContext.NonvacuousLawCovariant
      context.selectedLaw := by
  rcases kinematics with
    ⟨setup, admissible, reexpresses, _coordinateMap, _unfixedCoordinates,
      _scaleFixing, _finalCoordinates, _lightPreservation, _sameSituation,
      _reciprocalStatus, _noPreferredFrame⟩
  exact
    ⟨setup.2.2.2.1,
      ⟨context.lorentzTransformation, context.stationaryFrame,
        context.movingFrame, admissible, reexpresses⟩⟩

def LengthAndClockCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedLorentzKinematics ->
    context.bodyAtRestIn context.selectedBody context.movingFrame ->
      context.restLengthAt context.selectedBody context.restLength
          context.movingFrame ->
        context.measuredLengthAt context.selectedBody context.movingLength
            context.stationaryFrame /\
          context.longitudinalContractionAt context.selectedBody
              context.restLength context.movingLength context.relativeVelocity
                context.selectedRegime /\
            context.transportedClockLagsAt context.transportedClock
                context.clockB context.relativeVelocity context.selectedRegime /\
              context.closedClockPathLagAt context.transportedClock
                context.relativeVelocity context.selectedRegime

def EstablishedLengthAndClockEffects
    (context : SpecialRelativityContext T) : Prop :=
  context.measuredLengthAt context.selectedBody context.movingLength
      context.stationaryFrame /\
    context.longitudinalContractionAt context.selectedBody context.restLength
        context.movingLength context.relativeVelocity context.selectedRegime /\
      context.transportedClockLagsAt context.transportedClock context.clockB
          context.relativeVelocity context.selectedRegime /\
        context.closedClockPathLagAt context.transportedClock
          context.relativeVelocity context.selectedRegime

theorem lorentz_kinematics_yields_length_and_clock_effects
    (context : SpecialRelativityContext T)
    (kinematics : context.EstablishedLorentzKinematics)
    (bodyRest : context.bodyAtRestIn context.selectedBody context.movingFrame)
    (restLength :
      context.restLengthAt context.selectedBody context.restLength
        context.movingFrame)
    (calculation : context.LengthAndClockCalculation) :
    context.EstablishedLengthAndClockEffects :=
  calculation kinematics bodyRest restLength

def VelocityCompositionCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedLorentzKinematics ->
    context.velocityCompositionAt context.relativeVelocity
        context.secondaryVelocity context.composedVelocity
          context.selectedRegime /\
      (context.subluminalAt context.relativeVelocity
            context.invariantLightVelocity ->
          context.subluminalAt context.secondaryVelocity
              context.invariantLightVelocity ->
            context.subluminalAt context.composedVelocity
                context.invariantLightVelocity /\
              context.invariantUnderCompositionAt context.invariantLightVelocity
                  context.relativeVelocity context.selectedRegime /\
                context.parallelTransformationsFormGroupAt context.selectedRegime)

def EstablishedVelocityComposition
    (context : SpecialRelativityContext T) : Prop :=
  context.velocityCompositionAt context.relativeVelocity
      context.secondaryVelocity context.composedVelocity
        context.selectedRegime /\
    context.subluminalAt context.composedVelocity
        context.invariantLightVelocity /\
      context.invariantUnderCompositionAt context.invariantLightVelocity
          context.relativeVelocity context.selectedRegime /\
        context.parallelTransformationsFormGroupAt context.selectedRegime

theorem lorentz_transform_composition_preserves_the_speed_bound
    (context : SpecialRelativityContext T)
    (kinematics : context.EstablishedLorentzKinematics)
    (firstBelow :
      context.subluminalAt context.relativeVelocity
        context.invariantLightVelocity)
    (secondBelow :
      context.subluminalAt context.secondaryVelocity
        context.invariantLightVelocity)
    (calculation : context.VelocityCompositionCalculation) :
    context.EstablishedVelocityComposition := by
  have composed := calculation kinematics
  exact
    ⟨composed.1, (composed.2 firstBelow secondBelow).1,
      (composed.2 firstBelow secondBelow).2.1,
      (composed.2 firstBelow secondBelow).2.2⟩

def ElectromagneticTransformationCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedLorentzKinematics ->
    context.maxwellHertzEquationsAt context.stationaryField
        context.stationaryFrame context.selectedRegime ->
      context.electromagneticFieldTransformationAt
          context.lorentzTransformation context.stationaryField
            context.movingField context.selectedRegime /\
        context.maxwellHertzEquationsAt context.movingField
            context.movingFrame context.selectedRegime /\
          context.electricMagneticComponentsMixAt context.stationaryField
              context.movingField context.relativeVelocity /\
            context.magnetConductorAsymmetryRemovedAt context.selectedRegime /\
              context.electromotiveForceIsFrameDependentAuxiliaryAt
                context.selectedRegime

def EstablishedElectromagneticCovariance
    (context : SpecialRelativityContext T) : Prop :=
  context.electromagneticFieldTransformationAt context.lorentzTransformation
      context.stationaryField context.movingField context.selectedRegime /\
    context.maxwellHertzEquationsAt context.movingField context.movingFrame
        context.selectedRegime /\
      context.electricMagneticComponentsMixAt context.stationaryField
          context.movingField context.relativeVelocity /\
        context.magnetConductorAsymmetryRemovedAt context.selectedRegime /\
          context.electromotiveForceIsFrameDependentAuxiliaryAt
            context.selectedRegime

theorem field_transformation_removes_magnet_conductor_asymmetry
    (context : SpecialRelativityContext T)
    (kinematics : context.EstablishedLorentzKinematics)
    (maxwell : context.maxwellHertzEquationsAt context.stationaryField
      context.stationaryFrame context.selectedRegime)
    (calculation : context.ElectromagneticTransformationCalculation) :
    context.EstablishedElectromagneticCovariance :=
  calculation kinematics maxwell

def OpticalCalculation (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedElectromagneticCovariance ->
    context.planeWaveAt context.selectedWave context.stationaryField
        context.stationaryFrame ->
      context.dopplerFrequencyAt context.selectedWave context.relativeVelocity
          context.observedFrequency context.movingFrame /\
        context.aberrationCalculatedAt context.selectedWave
            context.relativeVelocity context.movingFrame /\
          context.amplitudeTransformationCalculatedAt context.selectedWave
            context.relativeVelocity context.movingFrame

def EstablishedOpticalTransformation
    (context : SpecialRelativityContext T) : Prop :=
  context.dopplerFrequencyAt context.selectedWave context.relativeVelocity
      context.observedFrequency context.movingFrame /\
    context.aberrationCalculatedAt context.selectedWave
        context.relativeVelocity context.movingFrame /\
      context.amplitudeTransformationCalculatedAt context.selectedWave
        context.relativeVelocity context.movingFrame

theorem transformed_plane_wave_yields_doppler_aberration_and_amplitude
    (context : SpecialRelativityContext T)
    (electromagnetism : context.EstablishedElectromagneticCovariance)
    (wave : context.planeWaveAt context.selectedWave context.stationaryField
      context.stationaryFrame)
    (calculation : context.OpticalCalculation) :
    context.EstablishedOpticalTransformation :=
  calculation electromagnetism wave

def LightEnergyAndPressureCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedOpticalTransformation ->
    context.lightComplexEnergyAt context.selectedWave
        context.stationaryLightEnergy context.stationaryFrame ->
      context.lightEnergyTransformationAt context.selectedWave
          context.stationaryLightEnergy context.movingLightEnergy
            context.relativeVelocity /\
        context.lightComplexEnergyAt context.selectedWave
            context.movingLightEnergy context.movingFrame /\
          context.radiationPressureAt context.selectedWave
            context.selectedRadiationPressure context.relativeVelocity
              context.selectedRegime

def EstablishedLightEnergyAndPressure
    (context : SpecialRelativityContext T) : Prop :=
  context.lightEnergyTransformationAt context.selectedWave
      context.stationaryLightEnergy context.movingLightEnergy
        context.relativeVelocity /\
    context.lightComplexEnergyAt context.selectedWave
        context.movingLightEnergy context.movingFrame /\
      context.radiationPressureAt context.selectedWave
        context.selectedRadiationPressure context.relativeVelocity
          context.selectedRegime

theorem optical_transform_and_energy_balance_yield_radiation_pressure
    (context : SpecialRelativityContext T)
    (optics : context.EstablishedOpticalTransformation)
    (stationaryEnergy : context.lightComplexEnergyAt context.selectedWave
      context.stationaryLightEnergy context.stationaryFrame)
    (calculation : context.LightEnergyAndPressureCalculation) :
    context.EstablishedLightEnergyAndPressure :=
  calculation optics stationaryEnergy

def ChargeCurrentCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedElectromagneticCovariance ->
    context.chargeDistributionAt context.selectedChargeDistribution
        context.stationaryFrame context.selectedRegime ->
      context.totalChargeAt context.selectedChargeDistribution
          context.selectedCharge context.stationaryFrame ->
        context.convectionCurrentTransformationAt
            context.selectedChargeDistribution context.lorentzTransformation
              context.selectedRegime /\
          context.totalChargeAt context.selectedChargeDistribution
              context.selectedCharge context.movingFrame /\
            context.chargeInvariantBetweenFramesAt
              context.selectedChargeDistribution context.selectedCharge
                context.stationaryFrame context.movingFrame

def EstablishedChargeCurrentCovariance
    (context : SpecialRelativityContext T) : Prop :=
  context.convectionCurrentTransformationAt context.selectedChargeDistribution
      context.lorentzTransformation context.selectedRegime /\
    context.totalChargeAt context.selectedChargeDistribution
        context.selectedCharge context.movingFrame /\
      context.chargeInvariantBetweenFramesAt context.selectedChargeDistribution
        context.selectedCharge context.stationaryFrame context.movingFrame

theorem transformed_convection_current_preserves_total_charge
    (context : SpecialRelativityContext T)
    (electromagnetism : context.EstablishedElectromagneticCovariance)
    (distribution : context.chargeDistributionAt
      context.selectedChargeDistribution context.stationaryFrame
        context.selectedRegime)
    (charge : context.totalChargeAt context.selectedChargeDistribution
      context.selectedCharge context.stationaryFrame)
    (calculation : context.ChargeCurrentCalculation) :
    context.EstablishedChargeCurrentCovariance :=
  calculation electromagnetism distribution charge

def ElectronDynamicsCalculation
    (context : SpecialRelativityContext T) : Prop :=
  context.EstablishedElectromagneticCovariance ->
    context.slowlyAcceleratedElectronAt context.selectedElectron
        context.selectedRegime ->
      context.electronAtRestLawAt context.selectedElectron
          context.electronRestMass context.electronForce context.movingFrame ->
        context.electronMotionTransformationAt context.selectedElectron
            context.lorentzTransformation context.selectedRegime /\
          context.velocityDependentElectronDynamicsAt context.selectedElectron
              context.electronRestMass context.electronForce
                context.relativeVelocity context.selectedRegime /\
            context.electronKineticEnergyAt context.selectedElectron
                context.electronKineticEnergy context.relativeVelocity
                  context.selectedRegime /\
              context.invariantSpeedRequiresUnboundedEnergyAt
                  context.selectedElectron context.invariantLightVelocity
                    context.selectedRegime /\
                context.longitudinalTransverseMassDefinitionDependentAt
                    context.selectedElectron context.relativeVelocity
                      context.selectedRegime /\
                  context.electronExperimentalRelationsAt
                    context.selectedElectron context.selectedRegime

def EstablishedElectronDynamics
    (context : SpecialRelativityContext T) : Prop :=
  context.electronMotionTransformationAt context.selectedElectron
      context.lorentzTransformation context.selectedRegime /\
    context.velocityDependentElectronDynamicsAt context.selectedElectron
        context.electronRestMass context.electronForce context.relativeVelocity
          context.selectedRegime /\
      context.electronKineticEnergyAt context.selectedElectron
          context.electronKineticEnergy context.relativeVelocity
            context.selectedRegime /\
        context.invariantSpeedRequiresUnboundedEnergyAt context.selectedElectron
            context.invariantLightVelocity context.selectedRegime /\
          context.longitudinalTransverseMassDefinitionDependentAt
              context.selectedElectron context.relativeVelocity
                context.selectedRegime /\
            context.electronExperimentalRelationsAt context.selectedElectron
              context.selectedRegime

theorem rest_frame_law_and_transform_yield_relativistic_electron_dynamics
    (context : SpecialRelativityContext T)
    (electromagnetism : context.EstablishedElectromagneticCovariance)
    (slow : context.slowlyAcceleratedElectronAt context.selectedElectron
      context.selectedRegime)
    (restLaw : context.electronAtRestLawAt context.selectedElectron
      context.electronRestMass context.electronForce context.movingFrame)
    (calculation : context.ElectronDynamicsCalculation) :
    context.EstablishedElectronDynamics :=
  calculation electromagnetism slow restLaw

structure PaperConclusions
    (context : SpecialRelativityContext T) : Prop where
  synchronizedFrameTime : context.EstablishedSynchronizedFrameTime
  relativeSimultaneity : context.EstablishedRelativityOfSimultaneity
  lorentzKinematics : context.EstablishedLorentzKinematics
  lengthAndClockEffects : context.EstablishedLengthAndClockEffects
  velocityComposition : context.EstablishedVelocityComposition
  electromagneticCovariance : context.EstablishedElectromagneticCovariance
  opticalTransformation : context.EstablishedOpticalTransformation
  lightEnergyAndPressure : context.EstablishedLightEnergyAndPressure
  chargeCurrentCovariance : context.EstablishedChargeCurrentCovariance
  electronDynamics : context.EstablishedElectronDynamics

theorem paper_conclusions_from_distinct_calculation_routes
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup)
    (synchronizationSetup : context.SynchronizationSetup)
    (synchronizationDefinitionNecessity :
      context.SynchronizationDefinitionNecessity)
    (synchronizationCalculation : context.SynchronizationCalculation)
    (simultaneityCalculation : context.RelativityOfSimultaneityCalculation)
    (kinematicCalculation : context.KinematicTransformationCalculation)
    (frameBridge : context.NoPreferredFrameBridge)
    (bodyRest : context.bodyAtRestIn context.selectedBody context.movingFrame)
    (restLength : context.restLengthAt context.selectedBody context.restLength
      context.movingFrame)
    (lengthClockCalculation : context.LengthAndClockCalculation)
    (firstBelow : context.subluminalAt context.relativeVelocity
      context.invariantLightVelocity)
    (secondBelow : context.subluminalAt context.secondaryVelocity
      context.invariantLightVelocity)
    (velocityCalculation : context.VelocityCompositionCalculation)
    (maxwell : context.maxwellHertzEquationsAt context.stationaryField
      context.stationaryFrame context.selectedRegime)
    (fieldCalculation : context.ElectromagneticTransformationCalculation)
    (wave : context.planeWaveAt context.selectedWave context.stationaryField
      context.stationaryFrame)
    (opticalCalculation : context.OpticalCalculation)
    (stationaryEnergy : context.lightComplexEnergyAt context.selectedWave
      context.stationaryLightEnergy context.stationaryFrame)
    (energyCalculation : context.LightEnergyAndPressureCalculation)
    (distribution : context.chargeDistributionAt
      context.selectedChargeDistribution context.stationaryFrame
        context.selectedRegime)
    (charge : context.totalChargeAt context.selectedChargeDistribution
      context.selectedCharge context.stationaryFrame)
    (chargeCalculation : context.ChargeCurrentCalculation)
    (slow : context.slowlyAcceleratedElectronAt context.selectedElectron
      context.selectedRegime)
    (restLaw : context.electronAtRestLawAt context.selectedElectron
      context.electronRestMass context.electronForce context.movingFrame)
    (electronCalculation : context.ElectronDynamicsCalculation) :
    PaperConclusions context := by
  have synchronized := context.light_round_trip_defines_synchronized_distant_time
    postulates synchronizationSetup synchronizationDefinitionNecessity
      synchronizationCalculation
  have relative :=
    context.moving_rod_clock_comparison_establishes_relative_simultaneity
      synchronized simultaneityCalculation
  have kinematics :=
    context.postulates_and_linear_calculation_establish_lorentz_kinematics
      postulates kinematicCalculation frameBridge
  have lengths := context.lorentz_kinematics_yields_length_and_clock_effects
    kinematics bodyRest restLength lengthClockCalculation
  have velocities :=
    context.lorentz_transform_composition_preserves_the_speed_bound
      kinematics firstBelow secondBelow velocityCalculation
  have fields := context.field_transformation_removes_magnet_conductor_asymmetry
    kinematics maxwell fieldCalculation
  have optics :=
    context.transformed_plane_wave_yields_doppler_aberration_and_amplitude
      fields wave opticalCalculation
  have energy :=
    context.optical_transform_and_energy_balance_yield_radiation_pressure
      optics stationaryEnergy energyCalculation
  have charges := context.transformed_convection_current_preserves_total_charge
    fields distribution charge chargeCalculation
  have electron :=
    context.rest_frame_law_and_transform_yield_relativistic_electron_dynamics
      fields slow restLaw electronCalculation
  exact
    { synchronizedFrameTime := synchronized
      relativeSimultaneity := relative
      lorentzKinematics := kinematics
      lengthAndClockEffects := lengths
      velocityComposition := velocities
      electromagneticCovariance := fields
      opticalTransformation := optics
      lightEnergyAndPressure := energy
      chargeCurrentCovariance := charges
      electronDynamics := electron }

/-! Narrow shared inertial-frame semantics independently repeated by Minkowski. -/

/--
Raw source premises interpreting Einstein's inertial-kinematics token. They
retain the light-clock definition and calculation, the two postulates, the
linear transformation calculation, and the reciprocal-frame bridge as
separate contracts rather than storing an established shared endpoint.
-/
def EinsteinInertialKinematicsDerivationObtains
    (context : SpecialRelativityContext T) :
    EinsteinInertialKinematicsDerivation -> Prop
  | .operationalSynchronizationAndLinearTransformation =>
      context.PostulateSetup /\
        context.SynchronizationSetup /\
          context.SynchronizationDefinitionNecessity /\
            context.SynchronizationCalculation /\
              context.KinematicTransformationCalculation /\
                context.NoPreferredFrameBridge

def toSharedInertialFrameContext
    (context : SpecialRelativityContext T) :
    InertialFrameKinematicsContext
      T.Frame T.Transformation T.Law T.Situation T.LightSignal T.Regime where
  selectedFirstFrame := context.stationaryFrame
  selectedSecondFrame := context.movingFrame
  selectedTransformation := context.lorentzTransformation
  selectedLaw := context.selectedLaw
  selectedSituation := context.selectedSituation
  selectedLightStructure := context.selectedLightSignal
  selectedRegime := context.selectedRegime
  inertialAt := context.inertialFrameAt
  admissibleAt := context.admissibleFrameTransformationAt
  reexpressesAt := context.transformationRelatesFramesAt
  lawSatisfiedAt := context.lawSatisfiedAt
  representsAt := context.frameRepresentsSituationAt
  finiteLightStructureAt := fun signal regime =>
    context.finiteInvariantLightStructureAt signal
      context.invariantLightVelocity regime
  preservesLightStructureAt := fun transformation signal regime =>
    context.transformationPreservesLightStructureAt transformation signal
      context.invariantLightVelocity regime
  noPreferredInertialFrameAt := context.noPreferredInertialFrameAt

def selectedInertialFrameModel
    (context : SpecialRelativityContext T) :
    InertialFrameKinematicsModel
      T.Frame T.Transformation T.Law T.Situation T.LightSignal T.Regime :=
  context.toSharedInertialFrameContext.modelAt

theorem shared_inertial_frame_model_retains_paper_semantics
    (context : SpecialRelativityContext T) :
    context.toSharedInertialFrameContext
      |>.SelectedInertialFrameSemanticsAt
        context.selectedInertialFrameModel :=
  rfl

theorem einstein_postulates_supply_shared_inertial_frame_setup
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup) :
    context.toSharedInertialFrameContext
      |>.InertialFrameSetupAt context.selectedInertialFrameModel := by
  obtain ⟨firstInertial, secondInertial, _uniformlyRelated,
      _lawCovariance, finiteLight, firstRepresents, secondRepresents,
      _firstCoordinates, _secondCoordinates, distinctFrames⟩ := postulates
  exact
    ⟨context.shared_inertial_frame_model_retains_paper_semantics,
      distinctFrames, firstInertial, secondInertial, firstRepresents,
      secondRepresents, finiteLight⟩

theorem einstein_inputs_make_shared_inertial_frame_route_applicable
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup)
    (calculation : context.KinematicTransformationCalculation)
    (frameBridge : context.NoPreferredFrameBridge) :
    context.toSharedInertialFrameContext
      |>.InertialFrameKinematicsRouteApplicableAt
        context.selectedInertialFrameModel := by
  let shared := context.toSharedInertialFrameContext
  let model := context.selectedInertialFrameModel
  rcases calculation postulates with
    ⟨admissible, reexpresses, _coordinateMap, _unfixedCoordinates,
      _reciprocalScale, _evenScale, _positiveScale, lightPreservation,
      reciprocalStatus⟩
  have setup : shared.InertialFrameSetupAt model :=
    context.einstein_postulates_supply_shared_inertial_frame_setup postulates
  obtain ⟨_firstInertial, _secondInertial, _uniformlyRelated,
      lawCovariance, _finiteLight, firstRepresents, secondRepresents,
      _firstCoordinates, _secondCoordinates, _distinctFrames⟩ := postulates
  have same :
      context.toPhysicalRedescriptionContext.SamePhysicalSituation
        context.stationaryFrame context.movingFrame :=
    ⟨context.selectedSituation, firstRepresents, secondRepresents⟩
  have transformation : shared.TransformationCalculationAt model := by
    exact
      ⟨admissible, reexpresses, lightPreservation⟩
  have covariance : shared.LawCovarianceAt model := by
    change context.RelativityPostulate
    exact lawCovariance
  have bridge : shared.NoPreferredFrameBridgeAt model := by
    intro _setup _transformation _covariance
    exact frameBridge same reciprocalStatus
  exact shared.inputs_make_inertial_frame_route_applicable
    setup transformation covariance bridge

/-
Source: original journal pp. 892-902. Distant time is first given operational
meaning by light-clock synchronization; the relativity and finite-light
postulates, homogeneity/linearity calculation, spherical-light preservation,
and reciprocal frame status then supply the shared finite-light route.
-/
theorem
    einstein_source_inputs_realize_source_structural_inertial_frame_kinematics_explanation
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup)
    (synchronizationSetup : context.SynchronizationSetup)
    (synchronizationNecessity : context.SynchronizationDefinitionNecessity)
    (synchronizationCalculation : context.SynchronizationCalculation)
    (transformationCalculation : context.KinematicTransformationCalculation)
    (frameBridge : context.NoPreferredFrameBridge) :
    context.toSharedInertialFrameContext
      |>.SourceStructuralInertialFrameKinematicsExplanationAt
        context.selectedInertialFrameModel
          .operationalSynchronizationAndLinearTransformation
            context.EinsteinInertialKinematicsDerivationObtains := by
  have applicable :=
    context.einstein_inputs_make_shared_inertial_frame_route_applicable
      postulates transformationCalculation frameBridge
  exact
    context.toSharedInertialFrameContext
      |>.source_derivation_and_applicable_route_realize_structural_inertial_frame_kinematics_explanation
        .operationalSynchronizationAndLinearTransformation
          context.EinsteinInertialKinematicsDerivationObtains
            ⟨postulates, synchronizationSetup, synchronizationNecessity,
              synchronizationCalculation, transformationCalculation,
              frameBridge⟩ applicable

theorem einstein_inputs_establish_shared_inertial_frame_kinematics
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup)
    (calculation : context.KinematicTransformationCalculation)
    (frameBridge : context.NoPreferredFrameBridge) :
    context.toSharedInertialFrameContext
      |>.EstablishedInertialFrameKinematicsAt
        context.selectedInertialFrameModel := by
  let shared := context.toSharedInertialFrameContext
  exact shared.applicable_route_establishes_inertial_frame_kinematics
    (context.einstein_inputs_make_shared_inertial_frame_route_applicable
      postulates calculation frameBridge)

/--
Original journal pp. 891-902: the relativity and finite-light postulates,
two relatively moving inertial systems, the section 3 transformation and
spherical-light preservation calculation, law covariance, and reciprocal
frame-status bridge exhibit one direct shared inertial-frame kinematics model.
-/
theorem
    einstein_inputs_exhibit_nonvacuous_shared_inertial_frame_kinematics
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup)
    (calculation : context.KinematicTransformationCalculation)
    (frameBridge : context.NoPreferredFrameBridge) :
    context.selectedInertialFrameModel
      |>.NonvacuousInertialFrameKinematicsAt :=
  context.toSharedInertialFrameContext
    |>.established_inertial_kinematics_exhibits_nonvacuous_inertial_frame_kinematics
      (context.einstein_inputs_establish_shared_inertial_frame_kinematics
        postulates calculation frameBridge)

theorem einstein_inertial_frame_model_inputs_establish_theory_model_grounding
    (context : SpecialRelativityContext T)
    (postulates : context.PostulateSetup)
    {Theory World : Type u}
    (interpretation :
      InertialFrameKinematicsInterpretation
        Theory World T.Frame T.Transformation T.Law T.Situation
          T.LightSignal T.Regime)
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
  · exact context.einstein_postulates_supply_shared_inertial_frame_setup postulates
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem einstein_inputs_establish_grounded_shared_inertial_kinematics
    (context : SpecialRelativityContext T)
    {Theory World : Type u}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World T.Frame T.Transformation T.Law T.Situation
          T.LightSignal T.Regime}
    {theory : Theory} {world : World}
    (postulates : context.PostulateSetup)
    (calculation : context.KinematicTransformationCalculation)
    (frameBridge : context.NoPreferredFrameBridge)
    (grounding :
      context.toSharedInertialFrameContext.TheoryModelGroundingAt
        interpretation theory world context.selectedInertialFrameModel) :
    context.toSharedInertialFrameContext
      |>.TheoryModelGroundedInertialFrameKinematicsAt
        interpretation theory world context.selectedInertialFrameModel :=
  context.toSharedInertialFrameContext
    |>.established_and_grounding_establish_grounded_result
      (context.einstein_inputs_establish_shared_inertial_frame_kinematics
        postulates calculation frameBridge)
      grounding

theorem grounded_einstein_inertial_kinematics_transfers_every_shared_claim
    (context : SpecialRelativityContext T)
    {Theory World : Type u}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World T.Frame T.Transformation T.Law T.Situation
          T.LightSignal T.Regime}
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

end SpecialRelativityContext

namespace Countermodels

structure ClockSynchronizationReadout where
  emissionTimeValue : Real
  reflectionTimeValue : Real
  returnTimeValue : Real

def ClockSynchronizationReadout.HasOrderedLocalRoundTrip
    (readout : ClockSynchronizationReadout) : Prop :=
  readout.emissionTimeValue < readout.returnTimeValue

def ClockSynchronizationReadout.HasSymmetricLightExchange
    (readout : ClockSynchronizationReadout) : Prop :=
  readout.reflectionTimeValue - readout.emissionTimeValue =
    readout.returnTimeValue - readout.reflectionTimeValue

def midpointClockReadout : ClockSynchronizationReadout where
  emissionTimeValue := 0
  reflectionTimeValue := 2
  returnTimeValue := 4

def earlyReflectionClockReadout : ClockSynchronizationReadout where
  emissionTimeValue := 0
  reflectionTimeValue := 1
  returnTimeValue := 4

/-- Einstein's symmetric light-exchange convention fixes the distant reading. -/
theorem symmetric_light_exchange_fixes_reflection_time_to_midpoint
    (readout : ClockSynchronizationReadout)
    (symmetric : readout.HasSymmetricLightExchange) :
    readout.reflectionTimeValue =
      (readout.emissionTimeValue + readout.returnTimeValue) / 2 := by
  dsimp [ClockSynchronizationReadout.HasSymmetricLightExchange] at symmetric
  linarith

theorem local_clock_readings_do_not_define_distant_synchronization :
    midpointClockReadout.HasOrderedLocalRoundTrip /\
      earlyReflectionClockReadout.HasOrderedLocalRoundTrip /\
        midpointClockReadout.emissionTimeValue =
            earlyReflectionClockReadout.emissionTimeValue /\
          midpointClockReadout.returnTimeValue =
              earlyReflectionClockReadout.returnTimeValue /\
            midpointClockReadout.reflectionTimeValue ≠
                earlyReflectionClockReadout.reflectionTimeValue /\
              midpointClockReadout.HasSymmetricLightExchange /\
                ¬earlyReflectionClockReadout.HasSymmetricLightExchange := by
  norm_num [midpointClockReadout, earlyReflectionClockReadout,
    ClockSynchronizationReadout.HasOrderedLocalRoundTrip,
    ClockSynchronizationReadout.HasSymmetricLightExchange]
  exact
    ⟨(by norm_num : (2 : Real) = 2),
      (by norm_num : ¬((1 : Real) = 3))⟩

structure LightConeScaleReport where
  relativeSpeed : Real
  lightSpeed : Real
  stationaryTime : Real
  stationaryX : Real
  stationaryY : Real
  stationaryZ : Real
  movingTime : Real
  movingX : Real
  movingY : Real
  movingZ : Real

def satisfiesStationarySphericalLightEquation
    (report : LightConeScaleReport) : Prop :=
  report.stationaryX ^ 2 + report.stationaryY ^ 2 +
      report.stationaryZ ^ 2 =
    report.lightSpeed ^ 2 * report.stationaryTime ^ 2

def satisfiesMovingSphericalLightEquation
    (report : LightConeScaleReport) : Prop :=
  report.movingX ^ 2 + report.movingY ^ 2 + report.movingZ ^ 2 =
    report.lightSpeed ^ 2 * report.movingTime ^ 2

def hasUnitCoordinateScale
    (report : LightConeScaleReport) : Prop :=
  report.movingTime = report.stationaryTime ∧
    report.movingX = report.stationaryX ∧
      report.movingY = report.stationaryY ∧
        report.movingZ = report.stationaryZ

def doubledLightConeReport : LightConeScaleReport where
  relativeSpeed := 0
  lightSpeed := 1
  stationaryTime := 1
  stationaryX := 1
  stationaryY := 0
  stationaryZ := 0
  movingTime := 2
  movingX := 2
  movingY := 0
  movingZ := 0

/--
Even at zero relative speed, a common rescaling preserves the spherical
light equation but is not the unit-normalized coordinate map. This is the
value-level reason Section 3 retains the separate phi(v) scale-fixing step.
-/
theorem spherical_light_wave_preservation_does_not_fix_unit_coordinate_scale :
    doubledLightConeReport.relativeSpeed = 0 ∧
      satisfiesStationarySphericalLightEquation doubledLightConeReport ∧
        satisfiesMovingSphericalLightEquation doubledLightConeReport ∧
          ¬hasUnitCoordinateScale doubledLightConeReport := by
  norm_num [doubledLightConeReport,
    satisfiesStationarySphericalLightEquation,
    satisfiesMovingSphericalLightEquation, hasUnitCoordinateScale]

/-- Finite light speed and preservation of both light equations do not fix the map. -/
theorem light_constancy_alone_does_not_supply_the_lorentz_transformation :
    0 < doubledLightConeReport.lightSpeed /\
      satisfiesStationarySphericalLightEquation doubledLightConeReport /\
        satisfiesMovingSphericalLightEquation doubledLightConeReport /\
          ¬hasUnitCoordinateScale doubledLightConeReport := by
  norm_num [doubledLightConeReport,
    satisfiesStationarySphericalLightEquation,
    satisfiesMovingSphericalLightEquation, hasUnitCoordinateScale]

structure LengthContractionReadout where
  restLengthValue : Real
  movingMeasuredLengthValue : Real
  movingIntrinsicLengthValue : Real
  relativeSpeedValue : Real
  lightSpeedValue : Real

def LengthContractionReadout.HasFrameRelativeContraction
    (readout : LengthContractionReadout) : Prop :=
  0 < readout.lightSpeedValue /\
    0 < readout.restLengthValue /\
      0 < readout.relativeSpeedValue /\
        readout.relativeSpeedValue < readout.lightSpeedValue /\
          0 < readout.movingMeasuredLengthValue /\
            readout.lightSpeedValue ^ 2 *
                readout.movingMeasuredLengthValue ^ 2 =
              (readout.lightSpeedValue ^ 2 -
                  readout.relativeSpeedValue ^ 2) *
                readout.restLengthValue ^ 2 /\
              readout.movingMeasuredLengthValue < readout.restLengthValue

def LengthContractionReadout.HasAbsoluteBodyDeformation
    (readout : LengthContractionReadout) : Prop :=
  readout.movingIntrinsicLengthValue ≠ readout.restLengthValue

def contractedWithoutAbsoluteDeformation : LengthContractionReadout where
  restLengthValue := 5
  movingMeasuredLengthValue := 4
  movingIntrinsicLengthValue := 5
  relativeSpeedValue := 3
  lightSpeedValue := 5

theorem measured_length_contraction_is_not_absolute_body_deformation :
    contractedWithoutAbsoluteDeformation.HasFrameRelativeContraction /\
      ¬contractedWithoutAbsoluteDeformation.HasAbsoluteBodyDeformation := by
  norm_num [contractedWithoutAbsoluteDeformation,
    LengthContractionReadout.HasFrameRelativeContraction,
    LengthContractionReadout.HasAbsoluteBodyDeformation]
  exact (by norm_num : (400 : Real) = 16 * 25)

structure VelocityElectronDynamicsReadout where
  firstSpeedValue : Real
  secondSpeedValue : Real
  composedSpeedValue : Real
  lightSpeedValue : Real
  restMassValue : Real
  longitudinalMassValue : Real
  transverseMassValue : Real
  longitudinalAccelerationValue : Real
  transverseAccelerationValue : Real
  longitudinalForceValue : Real
  transverseForceValue : Real

def VelocityElectronDynamicsReadout.HasParallelVelocityComposition
    (readout : VelocityElectronDynamicsReadout) : Prop :=
  0 < readout.lightSpeedValue /\
    0 ≤ readout.firstSpeedValue /\
      readout.firstSpeedValue < readout.lightSpeedValue /\
        0 ≤ readout.secondSpeedValue /\
          readout.secondSpeedValue < readout.lightSpeedValue /\
            readout.composedSpeedValue *
                (readout.lightSpeedValue ^ 2 +
                  readout.firstSpeedValue * readout.secondSpeedValue) =
              (readout.firstSpeedValue + readout.secondSpeedValue) *
                readout.lightSpeedValue ^ 2 /\
              0 ≤ readout.composedSpeedValue /\
                readout.composedSpeedValue < readout.lightSpeedValue

def VelocityElectronDynamicsReadout.HasSectionTenElectronDynamics
    (readout : VelocityElectronDynamicsReadout) : Prop :=
  0 < readout.lightSpeedValue /\
    0 < readout.restMassValue /\
      0 ≤ readout.composedSpeedValue /\
        readout.composedSpeedValue < readout.lightSpeedValue /\
          0 < readout.longitudinalMassValue /\
            0 < readout.transverseMassValue /\
              readout.longitudinalMassValue ^ 2 *
                  (readout.lightSpeedValue ^ 2 -
                    readout.composedSpeedValue ^ 2) ^ 3 =
                readout.restMassValue ^ 2 *
                  readout.lightSpeedValue ^ 6 /\
                readout.transverseMassValue *
                    (readout.lightSpeedValue ^ 2 -
                      readout.composedSpeedValue ^ 2) =
                  readout.restMassValue * readout.lightSpeedValue ^ 2 /\
                  readout.longitudinalMassValue *
                      readout.longitudinalAccelerationValue =
                    readout.longitudinalForceValue /\
                    readout.transverseMassValue *
                        readout.transverseAccelerationValue =
                      readout.transverseForceValue

def kinematicsWithoutElectronDynamics : VelocityElectronDynamicsReadout where
  firstSpeedValue := 0
  secondSpeedValue := 3
  composedSpeedValue := 3
  lightSpeedValue := 5
  restMassValue := 64
  longitudinalMassValue := 125
  transverseMassValue := 100
  longitudinalAccelerationValue := 0
  transverseAccelerationValue := 0
  longitudinalForceValue := 1
  transverseForceValue := 0

theorem velocity_composition_does_not_supply_electron_dynamics :
    kinematicsWithoutElectronDynamics.HasParallelVelocityComposition /\
      kinematicsWithoutElectronDynamics.longitudinalMassValue ^ 2 *
          (kinematicsWithoutElectronDynamics.lightSpeedValue ^ 2 -
            kinematicsWithoutElectronDynamics.composedSpeedValue ^ 2) ^ 3 =
        kinematicsWithoutElectronDynamics.restMassValue ^ 2 *
          kinematicsWithoutElectronDynamics.lightSpeedValue ^ 6 /\
        kinematicsWithoutElectronDynamics.transverseMassValue *
            (kinematicsWithoutElectronDynamics.lightSpeedValue ^ 2 -
              kinematicsWithoutElectronDynamics.composedSpeedValue ^ 2) =
          kinematicsWithoutElectronDynamics.restMassValue *
            kinematicsWithoutElectronDynamics.lightSpeedValue ^ 2 /\
          ¬kinematicsWithoutElectronDynamics.HasSectionTenElectronDynamics := by
  norm_num [kinematicsWithoutElectronDynamics,
    VelocityElectronDynamicsReadout.HasParallelVelocityComposition,
    VelocityElectronDynamicsReadout.HasSectionTenElectronDynamics]
  exact
    ⟨(by norm_num : (15625 : Real) * 16 ^ 3 = 64000000),
      (by norm_num : (100 : Real) * 16 = 1600)⟩

end Countermodels

end PhysicsLogic.Papers.EinsteinSpecialRelativity1905
