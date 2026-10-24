import PhysicsLogic.Philosophy.Covariance
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Finite-Light Inertial-Frame Kinematics

Einstein 1905 and Minkowski 1908 independently use the same narrow technical
inference. Two selected inertial descriptions represent one selected physical
situation in a declared regime. An admissible transformation reexpresses the
first description as the second and preserves a selected finite-speed light
structure. The selected law is covariant under admissible reexpressions. A
separate paper-local physical bridge then excludes either selected inertial
frame as preferred.

The neutral shared route does not require synchronization, coordinates, rods,
proper time, causal cones, electromagnetic fields, forces, or gravity. Separate
source-valued countermodels below nevertheless retain concrete Einstein and
Minkowski witnesses and scope boundaries without widening that common route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Covariance
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uFrame uTransformation uLaw uSituation uLightStructure uRegime uTheory uWorld
  uDerivation

/-- Exact proof-free data used by one selected inertial-frame route. -/
structure InertialFrameKinematicsModel
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime) where
  firstFrame : Frame
  secondFrame : Frame
  transformation : Transformation
  law : Law
  situation : Situation
  lightStructure : LightStructure
  regime : Regime
  inertialAt : Frame -> Regime -> Prop
  admissibleAt : Transformation -> Regime -> Prop
  reexpressesAt : Transformation -> Frame -> Frame -> Regime -> Prop
  lawSatisfiedAt : Law -> Frame -> Regime -> Prop
  representsAt : Frame -> Situation -> Regime -> Prop
  finiteLightStructureAt : LightStructure -> Regime -> Prop
  preservesLightStructureAt :
    Transformation -> LightStructure -> Regime -> Prop
  noPreferredInertialFrameAt : Frame -> Frame -> Regime -> Prop

/--
The exact proof-free model constrained by one shared inertial-frame route.
Selecting this constraint stores no setup, calculation, covariance, bridge,
or finite-light kinematics output.
-/
structure InertialFrameKinematicsConstraint
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime) where
  model :
    InertialFrameKinematicsModel
      Frame Transformation Law Situation LightStructure Regime

/--
The selected finite-light inertial-kinematics phenomenon. Its indices are
kept separate from the route constraint and from every paper-local derivation.
-/
structure SelectedFiniteLightInertialFrameKinematicsPhenomenon
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime) where
  firstFrame : Frame
  secondFrame : Frame
  transformation : Transformation
  law : Law
  situation : Situation
  lightStructure : LightStructure
  regime : Regime

/--
Proof-free source constraint for one paper-local inertial-kinematics
derivation. The relation interpreting the typed token is retained, but no
proof that the derivation obtains and no kinematics output is stored.
-/
structure InertialFrameKinematicsSourceConstraint
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    InertialFrameKinematicsModel
      Frame Transformation Law Situation LightStructure Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure InertialFrameKinematicsTheory
    (Theory : Type uTheory)
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    InertialFrameKinematicsModel
      Frame Transformation Law Situation LightStructure Regime

structure InertialFrameKinematicsWorld
    (World : Type uWorld)
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime) where
  world : World
  model :
    InertialFrameKinematicsModel
      Frame Transformation Law Situation LightStructure Regime

inductive InertialFrameKinematicsClaim where
  | selectedInertialFrameSemantics
  | distinctSelectedFrames
  | firstFrameInertial
  | secondFrameInertial
  | firstFrameRepresentsSituation
  | secondFrameRepresentsSituation
  | selectedFiniteLightStructure
  | selectedTransformationAdmissible
  | selectedTransformationReexpressesFrames
  | selectedTransformationPreservesLightStructure
  | selectedLawCovariant
  | noPreferredFrameBridge
  | noPreferredSelectedInertialFrame
  | routeApplicable
  | establishedInertialFrameKinematics
deriving DecidableEq, Repr

structure InertialFrameKinematicsInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime) where
  theoryUsesInertialFrameModel :
    Theory ->
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime -> Prop
  inertialFrameModelRepresentsWorld :
    InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      InertialFrameKinematicsModel
          Frame Transformation Law Situation LightStructure Regime ->
        InertialFrameKinematicsClaim -> Prop
  physicalClaim :
    World ->
      InertialFrameKinematicsModel
          Frame Transformation Law Situation LightStructure Regime ->
        InertialFrameKinematicsClaim -> Prop

/-- Paper-local relation families together with one exact selection. -/
structure InertialFrameKinematicsContext
    (Frame : Type uFrame)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (Situation : Type uSituation)
    (LightStructure : Type uLightStructure)
    (Regime : Type uRegime) where
  selectedFirstFrame : Frame
  selectedSecondFrame : Frame
  selectedTransformation : Transformation
  selectedLaw : Law
  selectedSituation : Situation
  selectedLightStructure : LightStructure
  selectedRegime : Regime
  inertialAt : Frame -> Regime -> Prop
  admissibleAt : Transformation -> Regime -> Prop
  reexpressesAt : Transformation -> Frame -> Frame -> Regime -> Prop
  lawSatisfiedAt : Law -> Frame -> Regime -> Prop
  representsAt : Frame -> Situation -> Regime -> Prop
  finiteLightStructureAt : LightStructure -> Regime -> Prop
  preservesLightStructureAt :
    Transformation -> LightStructure -> Regime -> Prop
  noPreferredInertialFrameAt : Frame -> Frame -> Regime -> Prop

namespace InertialFrameKinematicsModel

variable
  {Frame : Type uFrame}
  {Transformation : Type uTransformation}
  {Law : Type uLaw}
  {Situation : Type uSituation}
  {LightStructure : Type uLightStructure}
  {Regime : Type uRegime}

def toLawCovarianceContext
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    LawCovarianceContext Frame Transformation Law where
  admissibleReexpression := fun transformation =>
    model.admissibleAt transformation model.regime
  reexpresses := fun transformation first second =>
    model.reexpressesAt transformation first second model.regime
  lawSatisfied := fun law frame =>
    model.lawSatisfiedAt law frame model.regime

def SelectedLawCovariant
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  model.toLawCovarianceContext.LawCovariant model.law

/--
The complete inhabited finite-light inertial-frame route, stated directly at
one model. Two actually distinct inertial frames represent the same selected
situation, the selected finite-light structure is present, one actual
admissible transformation reexpresses the frames and preserves that structure,
the selected law is covariant, and neither selected frame is preferred.

The actual admissible reexpression in this conjunction prevents the universal
law-covariance clause from being witnessed only by an empty transformation
scope.
-/
def NonvacuousInertialFrameKinematicsAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  model.firstFrame ≠ model.secondFrame /\
    model.inertialAt model.firstFrame model.regime /\
      model.inertialAt model.secondFrame model.regime /\
        model.representsAt model.firstFrame model.situation model.regime /\
          model.representsAt model.secondFrame model.situation model.regime /\
            model.finiteLightStructureAt model.lightStructure model.regime /\
              model.admissibleAt model.transformation model.regime /\
                model.reexpressesAt model.transformation model.firstFrame
                    model.secondFrame model.regime /\
                  model.preservesLightStructureAt model.transformation
                      model.lightStructure model.regime /\
                    model.SelectedLawCovariant /\
                      model.noPreferredInertialFrameAt
                        model.firstFrame model.secondFrame model.regime

/-- Exact proof-free constraint selected by this model. -/
def selectedInertialFrameKinematicsConstraint
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    InertialFrameKinematicsConstraint
      Frame Transformation Law Situation LightStructure Regime where
  model := model

/-- Exact finite-light phenomenon selected by this model. -/
def selectedFiniteLightInertialFrameKinematicsPhenomenon
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    SelectedFiniteLightInertialFrameKinematicsPhenomenon
      Frame Transformation Law Situation LightStructure Regime where
  firstFrame := model.firstFrame
  secondFrame := model.secondFrame
  transformation := model.transformation
  law := model.law
  situation := model.situation
  lightStructure := model.lightStructure
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedInertialFrameKinematicsSourceConstraint
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    InertialFrameKinematicsSourceConstraint
      Frame Transformation Law Situation LightStructure Regime Derivation
    where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

end InertialFrameKinematicsModel

namespace InertialFrameKinematicsContext

variable
  {Frame : Type uFrame}
  {Transformation : Type uTransformation}
  {Law : Type uLaw}
  {Situation : Type uSituation}
  {LightStructure : Type uLightStructure}
  {Regime : Type uRegime}
  (context :
    InertialFrameKinematicsContext
      Frame Transformation Law Situation LightStructure Regime)

def modelAt :
    InertialFrameKinematicsModel
      Frame Transformation Law Situation LightStructure Regime where
  firstFrame := context.selectedFirstFrame
  secondFrame := context.selectedSecondFrame
  transformation := context.selectedTransformation
  law := context.selectedLaw
  situation := context.selectedSituation
  lightStructure := context.selectedLightStructure
  regime := context.selectedRegime
  inertialAt := context.inertialAt
  admissibleAt := context.admissibleAt
  reexpressesAt := context.reexpressesAt
  lawSatisfiedAt := context.lawSatisfiedAt
  representsAt := context.representsAt
  finiteLightStructureAt := context.finiteLightStructureAt
  preservesLightStructureAt := context.preservesLightStructureAt
  noPreferredInertialFrameAt := context.noPreferredInertialFrameAt

def SelectedInertialFrameSemanticsAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  model = context.modelAt

def InertialFrameSetupAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  context.SelectedInertialFrameSemanticsAt model /\
    model.firstFrame ≠ model.secondFrame /\
      model.inertialAt model.firstFrame model.regime /\
        model.inertialAt model.secondFrame model.regime /\
          model.representsAt model.firstFrame model.situation model.regime /\
            model.representsAt model.secondFrame model.situation model.regime /\
              model.finiteLightStructureAt model.lightStructure model.regime

def TransformationCalculationAt
    (_context :
      InertialFrameKinematicsContext
        Frame Transformation Law Situation LightStructure Regime)
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  model.admissibleAt model.transformation model.regime /\
    model.reexpressesAt model.transformation model.firstFrame
        model.secondFrame model.regime /\
      model.preservesLightStructureAt model.transformation
        model.lightStructure model.regime

def LawCovarianceAt
    (_context :
      InertialFrameKinematicsContext
        Frame Transformation Law Situation LightStructure Regime)
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  model.SelectedLawCovariant

def NoPreferredFrameBridgeAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  context.InertialFrameSetupAt model ->
    context.TransformationCalculationAt model ->
      context.LawCovarianceAt model ->
        model.noPreferredInertialFrameAt
          model.firstFrame model.secondFrame model.regime

def InertialFrameKinematicsRouteApplicableAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  context.InertialFrameSetupAt model /\
    context.TransformationCalculationAt model /\
      context.LawCovarianceAt model /\
        context.NoPreferredFrameBridgeAt model

/-!
The route structural projection requires the exact selected model and the
complete two-frame, transformation, covariance, and no-preference route. The
explained phenomenon is the direct finite-light inertial-kinematics output,
not synchronization, a spacetime ontology, or an entire relativistic theory.
-/
def toStructuralExplanationContext
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    StructuralExplanationContext
      (InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime)
      (InertialFrameKinematicsConstraint
        Frame Transformation Law Situation LightStructure Regime)
      (SelectedFiniteLightInertialFrameKinematicsPhenomenon
        Frame Transformation Law Situation LightStructure Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = model.selectedInertialFrameKinematicsConstraint /\
        regime = model.regime /\
          context.InertialFrameKinematicsRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon =
          model.selectedFiniteLightInertialFrameKinematicsPhenomenon /\
        regime = model.regime /\
          candidate.NonvacuousInertialFrameKinematicsAt

/-!
The source-sensitive projection keeps the same exact shared route and direct
phenomenon while additionally requiring one realized typed paper derivation.
Operational light-clock construction and finite-c spacetime-group reasoning
therefore cannot be exchanged merely because they yield the same output.
-/
def toSourceStructuralExplanationContext
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime)
      (InertialFrameKinematicsSourceConstraint
        Frame Transformation Law Situation LightStructure Regime Derivation)
      (SelectedFiniteLightInertialFrameKinematicsPhenomenon
        Frame Transformation Law Situation LightStructure Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedInertialFrameKinematicsSourceConstraint
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedInertialFrameKinematicsConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Structural explanation by the complete shared technical route. -/
def RouteStructuralInertialFrameKinematicsExplanationAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedFiniteLightInertialFrameKinematicsPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralInertialFrameKinematicsExplanationAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedFiniteLightInertialFrameKinematicsPhenomenon model.regime

def EstablishedInertialFrameKinematicsAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  context.SelectedInertialFrameSemanticsAt model /\
    model.NonvacuousInertialFrameKinematicsAt

theorem established_inertial_frame_kinematics_iff_selected_semantics_and_nonvacuous
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime} :
    context.EstablishedInertialFrameKinematicsAt model ↔
      context.SelectedInertialFrameSemanticsAt model /\
        model.NonvacuousInertialFrameKinematicsAt := by
  rfl

def ClaimHoldsAt
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    InertialFrameKinematicsClaim -> Prop
  | .selectedInertialFrameSemantics =>
      context.SelectedInertialFrameSemanticsAt model
  | .distinctSelectedFrames => model.firstFrame ≠ model.secondFrame
  | .firstFrameInertial =>
      model.inertialAt model.firstFrame model.regime
  | .secondFrameInertial =>
      model.inertialAt model.secondFrame model.regime
  | .firstFrameRepresentsSituation =>
      model.representsAt model.firstFrame model.situation model.regime
  | .secondFrameRepresentsSituation =>
      model.representsAt model.secondFrame model.situation model.regime
  | .selectedFiniteLightStructure =>
      model.finiteLightStructureAt model.lightStructure model.regime
  | .selectedTransformationAdmissible =>
      model.admissibleAt model.transformation model.regime
  | .selectedTransformationReexpressesFrames =>
      model.reexpressesAt model.transformation model.firstFrame
        model.secondFrame model.regime
  | .selectedTransformationPreservesLightStructure =>
      model.preservesLightStructureAt model.transformation
        model.lightStructure model.regime
  | .selectedLawCovariant => context.LawCovarianceAt model
  | .noPreferredFrameBridge => context.NoPreferredFrameBridgeAt model
  | .noPreferredSelectedInertialFrame =>
      model.noPreferredInertialFrameAt
        model.firstFrame model.secondFrame model.regime
  | .routeApplicable =>
      context.InertialFrameKinematicsRouteApplicableAt model
  | .establishedInertialFrameKinematics =>
      context.EstablishedInertialFrameKinematicsAt model

def inertialFrameTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    InertialFrameKinematicsTheory
      Theory Frame Transformation Law Situation LightStructure Regime :=
  ⟨theory, model⟩

def inertialFrameWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    InertialFrameKinematicsWorld
      World Frame Transformation Law Situation LightStructure Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime) :
    TheoryModelContext
      (InertialFrameKinematicsWorld
        World Frame Transformation Law Situation LightStructure Regime)
      (InertialFrameKinematicsTheory
        Theory Frame Transformation Law Situation LightStructure Regime)
      (InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime)
      InertialFrameKinematicsClaim Unit where
  modelOf model theory :=
    model = theory.model /\
      context.SelectedInertialFrameSemanticsAt model /\
        context.InertialFrameSetupAt model /\
          interpretation.theoryUsesInertialFrameModel theory.theory model
  represents model world _ :=
    model = world.model /\
      context.SelectedInertialFrameSemanticsAt model /\
        context.InertialFrameSetupAt model /\
          interpretation.inertialFrameModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedInertialFrameSemanticsAt model /\
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesInertialFrameModel
        theory.theory theory.model /\
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.inertialFrameModelRepresentsWorld
        world.model world.world /\
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime)
    (theory : Theory)
    (world : World)
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (inertialFrameTheoryAt theory model) () /\
    semantics.ModelConclusionsAreWorldSound
      model (inertialFrameWorldAt world model) ()

def TheoryModelGroundedInertialFrameKinematicsAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime)
    (theory : Theory)
    (world : World)
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) : Prop :=
  context.EstablishedInertialFrameKinematicsAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime)
    {theory : Theory}
    {world : World}
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (selected : context.SelectedInertialFrameSemanticsAt model)
    (setup : context.InertialFrameSetupAt model)
    (theoryUse : interpretation.theoryUsesInertialFrameModel theory model)
    (worldRepresentation :
      interpretation.inertialFrameModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (inertialFrameTheoryAt theory model) () /\
      semantics.ModelConclusionsAreWorldSound
        model (inertialFrameWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem inputs_make_inertial_frame_route_applicable
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (setup : context.InertialFrameSetupAt model)
    (transformation : context.TransformationCalculationAt model)
    (covariance : context.LawCovarianceAt model)
    (bridge : context.NoPreferredFrameBridgeAt model) :
    context.InertialFrameKinematicsRouteApplicableAt model :=
  ⟨setup, transformation, covariance, bridge⟩

theorem applicable_route_establishes_inertial_frame_kinematics
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (route : context.InertialFrameKinematicsRouteApplicableAt model) :
    context.EstablishedInertialFrameKinematicsAt model := by
  obtain ⟨setup, transformation, covariance, bridge⟩ := route
  obtain ⟨selected, distinctFrames, firstInertial, secondInertial,
      firstRepresents, secondRepresents, finiteLight⟩ := setup
  obtain ⟨admissible, reexpresses, preserves⟩ := transformation
  have setup : context.InertialFrameSetupAt model :=
    ⟨selected, distinctFrames, firstInertial, secondInertial,
      firstRepresents, secondRepresents, finiteLight⟩
  exact
    ⟨selected, distinctFrames, firstInertial, secondInertial, firstRepresents,
      secondRepresents, finiteLight, admissible, reexpresses, preserves,
      covariance, bridge setup ⟨admissible, reexpresses, preserves⟩ covariance⟩

/--
The selected proof-free constraint necessitates the selected finite-light
phenomenon. The proof executes the raw route and consumes no established,
nonvacuous, ordinary-explanation, or source-explanation endpoint.
-/
theorem
    selected_inertial_frame_kinematics_constraint_necessitates_finite_light_phenomenon
    (model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime) :
    (context.toStructuralExplanationContext model).ConstraintNecessitates
      model.selectedInertialFrameKinematicsConstraint
        model.selectedFiniteLightInertialFrameKinematicsPhenomenon
          model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨candidateEq, _constraintEq, _regimeEq, route⟩
  subst candidate
  have established :=
    context.applicable_route_establishes_inertial_frame_kinematics route
  exact ⟨rfl, rfl, rfl, established.2⟩

/-- The raw applicable route structurally explains its direct phenomenon. -/
theorem
    applicable_route_realizes_structural_inertial_frame_kinematics_explanation
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (route : context.InertialFrameKinematicsRouteApplicableAt model) :
    context.RouteStructuralInertialFrameKinematicsExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedInertialFrameKinematicsConstraint
        model.selectedFiniteLightInertialFrameKinematicsPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · exact
      context
        |>.selected_inertial_frame_kinematics_constraint_necessitates_finite_light_phenomenon
          model

/--
A realized paper derivation and the raw shared route explain the selected
finite-light phenomenon without consuming any terminal shared result.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_inertial_frame_kinematics_explanation
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.InertialFrameKinematicsRouteApplicableAt model) :
    context.SourceStructuralInertialFrameKinematicsExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedInertialFrameKinematicsSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedFiniteLightInertialFrameKinematicsPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_inertial_frame_kinematics_constraint_necessitates_finite_light_phenomenon
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_inertial_frame_kinematics_explanation_exposes_derivation
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralInertialFrameKinematicsExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary finite-light
inertial-frame kinematics explanation.
-/
theorem
    source_structural_inertial_frame_kinematics_explanation_entails_ordinary_explanation
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralInertialFrameKinematicsExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralInertialFrameKinematicsExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_inertial_frame_kinematics_explanation
      ordinarySatisfies.2.2.2

/-- Route explanation entails the complete direct finite-light output. -/
theorem
    structural_inertial_frame_kinematics_explanation_entails_nonvacuous_kinematics
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (explanation :
      context.RouteStructuralInertialFrameKinematicsExplanationAt model) :
    model.NonvacuousInertialFrameKinematicsAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedFiniteLightInertialFrameKinematicsPhenomenon model.regime
          explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the same direct shared output. -/
theorem
    source_structural_inertial_frame_kinematics_explanation_entails_nonvacuous_kinematics
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralInertialFrameKinematicsExplanationAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousInertialFrameKinematicsAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedFiniteLightInertialFrameKinematicsPhenomenon
        model.regime explanation
  exact obtains.2.2.2

/--
An established shared result exposes one direct inhabited two-frame model.
Unlike the implication-valued no-preference bridge, every route premise and
the no-preference conclusion hold together on the selected finite-light
kinematics model.
-/
theorem
    established_inertial_kinematics_exhibits_nonvacuous_inertial_frame_kinematics
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    model.NonvacuousInertialFrameKinematicsAt :=
  established.2

theorem established_inertial_kinematics_realizes_every_shared_claim
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  obtain ⟨selected, direct⟩ := established
  obtain ⟨distinctFrames, firstInertial, secondInertial, firstRepresents,
      secondRepresents, finiteLight, admissible, reexpresses, preserves,
      covariance, noPreference⟩ := direct
  have setup : context.InertialFrameSetupAt model :=
    ⟨selected, distinctFrames, firstInertial, secondInertial,
      firstRepresents, secondRepresents, finiteLight⟩
  have transformation : context.TransformationCalculationAt model :=
    ⟨admissible, reexpresses, preserves⟩
  have bridge : context.NoPreferredFrameBridgeAt model :=
    fun _setup _transformation _covariance => noPreference
  have route : context.InertialFrameKinematicsRouteApplicableAt model :=
    ⟨setup, transformation, covariance, bridge⟩
  intro claim
  cases claim with
  | selectedInertialFrameSemantics => exact selected
  | distinctSelectedFrames => exact distinctFrames
  | firstFrameInertial => exact firstInertial
  | secondFrameInertial => exact secondInertial
  | firstFrameRepresentsSituation => exact firstRepresents
  | secondFrameRepresentsSituation => exact secondRepresents
  | selectedFiniteLightStructure => exact finiteLight
  | selectedTransformationAdmissible => exact admissible
  | selectedTransformationReexpressesFrames => exact reexpresses
  | selectedTransformationPreservesLightStructure => exact preserves
  | selectedLawCovariant => exact covariance
  | noPreferredFrameBridge => exact bridge
  | noPreferredSelectedInertialFrame => exact noPreference
  | routeApplicable => exact route
  | establishedInertialFrameKinematics =>
      exact
        ⟨selected, distinctFrames, firstInertial, secondInertial,
          firstRepresents, secondRepresents, finiteLight, admissible,
          reexpresses, preserves, covariance, noPreference⟩

theorem established_inertial_kinematics_exposes_selected_semantics
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    context.SelectedInertialFrameSemanticsAt model :=
  established.1

theorem established_inertial_kinematics_exposes_complete_route
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    context.InertialFrameKinematicsRouteApplicableAt model := by
  obtain ⟨selected, direct⟩ := established
  obtain ⟨distinctFrames, firstInertial, secondInertial, firstRepresents,
      secondRepresents, finiteLight, admissible, reexpresses, preserves,
      covariance, noPreference⟩ := direct
  exact
    ⟨⟨selected, distinctFrames, firstInertial, secondInertial,
        firstRepresents, secondRepresents, finiteLight⟩,
      ⟨admissible, reexpresses, preserves⟩,
      covariance,
      fun _setup _transformation _covariance => noPreference⟩

theorem established_inertial_kinematics_exposes_distinct_frames
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    model.firstFrame ≠ model.secondFrame :=
  established.2.1

theorem established_inertial_kinematics_exposes_frame_setup
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    context.InertialFrameSetupAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1, established.2.2.2.2.2.2.1⟩

theorem established_inertial_kinematics_exposes_transformation
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    context.TransformationCalculationAt model :=
  ⟨established.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2.1,
    established.2.2.2.2.2.2.2.2.2.1⟩

theorem established_inertial_kinematics_exposes_law_covariance
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    context.LawCovarianceAt model :=
  established.2.2.2.2.2.2.2.2.2.2.1

theorem established_inertial_kinematics_exposes_no_preference_bridge
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    context.NoPreferredFrameBridgeAt model :=
  fun _setup _transformation _covariance =>
    established.2.2.2.2.2.2.2.2.2.2.2

theorem established_inertial_kinematics_excludes_selected_preference
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model) :
    model.noPreferredInertialFrameAt
      model.firstFrame model.secondFrame model.regime :=
  established.2.2.2.2.2.2.2.2.2.2.2

theorem established_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime}
    {theory : Theory}
    {world : World}
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (established : context.EstablishedInertialFrameKinematicsAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedInertialFrameKinematicsAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_inertial_kinematics_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime}
    {theory : Theory}
    {world : World}
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (grounded :
      context.TheoryModelGroundedInertialFrameKinematicsAt
        interpretation theory world model) :
    context.InertialFrameKinematicsRouteApplicableAt model :=
  context.established_inertial_kinematics_exposes_complete_route grounded.1

theorem grounded_inertial_kinematics_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime}
    {theory : Theory}
    {world : World}
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (grounded :
      context.TheoryModelGroundedInertialFrameKinematicsAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_inertial_kinematics_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      InertialFrameKinematicsInterpretation
        Theory World Frame Transformation Law Situation LightStructure Regime}
    {theory : Theory}
    {world : World}
    {model :
      InertialFrameKinematicsModel
        Frame Transformation Law Situation LightStructure Regime}
    (grounded :
      context.TheoryModelGroundedInertialFrameKinematicsAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails (inertialFrameTheoryAt theory model) claim ()) /\
        (context.toTheoryModelContext interpretation
          |>.trueIn (inertialFrameWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_inertial_kinematics_exposes_selected_semantics
        grounded.1,
      context.established_inertial_kinematics_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (inertialFrameTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (inertialFrameWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

end InertialFrameKinematicsContext

namespace InertialFrameKinematicsCountermodels

def emptySetupContext :
    InertialFrameKinematicsContext Unit Unit Unit Unit Unit Unit where
  selectedFirstFrame := ()
  selectedSecondFrame := ()
  selectedTransformation := ()
  selectedLaw := ()
  selectedSituation := ()
  selectedLightStructure := ()
  selectedRegime := ()
  inertialAt := fun _ _ => False
  admissibleAt := fun _ _ => True
  reexpressesAt := fun _ _ _ _ => True
  lawSatisfiedAt := fun _ _ _ => True
  representsAt := fun _ _ _ => True
  finiteLightStructureAt := fun _ _ => True
  preservesLightStructureAt := fun _ _ _ => True
  noPreferredInertialFrameAt := fun _ _ _ => False

def emptySetupModel := emptySetupContext.modelAt

theorem implication_valued_bridge_without_setup_is_not_applicable :
    emptySetupContext.TransformationCalculationAt emptySetupModel /\
      emptySetupContext.LawCovarianceAt emptySetupModel /\
        emptySetupContext.NoPreferredFrameBridgeAt emptySetupModel /\
          ¬emptySetupContext.InertialFrameKinematicsRouteApplicableAt
            emptySetupModel := by
  constructor
  · exact ⟨trivial, trivial, trivial⟩
  constructor
  · intro _ _ _ _ _
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  constructor
  · intro setup _ _
    exact (setup.2.1 rfl).elim
  · intro route
    exact route.1.2.1 rfl

/--
The transformation calculation, covariance law, and no-preference bridge can
all hold while the two-frame setup is empty. They therefore do not by
themselves exhibit an inhabited inertial-frame kinematics route.
-/
theorem
    implication_valued_bridge_without_setup_does_not_exhibit_nonvacuous_inertial_kinematics :
    emptySetupContext.TransformationCalculationAt emptySetupModel /\
      emptySetupContext.LawCovarianceAt emptySetupModel /\
        emptySetupContext.NoPreferredFrameBridgeAt emptySetupModel /\
          ¬emptySetupModel.NonvacuousInertialFrameKinematicsAt := by
  refine
    ⟨implication_valued_bridge_without_setup_is_not_applicable.1,
      implication_valued_bridge_without_setup_is_not_applicable.2.1,
      implication_valued_bridge_without_setup_is_not_applicable.2.2.1,
      ?_⟩
  simp [InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
    emptySetupModel, emptySetupContext, InertialFrameKinematicsContext.modelAt]

def completeRouteContext :
    InertialFrameKinematicsContext Bool Bool Bool Bool Bool Bool where
  selectedFirstFrame := false
  selectedSecondFrame := true
  selectedTransformation := false
  selectedLaw := false
  selectedSituation := false
  selectedLightStructure := false
  selectedRegime := false
  inertialAt := fun _ _ => True
  admissibleAt := fun _ _ => True
  reexpressesAt := fun _ _ _ _ => True
  lawSatisfiedAt := fun _ _ _ => True
  representsAt := fun _ _ _ => True
  finiteLightStructureAt := fun _ _ => True
  preservesLightStructureAt := fun _ _ _ => True
  noPreferredInertialFrameAt := fun _ _ _ => True

def completeRouteModel := completeRouteContext.modelAt

/-- The complete finite route, constructed without proposition rewriting. -/
def completeRoute :
    completeRouteContext.InertialFrameKinematicsRouteApplicableAt
      completeRouteModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ?_, trivial, trivial, trivial, trivial, trivial⟩
    intro framesEqual
    exact Bool.noConfusion framesEqual
  · exact ⟨trivial, trivial, trivial⟩
  · intro _transformation _firstFrame _secondFrame _admissible _reexpresses
    exact Iff.rfl
  · intro _setup _transformation _covariance
    trivial

theorem complete_route_context_establishes_inertial_frame_kinematics :
    completeRouteContext.EstablishedInertialFrameKinematicsAt
      completeRouteModel :=
  completeRouteContext.applicable_route_establishes_inertial_frame_kinematics
    completeRoute

/--
A complete shared route, established output, ordinary explanation, and the
same direct phenomenon do not manufacture a paper-local derivation.
-/
theorem
    complete_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completeRouteContext.EstablishedInertialFrameKinematicsAt
        completeRouteModel /\
      completeRouteContext.InertialFrameKinematicsRouteApplicableAt
          completeRouteModel /\
        completeRouteContext.RouteStructuralInertialFrameKinematicsExplanationAt
            completeRouteModel /\
          ((completeRouteContext.toSourceStructuralExplanationContext
              completeRouteModel () (fun _ : Unit => False))
            |>.phenomenonObtains completeRouteModel
              completeRouteModel.selectedFiniteLightInertialFrameKinematicsPhenomenon
                completeRouteModel.regime) /\
            ¬completeRouteContext.SourceStructuralInertialFrameKinematicsExplanationAt
              completeRouteModel () (fun _ : Unit => False) := by
  have ordinary :=
    completeRouteContext
      |>.applicable_route_realizes_structural_inertial_frame_kinematics_explanation
        completeRoute
  have phenomenon :
      (completeRouteContext.toSourceStructuralExplanationContext
          completeRouteModel () (fun _ : Unit => False))
        |>.phenomenonObtains completeRouteModel
          completeRouteModel.selectedFiniteLightInertialFrameKinematicsPhenomenon
            completeRouteModel.regime := by
    exact
      structural_explanation_entails_explained_phenomenon
        (completeRouteContext.toStructuralExplanationContext completeRouteModel)
        completeRouteModel
          completeRouteModel.selectedFiniteLightInertialFrameKinematicsPhenomenon
            completeRouteModel.regime ordinary
  refine
    ⟨complete_route_context_establishes_inertial_frame_kinematics,
      completeRoute, ordinary, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def collapsedSelectedFramesContext :=
  { completeRouteContext with selectedSecondFrame := false }

def collapsedSelectedFramesModel :=
  collapsedSelectedFramesContext.modelAt

theorem one_selected_frame_cannot_realize_the_two_frame_route :
    collapsedSelectedFramesModel.firstFrame =
        collapsedSelectedFramesModel.secondFrame /\
      collapsedSelectedFramesContext.TransformationCalculationAt
          collapsedSelectedFramesModel /\
        collapsedSelectedFramesContext.LawCovarianceAt
            collapsedSelectedFramesModel /\
          collapsedSelectedFramesModel.noPreferredInertialFrameAt
              collapsedSelectedFramesModel.firstFrame
              collapsedSelectedFramesModel.secondFrame
              collapsedSelectedFramesModel.regime /\
            (¬collapsedSelectedFramesContext.InertialFrameSetupAt
              collapsedSelectedFramesModel) /\
              ¬(collapsedSelectedFramesContext
                |>.InertialFrameKinematicsRouteApplicableAt
                  collapsedSelectedFramesModel) := by
  simp [collapsedSelectedFramesContext, collapsedSelectedFramesModel,
    completeRouteContext,
    InertialFrameKinematicsContext.TransformationCalculationAt,
    InertialFrameKinematicsContext.LawCovarianceAt,
    InertialFrameKinematicsModel.SelectedLawCovariant,
    InertialFrameKinematicsModel.toLawCovarianceContext,
    LawCovarianceContext.LawCovariant,
    InertialFrameKinematicsContext.InertialFrameSetupAt,
    InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
    InertialFrameKinematicsContext.InertialFrameKinematicsRouteApplicableAt,
    InertialFrameKinematicsContext.modelAt]

def preferredFrameClockRate (frame : Bool) : Nat :=
  if frame then 2 else 1

def covarianceAndLightWithPreferredFrameContext :=
  { completeRouteContext with
      noPreferredInertialFrameAt := fun first second _ =>
        preferredFrameClockRate first = preferredFrameClockRate second }

def covarianceAndLightWithPreferredFrameModel :=
  covarianceAndLightWithPreferredFrameContext.modelAt

theorem covariance_and_light_preservation_do_not_exclude_a_preferred_frame :
    covarianceAndLightWithPreferredFrameContext.InertialFrameSetupAt
        covarianceAndLightWithPreferredFrameModel /\
      covarianceAndLightWithPreferredFrameContext.TransformationCalculationAt
          covarianceAndLightWithPreferredFrameModel /\
        covarianceAndLightWithPreferredFrameContext.LawCovarianceAt
            covarianceAndLightWithPreferredFrameModel /\
          ¬(covarianceAndLightWithPreferredFrameModel
            |>.noPreferredInertialFrameAt
              covarianceAndLightWithPreferredFrameModel.firstFrame
              covarianceAndLightWithPreferredFrameModel.secondFrame
              covarianceAndLightWithPreferredFrameModel.regime) /\
            ¬(covarianceAndLightWithPreferredFrameContext
              |>.InertialFrameKinematicsRouteApplicableAt
                covarianceAndLightWithPreferredFrameModel) := by
  have covariance :
      covarianceAndLightWithPreferredFrameContext.LawCovarianceAt
        covarianceAndLightWithPreferredFrameModel := by
    intro _transformation _first _second _admissible _reexpression
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  refine ⟨?_, ?_, covariance, ?_, ?_⟩
  · simp [covarianceAndLightWithPreferredFrameContext,
      covarianceAndLightWithPreferredFrameModel, completeRouteContext,
      InertialFrameKinematicsContext.InertialFrameSetupAt,
      InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
      InertialFrameKinematicsContext.modelAt]
  · simp [covarianceAndLightWithPreferredFrameContext,
      covarianceAndLightWithPreferredFrameModel, completeRouteContext,
      InertialFrameKinematicsContext.TransformationCalculationAt,
      InertialFrameKinematicsContext.modelAt]
  · simp [covarianceAndLightWithPreferredFrameContext,
      covarianceAndLightWithPreferredFrameModel,
      completeRouteContext, InertialFrameKinematicsContext.modelAt,
      preferredFrameClockRate]
  · intro route
    have preferred := route.2.2.2 route.1 route.2.1 route.2.2.1
    have impossible : (1 : Nat) = 2 := preferred
    simp at impossible

def lightPreservingNoncovariantContext :=
  { completeRouteContext with
      lawSatisfiedAt := fun _ frame _ => frame = false }

def lightPreservingNoncovariantModel :=
  lightPreservingNoncovariantContext.modelAt

theorem light_structure_preservation_does_not_supply_law_covariance :
    lightPreservingNoncovariantContext.InertialFrameSetupAt
        lightPreservingNoncovariantModel /\
      lightPreservingNoncovariantContext.TransformationCalculationAt
          lightPreservingNoncovariantModel /\
        ¬lightPreservingNoncovariantContext.LawCovarianceAt
          lightPreservingNoncovariantModel := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lightPreservingNoncovariantContext,
      lightPreservingNoncovariantModel,
      completeRouteContext,
      InertialFrameKinematicsContext.InertialFrameSetupAt,
      InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
      InertialFrameKinematicsContext.modelAt]
  · simp [lightPreservingNoncovariantContext,
      lightPreservingNoncovariantModel,
      completeRouteContext,
      InertialFrameKinematicsContext.TransformationCalculationAt,
      InertialFrameKinematicsContext.modelAt]
  · intro covariance
    unfold InertialFrameKinematicsContext.LawCovarianceAt at covariance
    unfold InertialFrameKinematicsModel.SelectedLawCovariant at covariance
    unfold LawCovarianceContext.LawCovariant at covariance
    have incompatible := covariance false false true trivial trivial
    have impossible : true = false := incompatible.mp rfl
    exact Bool.noConfusion impossible

def transformedLightConeSpeed (transformation : Bool) : Nat :=
  if transformation then 2 else 1

def initialLightConeSpeed (lightStructure : Bool) : Nat :=
  if lightStructure then 1 else 2

def covariantWithoutLightPreservationContext :=
  { completeRouteContext with
      preservesLightStructureAt := fun transformation lightStructure _ =>
        transformedLightConeSpeed transformation =
          initialLightConeSpeed lightStructure }

def covariantWithoutLightPreservationModel :=
  covariantWithoutLightPreservationContext.modelAt

theorem law_covariance_and_reexpression_do_not_supply_light_preservation :
    covariantWithoutLightPreservationContext.InertialFrameSetupAt
        covariantWithoutLightPreservationModel /\
      covariantWithoutLightPreservationContext.LawCovarianceAt
          covariantWithoutLightPreservationModel /\
        covariantWithoutLightPreservationModel.admissibleAt
            covariantWithoutLightPreservationModel.transformation
            covariantWithoutLightPreservationModel.regime /\
          covariantWithoutLightPreservationModel.reexpressesAt
              covariantWithoutLightPreservationModel.transformation
              covariantWithoutLightPreservationModel.firstFrame
              covariantWithoutLightPreservationModel.secondFrame
              covariantWithoutLightPreservationModel.regime /\
            ¬covariantWithoutLightPreservationModel.preservesLightStructureAt
                covariantWithoutLightPreservationModel.transformation
                covariantWithoutLightPreservationModel.lightStructure
                covariantWithoutLightPreservationModel.regime /\
              ¬(covariantWithoutLightPreservationContext
                |>.TransformationCalculationAt
                  covariantWithoutLightPreservationModel) := by
  have covariance :
      covariantWithoutLightPreservationContext.LawCovarianceAt
        covariantWithoutLightPreservationModel := by
    intro _transformation _first _second _admissible _reexpression
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  refine ⟨?_, covariance, ?_, ?_, ?_, ?_⟩
  · simp [covariantWithoutLightPreservationContext,
      covariantWithoutLightPreservationModel, completeRouteContext,
      InertialFrameKinematicsContext.InertialFrameSetupAt,
      InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
      InertialFrameKinematicsContext.modelAt]
  · trivial
  · trivial
  · intro preservation
    have impossible : (1 : Nat) = 2 := preservation
    simp at impossible
  · intro transformation
    have impossible : (1 : Nat) = 2 := transformation.2.2
    simp at impossible

def noPreferenceConclusionOnlyContext :=
  { completeRouteContext with
      inertialAt := fun _ _ => False
      admissibleAt := fun _ _ => False
      reexpressesAt := fun _ _ _ _ => False
      finiteLightStructureAt := fun _ _ => False
      preservesLightStructureAt := fun _ _ _ => False }

def noPreferenceConclusionOnlyModel :=
  noPreferenceConclusionOnlyContext.modelAt

theorem no_preferred_frame_conclusion_does_not_reconstruct_the_route :
    noPreferenceConclusionOnlyModel.noPreferredInertialFrameAt
        noPreferenceConclusionOnlyModel.firstFrame
        noPreferenceConclusionOnlyModel.secondFrame
        noPreferenceConclusionOnlyModel.regime /\
      ¬(noPreferenceConclusionOnlyContext
          |>.InertialFrameKinematicsRouteApplicableAt
            noPreferenceConclusionOnlyModel) /\
        ¬(noPreferenceConclusionOnlyContext
          |>.EstablishedInertialFrameKinematicsAt
            noPreferenceConclusionOnlyModel) := by
  simp [noPreferenceConclusionOnlyContext,
    noPreferenceConclusionOnlyModel,
    completeRouteContext,
    InertialFrameKinematicsContext.EstablishedInertialFrameKinematicsAt,
    InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
    InertialFrameKinematicsContext.InertialFrameKinematicsRouteApplicableAt,
    InertialFrameKinematicsContext.InertialFrameSetupAt,
    InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
    InertialFrameKinematicsContext.modelAt]

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def declaredInterpretation :
    InertialFrameKinematicsInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesInertialFrameModel := fun _ _ => True
  inertialFrameModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredBoolInterpretation :
    InertialFrameKinematicsInterpretation
      TestTheory TestWorld Bool Bool Bool Bool Bool Bool where
  theoryUsesInertialFrameModel := fun _ _ => True
  inertialFrameModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingBoolInterpretation :
    InertialFrameKinematicsInterpretation
      TestTheory TestWorld Bool Bool Bool Bool Bool Bool where
  theoryUsesInertialFrameModel := fun _ _ => False
  inertialFrameModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem established_inertial_kinematics_does_not_supply_theory_model_grounding :
    completeRouteContext.EstablishedInertialFrameKinematicsAt
        completeRouteModel /\
      ¬completeRouteContext.TheoryModelGroundingAt
        rejectingBoolInterpretation .selected .selected completeRouteModel := by
  refine ⟨complete_route_context_establishes_inertial_frame_kinematics, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

def setupWithoutKinematicsOutputsContext :=
  { completeRouteContext with
      lawSatisfiedAt := fun law frame regime =>
        law = false /\ frame = false /\ regime = false
      preservesLightStructureAt := fun _ _ _ => False
      noPreferredInertialFrameAt := fun _ _ _ => False }

def setupWithoutKinematicsOutputsModel :=
  setupWithoutKinematicsOutputsContext.modelAt

def setupWithoutKinematicsOutputs :
    setupWithoutKinematicsOutputsContext.InertialFrameSetupAt
      setupWithoutKinematicsOutputsModel := by
  simp [setupWithoutKinematicsOutputsContext,
    setupWithoutKinematicsOutputsModel, completeRouteContext,
    InertialFrameKinematicsContext.InertialFrameSetupAt,
    InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
    InertialFrameKinematicsContext.modelAt]

private theorem setup_without_outputs_is_not_law_covariant :
    ¬setupWithoutKinematicsOutputsContext.LawCovarianceAt
      setupWithoutKinematicsOutputsModel := by
  intro covariance
  have mismatch := covariance false false true trivial trivial
  simp [setupWithoutKinematicsOutputsContext,
    setupWithoutKinematicsOutputsModel, completeRouteContext,
    InertialFrameKinematicsModel.toLawCovarianceContext,
    InertialFrameKinematicsContext.modelAt] at mismatch

def groundingWithoutTechnicalRoute :
    setupWithoutKinematicsOutputsContext.TheoryModelGroundingAt
      declaredBoolInterpretation .selected .selected
        setupWithoutKinematicsOutputsModel := by
  apply setupWithoutKinematicsOutputsContext
    |>.theory_model_inputs_establish_grounding declaredBoolInterpretation
  · rfl
  · exact setupWithoutKinematicsOutputs
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_requires_inertial_frame_setup :
    ¬emptySetupContext.TheoryModelGroundingAt
      declaredInterpretation .selected .selected emptySetupModel := by
  intro grounding
  have setup : emptySetupContext.InertialFrameSetupAt emptySetupModel :=
    grounding.1.1.2.2.1
  exact setup.2.1 rfl

theorem theory_model_grounding_does_not_supply_kinematics_outputs :
    setupWithoutKinematicsOutputsContext.TheoryModelGroundingAt
        declaredBoolInterpretation .selected .selected
          setupWithoutKinematicsOutputsModel /\
      ¬setupWithoutKinematicsOutputsContext.TransformationCalculationAt
          setupWithoutKinematicsOutputsModel /\
        ¬setupWithoutKinematicsOutputsContext.LawCovarianceAt
            setupWithoutKinematicsOutputsModel /\
          ¬setupWithoutKinematicsOutputsModel.noPreferredInertialFrameAt
            setupWithoutKinematicsOutputsModel.firstFrame
            setupWithoutKinematicsOutputsModel.secondFrame
            setupWithoutKinematicsOutputsModel.regime := by
  refine ⟨groundingWithoutTechnicalRoute, ?_,
    setup_without_outputs_is_not_law_covariant, ?_⟩
  · intro transformation
    exact transformation.2.2
  · simp [setupWithoutKinematicsOutputsModel,
      setupWithoutKinematicsOutputsContext, completeRouteContext,
      InertialFrameKinematicsContext.modelAt]

theorem theory_model_grounding_does_not_supply_inertial_kinematics :
    setupWithoutKinematicsOutputsContext.TheoryModelGroundingAt
        declaredBoolInterpretation .selected .selected
          setupWithoutKinematicsOutputsModel /\
      ¬setupWithoutKinematicsOutputsContext.InertialFrameKinematicsRouteApplicableAt
        setupWithoutKinematicsOutputsModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact theory_model_grounding_does_not_supply_kinematics_outputs.2.1 route.2.1

theorem
    theory_model_grounding_does_not_supply_nonvacuous_or_established_inertial_kinematics :
    setupWithoutKinematicsOutputsContext.TheoryModelGroundingAt
        declaredBoolInterpretation .selected .selected
          setupWithoutKinematicsOutputsModel /\
      ¬setupWithoutKinematicsOutputsModel.NonvacuousInertialFrameKinematicsAt /\
        ¬setupWithoutKinematicsOutputsContext.EstablishedInertialFrameKinematicsAt
          setupWithoutKinematicsOutputsModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact theory_model_grounding_does_not_supply_kinematics_outputs.2.1
      ⟨direct.2.2.2.2.2.2.1, direct.2.2.2.2.2.2.2.1,
        direct.2.2.2.2.2.2.2.2.1⟩
  · intro established
    exact theory_model_grounding_does_not_supply_kinematics_outputs.2.1
      ⟨established.2.2.2.2.2.2.2.1,
        established.2.2.2.2.2.2.2.2.1,
        established.2.2.2.2.2.2.2.2.2.1⟩

/-- Distinguishable selected indices and relation families for retention tests. -/
def selectedSemanticsContext :
    InertialFrameKinematicsContext Bool Bool Bool Bool Bool Bool where
  selectedFirstFrame := false
  selectedSecondFrame := true
  selectedTransformation := false
  selectedLaw := false
  selectedSituation := false
  selectedLightStructure := false
  selectedRegime := false
  inertialAt := fun _frame regime => regime = false
  admissibleAt := fun transformation regime =>
    transformation = false /\ regime = false
  reexpressesAt := fun transformation first second regime =>
    transformation = false /\ first = false /\ second = true /\
      regime = false
  lawSatisfiedAt := fun law frame regime =>
    regime = false /\ (law = false \/ frame = false)
  representsAt := fun _frame situation regime =>
    situation = false /\ regime = false
  finiteLightStructureAt := fun light regime =>
    light = false /\ regime = false
  preservesLightStructureAt := fun transformation light regime =>
    transformation = false /\ light = false /\ regime = false
  noPreferredInertialFrameAt := fun first second regime =>
    first = false /\ second = true /\ regime = false

def selectedSemanticsModel := selectedSemanticsContext.modelAt

def changedFirstFrameModel :=
  { selectedSemanticsModel with firstFrame := true }

def changedSecondFrameModel :=
  { selectedSemanticsModel with secondFrame := false }

def changedTransformationModel :=
  { selectedSemanticsModel with transformation := true }

def changedLawModel :=
  { selectedSemanticsModel with law := true }

def changedSituationModel :=
  { selectedSemanticsModel with situation := true }

def changedLightStructureModel :=
  { selectedSemanticsModel with lightStructure := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedInertialRelationModel :=
  { selectedSemanticsModel with inertialAt := fun _ _ => False }

def changedAdmissibilityRelationModel :=
  { selectedSemanticsModel with admissibleAt := fun _ _ => False }

def changedReexpressionRelationModel :=
  { selectedSemanticsModel with reexpressesAt := fun _ _ _ _ => False }

def changedLawSatisfactionRelationModel :=
  { selectedSemanticsModel with lawSatisfiedAt := fun _ frame _ => frame = false }

def changedRepresentationRelationModel :=
  { selectedSemanticsModel with representsAt := fun _ _ _ => False }

def changedFiniteLightRelationModel :=
  { selectedSemanticsModel with finiteLightStructureAt := fun _ _ => False }

def changedLightPreservationModel :=
  { selectedSemanticsModel with
      preservesLightStructureAt := fun _ _ _ => False }

def changedNoPreferenceRelationModel :=
  { selectedSemanticsModel with
      noPreferredInertialFrameAt := fun _ _ _ => False }

inductive SelectedInertialFrameKinematicsIndex where
  | firstFrame
  | secondFrame
  | transformation
  | law
  | situation
  | lightStructure
  | regime
deriving DecidableEq, Repr

def mutateSelectedInertialFrameKinematicsIndex :
    SelectedInertialFrameKinematicsIndex ->
      InertialFrameKinematicsModel Bool Bool Bool Bool Bool Bool
  | .firstFrame => changedFirstFrameModel
  | .secondFrame => changedSecondFrameModel
  | .transformation => changedTransformationModel
  | .law => changedLawModel
  | .situation => changedSituationModel
  | .lightStructure => changedLightStructureModel
  | .regime => changedRegimeModel

inductive InertialFrameKinematicsRetainedFamily where
  | inertialAt
  | admissibleAt
  | reexpressesAt
  | lawSatisfiedAt
  | representsAt
  | finiteLightStructureAt
  | preservesLightStructureAt
  | noPreferredInertialFrameAt
deriving DecidableEq, Repr

def mutateInertialFrameKinematicsRetainedFamily :
    InertialFrameKinematicsRetainedFamily ->
      InertialFrameKinematicsModel Bool Bool Bool Bool Bool Bool
  | .inertialAt => changedInertialRelationModel
  | .admissibleAt => changedAdmissibilityRelationModel
  | .reexpressesAt => changedReexpressionRelationModel
  | .lawSatisfiedAt => changedLawSatisfactionRelationModel
  | .representsAt => changedRepresentationRelationModel
  | .finiteLightStructureAt => changedFiniteLightRelationModel
  | .preservesLightStructureAt => changedLightPreservationModel
  | .noPreferredInertialFrameAt => changedNoPreferenceRelationModel

theorem selected_semantics_model_has_nonvacuous_distinct_inertial_frame_route :
    selectedSemanticsContext.EstablishedInertialFrameKinematicsAt
        selectedSemanticsModel /\
      selectedSemanticsModel.firstFrame ≠ selectedSemanticsModel.secondFrame /\
      selectedSemanticsContext.TransformationCalculationAt
          selectedSemanticsModel /\
        selectedSemanticsContext.LawCovarianceAt selectedSemanticsModel /\
          selectedSemanticsModel.noPreferredInertialFrameAt
            selectedSemanticsModel.firstFrame
            selectedSemanticsModel.secondFrame
            selectedSemanticsModel.regime := by
  simp [
    InertialFrameKinematicsContext.EstablishedInertialFrameKinematicsAt,
    InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
    InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
    InertialFrameKinematicsContext.TransformationCalculationAt,
    InertialFrameKinematicsContext.LawCovarianceAt,
    InertialFrameKinematicsModel.SelectedLawCovariant,
    InertialFrameKinematicsModel.toLawCovarianceContext,
    LawCovarianceContext.LawCovariant,
    selectedSemanticsModel, selectedSemanticsContext,
    InertialFrameKinematicsContext.modelAt]

private theorem changed_law_index_is_not_covariant :
    ¬selectedSemanticsContext.LawCovarianceAt changedLawModel := by
  intro covariance
  have mismatch :=
    covariance false false true
      (by simp [changedLawModel, selectedSemanticsModel,
        selectedSemanticsContext, InertialFrameKinematicsContext.modelAt,
        InertialFrameKinematicsModel.toLawCovarianceContext])
      (by simp [changedLawModel, selectedSemanticsModel,
        selectedSemanticsContext, InertialFrameKinematicsContext.modelAt,
        InertialFrameKinematicsModel.toLawCovarianceContext])
  simp [changedLawModel, selectedSemanticsModel, selectedSemanticsContext,
    InertialFrameKinematicsContext.modelAt,
    InertialFrameKinematicsModel.toLawCovarianceContext] at mismatch

private theorem changed_law_satisfaction_relation_is_not_covariant :
    ¬selectedSemanticsContext.LawCovarianceAt
      changedLawSatisfactionRelationModel := by
  intro covariance
  have mismatch :=
    covariance false false true
      (by simp [changedLawSatisfactionRelationModel, selectedSemanticsModel,
        selectedSemanticsContext, InertialFrameKinematicsContext.modelAt,
        InertialFrameKinematicsModel.toLawCovarianceContext])
      (by simp [changedLawSatisfactionRelationModel, selectedSemanticsModel,
        selectedSemanticsContext, InertialFrameKinematicsContext.modelAt,
        InertialFrameKinematicsModel.toLawCovarianceContext])
  simp [changedLawSatisfactionRelationModel, selectedSemanticsModel,
    selectedSemanticsContext, InertialFrameKinematicsContext.modelAt,
    InertialFrameKinematicsModel.toLawCovarianceContext]
    at mismatch

theorem direct_model_realizes_nonvacuous_inertial_frame_kinematics :
    selectedSemanticsModel.NonvacuousInertialFrameKinematicsAt :=
  selectedSemanticsContext
    |>.established_inertial_kinematics_exhibits_nonvacuous_inertial_frame_kinematics
      selected_semantics_model_has_nonvacuous_distinct_inertial_frame_route.1

theorem all_seven_inertial_frame_indices_change_direct_semantics
    (index : SelectedInertialFrameKinematicsIndex) :
    selectedSemanticsModel.NonvacuousInertialFrameKinematicsAt /\
      ¬((mutateSelectedInertialFrameKinematicsIndex index)
        |>.NonvacuousInertialFrameKinematicsAt) := by
  refine ⟨direct_model_realizes_nonvacuous_inertial_frame_kinematics, ?_⟩
  cases index with
  | firstFrame =>
      simp [mutateSelectedInertialFrameKinematicsIndex,
        changedFirstFrameModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | secondFrame =>
      simp [mutateSelectedInertialFrameKinematicsIndex,
        changedSecondFrameModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | transformation =>
      simp [mutateSelectedInertialFrameKinematicsIndex,
        changedTransformationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | law =>
      intro direct
      obtain ⟨_, _, _, _, _, _, _, _, _, covariance, _⟩ := direct
      exact changed_law_index_is_not_covariant covariance
  | situation =>
      simp [mutateSelectedInertialFrameKinematicsIndex,
        changedSituationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | lightStructure =>
      simp [mutateSelectedInertialFrameKinematicsIndex,
        changedLightStructureModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | regime =>
      simp [mutateSelectedInertialFrameKinematicsIndex,
        changedRegimeModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]

theorem all_eight_inertial_frame_relation_families_change_direct_semantics
    (family : InertialFrameKinematicsRetainedFamily) :
    selectedSemanticsModel.NonvacuousInertialFrameKinematicsAt /\
      ¬((mutateInertialFrameKinematicsRetainedFamily family)
        |>.NonvacuousInertialFrameKinematicsAt) := by
  refine ⟨direct_model_realizes_nonvacuous_inertial_frame_kinematics, ?_⟩
  cases family with
  | inertialAt =>
      simp [mutateInertialFrameKinematicsRetainedFamily,
        changedInertialRelationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | admissibleAt =>
      simp [mutateInertialFrameKinematicsRetainedFamily,
        changedAdmissibilityRelationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | reexpressesAt =>
      simp [mutateInertialFrameKinematicsRetainedFamily,
        changedReexpressionRelationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | lawSatisfiedAt =>
      intro direct
      obtain ⟨_, _, _, _, _, _, _, _, _, covariance, _⟩ := direct
      exact changed_law_satisfaction_relation_is_not_covariant covariance
  | representsAt =>
      simp [mutateInertialFrameKinematicsRetainedFamily,
        changedRepresentationRelationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | finiteLightStructureAt =>
      simp [mutateInertialFrameKinematicsRetainedFamily,
        changedFiniteLightRelationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | preservesLightStructureAt =>
      simp [mutateInertialFrameKinematicsRetainedFamily,
        changedLightPreservationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]
  | noPreferredInertialFrameAt =>
      simp [mutateInertialFrameKinematicsRetainedFamily,
        changedNoPreferenceRelationModel,
        InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
        selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt]

theorem all_seven_selected_inertial_frame_indices_are_semantically_active :
    (selectedSemanticsModel.firstFrame ≠
        selectedSemanticsModel.secondFrame /\
      (¬(changedFirstFrameModel.firstFrame ≠
        changedFirstFrameModel.secondFrame)) /\
      ¬(changedSecondFrameModel.firstFrame ≠
        changedSecondFrameModel.secondFrame)) /\
    (selectedSemanticsContext.TransformationCalculationAt
        selectedSemanticsModel /\
      ¬selectedSemanticsContext.TransformationCalculationAt
        changedTransformationModel) /\
    (selectedSemanticsContext.LawCovarianceAt selectedSemanticsModel /\
      ¬selectedSemanticsContext.LawCovarianceAt changedLawModel) /\
    (selectedSemanticsModel.representsAt selectedSemanticsModel.firstFrame
        selectedSemanticsModel.situation selectedSemanticsModel.regime /\
      ¬changedSituationModel.representsAt changedSituationModel.firstFrame
        changedSituationModel.situation changedSituationModel.regime) /\
    (selectedSemanticsModel.finiteLightStructureAt
        selectedSemanticsModel.lightStructure selectedSemanticsModel.regime /\
      ¬changedLightStructureModel.finiteLightStructureAt
        changedLightStructureModel.lightStructure
        changedLightStructureModel.regime) /\
    (selectedSemanticsModel.inertialAt selectedSemanticsModel.firstFrame
        selectedSemanticsModel.regime /\
      ¬changedRegimeModel.inertialAt changedRegimeModel.firstFrame
        changedRegimeModel.regime) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [changedFirstFrameModel, changedSecondFrameModel,
      selectedSemanticsModel, selectedSemanticsContext,
      InertialFrameKinematicsContext.modelAt]
  · simp [InertialFrameKinematicsContext.TransformationCalculationAt,
      changedTransformationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · exact
      ⟨selected_semantics_model_has_nonvacuous_distinct_inertial_frame_route
          |>.2.2.2.1,
        changed_law_index_is_not_covariant⟩
  · simp [changedSituationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · simp [changedLightStructureModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]

theorem all_eight_inertial_frame_relations_change_route_used_semantics :
    (selectedSemanticsModel.inertialAt selectedSemanticsModel.firstFrame
        selectedSemanticsModel.regime /\
      ¬changedInertialRelationModel.inertialAt
        changedInertialRelationModel.firstFrame
        changedInertialRelationModel.regime) /\
    (selectedSemanticsModel.admissibleAt selectedSemanticsModel.transformation
        selectedSemanticsModel.regime /\
      ¬changedAdmissibilityRelationModel.admissibleAt
        changedAdmissibilityRelationModel.transformation
        changedAdmissibilityRelationModel.regime) /\
    (selectedSemanticsModel.reexpressesAt selectedSemanticsModel.transformation
        selectedSemanticsModel.firstFrame selectedSemanticsModel.secondFrame
        selectedSemanticsModel.regime /\
      ¬changedReexpressionRelationModel.reexpressesAt
        changedReexpressionRelationModel.transformation
        changedReexpressionRelationModel.firstFrame
        changedReexpressionRelationModel.secondFrame
        changedReexpressionRelationModel.regime) /\
    (selectedSemanticsContext.LawCovarianceAt selectedSemanticsModel /\
      ¬selectedSemanticsContext.LawCovarianceAt
        changedLawSatisfactionRelationModel) /\
    (selectedSemanticsModel.representsAt selectedSemanticsModel.firstFrame
        selectedSemanticsModel.situation selectedSemanticsModel.regime /\
      ¬changedRepresentationRelationModel.representsAt
        changedRepresentationRelationModel.firstFrame
        changedRepresentationRelationModel.situation
        changedRepresentationRelationModel.regime) /\
    (selectedSemanticsModel.finiteLightStructureAt
        selectedSemanticsModel.lightStructure selectedSemanticsModel.regime /\
      ¬changedFiniteLightRelationModel.finiteLightStructureAt
        changedFiniteLightRelationModel.lightStructure
        changedFiniteLightRelationModel.regime) /\
    (selectedSemanticsModel.preservesLightStructureAt
        selectedSemanticsModel.transformation
        selectedSemanticsModel.lightStructure selectedSemanticsModel.regime /\
      ¬changedLightPreservationModel.preservesLightStructureAt
        changedLightPreservationModel.transformation
        changedLightPreservationModel.lightStructure
        changedLightPreservationModel.regime) /\
    (selectedSemanticsModel.noPreferredInertialFrameAt
        selectedSemanticsModel.firstFrame selectedSemanticsModel.secondFrame
        selectedSemanticsModel.regime /\
      ¬changedNoPreferenceRelationModel.noPreferredInertialFrameAt
        changedNoPreferenceRelationModel.firstFrame
        changedNoPreferenceRelationModel.secondFrame
        changedNoPreferenceRelationModel.regime) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [changedInertialRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · simp [changedAdmissibilityRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · simp [changedReexpressionRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · exact
      ⟨selected_semantics_model_has_nonvacuous_distinct_inertial_frame_route
          |>.2.2.2.1,
        changed_law_satisfaction_relation_is_not_covariant⟩
  · simp [changedRepresentationRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · simp [changedFiniteLightRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · simp [changedLightPreservationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]
  · simp [changedNoPreferenceRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, InertialFrameKinematicsContext.modelAt]

theorem selected_inertial_frame_indices_are_distinct :
    changedFirstFrameModel ≠ selectedSemanticsModel /\
      changedSecondFrameModel ≠ selectedSemanticsModel /\
        changedTransformationModel ≠ selectedSemanticsModel /\
          changedLawModel ≠ selectedSemanticsModel /\
            changedSituationModel ≠ selectedSemanticsModel /\
              changedLightStructureModel ≠ selectedSemanticsModel /\
                changedRegimeModel ≠ selectedSemanticsModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro equality
  · exact Bool.noConfusion
      (congrArg InertialFrameKinematicsModel.firstFrame equality)
  · exact Bool.noConfusion
      (congrArg InertialFrameKinematicsModel.secondFrame equality)
  · exact Bool.noConfusion
      (congrArg InertialFrameKinematicsModel.transformation equality)
  · exact Bool.noConfusion
      (congrArg InertialFrameKinematicsModel.law equality)
  · exact Bool.noConfusion
      (congrArg InertialFrameKinematicsModel.situation equality)
  · exact Bool.noConfusion
      (congrArg InertialFrameKinematicsModel.lightStructure equality)
  · exact Bool.noConfusion
      (congrArg InertialFrameKinematicsModel.regime equality)

private theorem changed_relation_is_not_selected
    (changed :
      InertialFrameKinematicsModel Bool Bool Bool Bool Bool Bool)
    (observe :
      InertialFrameKinematicsModel Bool Bool Bool Bool Bool Bool -> Prop)
    (selectedTrue : observe selectedSemanticsModel)
    (changedFalse : ¬observe changed) :
    ¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt changed := by
  intro selected
  have observed := congrArg observe selected
  exact changedFalse (Eq.mp observed.symm selectedTrue)

theorem selected_inertial_frame_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
        changedInertialRelationModel) /\
      (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedAdmissibilityRelationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
            changedReexpressionRelationModel) /\
          (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
              changedLawSatisfactionRelationModel) /\
            (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
                changedRepresentationRelationModel) /\
              (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
                  changedFiniteLightRelationModel) /\
                (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
                    changedLightPreservationModel) /\
                  (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
                    changedNoPreferenceRelationModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact changed_relation_is_not_selected changedInertialRelationModel
      (fun model => model.inertialAt false false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedInertialRelationModel])
  · exact changed_relation_is_not_selected changedAdmissibilityRelationModel
      (fun model => model.admissibleAt false false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedAdmissibilityRelationModel])
  · exact changed_relation_is_not_selected changedReexpressionRelationModel
      (fun model => model.reexpressesAt false false true false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedReexpressionRelationModel])
  · exact changed_relation_is_not_selected
      changedLawSatisfactionRelationModel
      (fun model => model.lawSatisfiedAt false true false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedLawSatisfactionRelationModel])
  · exact changed_relation_is_not_selected changedRepresentationRelationModel
      (fun model => model.representsAt false false false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedRepresentationRelationModel])
  · exact changed_relation_is_not_selected changedFiniteLightRelationModel
      (fun model => model.finiteLightStructureAt false false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedFiniteLightRelationModel])
  · exact changed_relation_is_not_selected changedLightPreservationModel
      (fun model => model.preservesLightStructureAt false false false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedLightPreservationModel])
  · exact changed_relation_is_not_selected changedNoPreferenceRelationModel
      (fun model => model.noPreferredInertialFrameAt false true false)
      (by simp [selectedSemanticsModel, selectedSemanticsContext,
        InertialFrameKinematicsContext.modelAt])
      (by simp [changedNoPreferenceRelationModel])

theorem selected_inertial_frame_model_retains_every_component :
    (changedFirstFrameModel ≠ selectedSemanticsModel /\
      changedSecondFrameModel ≠ selectedSemanticsModel /\
        changedTransformationModel ≠ selectedSemanticsModel /\
          changedLawModel ≠ selectedSemanticsModel /\
            changedSituationModel ≠ selectedSemanticsModel /\
              changedLightStructureModel ≠ selectedSemanticsModel /\
                changedRegimeModel ≠ selectedSemanticsModel) /\
      ((¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedInertialRelationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedAdmissibilityRelationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedReexpressionRelationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedLawSatisfactionRelationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedRepresentationRelationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedFiniteLightRelationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedLightPreservationModel) /\
        (¬selectedSemanticsContext.SelectedInertialFrameSemanticsAt
          changedNoPreferenceRelationModel)) :=
  ⟨selected_inertial_frame_indices_are_distinct,
    selected_inertial_frame_relations_are_not_semantically_inert⟩

inductive PhysicalInertialFrame where
  | einsteinRestFrame
  | einsteinMovingFrame
  | minkowskiTimeAxis
  | minkowskiBoostedAxis
deriving DecidableEq

inductive PhysicalInertialTransformation where
  | synchronizedLorentzBoost
  | hyperbolicSpacetimeRotation
deriving DecidableEq

inductive PhysicalInertialLaw where
  | maxwellLightPropagation
  | invariantSpacetimeInterval
deriving DecidableEq

inductive PhysicalInertialSituation where
  | sharedLightEmission
  | sharedSpacetimeEventPair
deriving DecidableEq

inductive PhysicalFiniteLightStructure where
  | invariantLightSphere
  | minkowskiNullCone
deriving DecidableEq

inductive PhysicalInertialRegime where
  | synchronizedMovingCoordinates
  | fourDimensionalSpacetime
deriving DecidableEq

def physicalEinsteinInertialContext :
    InertialFrameKinematicsContext
      PhysicalInertialFrame PhysicalInertialTransformation
      PhysicalInertialLaw PhysicalInertialSituation
      PhysicalFiniteLightStructure PhysicalInertialRegime where
  selectedFirstFrame := .einsteinRestFrame
  selectedSecondFrame := .einsteinMovingFrame
  selectedTransformation := .synchronizedLorentzBoost
  selectedLaw := .maxwellLightPropagation
  selectedSituation := .sharedLightEmission
  selectedLightStructure := .invariantLightSphere
  selectedRegime := .synchronizedMovingCoordinates
  inertialAt := fun frame regime =>
    match frame, regime with
    | .einsteinRestFrame, .synchronizedMovingCoordinates => True
    | .einsteinMovingFrame, .synchronizedMovingCoordinates => True
    | .minkowskiTimeAxis, .fourDimensionalSpacetime => True
    | .minkowskiBoostedAxis, .fourDimensionalSpacetime => True
    | _, _ => False
  admissibleAt := fun transformation regime =>
    match transformation, regime with
    | .synchronizedLorentzBoost, .synchronizedMovingCoordinates => True
    | .hyperbolicSpacetimeRotation, .fourDimensionalSpacetime => True
    | _, _ => False
  reexpressesAt := fun transformation first second regime =>
    match transformation, first, second, regime with
    | .synchronizedLorentzBoost, .einsteinRestFrame,
        .einsteinMovingFrame, .synchronizedMovingCoordinates => True
    | .hyperbolicSpacetimeRotation, .minkowskiTimeAxis,
        .minkowskiBoostedAxis, .fourDimensionalSpacetime => True
    | _, _, _, _ => False
  lawSatisfiedAt := fun _ _ _ => True
  representsAt := fun frame situation regime =>
    match frame, situation, regime with
    | .einsteinRestFrame, .sharedLightEmission,
        .synchronizedMovingCoordinates => True
    | .einsteinMovingFrame, .sharedLightEmission,
        .synchronizedMovingCoordinates => True
    | .minkowskiTimeAxis, .sharedSpacetimeEventPair,
        .fourDimensionalSpacetime => True
    | .minkowskiBoostedAxis, .sharedSpacetimeEventPair,
        .fourDimensionalSpacetime => True
    | _, _, _ => False
  finiteLightStructureAt := fun light regime =>
    match light, regime with
    | .invariantLightSphere, .synchronizedMovingCoordinates => True
    | .minkowskiNullCone, .fourDimensionalSpacetime => True
    | _, _ => False
  preservesLightStructureAt := fun transformation light regime =>
    match transformation, light, regime with
    | .synchronizedLorentzBoost, .invariantLightSphere,
        .synchronizedMovingCoordinates => True
    | .hyperbolicSpacetimeRotation, .minkowskiNullCone,
        .fourDimensionalSpacetime => True
    | _, _, _ => False
  noPreferredInertialFrameAt := fun first second regime =>
    match first, second, regime with
    | .einsteinRestFrame, .einsteinMovingFrame,
        .synchronizedMovingCoordinates => True
    | .minkowskiTimeAxis, .minkowskiBoostedAxis,
        .fourDimensionalSpacetime => True
    | _, _, _ => False

def physicalEinsteinInertialModel :=
  physicalEinsteinInertialContext.modelAt

def physicalCoincidentInertialFrameContext :
    InertialFrameKinematicsContext
      PhysicalInertialFrame PhysicalInertialTransformation
      PhysicalInertialLaw PhysicalInertialSituation
      PhysicalFiniteLightStructure PhysicalInertialRegime :=
  { physicalEinsteinInertialContext with
    selectedSecondFrame := .einsteinRestFrame }

def physicalCoincidentInertialFrameModel :=
  physicalCoincidentInertialFrameContext.modelAt

def physicalTransformationWithoutLightPreservationContext :=
  { physicalEinsteinInertialContext with
    preservesLightStructureAt := fun transformation light regime =>
      match transformation, light, regime with
      | .hyperbolicSpacetimeRotation, .minkowskiNullCone,
          .fourDimensionalSpacetime => True
      | _, _, _ => False }

def physicalTransformationWithoutLightPreservationModel :=
  physicalTransformationWithoutLightPreservationContext.modelAt

def physicalCovarianceWithPreferredFrameContext :=
  { physicalEinsteinInertialContext with
    noPreferredInertialFrameAt := fun first second regime =>
      match first, second, regime with
      | .minkowskiTimeAxis, .minkowskiBoostedAxis,
          .fourDimensionalSpacetime => True
      | _, _, _ => False }

def physicalCovarianceWithPreferredFrameModel :=
  physicalCovarianceWithPreferredFrameContext.modelAt

def minkowskiNullConeControlContext :
    InertialFrameKinematicsContext
      PhysicalInertialFrame PhysicalInertialTransformation
      PhysicalInertialLaw PhysicalInertialSituation
      PhysicalFiniteLightStructure PhysicalInertialRegime :=
  { physicalEinsteinInertialContext with
    selectedFirstFrame := .minkowskiTimeAxis
    selectedSecondFrame := .minkowskiBoostedAxis
    selectedTransformation := .hyperbolicSpacetimeRotation
    selectedLaw := .invariantSpacetimeInterval
    selectedSituation := .sharedSpacetimeEventPair
    selectedLightStructure := .minkowskiNullCone
    selectedRegime := .fourDimensionalSpacetime }

def minkowskiNullConeControlModel :=
  minkowskiNullConeControlContext.modelAt

theorem
    inertial_kinematics_distinguishes_frames_boosts_light_cones_preference_and_controls :
    physicalEinsteinInertialModel.firstFrame ≠
        physicalEinsteinInertialModel.secondFrame ∧
      physicalEinsteinInertialModel.transformation ≠
          minkowskiNullConeControlModel.transformation ∧
        physicalEinsteinInertialModel.law ≠
            minkowskiNullConeControlModel.law ∧
          physicalEinsteinInertialModel.lightStructure ≠
              minkowskiNullConeControlModel.lightStructure ∧
            ¬physicalCoincidentInertialFrameModel.NonvacuousInertialFrameKinematicsAt ∧
              physicalTransformationWithoutLightPreservationModel.admissibleAt
                  .synchronizedLorentzBoost .synchronizedMovingCoordinates ∧
                ¬physicalTransformationWithoutLightPreservationModel.preservesLightStructureAt
                    .synchronizedLorentzBoost .invariantLightSphere
                      .synchronizedMovingCoordinates ∧
                  ¬physicalCovarianceWithPreferredFrameModel.noPreferredInertialFrameAt
                      .einsteinRestFrame .einsteinMovingFrame
                        .synchronizedMovingCoordinates ∧
                    ¬physicalCovarianceWithPreferredFrameModel.NonvacuousInertialFrameKinematicsAt ∧
                      physicalEinsteinInertialContext.EstablishedInertialFrameKinematicsAt
                          physicalEinsteinInertialModel ∧
                        minkowskiNullConeControlContext.EstablishedInertialFrameKinematicsAt
                            minkowskiNullConeControlModel := by
  simp [physicalEinsteinInertialModel, minkowskiNullConeControlModel,
    physicalCoincidentInertialFrameModel,
    physicalTransformationWithoutLightPreservationModel,
    physicalCovarianceWithPreferredFrameModel,
    physicalEinsteinInertialContext, minkowskiNullConeControlContext,
    physicalCoincidentInertialFrameContext,
    physicalTransformationWithoutLightPreservationContext,
    physicalCovarianceWithPreferredFrameContext,
    InertialFrameKinematicsContext.EstablishedInertialFrameKinematicsAt,
    InertialFrameKinematicsContext.SelectedInertialFrameSemanticsAt,
    InertialFrameKinematicsModel.NonvacuousInertialFrameKinematicsAt,
    InertialFrameKinematicsModel.SelectedLawCovariant,
    InertialFrameKinematicsModel.toLawCovarianceContext,
    PhysicsLogic.Philosophy.Covariance.LawCovarianceContext.LawCovariant,
    InertialFrameKinematicsContext.modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalInertialSource where
  | einstein1905
  | minkowski1908
deriving DecidableEq, Repr

inductive PhysicalInertialDerivation where
  | operationalSynchronizationAndLorentzTransformation
  | finiteSpeedHyperboloidAndWorldGeometry
deriving DecidableEq, Repr

inductive PhysicalInertialSourceBranch where
  | einsteinRoundTripSynchronization
  | einsteinLorentzCoordinateTransformation
  | einsteinRelativeSimultaneity
  | einsteinRodAndClockReadout
  | einsteinVelocityComposition
  | minkowskiUpperHyperboloid
  | minkowskiNullAndTimelikeIntervals
  | minkowskiMichelsonAndWorldPostulate
  | minkowskiQualifiedGravityAnalogy
deriving DecidableEq, Repr

inductive PhysicalInertialScopeClaim where
  | operationalSynchronizationFixesDistantClock
  | finiteLightPostulatesSupportLorentzKinematics
  | finiteSpeedQuadraticFormPreservesWorldGeometry
  | michelsonEvidenceMotivatesWorldPostulate
  | universalSpacetimeValidityRemainsExpectation
  | nullExperimentAloneDerivesWorldPostulate
  | lightConePreservationAloneFixesCoordinateScale
  | measuredRodContractionIsAbsoluteDeformation
  | finiteLightKinematicsDerivesGravitationalDynamics
  | june1905ArticleDerivesMassEnergyEquivalence
  | qualifiedGravityAnalogyEstablishesUniversalGravitation
  | preferredEtherFrameIsExperimentallyEstablished
deriving DecidableEq, Repr

/-- Proof-free value witnesses for the two different historical derivations. -/
structure PhysicalInertialSourceReadout where
  source : PhysicalInertialSource
  derivation : PhysicalInertialDerivation
  branch : PhysicalInertialSourceBranch
  model :
    InertialFrameKinematicsModel
      PhysicalInertialFrame PhysicalInertialTransformation
        PhysicalInertialLaw PhysicalInertialSituation
          PhysicalFiniteLightStructure PhysicalInertialRegime
  emissionTimeValue : Real
  reflectionTimeValue : Real
  returnTimeValue : Real
  lightSpeedValue : Real
  relativeSpeedValue : Real
  lorentzFactorValue : Real
  stationaryPositionValue : Real
  stationaryTimeValue : Real
  movingPositionValue : Real
  movingTimeValue : Real
  firstSimultaneousPositionValue : Real
  secondSimultaneousPositionValue : Real
  simultaneousStationaryTimeValue : Real
  firstMovingEventTimeValue : Real
  secondMovingEventTimeValue : Real
  nullStationaryPositionValue : Real
  nullStationaryTimeValue : Real
  nullMovingPositionValue : Real
  nullMovingTimeValue : Real
  hyperboloidStationaryPositionValue : Real
  hyperboloidStationaryTimeValue : Real
  hyperboloidMovingPositionValue : Real
  hyperboloidMovingTimeValue : Real
  restLengthValue : Real
  movingMeasuredLengthValue : Real
  movingIntrinsicLengthValue : Real
  properClockTimeValue : Real
  coordinateClockTimeValue : Real
  secondarySpeedValue : Real
  composedSpeedValue : Real
  coordinateScaleValue : Real
  relativityPostulateRetained : Bool
  lightSpeedPostulateRetained : Bool
  michelsonNullEvidenceRetained : Bool
  worldPostulateSuppliedSeparately : Bool
  gravityAnalogyQualified : Bool
  universalGravityDerived : Bool
  massEnergyEquivalenceDerived : Bool
  preferredEtherFrameEstablished : Bool
  universalValidityProved : Bool

def PhysicalEinsteinRoundTripSynchronizationAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .operationalSynchronizationAndLorentzTransformation ∧
      readout.branch = .einsteinRoundTripSynchronization ∧
        readout.model = physicalEinsteinInertialModel ∧
          readout.emissionTimeValue < readout.reflectionTimeValue ∧
            readout.reflectionTimeValue < readout.returnTimeValue ∧
              readout.reflectionTimeValue - readout.emissionTimeValue =
                readout.returnTimeValue - readout.reflectionTimeValue

def PhysicalEinsteinLorentzCoordinateTransformationAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .operationalSynchronizationAndLorentzTransformation ∧
      readout.branch = .einsteinLorentzCoordinateTransformation ∧
        readout.model = physicalEinsteinInertialModel ∧
          0 < readout.lightSpeedValue ∧
            0 < readout.relativeSpeedValue ∧
              readout.relativeSpeedValue < readout.lightSpeedValue ∧
                0 < readout.lorentzFactorValue ∧
                  readout.lorentzFactorValue ^ 2 *
                      (readout.lightSpeedValue ^ 2 -
                        readout.relativeSpeedValue ^ 2) =
                    readout.lightSpeedValue ^ 2 ∧
                    readout.movingPositionValue =
                      readout.lorentzFactorValue *
                        (readout.stationaryPositionValue -
                          readout.relativeSpeedValue *
                            readout.stationaryTimeValue) ∧
                      readout.movingTimeValue =
                        readout.lorentzFactorValue *
                          (readout.stationaryTimeValue -
                            readout.relativeSpeedValue *
                              readout.stationaryPositionValue /
                                readout.lightSpeedValue ^ 2) ∧
                        readout.coordinateScaleValue = 1 ∧
                          readout.relativityPostulateRetained = true ∧
                            readout.lightSpeedPostulateRetained = true

def PhysicalEinsteinRelativeSimultaneityAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .operationalSynchronizationAndLorentzTransformation ∧
      readout.branch = .einsteinRelativeSimultaneity ∧
        readout.model = physicalEinsteinInertialModel ∧
          readout.firstSimultaneousPositionValue ≠
              readout.secondSimultaneousPositionValue ∧
            readout.firstMovingEventTimeValue =
              readout.lorentzFactorValue *
                (readout.simultaneousStationaryTimeValue -
                  readout.relativeSpeedValue *
                    readout.firstSimultaneousPositionValue /
                      readout.lightSpeedValue ^ 2) ∧
              readout.secondMovingEventTimeValue =
                readout.lorentzFactorValue *
                  (readout.simultaneousStationaryTimeValue -
                    readout.relativeSpeedValue *
                      readout.secondSimultaneousPositionValue /
                        readout.lightSpeedValue ^ 2) ∧
                readout.firstMovingEventTimeValue ≠
                  readout.secondMovingEventTimeValue

def PhysicalEinsteinRodAndClockReadoutAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .operationalSynchronizationAndLorentzTransformation ∧
      readout.branch = .einsteinRodAndClockReadout ∧
        readout.model = physicalEinsteinInertialModel ∧
          0 < readout.restLengthValue ∧
            readout.movingMeasuredLengthValue * readout.lorentzFactorValue =
              readout.restLengthValue ∧
              readout.movingMeasuredLengthValue < readout.restLengthValue ∧
                readout.movingIntrinsicLengthValue = readout.restLengthValue ∧
                  0 < readout.properClockTimeValue ∧
                    readout.coordinateClockTimeValue =
                      readout.lorentzFactorValue * readout.properClockTimeValue

def PhysicalEinsteinVelocityCompositionAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .einstein1905 ∧
    readout.derivation = .operationalSynchronizationAndLorentzTransformation ∧
      readout.branch = .einsteinVelocityComposition ∧
        readout.model = physicalEinsteinInertialModel ∧
          0 < readout.secondarySpeedValue ∧
            readout.secondarySpeedValue < readout.lightSpeedValue ∧
              readout.composedSpeedValue *
                  (readout.lightSpeedValue ^ 2 +
                    readout.relativeSpeedValue * readout.secondarySpeedValue) =
                (readout.relativeSpeedValue + readout.secondarySpeedValue) *
                  readout.lightSpeedValue ^ 2 ∧
                readout.composedSpeedValue < readout.lightSpeedValue

def PhysicalMinkowskiUpperHyperboloidAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .minkowski1908 ∧
    readout.derivation = .finiteSpeedHyperboloidAndWorldGeometry ∧
      readout.branch = .minkowskiUpperHyperboloid ∧
        readout.model = minkowskiNullConeControlModel ∧
          0 < readout.lightSpeedValue ∧
            0 < readout.hyperboloidStationaryTimeValue ∧
              0 < readout.hyperboloidMovingTimeValue ∧
                readout.lightSpeedValue ^ 2 *
                    readout.hyperboloidStationaryTimeValue ^ 2 -
                      readout.hyperboloidStationaryPositionValue ^ 2 = 1 ∧
                  readout.lightSpeedValue ^ 2 *
                      readout.hyperboloidMovingTimeValue ^ 2 -
                        readout.hyperboloidMovingPositionValue ^ 2 = 1

def PhysicalMinkowskiNullAndTimelikeIntervalsAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .minkowski1908 ∧
    readout.derivation = .finiteSpeedHyperboloidAndWorldGeometry ∧
      readout.branch = .minkowskiNullAndTimelikeIntervals ∧
        readout.model = minkowskiNullConeControlModel ∧
          readout.lightSpeedValue ^ 2 * readout.nullStationaryTimeValue ^ 2 =
              readout.nullStationaryPositionValue ^ 2 ∧
            readout.lightSpeedValue ^ 2 * readout.nullMovingTimeValue ^ 2 =
                readout.nullMovingPositionValue ^ 2 ∧
              0 < readout.lightSpeedValue ^ 2 *
                  readout.stationaryTimeValue ^ 2 -
                    readout.stationaryPositionValue ^ 2 ∧
                readout.lightSpeedValue ^ 2 * readout.movingTimeValue ^ 2 -
                    readout.movingPositionValue ^ 2 =
                  readout.lightSpeedValue ^ 2 * readout.stationaryTimeValue ^ 2 -
                    readout.stationaryPositionValue ^ 2

def PhysicalMinkowskiMichelsonWorldPostulateBoundaryAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .minkowski1908 ∧
    readout.derivation = .finiteSpeedHyperboloidAndWorldGeometry ∧
      readout.branch = .minkowskiMichelsonAndWorldPostulate ∧
        readout.model = minkowskiNullConeControlModel ∧
          readout.michelsonNullEvidenceRetained = true ∧
            readout.worldPostulateSuppliedSeparately = true ∧
              readout.preferredEtherFrameEstablished = false ∧
                readout.universalValidityProved = false

def PhysicalMinkowskiQualifiedGravityAnalogyAt
    (readout : PhysicalInertialSourceReadout) : Prop :=
  readout.source = .minkowski1908 ∧
    readout.derivation = .finiteSpeedHyperboloidAndWorldGeometry ∧
      readout.branch = .minkowskiQualifiedGravityAnalogy ∧
        readout.model = minkowskiNullConeControlModel ∧
          readout.gravityAnalogyQualified = true ∧
            readout.universalGravityDerived = false ∧
              readout.universalValidityProved = false

def physicalEinsteinSynchronizationReadout : PhysicalInertialSourceReadout where
  source := .einstein1905
  derivation := .operationalSynchronizationAndLorentzTransformation
  branch := .einsteinRoundTripSynchronization
  model := physicalEinsteinInertialModel
  emissionTimeValue := 0
  reflectionTimeValue := 2
  returnTimeValue := 4
  lightSpeedValue := 5
  relativeSpeedValue := 3
  lorentzFactorValue := 5 / 4
  stationaryPositionValue := 3
  stationaryTimeValue := 1
  movingPositionValue := 0
  movingTimeValue := 4 / 5
  firstSimultaneousPositionValue := 0
  secondSimultaneousPositionValue := 5
  simultaneousStationaryTimeValue := 1
  firstMovingEventTimeValue := 5 / 4
  secondMovingEventTimeValue := 1 / 2
  nullStationaryPositionValue := 5
  nullStationaryTimeValue := 1
  nullMovingPositionValue := 5 / 2
  nullMovingTimeValue := 1 / 2
  hyperboloidStationaryPositionValue := 0
  hyperboloidStationaryTimeValue := 1 / 5
  hyperboloidMovingPositionValue := -3 / 4
  hyperboloidMovingTimeValue := 1 / 4
  restLengthValue := 5
  movingMeasuredLengthValue := 4
  movingIntrinsicLengthValue := 5
  properClockTimeValue := 4
  coordinateClockTimeValue := 5
  secondarySpeedValue := 1
  composedSpeedValue := 25 / 7
  coordinateScaleValue := 1
  relativityPostulateRetained := true
  lightSpeedPostulateRetained := true
  michelsonNullEvidenceRetained := true
  worldPostulateSuppliedSeparately := true
  gravityAnalogyQualified := true
  universalGravityDerived := false
  massEnergyEquivalenceDerived := false
  preferredEtherFrameEstablished := false
  universalValidityProved := false

def physicalEinsteinLorentzReadout :=
  { physicalEinsteinSynchronizationReadout with
    branch := .einsteinLorentzCoordinateTransformation }

def physicalEinsteinSimultaneityReadout :=
  { physicalEinsteinSynchronizationReadout with
    branch := .einsteinRelativeSimultaneity }

def physicalEinsteinRodAndClockReadout :=
  { physicalEinsteinSynchronizationReadout with
    branch := .einsteinRodAndClockReadout }

def physicalEinsteinVelocityCompositionReadout :=
  { physicalEinsteinSynchronizationReadout with
    branch := .einsteinVelocityComposition }

def physicalMinkowskiHyperboloidReadout :=
  { physicalEinsteinSynchronizationReadout with
    source := .minkowski1908
    derivation := .finiteSpeedHyperboloidAndWorldGeometry
    branch := .minkowskiUpperHyperboloid
    model := minkowskiNullConeControlModel }

def physicalMinkowskiNullAndTimelikeReadout :=
  { physicalMinkowskiHyperboloidReadout with
    branch := .minkowskiNullAndTimelikeIntervals }

def physicalMinkowskiMichelsonWorldPostulateReadout :=
  { physicalMinkowskiHyperboloidReadout with
    branch := .minkowskiMichelsonAndWorldPostulate }

def physicalMinkowskiQualifiedGravityReadout :=
  { physicalMinkowskiHyperboloidReadout with
    branch := .minkowskiQualifiedGravityAnalogy }

def physicalEinsteinAsymmetricSynchronizationControl :=
  { physicalEinsteinSynchronizationReadout with reflectionTimeValue := 1 }

def physicalEinsteinGalileanTimeControl :=
  { physicalEinsteinLorentzReadout with movingTimeValue := 1 }

def physicalEinsteinMissingRelativityPostulateControl :=
  { physicalEinsteinLorentzReadout with relativityPostulateRetained := false }

def physicalEinsteinUnfixedCoordinateScaleControl :=
  { physicalEinsteinLorentzReadout with coordinateScaleValue := 2 }

def physicalEinsteinAbsoluteSimultaneityControl :=
  { physicalEinsteinSimultaneityReadout with secondMovingEventTimeValue := 5 / 4 }

def physicalEinsteinAbsoluteRodDeformationControl :=
  { physicalEinsteinRodAndClockReadout with movingIntrinsicLengthValue := 4 }

def physicalEinsteinReversedClockDilationControl :=
  { physicalEinsteinRodAndClockReadout with coordinateClockTimeValue := 4 }

def physicalEinsteinGalileanVelocityAdditionControl :=
  { physicalEinsteinVelocityCompositionReadout with composedSpeedValue := 4 }

def physicalMinkowskiLowerHyperboloidControl :=
  { physicalMinkowskiHyperboloidReadout with hyperboloidMovingTimeValue := -1 / 4 }

def physicalMinkowskiQuadraticFormSignControl :=
  { physicalMinkowskiHyperboloidReadout with hyperboloidMovingPositionValue := 0 }

def physicalMinkowskiBrokenNullConeControl :=
  { physicalMinkowskiNullAndTimelikeReadout with nullMovingPositionValue := 2 }

def physicalMinkowskiBrokenTimelikeIntervalControl :=
  { physicalMinkowskiNullAndTimelikeReadout with movingTimeValue := 1 }

def physicalMinkowskiWorldPostulateInferredFromNullResultControl :=
  { physicalMinkowskiMichelsonWorldPostulateReadout with
    worldPostulateSuppliedSeparately := false }

def physicalMinkowskiUniversalValidityAssertedControl :=
  { physicalMinkowskiMichelsonWorldPostulateReadout with
    universalValidityProved := true }

def physicalMinkowskiUniversalGravityClaimedControl :=
  { physicalMinkowskiQualifiedGravityReadout with
    universalGravityDerived := true }

def physicalInertialPossibility :
    PossibilityStatusContext PhysicalInertialScopeClaim PhysicalInertialSource where
  consideredPossibleAt
    | .universalSpacetimeValidityRemainsExpectation, .minkowski1908 => True
    | _, _ => False

def physicalInertialEstablishment :
    EstablishmentStatusContext PhysicalInertialScopeClaim PhysicalInertialSource where
  establishedAt
    | .operationalSynchronizationFixesDistantClock, .einstein1905 => True
    | .finiteLightPostulatesSupportLorentzKinematics, .einstein1905 => True
    | .finiteSpeedQuadraticFormPreservesWorldGeometry, .minkowski1908 => True
    | .michelsonEvidenceMotivatesWorldPostulate, .minkowski1908 => True
    | _, _ => False

theorem physical_einstein_synchronization_uses_the_actual_round_trip_midpoint :
    PhysicalEinsteinRoundTripSynchronizationAt
        physicalEinsteinSynchronizationReadout ∧
      physicalEinsteinSynchronizationReadout.reflectionTimeValue =
        (physicalEinsteinSynchronizationReadout.emissionTimeValue +
          physicalEinsteinSynchronizationReadout.returnTimeValue) / 2 := by
  norm_num [PhysicalEinsteinRoundTripSynchronizationAt,
    physicalEinsteinSynchronizationReadout]
  exact ⟨rfl, rfl⟩

theorem physical_einstein_lorentz_boost_retains_both_postulates_and_time_mixing :
    PhysicalEinsteinLorentzCoordinateTransformationAt
        physicalEinsteinLorentzReadout ∧
      physicalEinsteinLorentzReadout.movingTimeValue ≠
        physicalEinsteinLorentzReadout.stationaryTimeValue := by
  have normalizedFactor : (25 / 16 : Real) * 16 = 25 := by
    norm_num
  norm_num [PhysicalEinsteinLorentzCoordinateTransformationAt,
    physicalEinsteinLorentzReadout,
    physicalEinsteinSynchronizationReadout]
  exact normalizedFactor

theorem physical_einstein_simultaneous_events_become_distinct_in_the_moving_frame :
    PhysicalEinsteinRelativeSimultaneityAt physicalEinsteinSimultaneityReadout ∧
      physicalEinsteinSimultaneityReadout.firstMovingEventTimeValue ≠
        physicalEinsteinSimultaneityReadout.secondMovingEventTimeValue := by
  norm_num [PhysicalEinsteinRelativeSimultaneityAt,
    physicalEinsteinSimultaneityReadout, physicalEinsteinSynchronizationReadout]

theorem physical_einstein_rod_contraction_is_relative_and_clock_dilation_is_oriented :
    PhysicalEinsteinRodAndClockReadoutAt physicalEinsteinRodAndClockReadout ∧
      physicalEinsteinRodAndClockReadout.movingIntrinsicLengthValue =
        physicalEinsteinRodAndClockReadout.restLengthValue := by
  norm_num [PhysicalEinsteinRodAndClockReadoutAt,
    physicalEinsteinRodAndClockReadout,
    physicalEinsteinSynchronizationReadout]
  rfl

theorem physical_einstein_velocity_composition_remains_below_finite_light_speed :
    PhysicalEinsteinVelocityCompositionAt physicalEinsteinVelocityCompositionReadout ∧
      physicalEinsteinVelocityCompositionReadout.composedSpeedValue = 25 / 7 := by
  norm_num [PhysicalEinsteinVelocityCompositionAt,
    physicalEinsteinVelocityCompositionReadout,
    physicalEinsteinSynchronizationReadout]
  rfl

theorem physical_minkowski_transformation_retains_the_upper_unit_hyperboloid :
    PhysicalMinkowskiUpperHyperboloidAt physicalMinkowskiHyperboloidReadout ∧
      0 < physicalMinkowskiHyperboloidReadout.hyperboloidMovingTimeValue := by
  norm_num [PhysicalMinkowskiUpperHyperboloidAt,
    physicalMinkowskiHyperboloidReadout,
    physicalEinsteinSynchronizationReadout]
  exact ⟨rfl, rfl⟩

theorem physical_minkowski_null_cone_and_timelike_interval_remain_distinct :
    PhysicalMinkowskiNullAndTimelikeIntervalsAt
        physicalMinkowskiNullAndTimelikeReadout ∧
      physicalMinkowskiNullAndTimelikeReadout.lightSpeedValue ^ 2 *
          physicalMinkowskiNullAndTimelikeReadout.movingTimeValue ^ 2 -
            physicalMinkowskiNullAndTimelikeReadout.movingPositionValue ^ 2 =
        16 := by
  have sixteenPositive : (0 : Real) < 16 := by norm_num
  norm_num [PhysicalMinkowskiNullAndTimelikeIntervalsAt,
    physicalMinkowskiNullAndTimelikeReadout,
    physicalMinkowskiHyperboloidReadout,
    physicalEinsteinSynchronizationReadout]
  exact ⟨⟨sixteenPositive, rfl⟩, rfl⟩

theorem einstein_synchronization_postulates_scale_and_galilean_time_are_independent :
    PhysicalEinsteinRoundTripSynchronizationAt
        physicalEinsteinSynchronizationReadout ∧
      ¬PhysicalEinsteinRoundTripSynchronizationAt
          physicalEinsteinAsymmetricSynchronizationControl ∧
        PhysicalEinsteinLorentzCoordinateTransformationAt
            physicalEinsteinLorentzReadout ∧
          ¬PhysicalEinsteinLorentzCoordinateTransformationAt
              physicalEinsteinGalileanTimeControl ∧
            ¬PhysicalEinsteinLorentzCoordinateTransformationAt
                physicalEinsteinMissingRelativityPostulateControl ∧
              ¬PhysicalEinsteinLorentzCoordinateTransformationAt
                  physicalEinsteinUnfixedCoordinateScaleControl := by
  have oneNotThree : (1 : Real) ≠ 3 := by norm_num
  have normalizedFactor : (25 / 16 : Real) * 16 = 25 := by
    norm_num
  norm_num [PhysicalEinsteinRoundTripSynchronizationAt,
    PhysicalEinsteinLorentzCoordinateTransformationAt,
    physicalEinsteinAsymmetricSynchronizationControl,
    physicalEinsteinGalileanTimeControl,
    physicalEinsteinMissingRelativityPostulateControl,
    physicalEinsteinUnfixedCoordinateScaleControl,
    physicalEinsteinLorentzReadout,
    physicalEinsteinSynchronizationReadout]
  exact ⟨rfl, oneNotThree, normalizedFactor⟩

theorem einstein_simultaneity_intrinsic_length_clock_orientation_and_velocity_are_independent :
    PhysicalEinsteinRelativeSimultaneityAt physicalEinsteinSimultaneityReadout ∧
      ¬PhysicalEinsteinRelativeSimultaneityAt
          physicalEinsteinAbsoluteSimultaneityControl ∧
        PhysicalEinsteinRodAndClockReadoutAt physicalEinsteinRodAndClockReadout ∧
          ¬PhysicalEinsteinRodAndClockReadoutAt
              physicalEinsteinAbsoluteRodDeformationControl ∧
            ¬PhysicalEinsteinRodAndClockReadoutAt
                physicalEinsteinReversedClockDilationControl ∧
              PhysicalEinsteinVelocityCompositionAt
                  physicalEinsteinVelocityCompositionReadout ∧
                ¬PhysicalEinsteinVelocityCompositionAt
                    physicalEinsteinGalileanVelocityAdditionControl := by
  norm_num [PhysicalEinsteinRelativeSimultaneityAt,
    PhysicalEinsteinRodAndClockReadoutAt, PhysicalEinsteinVelocityCompositionAt,
    physicalEinsteinAbsoluteSimultaneityControl,
    physicalEinsteinAbsoluteRodDeformationControl,
    physicalEinsteinReversedClockDilationControl,
    physicalEinsteinGalileanVelocityAdditionControl,
    physicalEinsteinSimultaneityReadout, physicalEinsteinRodAndClockReadout,
    physicalEinsteinVelocityCompositionReadout,
    physicalEinsteinSynchronizationReadout]
  exact ⟨rfl, rfl⟩

theorem minkowski_hyperboloid_branch_null_cone_timelike_interval_and_postulates_are_independent :
    PhysicalMinkowskiUpperHyperboloidAt physicalMinkowskiHyperboloidReadout ∧
      ¬PhysicalMinkowskiUpperHyperboloidAt
          physicalMinkowskiLowerHyperboloidControl ∧
        ¬PhysicalMinkowskiUpperHyperboloidAt
            physicalMinkowskiQuadraticFormSignControl ∧
          PhysicalMinkowskiNullAndTimelikeIntervalsAt
              physicalMinkowskiNullAndTimelikeReadout ∧
            ¬PhysicalMinkowskiNullAndTimelikeIntervalsAt
                physicalMinkowskiBrokenNullConeControl ∧
              ¬PhysicalMinkowskiNullAndTimelikeIntervalsAt
                  physicalMinkowskiBrokenTimelikeIntervalControl ∧
                PhysicalMinkowskiMichelsonWorldPostulateBoundaryAt
                    physicalMinkowskiMichelsonWorldPostulateReadout ∧
                  ¬PhysicalMinkowskiMichelsonWorldPostulateBoundaryAt
                      physicalMinkowskiWorldPostulateInferredFromNullResultControl ∧
                    ¬PhysicalMinkowskiMichelsonWorldPostulateBoundaryAt
                        physicalMinkowskiUniversalValidityAssertedControl ∧
                      PhysicalMinkowskiQualifiedGravityAnalogyAt
                          physicalMinkowskiQualifiedGravityReadout ∧
                        ¬PhysicalMinkowskiQualifiedGravityAnalogyAt
                            physicalMinkowskiUniversalGravityClaimedControl := by
  have sixteenPositive : (0 : Real) < 16 := by norm_num
  have twentyFiveNotSixteen : (25 : Real) ≠ 16 := by norm_num
  norm_num [PhysicalMinkowskiUpperHyperboloidAt,
    PhysicalMinkowskiNullAndTimelikeIntervalsAt,
    PhysicalMinkowskiMichelsonWorldPostulateBoundaryAt,
    PhysicalMinkowskiQualifiedGravityAnalogyAt,
    physicalMinkowskiLowerHyperboloidControl,
    physicalMinkowskiQuadraticFormSignControl,
    physicalMinkowskiBrokenNullConeControl,
    physicalMinkowskiBrokenTimelikeIntervalControl,
    physicalMinkowskiWorldPostulateInferredFromNullResultControl,
    physicalMinkowskiUniversalValidityAssertedControl,
    physicalMinkowskiUniversalGravityClaimedControl,
    physicalMinkowskiNullAndTimelikeReadout,
    physicalMinkowskiMichelsonWorldPostulateReadout,
    physicalMinkowskiQualifiedGravityReadout,
    physicalMinkowskiHyperboloidReadout,
    physicalEinsteinSynchronizationReadout]
  exact ⟨⟨rfl, rfl⟩, ⟨sixteenPositive, rfl⟩,
    fun _ => twentyFiveNotSixteen⟩

theorem inertial_source_overclaims_remain_epistemically_unestablished :
    ¬physicalInertialEstablishment.establishedAt
        .nullExperimentAloneDerivesWorldPostulate .minkowski1908 ∧
      ¬physicalInertialEstablishment.establishedAt
          .lightConePreservationAloneFixesCoordinateScale .einstein1905 ∧
        ¬physicalInertialEstablishment.establishedAt
            .measuredRodContractionIsAbsoluteDeformation .einstein1905 ∧
          ¬physicalInertialEstablishment.establishedAt
              .finiteLightKinematicsDerivesGravitationalDynamics .minkowski1908 ∧
            ¬physicalInertialEstablishment.establishedAt
                .june1905ArticleDerivesMassEnergyEquivalence .einstein1905 ∧
              ¬physicalInertialEstablishment.establishedAt
                  .qualifiedGravityAnalogyEstablishesUniversalGravitation
                    .minkowski1908 ∧
                ¬physicalInertialEstablishment.establishedAt
                    .preferredEtherFrameIsExperimentallyEstablished
                      .minkowski1908 ∧
                  physicalInertialPossibility.TentativeAt
                    physicalInertialEstablishment
                      .universalSpacetimeValidityRemainsExpectation
                        .minkowski1908 := by
  simp [physicalInertialPossibility, physicalInertialEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    inertial_sources_distinguish_synchronization_lorentz_hyperboloid_world_postulate_and_scope :
    PhysicalEinsteinRoundTripSynchronizationAt
        physicalEinsteinSynchronizationReadout ∧
      PhysicalEinsteinLorentzCoordinateTransformationAt
          physicalEinsteinLorentzReadout ∧
        PhysicalEinsteinRelativeSimultaneityAt
            physicalEinsteinSimultaneityReadout ∧
          PhysicalEinsteinRodAndClockReadoutAt
              physicalEinsteinRodAndClockReadout ∧
            PhysicalEinsteinVelocityCompositionAt
                physicalEinsteinVelocityCompositionReadout ∧
              PhysicalMinkowskiUpperHyperboloidAt
                  physicalMinkowskiHyperboloidReadout ∧
                PhysicalMinkowskiNullAndTimelikeIntervalsAt
                    physicalMinkowskiNullAndTimelikeReadout ∧
                  PhysicalMinkowskiMichelsonWorldPostulateBoundaryAt
                      physicalMinkowskiMichelsonWorldPostulateReadout ∧
                    PhysicalMinkowskiQualifiedGravityAnalogyAt
                        physicalMinkowskiQualifiedGravityReadout ∧
                      physicalEinsteinSynchronizationReadout.source ≠
                          physicalMinkowskiHyperboloidReadout.source ∧
                        ¬physicalInertialEstablishment.establishedAt
                            .june1905ArticleDerivesMassEnergyEquivalence
                              .einstein1905 := by
  refine ⟨physical_einstein_synchronization_uses_the_actual_round_trip_midpoint.1,
    physical_einstein_lorentz_boost_retains_both_postulates_and_time_mixing.1,
    physical_einstein_simultaneous_events_become_distinct_in_the_moving_frame.1,
    physical_einstein_rod_contraction_is_relative_and_clock_dilation_is_oriented.1,
    physical_einstein_velocity_composition_remains_below_finite_light_speed.1,
    physical_minkowski_transformation_retains_the_upper_unit_hyperboloid.1,
    physical_minkowski_null_cone_and_timelike_interval_remain_distinct.1,
    minkowski_hyperboloid_branch_null_cone_timelike_interval_and_postulates_are_independent.2.2.2.2.2.2.1,
    minkowski_hyperboloid_branch_null_cone_timelike_interval_and_postulates_are_independent.2.2.2.2.2.2.2.2.2.1,
    ?_, inertial_source_overclaims_remain_epistemically_unestablished.2.2.2.2.1⟩
  decide

end

end InertialFrameKinematicsCountermodels

end PhysicsLogic.Framework
