import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.EquivalencePrinciples

/-!
# Accelerated-Frame Gravity

Einstein 1911 and Einstein 1916 independently use the same narrow inference.
A reference frame, accelerated frame, experiment, and regime are selected. A
declared comparison and universal free fall support a paper-local bridge that
the accelerated description reproduces the selected gravitational motion. A
second, logically distinct bridge establishes the paper's scoped equivalence
of the two descriptions.

An optional foundation contract records when the selected setup and universal
free-fall premise realize a nonvacuous weak-equivalence proposition. The
technical route never manufactures that interpretation: a finite
composition-dependent countermodel completes the accelerated-frame route while
refuting weak equivalence.

This module does not identify mechanical agreement with equivalence for all
physical processes. It does not define acceleration, gravitation, inertial
motion, coordinate transformations, arbitrary gravitational fields, general
covariance, Einstein equivalence, or strong equivalence. Those meanings and
stronger inferences remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uFrame uExperiment uRegime uTheory uWorld
  uBody uTrial uFallResult uFallPlace uDerivation

/--
Proof-free data selected by one accelerated-frame comparison. The four
selected objects and all four route-used relation families are retained.
-/
structure AcceleratedFrameGravityModel
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime) where
  referenceFrame : Frame
  acceleratedFrame : Frame
  experiment : Experiment
  regime : Regime
  acceleratedComparisonSetupAt :
    Frame → Frame → Experiment → Regime → Prop
  universalFreeFallAt :
    Frame → Experiment → Regime → Prop
  acceleratedDescriptionReproducesGravitationalMotionAt :
    Frame → Frame → Experiment → Regime → Prop
  descriptionsEquivalentAt :
    Frame → Frame → Experiment → Regime → Prop

/-- The exact repeated constraint selected by one accelerated-frame route. -/
structure AcceleratedFrameGravityConstraint
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime) where
  referenceFrame : Frame
  acceleratedFrame : Frame
  experiment : Experiment
  regime : Regime

/-- The repeated comparison paired with one typed paper-local derivation. -/
structure AcceleratedFrameGravityDerivationConstraint
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  comparisonConstraint :
    AcceleratedFrameGravityConstraint Frame Experiment Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- Scoped gravitational motion reproduced by an accelerated description. -/
structure AcceleratedFrameGravityPhenomenon
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime) where
  referenceFrame : Frame
  acceleratedFrame : Frame
  experiment : Experiment
  regime : Regime

/-- The paper-local theory using the selected comparison model. -/
structure AcceleratedFrameGravityTheory
    (Theory : Type uTheory)
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime) where
  theory : Theory
  model : AcceleratedFrameGravityModel Frame Experiment Regime

/-- The represented situation remains distinct from model and theory. -/
structure AcceleratedFrameGravityWorld
    (World : Type uWorld)
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime) where
  world : World
  model : AcceleratedFrameGravityModel Frame Experiment Regime

/-- Every proposition retained by the shared route. -/
inductive AcceleratedFrameGravityClaim where
  | selectedAcceleratedFrameGravitySemantics
  | comparisonSetup
  | universalFreeFall
  | gravitationalMotionReproductionBridge
  | acceleratedDescriptionReproducesGravitationalMotion
  | descriptionEquivalenceBridge
  | descriptionsEquivalent
  | routeApplicable
  | nonvacuousAcceleratedFrameGravity
  | establishedAcceleratedFrameGravity
deriving DecidableEq, Repr

/-- Paper-local theory and world interpretations of the exact model. -/
structure AcceleratedFrameGravityInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime) where
  theoryUsesAcceleratedFrameModel :
    Theory → AcceleratedFrameGravityModel Frame Experiment Regime → Prop
  acceleratedFrameModelRepresentsWorld :
    AcceleratedFrameGravityModel Frame Experiment Regime → World → Prop
  theoryClaim :
    Theory → AcceleratedFrameGravityModel Frame Experiment Regime →
      AcceleratedFrameGravityClaim → Prop
  physicalClaim :
    World → AcceleratedFrameGravityModel Frame Experiment Regime →
      AcceleratedFrameGravityClaim → Prop

/--
Paper-local relation families together with the exact selected comparison.
The context contains no proof of setup, free fall, either bridge, or either
conclusion.
-/
structure AcceleratedFrameGravityContext
    (Frame : Type uFrame)
    (Experiment : Type uExperiment)
    (Regime : Type uRegime) where
  selectedReferenceFrame : Frame
  selectedAcceleratedFrame : Frame
  selectedExperiment : Experiment
  selectedRegime : Regime
  acceleratedComparisonSetupAt :
    Frame → Frame → Experiment → Regime → Prop
  universalFreeFallAt :
    Frame → Experiment → Regime → Prop
  acceleratedDescriptionReproducesGravitationalMotionAt :
    Frame → Frame → Experiment → Regime → Prop
  descriptionsEquivalentAt :
    Frame → Frame → Experiment → Regime → Prop

namespace AcceleratedFrameGravityModel

variable
  {Frame : Type uFrame}
  {Experiment : Type uExperiment}
  {Regime : Type uRegime}
  (model : AcceleratedFrameGravityModel Frame Experiment Regime)

def ComparisonSetup : Prop :=
  model.acceleratedComparisonSetupAt
    model.referenceFrame model.acceleratedFrame model.experiment model.regime

def UniversalFreeFall : Prop :=
  model.universalFreeFallAt model.referenceFrame model.experiment model.regime

def AcceleratedDescriptionReproducesGravitationalMotion : Prop :=
  model.acceleratedDescriptionReproducesGravitationalMotionAt
    model.referenceFrame model.acceleratedFrame model.experiment model.regime

def DescriptionsEquivalent : Prop :=
  model.descriptionsEquivalentAt
    model.referenceFrame model.acceleratedFrame model.experiment model.regime

/--
The realized stopping point of the shared accelerated-frame route, stated
directly on one model. It retains the selected comparison, universal free
fall, reproduced gravitational motion, and scoped description equivalence
without letting implication-valued bridges become true merely because the
setup is absent.
-/
def NonvacuousAcceleratedFrameGravityAt : Prop :=
  model.ComparisonSetup ∧
    model.UniversalFreeFall ∧
      model.AcceleratedDescriptionReproducesGravitationalMotion ∧
        model.DescriptionsEquivalent

/--
An explicit foundation-level interpretation of this model's setup and
universal-free-fall premise. It is a contract supplied by a paper adapter, not
a consequence of the technical vocabulary `UniversalFreeFall`.
-/
def WeakEquivalenceRealization
    {Body : Type uBody}
    {Trial : Type uTrial}
    {FallResult : Type uFallResult}
    {FallPlace : Type uFallPlace}
    (freeFall :
      PhysicsLogic.Paradigm.EquivalencePrinciples.FreeFallContext
        Body Trial FallResult FallPlace) : Prop :=
  model.ComparisonSetup →
    model.UniversalFreeFall →
      freeFall.NonvacuousWeakEquivalencePrinciple

/--
The paper-local bridge from comparison plus universal free fall to agreement
on the selected gravitational motion.
-/
def GravitationalMotionReproductionBridge : Prop :=
  model.ComparisonSetup →
    model.UniversalFreeFall →
      model.AcceleratedDescriptionReproducesGravitationalMotion

/--
The distinct paper-local bridge from the reproduced motion to the paper's
scoped equivalence conclusion.
-/
def DescriptionEquivalenceBridge : Prop :=
  model.ComparisonSetup →
    model.UniversalFreeFall →
      model.AcceleratedDescriptionReproducesGravitationalMotion →
        model.DescriptionsEquivalent

def TechnicalRouteApplicable : Prop :=
  model.ComparisonSetup ∧
    model.UniversalFreeFall ∧
      model.GravitationalMotionReproductionBridge ∧
        model.DescriptionEquivalenceBridge

def selectedAcceleratedFrameGravityConstraint :
    AcceleratedFrameGravityConstraint Frame Experiment Regime where
  referenceFrame := model.referenceFrame
  acceleratedFrame := model.acceleratedFrame
  experiment := model.experiment
  regime := model.regime

def selectedAcceleratedFrameGravityDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    AcceleratedFrameGravityDerivationConstraint
      Frame Experiment Regime Derivation where
  comparisonConstraint := model.selectedAcceleratedFrameGravityConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedAcceleratedFrameGravityPhenomenon :
    AcceleratedFrameGravityPhenomenon Frame Experiment Regime where
  referenceFrame := model.referenceFrame
  acceleratedFrame := model.acceleratedFrame
  experiment := model.experiment
  regime := model.regime

end AcceleratedFrameGravityModel

namespace AcceleratedFrameGravityContext

variable
  {Frame : Type uFrame}
  {Experiment : Type uExperiment}
  {Regime : Type uRegime}
  (context : AcceleratedFrameGravityContext Frame Experiment Regime)

/-- The model induced by the paper-local context at explicit indices. -/
def modelAt
    (reference accelerated : Frame)
    (experiment : Experiment)
    (regime : Regime) :
    AcceleratedFrameGravityModel Frame Experiment Regime :=
  {
    referenceFrame := reference
    acceleratedFrame := accelerated
    experiment := experiment
    regime := regime
    acceleratedComparisonSetupAt := context.acceleratedComparisonSetupAt
    universalFreeFallAt := context.universalFreeFallAt
    acceleratedDescriptionReproducesGravitationalMotionAt :=
      context.acceleratedDescriptionReproducesGravitationalMotionAt
    descriptionsEquivalentAt := context.descriptionsEquivalentAt
  }

/-- Exact equality with the one selected paper-local model. -/
def SelectedAcceleratedFrameGravitySemanticsAt
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  model = context.modelAt
    context.selectedReferenceFrame context.selectedAcceleratedFrame
      context.selectedExperiment context.selectedRegime

def ModelComparisonSetupAt
    (_context : AcceleratedFrameGravityContext Frame Experiment Regime)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  model.ComparisonSetup

def ModelUniversalFreeFallAt
    (_context : AcceleratedFrameGravityContext Frame Experiment Regime)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  model.UniversalFreeFall

def ModelGravitationalMotionReproductionBridgeAt
    (_context : AcceleratedFrameGravityContext Frame Experiment Regime)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  model.GravitationalMotionReproductionBridge

def ModelDescriptionEquivalenceBridgeAt
    (_context : AcceleratedFrameGravityContext Frame Experiment Regime)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  model.DescriptionEquivalenceBridge

def AcceleratedFrameGravityRouteApplicableAt
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  context.SelectedAcceleratedFrameGravitySemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
The output-led terminal result. It stores the inhabited physical comparison
and its direct conclusions, not implication-valued calculation bridges.
-/
def EstablishedAcceleratedFrameGravityAt
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  context.SelectedAcceleratedFrameGravitySemanticsAt model ∧
    model.NonvacuousAcceleratedFrameGravityAt

/-!
The ordinary structural projection remembers only the repeated inference from
one selected accelerated-frame comparison to reproduced gravitational motion
and scoped descriptive equivalence. The physical route establishing those
relations remains paper-local.
-/
def toStructuralExplanationContext
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) :
    StructuralExplanationContext
      (AcceleratedFrameGravityModel Frame Experiment Regime)
      (AcceleratedFrameGravityConstraint Frame Experiment Regime)
      (AcceleratedFrameGravityPhenomenon Frame Experiment Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedAcceleratedFrameGravityConstraint ∧
        regime = model.regime ∧
          context.AcceleratedFrameGravityRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedAcceleratedFrameGravityPhenomenon ∧
        regime = model.regime ∧
          candidate.NonvacuousAcceleratedFrameGravityAt

def DirectStructuralAcceleratedFrameGravityExplanationAt
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedAcceleratedFrameGravityPhenomenon model.regime

/-! Source-sensitive projection retaining an independent typed derivation. -/
def toSourceSensitiveStructuralExplanationContext
    (model : AcceleratedFrameGravityModel Frame Experiment Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (AcceleratedFrameGravityModel Frame Experiment Regime)
      (AcceleratedFrameGravityDerivationConstraint
        Frame Experiment Regime Derivation)
      (AcceleratedFrameGravityPhenomenon Frame Experiment Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedAcceleratedFrameGravityDerivationConstraint
          sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.AcceleratedFrameGravityRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedAcceleratedFrameGravityPhenomenon ∧
        regime = model.regime ∧
          candidate.NonvacuousAcceleratedFrameGravityAt

def DirectSourceStructuralAcceleratedFrameGravityExplanationAt
    (model : AcceleratedFrameGravityModel Frame Experiment Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
    model sourceDerivation derivationObtains).StructurallyExplains
      model model.selectedAcceleratedFrameGravityPhenomenon model.regime

theorem established_accelerated_frame_gravity_iff_selected_semantics_and_nonvacuous
    {model : AcceleratedFrameGravityModel Frame Experiment Regime} :
    context.EstablishedAcceleratedFrameGravityAt model ↔
      context.SelectedAcceleratedFrameGravitySemanticsAt model ∧
        model.NonvacuousAcceleratedFrameGravityAt := by
  rfl

def ClaimHoldsAt
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) :
    AcceleratedFrameGravityClaim → Prop
  | .selectedAcceleratedFrameGravitySemantics =>
      context.SelectedAcceleratedFrameGravitySemanticsAt model
  | .comparisonSetup => model.ComparisonSetup
  | .universalFreeFall => model.UniversalFreeFall
  | .gravitationalMotionReproductionBridge =>
      model.GravitationalMotionReproductionBridge
  | .acceleratedDescriptionReproducesGravitationalMotion =>
      model.AcceleratedDescriptionReproducesGravitationalMotion
  | .descriptionEquivalenceBridge => model.DescriptionEquivalenceBridge
  | .descriptionsEquivalent => model.DescriptionsEquivalent
  | .routeApplicable =>
      context.AcceleratedFrameGravityRouteApplicableAt model
  | .nonvacuousAcceleratedFrameGravity =>
      model.NonvacuousAcceleratedFrameGravityAt
  | .establishedAcceleratedFrameGravity =>
      context.EstablishedAcceleratedFrameGravityAt model

def acceleratedFrameGravityTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) :
    AcceleratedFrameGravityTheory Theory Frame Experiment Regime :=
  ⟨theory, model⟩

def acceleratedFrameGravityWorldAt
    {World : Type uWorld}
    (world : World)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) :
    AcceleratedFrameGravityWorld World Frame Experiment Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime) :
    TheoryModelContext
      (AcceleratedFrameGravityWorld World Frame Experiment Regime)
      (AcceleratedFrameGravityTheory Theory Frame Experiment Regime)
      (AcceleratedFrameGravityModel Frame Experiment Regime)
      AcceleratedFrameGravityClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedAcceleratedFrameGravitySemanticsAt model ∧
        model.ComparisonSetup ∧
          model.UniversalFreeFall ∧
            interpretation.theoryUsesAcceleratedFrameModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedAcceleratedFrameGravitySemanticsAt model ∧
        model.ComparisonSetup ∧
          model.UniversalFreeFall ∧
            interpretation.acceleratedFrameModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedAcceleratedFrameGravitySemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesAcceleratedFrameModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.acceleratedFrameModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime)
    (theory : Theory)
    (world : World)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (acceleratedFrameGravityTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (acceleratedFrameGravityWorldAt world model) ()

def TheoryModelGroundedAcceleratedFrameGravityAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime)
    (theory : Theory)
    (world : World)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime) : Prop :=
  context.EstablishedAcceleratedFrameGravityAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_free_fall_and_bridges_make_route_applicable
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (selected : context.SelectedAcceleratedFrameGravitySemanticsAt model)
    (setup : model.ComparisonSetup)
    (universal : model.UniversalFreeFall)
    (motionBridge : model.GravitationalMotionReproductionBridge)
    (equivalenceBridge : model.DescriptionEquivalenceBridge) :
    context.AcceleratedFrameGravityRouteApplicableAt model :=
  ⟨selected, setup, universal, motionBridge, equivalenceBridge⟩

theorem applicable_route_establishes_accelerated_frame_gravity
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (route : context.AcceleratedFrameGravityRouteApplicableAt model) :
    context.EstablishedAcceleratedFrameGravityAt model := by
  have reproduced := route.2.2.2.1 route.2.1 route.2.2.1
  have equivalent := route.2.2.2.2 route.2.1 route.2.2.1 reproduced
  exact ⟨route.1, route.2.1, route.2.2.1, reproduced, equivalent⟩

theorem applicable_route_exhibits_accelerated_frame_gravity_phenomenon
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (route : context.AcceleratedFrameGravityRouteApplicableAt model) :
    model.NonvacuousAcceleratedFrameGravityAt :=
  (context.applicable_route_establishes_accelerated_frame_gravity route).2

theorem applicable_route_realizes_structural_accelerated_frame_gravity_explanation
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (route : context.AcceleratedFrameGravityRouteApplicableAt model) :
    context.DirectStructuralAcceleratedFrameGravityExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedAcceleratedFrameGravityConstraint
        model.selectedAcceleratedFrameGravityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, applicable⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_accelerated_frame_gravity_phenomenon
            applicable⟩

theorem source_derivation_and_applicable_route_realize_source_structural_accelerated_frame_gravity_explanation
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.AcceleratedFrameGravityRouteApplicableAt model) :
    context.DirectSourceStructuralAcceleratedFrameGravityExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedAcceleratedFrameGravityDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedAcceleratedFrameGravityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, applicable⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_accelerated_frame_gravity_phenomenon
            applicable⟩

theorem source_structural_accelerated_frame_gravity_explanation_exposes_derivation
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralAcceleratedFrameGravityExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem source_structural_accelerated_frame_gravity_explanation_entails_ordinary_explanation
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralAcceleratedFrameGravityExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralAcceleratedFrameGravityExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_accelerated_frame_gravity_explanation
        satisfied.2.2.2.2

theorem established_accelerated_frame_gravity_exhibits_nonvacuous_accelerated_frame_gravity
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    model.NonvacuousAcceleratedFrameGravityAt :=
  established.2

theorem established_accelerated_frame_gravity_exposes_selected_semantics
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    context.SelectedAcceleratedFrameGravitySemanticsAt model :=
  established.1

theorem established_accelerated_frame_gravity_exposes_setup
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    model.ComparisonSetup := established.2.1

theorem established_accelerated_frame_gravity_exposes_universal_free_fall
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    model.UniversalFreeFall := established.2.2.1

/--
The technical route exports weak equivalence only through an explicit
foundation realization supplied by the paper-local adapter.
-/
theorem established_accelerated_frame_gravity_and_weak_equivalence_realization_establish_nonvacuous_weak_equivalence
    {Body : Type uBody}
    {Trial : Type uTrial}
    {FallResult : Type uFallResult}
    {FallPlace : Type uFallPlace}
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (freeFall :
      PhysicsLogic.Paradigm.EquivalencePrinciples.FreeFallContext
        Body Trial FallResult FallPlace)
    (established : context.EstablishedAcceleratedFrameGravityAt model)
    (realization : model.WeakEquivalenceRealization freeFall) :
    freeFall.NonvacuousWeakEquivalencePrinciple :=
  realization established.2.1 established.2.2.1

theorem established_accelerated_frame_gravity_exposes_motion_bridge
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    model.GravitationalMotionReproductionBridge := by
  intro _setup _universal
  exact established.2.2.2.1

theorem established_accelerated_frame_gravity_exposes_equivalence_bridge
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    model.DescriptionEquivalenceBridge := by
  intro _setup _universal _reproduced
  exact established.2.2.2.2

theorem established_accelerated_frame_gravity_exposes_motion_reproduction
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    model.AcceleratedDescriptionReproducesGravitationalMotion :=
  established.2.2.2.1

theorem established_accelerated_frame_gravity_exposes_equivalence
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    model.DescriptionsEquivalent := established.2.2.2.2

theorem established_accelerated_frame_gravity_exposes_complete_route
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    context.AcceleratedFrameGravityRouteApplicableAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    context.established_accelerated_frame_gravity_exposes_motion_bridge
      established,
    context.established_accelerated_frame_gravity_exposes_equivalence_bridge
      established⟩

theorem established_accelerated_frame_gravity_realizes_every_shared_claim
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedAcceleratedFrameGravitySemantics => exact established.1
  | comparisonSetup => exact established.2.1
  | universalFreeFall => exact established.2.2.1
  | gravitationalMotionReproductionBridge =>
      exact context.established_accelerated_frame_gravity_exposes_motion_bridge
        established
  | acceleratedDescriptionReproducesGravitationalMotion =>
      exact established.2.2.2.1
  | descriptionEquivalenceBridge =>
      exact
        context.established_accelerated_frame_gravity_exposes_equivalence_bridge
          established
  | descriptionsEquivalent => exact established.2.2.2.2
  | routeApplicable =>
      exact context.established_accelerated_frame_gravity_exposes_complete_route
        established
  | nonvacuousAcceleratedFrameGravity =>
      exact context
        |>.established_accelerated_frame_gravity_exhibits_nonvacuous_accelerated_frame_gravity
          established
  | establishedAcceleratedFrameGravity => exact established

/--
Ground the exact comparison setup independently of the paper-local calculation.
Reproduced motion and description equivalence remain technical-route outputs.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime)
    (theory : Theory)
    (world : World)
    (model : AcceleratedFrameGravityModel Frame Experiment Regime)
    (selected : context.SelectedAcceleratedFrameGravitySemanticsAt model)
    (setup : model.ComparisonSetup)
    (universal : model.UniversalFreeFall)
    (theoryUses :
      interpretation.theoryUsesAcceleratedFrameModel theory model)
    (represents :
      interpretation.acceleratedFrameModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim, context.ClaimHoldsAt model claim →
        interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim, context.ClaimHoldsAt model claim →
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, universal, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, universal, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_accelerated_frame_gravity_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime}
    {theory : Theory}
    {world : World}
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (established : context.EstablishedAcceleratedFrameGravityAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedAcceleratedFrameGravityAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_accelerated_frame_gravity_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime}
    {theory : Theory}
    {world : World}
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (grounded :
      context.TheoryModelGroundedAcceleratedFrameGravityAt
        interpretation theory world model) :
    context.AcceleratedFrameGravityRouteApplicableAt model :=
  context.established_accelerated_frame_gravity_exposes_complete_route
    grounded.1

theorem grounded_accelerated_frame_gravity_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime}
    {theory : Theory}
    {world : World}
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (grounded :
      context.TheoryModelGroundedAcceleratedFrameGravityAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_accelerated_frame_gravity_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      AcceleratedFrameGravityInterpretation
        Theory World Frame Experiment Regime}
    {theory : Theory}
    {world : World}
    {model : AcceleratedFrameGravityModel Frame Experiment Regime}
    (grounded :
      context.TheoryModelGroundedAcceleratedFrameGravityAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (acceleratedFrameGravityTheoryAt theory model) claim ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn
          (acceleratedFrameGravityWorldAt world model) claim ()) := by
  intro claim
  have selected :=
    context.established_accelerated_frame_gravity_exposes_selected_semantics
      grounded.1
  have claimHolds :=
    context.established_accelerated_frame_gravity_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨selected, claimHolds⟩
  exact ⟨grounded.2.1.2 claim modelConclusion,
    grounded.2.2.2 claim modelConclusion⟩

namespace Countermodels

inductive TestFrame where
  | reference
  | accelerated
deriving DecidableEq

inductive TestExperiment where
  | freeFall
deriving DecidableEq

inductive TestRegime where
  | local
deriving DecidableEq

def testContext
    (setup universal reproduced equivalent : Prop) :
    AcceleratedFrameGravityContext TestFrame TestExperiment TestRegime where
  selectedReferenceFrame := .reference
  selectedAcceleratedFrame := .accelerated
  selectedExperiment := .freeFall
  selectedRegime := .local
  acceleratedComparisonSetupAt := fun _ _ _ _ => setup
  universalFreeFallAt := fun _ _ _ => universal
  acceleratedDescriptionReproducesGravitationalMotionAt :=
    fun _ _ _ _ => reproduced
  descriptionsEquivalentAt := fun _ _ _ _ => equivalent

def testModel
    (setup universal reproduced equivalent : Prop) :
    AcceleratedFrameGravityModel TestFrame TestExperiment TestRegime :=
  (testContext setup universal reproduced equivalent).modelAt
    .reference .accelerated .freeFall .local

theorem universal_free_fall_does_not_supply_comparison_setup :
    (testModel False True False False).UniversalFreeFall ∧
      ¬(testModel False True False False).ComparisonSetup :=
  ⟨trivial, id⟩

theorem setup_and_free_fall_do_not_supply_motion_reproduction_bridge :
    (testModel True True False False).ComparisonSetup ∧
      (testModel True True False False).UniversalFreeFall ∧
        ¬((testModel True True False False)
          |>.GravitationalMotionReproductionBridge) := by
  refine ⟨trivial, trivial, ?_⟩
  intro bridge
  exact bridge trivial trivial

theorem motion_reproduction_does_not_supply_description_equivalence_bridge :
    ((testModel True True True False)
        |>.AcceleratedDescriptionReproducesGravitationalMotion) ∧
      ¬(testModel True True True False).DescriptionEquivalenceBridge := by
  refine ⟨trivial, ?_⟩
  intro bridge
  exact bridge trivial trivial trivial

theorem implication_valued_bridges_without_setup_are_not_applicable :
    ((testModel False False False False)
        |>.GravitationalMotionReproductionBridge) ∧
      (testModel False False False False).DescriptionEquivalenceBridge ∧
        ¬((testContext False False False False)
          |>.AcceleratedFrameGravityRouteApplicableAt
            (testModel False False False False)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup
  · intro setup
    exact False.elim setup
  · intro route
    exact route.2.1

theorem implication_valued_bridges_without_setup_are_not_directly_nonvacuous :
    ((testModel False False False False)
        |>.GravitationalMotionReproductionBridge) ∧
      (testModel False False False False).DescriptionEquivalenceBridge ∧
        ¬((testModel False False False False)
          |>.NonvacuousAcceleratedFrameGravityAt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup
  · intro setup
    exact False.elim setup
  · intro direct
    exact direct.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeContext :
    AcceleratedFrameGravityContext TestFrame TestExperiment TestRegime :=
  testContext True True True True

def completeModel :
    AcceleratedFrameGravityModel TestFrame TestExperiment TestRegime :=
  testModel True True True True

def completedResult :
    completeContext.EstablishedAcceleratedFrameGravityAt completeModel :=
  completeContext.applicable_route_establishes_accelerated_frame_gravity
    (completeContext.setup_free_fall_and_bridges_make_route_applicable
      rfl trivial trivial
      (fun _setup _universal => trivial)
      (fun _setup _universal _reproduced => trivial))

theorem completed_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completeContext.EstablishedAcceleratedFrameGravityAt completeModel ∧
      completeContext.DirectStructuralAcceleratedFrameGravityExplanationAt
        completeModel ∧
      ¬(completeContext
        |>.DirectSourceStructuralAcceleratedFrameGravityExplanationAt
          completeModel false (fun derivation : Bool => derivation = true)) := by
  have route :=
    completeContext.established_accelerated_frame_gravity_exposes_complete_route
      completedResult
  refine
    ⟨completedResult,
      completeContext
        |>.applicable_route_realizes_structural_accelerated_frame_gravity_explanation
          route,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    completeContext
      |>.source_structural_accelerated_frame_gravity_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

/-- A free-fall semantics with two test bodies whose fall results differ. -/
def compositionDependentFreeFall :
    PhysicsLogic.Paradigm.EquivalencePrinciples.FreeFallContext
      Bool Unit Bool Unit where
  testBody := fun _body => True
  trialAt := fun _trial _place => True
  freeFallResult := fun body _trial => body

/--
Completing the accelerated-frame route does not itself interpret its opaque
free-fall premise as weak equivalence. The countermodel even supplies an
inhabited two-body comparison scope while weak equivalence fails.
-/
theorem completed_accelerated_frame_route_does_not_supply_weak_equivalence_realization :
    completeContext.EstablishedAcceleratedFrameGravityAt completeModel ∧
      compositionDependentFreeFall.WeakEquivalenceScopeInhabited ∧
        ¬compositionDependentFreeFall.WeakEquivalencePrinciple ∧
          ¬compositionDependentFreeFall.NonvacuousWeakEquivalencePrinciple ∧
            ¬completeModel.WeakEquivalenceRealization
              compositionDependentFreeFall := by
  have scope :
      compositionDependentFreeFall.WeakEquivalenceScopeInhabited := by
    exact ⟨false, true, (), (), by decide, trivial, trivial, trivial⟩
  have notWeak :
      ¬compositionDependentFreeFall.WeakEquivalencePrinciple := by
    intro weak
    have equal := weak false true () () trivial trivial trivial
    exact Bool.noConfusion equal
  have notNonvacuous :
      ¬compositionDependentFreeFall.NonvacuousWeakEquivalencePrinciple := by
    intro nonvacuous
    exact notWeak nonvacuous.1
  refine ⟨completedResult, scope, notWeak, notNonvacuous, ?_⟩
  intro realization
  exact notNonvacuous (realization trivial trivial)

def theoryRejectsEquivalence :
    AcceleratedFrameGravityInterpretation
      TestTheory TestWorld TestFrame TestExperiment TestRegime where
  theoryUsesAcceleratedFrameModel := fun _ _ => True
  acceleratedFrameModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim => claim ≠ .descriptionsEquivalent
  physicalClaim := fun _ _ _ => True

theorem completed_route_does_not_supply_theory_model_grounding :
    completeContext.EstablishedAcceleratedFrameGravityAt completeModel ∧
      ¬completeContext.TheoryModelGroundingAt
        theoryRejectsEquivalence .selected .selected completeModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  have modelConclusion :
      (completeContext.toTheoryModelContext theoryRejectsEquivalence
        |>.modelEntails completeModel .descriptionsEquivalent ()) :=
    ⟨completedResult.1, completedResult.2.2.2.2⟩
  have theoryConclusion := grounding.1.2 .descriptionsEquivalent modelConclusion
  exact theoryConclusion.2 rfl

def incompleteContext :
    AcceleratedFrameGravityContext TestFrame TestExperiment TestRegime :=
  testContext False False False False

def incompleteModel :
    AcceleratedFrameGravityModel TestFrame TestExperiment TestRegime :=
  testModel False False False False

def noUniversalContext :
    AcceleratedFrameGravityContext TestFrame TestExperiment TestRegime :=
  testContext True False False False

def noUniversalModel :
    AcceleratedFrameGravityModel TestFrame TestExperiment TestRegime :=
  testModel True False False False

def allClaimsDeclaredTrue :
    AcceleratedFrameGravityInterpretation
      TestTheory TestWorld TestFrame TestExperiment TestRegime where
  theoryUsesAcceleratedFrameModel := fun _ _ => True
  acceleratedFrameModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutOutputsContext :
    AcceleratedFrameGravityContext TestFrame TestExperiment TestRegime :=
  testContext True True False False

def setupWithoutOutputsModel :
    AcceleratedFrameGravityModel TestFrame TestExperiment TestRegime :=
  testModel True True False False

def groundingWithoutTechnicalOutputs :
    setupWithoutOutputsContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected setupWithoutOutputsModel := by
  apply setupWithoutOutputsContext.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue .selected .selected setupWithoutOutputsModel
  · rfl
  · trivial
  · trivial
  · trivial
  · trivial
  · intro _claim _claimHolds
    trivial
  · intro _claim _claimHolds
    trivial

theorem theory_model_grounding_requires_comparison_setup :
    ¬incompleteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected incompleteModel := by
  intro grounding
  exact grounding.1.1.2.2.1

theorem theory_model_grounding_requires_universal_free_fall :
    ¬noUniversalContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected noUniversalModel := by
  intro grounding
  exact grounding.1.1.2.2.2.1

theorem theory_model_grounding_does_not_supply_accelerated_frame_outputs :
    setupWithoutOutputsContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected setupWithoutOutputsModel ∧
      (¬setupWithoutOutputsModel.AcceleratedDescriptionReproducesGravitationalMotion) ∧
        (¬setupWithoutOutputsModel.DescriptionsEquivalent) := by
  exact ⟨groundingWithoutTechnicalOutputs, id, id⟩

theorem theory_model_grounding_does_not_supply_accelerated_frame_route :
    setupWithoutOutputsContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected setupWithoutOutputsModel ∧
      ¬setupWithoutOutputsContext.AcceleratedFrameGravityRouteApplicableAt
        setupWithoutOutputsModel := by
  refine ⟨groundingWithoutTechnicalOutputs, ?_⟩
  intro route
  exact route.2.2.2.1 route.2.1 route.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_accelerated_frame_route :
    let semantics := incompleteContext.toTheoryModelContext allClaimsDeclaredTrue
    let theory := acceleratedFrameGravityTheoryAt TestTheory.selected incompleteModel
    let world := acceleratedFrameGravityWorldAt TestWorld.selected incompleteModel
    (∀ claim, semantics.theoryEntails theory claim ()) ∧
      (∀ claim, semantics.trueIn world claim ()) ∧
        ¬incompleteContext.EstablishedAcceleratedFrameGravityAt
          incompleteModel := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro established
      exact established.2.1

end Countermodels

namespace ModelSensitivity

def selectedContext : AcceleratedFrameGravityContext Bool Bool Bool where
  selectedReferenceFrame := false
  selectedAcceleratedFrame := true
  selectedExperiment := false
  selectedRegime := false
  acceleratedComparisonSetupAt :=
    fun reference accelerated experiment regime =>
      reference = false ∧
        accelerated = true ∧
          experiment = false ∧
            regime = false
  universalFreeFallAt := fun reference experiment regime =>
    reference = false ∧
      experiment = false ∧
        regime = false
  acceleratedDescriptionReproducesGravitationalMotionAt :=
    fun reference accelerated experiment regime =>
      reference = false ∧
        accelerated = true ∧
          experiment = false ∧
            regime = false
  descriptionsEquivalentAt :=
    fun reference accelerated experiment regime =>
      reference = false ∧
        accelerated = true ∧
          experiment = false ∧
            regime = false

def selectedModel : AcceleratedFrameGravityModel Bool Bool Bool :=
  selectedContext.modelAt false true false false

def changedReferenceFrameModel := { selectedModel with referenceFrame := true }
def changedAcceleratedFrameModel := { selectedModel with acceleratedFrame := false }
def changedExperimentModel := { selectedModel with experiment := true }
def changedRegimeModel := { selectedModel with regime := true }
def changedComparisonSetupRelationModel :=
  { selectedModel with acceleratedComparisonSetupAt := fun _ _ _ _ => False }
def changedUniversalFreeFallRelationModel :=
  { selectedModel with universalFreeFallAt := fun _ _ _ => False }
def changedMotionReproductionRelationModel :=
  { selectedModel with
    acceleratedDescriptionReproducesGravitationalMotionAt :=
      fun _ _ _ _ => False }
def changedDescriptionEquivalenceRelationModel :=
  { selectedModel with descriptionsEquivalentAt := fun _ _ _ _ => False }

theorem all_eight_accelerated_frame_model_components_are_observable :
    selectedContext.SelectedAcceleratedFrameGravitySemanticsAt selectedModel ∧
      selectedModel ≠ changedReferenceFrameModel ∧
      selectedModel ≠ changedAcceleratedFrameModel ∧
      selectedModel ≠ changedExperimentModel ∧
      selectedModel ≠ changedRegimeModel ∧
      (¬selectedContext.SelectedAcceleratedFrameGravitySemanticsAt
        changedComparisonSetupRelationModel) ∧
      (¬selectedContext.SelectedAcceleratedFrameGravitySemanticsAt
        changedUniversalFreeFallRelationModel) ∧
      (¬selectedContext.SelectedAcceleratedFrameGravitySemanticsAt
        changedMotionReproductionRelationModel) ∧
      ¬selectedContext.SelectedAcceleratedFrameGravitySemanticsAt
        changedDescriptionEquivalenceRelationModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.referenceFrame) equal
    simp [changedReferenceFrameModel, selectedModel, selectedContext, modelAt]
      at changed
  · intro equal
    have changed := congrArg (fun model => model.acceleratedFrame) equal
    simp [changedAcceleratedFrameModel, selectedModel, selectedContext, modelAt]
      at changed
  · intro equal
    have changed := congrArg (fun model => model.experiment) equal
    simp [changedExperimentModel, selectedModel, selectedContext, modelAt]
      at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedModel, selectedContext, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.acceleratedComparisonSetupAt false true false false)
      selected
    simp [changedComparisonSetupRelationModel, selectedModel, selectedContext,
      modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.universalFreeFallAt false false false) selected
    simp [changedUniversalFreeFallRelationModel, selectedModel, selectedContext,
      modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.acceleratedDescriptionReproducesGravitationalMotionAt
          false true false false) selected
    simp [changedMotionReproductionRelationModel, selectedModel,
      selectedContext, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.descriptionsEquivalentAt false true false false)
      selected
    simp [changedDescriptionEquivalenceRelationModel, selectedModel,
      selectedContext, modelAt] at changed

theorem selected_model_exhibits_nonvacuous_accelerated_frame_gravity :
    selectedModel.NonvacuousAcceleratedFrameGravityAt := by
  simp [AcceleratedFrameGravityModel.NonvacuousAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.ComparisonSetup,
    AcceleratedFrameGravityModel.UniversalFreeFall,
    AcceleratedFrameGravityModel.AcceleratedDescriptionReproducesGravitationalMotion,
    AcceleratedFrameGravityModel.DescriptionsEquivalent,
    selectedModel, selectedContext, modelAt]

theorem all_four_selected_accelerated_frame_indices_directly_change_nonvacuous_accelerated_frame_gravity :
    selectedModel.NonvacuousAcceleratedFrameGravityAt ∧
      ¬changedReferenceFrameModel.NonvacuousAcceleratedFrameGravityAt ∧
        ¬changedAcceleratedFrameModel.NonvacuousAcceleratedFrameGravityAt ∧
          ¬changedExperimentModel.NonvacuousAcceleratedFrameGravityAt ∧
            ¬changedRegimeModel.NonvacuousAcceleratedFrameGravityAt := by
  simp [AcceleratedFrameGravityModel.NonvacuousAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.ComparisonSetup,
    AcceleratedFrameGravityModel.UniversalFreeFall,
    AcceleratedFrameGravityModel.AcceleratedDescriptionReproducesGravitationalMotion,
    AcceleratedFrameGravityModel.DescriptionsEquivalent,
    changedReferenceFrameModel, changedAcceleratedFrameModel,
    changedExperimentModel, changedRegimeModel,
    selectedModel, selectedContext, modelAt]

theorem all_four_accelerated_frame_relation_families_directly_change_nonvacuous_accelerated_frame_gravity :
    selectedModel.NonvacuousAcceleratedFrameGravityAt ∧
      ¬changedComparisonSetupRelationModel.NonvacuousAcceleratedFrameGravityAt ∧
        ¬changedUniversalFreeFallRelationModel.NonvacuousAcceleratedFrameGravityAt ∧
          ¬changedMotionReproductionRelationModel.NonvacuousAcceleratedFrameGravityAt ∧
            ¬changedDescriptionEquivalenceRelationModel.NonvacuousAcceleratedFrameGravityAt := by
  simp [AcceleratedFrameGravityModel.NonvacuousAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.ComparisonSetup,
    AcceleratedFrameGravityModel.UniversalFreeFall,
    AcceleratedFrameGravityModel.AcceleratedDescriptionReproducesGravitationalMotion,
    AcceleratedFrameGravityModel.DescriptionsEquivalent,
    changedComparisonSetupRelationModel,
    changedUniversalFreeFallRelationModel,
    changedMotionReproductionRelationModel,
    changedDescriptionEquivalenceRelationModel,
    selectedModel, selectedContext, modelAt]

theorem all_eight_accelerated_frame_model_components_directly_change_nonvacuous_accelerated_frame_gravity :
    (selectedModel.NonvacuousAcceleratedFrameGravityAt ∧
      ¬changedReferenceFrameModel.NonvacuousAcceleratedFrameGravityAt ∧
        ¬changedAcceleratedFrameModel.NonvacuousAcceleratedFrameGravityAt ∧
          ¬changedExperimentModel.NonvacuousAcceleratedFrameGravityAt ∧
            ¬changedRegimeModel.NonvacuousAcceleratedFrameGravityAt) ∧
      (selectedModel.NonvacuousAcceleratedFrameGravityAt ∧
        ¬changedComparisonSetupRelationModel.NonvacuousAcceleratedFrameGravityAt ∧
          ¬changedUniversalFreeFallRelationModel.NonvacuousAcceleratedFrameGravityAt ∧
            ¬changedMotionReproductionRelationModel.NonvacuousAcceleratedFrameGravityAt ∧
              ¬changedDescriptionEquivalenceRelationModel.NonvacuousAcceleratedFrameGravityAt) :=
  ⟨all_four_selected_accelerated_frame_indices_directly_change_nonvacuous_accelerated_frame_gravity,
    all_four_accelerated_frame_relation_families_directly_change_nonvacuous_accelerated_frame_gravity⟩

end ModelSensitivity

namespace Countermodels

/-- The physically different frame roles used in Einstein's two arguments. -/
inductive PhysicalGravityFrameRole where
  | homogeneousGravitationalRest1911
  | gravityFreeUniformAcceleration1911
  | galileanInertial1916
  | uniformlyAcceleratedCoordinates1916
  | nonuniformAccelerationControl
deriving DecidableEq, Repr

/-- Frame labels retain the actual acceleration and gravity-free conditions. -/
structure PhysicalGravityFrame where
  role : PhysicalGravityFrameRole
  coordinateAcceleration : Nat
  gravitationalAcceleration : Nat
  gravityFree : Bool
  uniformlyAccelerated : Bool
  inertial : Bool
deriving DecidableEq, Repr

inductive PhysicalFallingBody where
  | ironSphere1911
  | copperSphere1911
  | woodenSphere1916
  | aluminumSphere1916
  | lightSignalControl
deriving DecidableEq, Repr

/-- Distinct material compositions and their observed accelerations are data. -/
structure PhysicalGravityExperiment where
  firstBody : PhysicalFallingBody
  secondBody : PhysicalFallingBody
  firstAcceleration : Nat
  secondAcceleration : Nat
  resolvesTidalSeparation : Bool
deriving DecidableEq, Repr

inductive PhysicalGravityRegimeRole where
  | firstOrderHomogeneousPatch1911
  | selectedFourDimensionalRegion1916
  | extendedTidalRegionControl
  | nonuniformFieldControl
deriving DecidableEq, Repr

/-- Scope includes dimension, approximation order, size, and tidal content. -/
structure PhysicalGravityRegime where
  role : PhysicalGravityRegimeRole
  spacetimeDimension : Nat
  firstOrderOnly : Bool
  regionExtent : Nat
  tidalAccelerationDifference : Nat
deriving DecidableEq, Repr

inductive PhysicalAcceleratedGravitySource where
  | einstein1911HomogeneousFieldMechanicalComparison
  | einstein1916CompositionIndependentAcceleratedCoordinates
deriving DecidableEq, Repr

inductive PhysicalAcceleratedGravitySourceBridge where
  | homogeneousGravitationalRestFrame1911
  | gravityFreeUniformlyAcceleratedFrame1911
  | matchedGravityAndFrameAcceleration1911
  | equalMaterialFreeFall1911
  | ordinaryMechanicalComparison1911
  | firstOrderHomogeneousScope1911
  | arbitraryFieldNotRemovableByOneFrame1911
  | allProcessEquivalenceNeedsSeparateHypothesis1911
  | galileanInertialReference1916
  | uniformlyAcceleratedTranslation1916
  | compositionIndependentBodyAcceleration1916
  | selectedFourDimensionalRegion1916
  | eotvosCompositionIndependenceEvidence1916
  | equalCoordinateDescriptionStanding1916
  | generalCovarianceNeedsAdditionalPostulate1916
  | metricFieldEquationNeedsIndependentSelection1916
deriving DecidableEq, Repr

inductive PhysicalAcceleratedGravityInterpretiveClaim where
  | scopedHomogeneousMechanicalEquivalence1911
  | scopedCompositionIndependentCoordinateEquivalence1916
  | allPhysicalProcessesEquivalentWithoutAdditionalHypothesis1911
  | exactPredictionBeyondFirstOrder1911
  | globalRemovalOfCurvedGravityByOneFrame1916
  | metricFieldEquationDerivedFromFrameComparison1916
  | strongEquivalenceForSelfGravitatingBodies1916
deriving DecidableEq, Repr

def physical1911GravitationalRestFrame : PhysicalGravityFrame where
  role := .homogeneousGravitationalRest1911
  coordinateAcceleration := 0
  gravitationalAcceleration := 3
  gravityFree := false
  uniformlyAccelerated := false
  inertial := false

def physical1911GravityFreeAcceleratedFrame : PhysicalGravityFrame where
  role := .gravityFreeUniformAcceleration1911
  coordinateAcceleration := 3
  gravitationalAcceleration := 0
  gravityFree := true
  uniformlyAccelerated := true
  inertial := false

def physical1916GalileanInertialFrame : PhysicalGravityFrame where
  role := .galileanInertial1916
  coordinateAcceleration := 0
  gravitationalAcceleration := 0
  gravityFree := true
  uniformlyAccelerated := false
  inertial := true

def physical1916UniformlyAcceleratedCoordinateFrame : PhysicalGravityFrame where
  role := .uniformlyAcceleratedCoordinates1916
  coordinateAcceleration := 3
  gravitationalAcceleration := 0
  gravityFree := true
  uniformlyAccelerated := true
  inertial := false

def physical1911DistinctMaterialFreeFall : PhysicalGravityExperiment where
  firstBody := .ironSphere1911
  secondBody := .copperSphere1911
  firstAcceleration := 3
  secondAcceleration := 3
  resolvesTidalSeparation := false

def physical1916CompositionIndependentFreeFall : PhysicalGravityExperiment where
  firstBody := .woodenSphere1916
  secondBody := .aluminumSphere1916
  firstAcceleration := 3
  secondAcceleration := 3
  resolvesTidalSeparation := false

def physicalExtendedTidalBodyPair : PhysicalGravityExperiment where
  firstBody := .woodenSphere1916
  secondBody := .aluminumSphere1916
  firstAcceleration := 3
  secondAcceleration := 5
  resolvesTidalSeparation := true

def physical1911FirstOrderHomogeneousRegime : PhysicalGravityRegime where
  role := .firstOrderHomogeneousPatch1911
  spacetimeDimension := 4
  firstOrderOnly := true
  regionExtent := 1
  tidalAccelerationDifference := 0

def physical1916SelectedFourDimensionalRegime : PhysicalGravityRegime where
  role := .selectedFourDimensionalRegion1916
  spacetimeDimension := 4
  firstOrderOnly := false
  regionExtent := 1
  tidalAccelerationDifference := 0

def physicalExtendedTidalRegime : PhysicalGravityRegime where
  role := .extendedTidalRegionControl
  spacetimeDimension := 4
  firstOrderOnly := false
  regionExtent := 2
  tidalAccelerationDifference := 2

def physicalMaterialBodyAt (body : PhysicalFallingBody) : Prop :=
  body ≠ .lightSignalControl

def PhysicalCompositionIndependentFallAt
    (experiment : PhysicalGravityExperiment)
    (regime : PhysicalGravityRegime) : Prop :=
  experiment.firstBody ≠ experiment.secondBody ∧
    physicalMaterialBodyAt experiment.firstBody ∧
      physicalMaterialBodyAt experiment.secondBody ∧
        experiment.firstAcceleration = experiment.secondAcceleration ∧
          0 < experiment.firstAcceleration ∧
            regime.tidalAccelerationDifference = 0

def PhysicalHomogeneousFirstOrderComparisonAt
    (reference accelerated : PhysicalGravityFrame)
    (experiment : PhysicalGravityExperiment)
    (regime : PhysicalGravityRegime) : Prop :=
  reference.role = .homogeneousGravitationalRest1911 ∧
    accelerated.role = .gravityFreeUniformAcceleration1911 ∧
      reference.gravityFree = false ∧
        accelerated.gravityFree = true ∧
          accelerated.uniformlyAccelerated = true ∧
            0 < reference.gravitationalAcceleration ∧
              reference.gravitationalAcceleration =
                  accelerated.coordinateAcceleration ∧
                experiment.firstAcceleration =
                    reference.gravitationalAcceleration ∧
                  regime.role = .firstOrderHomogeneousPatch1911 ∧
                    regime.firstOrderOnly = true ∧
                      regime.spacetimeDimension = 4 ∧
                        regime.regionExtent = 1 ∧
                          regime.tidalAccelerationDifference = 0

def PhysicalAcceleratedCoordinateComparisonAt
    (reference accelerated : PhysicalGravityFrame)
    (experiment : PhysicalGravityExperiment)
    (regime : PhysicalGravityRegime) : Prop :=
  reference.role = .galileanInertial1916 ∧
    reference.inertial = true ∧
      accelerated.role = .uniformlyAcceleratedCoordinates1916 ∧
        accelerated.gravityFree = true ∧
          accelerated.uniformlyAccelerated = true ∧
            0 < accelerated.coordinateAcceleration ∧
              experiment.firstAcceleration =
                  accelerated.coordinateAcceleration ∧
                regime.role = .selectedFourDimensionalRegion1916 ∧
                  regime.spacetimeDimension = 4 ∧
                    regime.regionExtent = 1 ∧
                      regime.tidalAccelerationDifference = 0

def PhysicalAcceleratedGravityComparisonAt
    (reference accelerated : PhysicalGravityFrame)
    (experiment : PhysicalGravityExperiment)
    (regime : PhysicalGravityRegime) : Prop :=
  PhysicalHomogeneousFirstOrderComparisonAt
      reference accelerated experiment regime ∨
    PhysicalAcceleratedCoordinateComparisonAt
      reference accelerated experiment regime

def PhysicalScopedMechanicalEquivalenceAt
    (reference accelerated : PhysicalGravityFrame)
    (experiment : PhysicalGravityExperiment)
    (regime : PhysicalGravityRegime) : Prop :=
  PhysicalAcceleratedGravityComparisonAt
      reference accelerated experiment regime ∧
    PhysicalCompositionIndependentFallAt experiment regime ∧
      experiment.resolvesTidalSeparation = false

def physicalAcceleratedGravityContext
    (reference accelerated : PhysicalGravityFrame)
    (experiment : PhysicalGravityExperiment)
    (regime : PhysicalGravityRegime) :
    AcceleratedFrameGravityContext
      PhysicalGravityFrame PhysicalGravityExperiment PhysicalGravityRegime where
  selectedReferenceFrame := reference
  selectedAcceleratedFrame := accelerated
  selectedExperiment := experiment
  selectedRegime := regime
  acceleratedComparisonSetupAt := PhysicalAcceleratedGravityComparisonAt
  universalFreeFallAt := fun _ trial scope =>
    PhysicalCompositionIndependentFallAt trial scope
  acceleratedDescriptionReproducesGravitationalMotionAt :=
    fun inertial moving trial scope =>
      PhysicalAcceleratedGravityComparisonAt inertial moving trial scope ∧
        PhysicalCompositionIndependentFallAt trial scope ∧
          trial.firstAcceleration = moving.coordinateAcceleration
  descriptionsEquivalentAt := PhysicalScopedMechanicalEquivalenceAt

def physicalEinstein1911GravityContext :=
  physicalAcceleratedGravityContext
    physical1911GravitationalRestFrame
    physical1911GravityFreeAcceleratedFrame
    physical1911DistinctMaterialFreeFall
    physical1911FirstOrderHomogeneousRegime

def physicalEinstein1916GravityContext :=
  physicalAcceleratedGravityContext
    physical1916GalileanInertialFrame
    physical1916UniformlyAcceleratedCoordinateFrame
    physical1916CompositionIndependentFreeFall
    physical1916SelectedFourDimensionalRegime

def physicalEinstein1911GravityModel :
    AcceleratedFrameGravityModel
      PhysicalGravityFrame PhysicalGravityExperiment PhysicalGravityRegime :=
  physicalEinstein1911GravityContext.modelAt
    physical1911GravitationalRestFrame
    physical1911GravityFreeAcceleratedFrame
    physical1911DistinctMaterialFreeFall
    physical1911FirstOrderHomogeneousRegime

def physicalEinstein1916GravityModel :
    AcceleratedFrameGravityModel
      PhysicalGravityFrame PhysicalGravityExperiment PhysicalGravityRegime :=
  physicalEinstein1916GravityContext.modelAt
    physical1916GalileanInertialFrame
    physical1916UniformlyAcceleratedCoordinateFrame
    physical1916CompositionIndependentFreeFall
    physical1916SelectedFourDimensionalRegime

def physicalAcceleratedGravitySourceBridges :
    PhysicalAcceleratedGravitySource → List PhysicalAcceleratedGravitySourceBridge
  | .einstein1911HomogeneousFieldMechanicalComparison =>
      [.homogeneousGravitationalRestFrame1911,
        .gravityFreeUniformlyAcceleratedFrame1911,
        .matchedGravityAndFrameAcceleration1911,
        .equalMaterialFreeFall1911,
        .ordinaryMechanicalComparison1911,
        .firstOrderHomogeneousScope1911,
        .arbitraryFieldNotRemovableByOneFrame1911,
        .allProcessEquivalenceNeedsSeparateHypothesis1911]
  | .einstein1916CompositionIndependentAcceleratedCoordinates =>
      [.galileanInertialReference1916,
        .uniformlyAcceleratedTranslation1916,
        .compositionIndependentBodyAcceleration1916,
        .selectedFourDimensionalRegion1916,
        .eotvosCompositionIndependenceEvidence1916,
        .equalCoordinateDescriptionStanding1916,
        .generalCovarianceNeedsAdditionalPostulate1916,
        .metricFieldEquationNeedsIndependentSelection1916]

def physicalAcceleratedGravitySourceBridgeAt
    (source : PhysicalAcceleratedGravitySource)
    (bridge : PhysicalAcceleratedGravitySourceBridge) : Prop :=
  bridge ∈ physicalAcceleratedGravitySourceBridges source

def physicalAcceleratedGravitySourceReferenceAt :
    PhysicalAcceleratedGravitySource → PhysicalGravityFrame
  | .einstein1911HomogeneousFieldMechanicalComparison =>
      physical1911GravitationalRestFrame
  | .einstein1916CompositionIndependentAcceleratedCoordinates =>
      physical1916GalileanInertialFrame

def physicalAcceleratedGravitySourceAcceleratedFrameAt :
    PhysicalAcceleratedGravitySource → PhysicalGravityFrame
  | .einstein1911HomogeneousFieldMechanicalComparison =>
      physical1911GravityFreeAcceleratedFrame
  | .einstein1916CompositionIndependentAcceleratedCoordinates =>
      physical1916UniformlyAcceleratedCoordinateFrame

def physicalAcceleratedGravitySourceExperimentAt :
    PhysicalAcceleratedGravitySource → PhysicalGravityExperiment
  | .einstein1911HomogeneousFieldMechanicalComparison =>
      physical1911DistinctMaterialFreeFall
  | .einstein1916CompositionIndependentAcceleratedCoordinates =>
      physical1916CompositionIndependentFreeFall

def physicalAcceleratedGravitySourceRegimeAt :
    PhysicalAcceleratedGravitySource → PhysicalGravityRegime
  | .einstein1911HomogeneousFieldMechanicalComparison =>
      physical1911FirstOrderHomogeneousRegime
  | .einstein1916CompositionIndependentAcceleratedCoordinates =>
      physical1916SelectedFourDimensionalRegime

def PhysicalSourceAcceleratedFrameGravityAt
    (source : PhysicalAcceleratedGravitySource)
    (model : AcceleratedFrameGravityModel
      PhysicalGravityFrame PhysicalGravityExperiment PhysicalGravityRegime) :
    Prop :=
  model.NonvacuousAcceleratedFrameGravityAt ∧
    model.referenceFrame = physicalAcceleratedGravitySourceReferenceAt source ∧
      model.acceleratedFrame =
          physicalAcceleratedGravitySourceAcceleratedFrameAt source ∧
        model.experiment = physicalAcceleratedGravitySourceExperimentAt source ∧
          model.regime = physicalAcceleratedGravitySourceRegimeAt source

def physicalGravityInterpretationPossibility :
    PossibilityStatusContext
      PhysicalAcceleratedGravityInterpretiveClaim
      PhysicalAcceleratedGravitySource where
  consideredPossibleAt := fun claim source =>
    (claim = .allPhysicalProcessesEquivalentWithoutAdditionalHypothesis1911 ∧
        source = .einstein1911HomogeneousFieldMechanicalComparison) ∨
      (claim = .exactPredictionBeyondFirstOrder1911 ∧
        source = .einstein1911HomogeneousFieldMechanicalComparison) ∨
        (claim = .globalRemovalOfCurvedGravityByOneFrame1916 ∧
          source = .einstein1916CompositionIndependentAcceleratedCoordinates) ∨
          (claim = .metricFieldEquationDerivedFromFrameComparison1916 ∧
            source = .einstein1916CompositionIndependentAcceleratedCoordinates) ∨
            (claim = .strongEquivalenceForSelfGravitatingBodies1916 ∧
              source = .einstein1916CompositionIndependentAcceleratedCoordinates)

def physicalGravityInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalAcceleratedGravityInterpretiveClaim
      PhysicalAcceleratedGravitySource where
  establishedAt := fun claim source =>
    (claim = .scopedHomogeneousMechanicalEquivalence1911 ∧
        source = .einstein1911HomogeneousFieldMechanicalComparison) ∨
      (claim = .scopedCompositionIndependentCoordinateEquivalence1916 ∧
        source = .einstein1916CompositionIndependentAcceleratedCoordinates)

def physical1911MismatchedAccelerationModel :=
  { physicalEinstein1911GravityModel with
      acceleratedFrame :=
        { physical1911GravityFreeAcceleratedFrame with
            coordinateAcceleration := 4 } }

def physical1911SameCompositionModel :=
  { physicalEinstein1911GravityModel with
      experiment :=
        { physical1911DistinctMaterialFreeFall with
            secondBody := .ironSphere1911 } }

def physical1911NonmaterialLightSubstitutionModel :=
  { physicalEinstein1911GravityModel with
      experiment :=
        { physical1911DistinctMaterialFreeFall with
            firstBody := .lightSignalControl } }

def physical1911BeyondFirstOrderModel :=
  { physicalEinstein1911GravityModel with
      regime :=
        { physical1911FirstOrderHomogeneousRegime with
            firstOrderOnly := false } }

def physical1916NoninertialReferenceModel :=
  { physicalEinstein1916GravityModel with
      referenceFrame := physical1911GravitationalRestFrame }

def physical1916NonuniformAccelerationModel :=
  { physicalEinstein1916GravityModel with
      acceleratedFrame :=
        { physical1916UniformlyAcceleratedCoordinateFrame with
            role := .nonuniformAccelerationControl
            uniformlyAccelerated := false } }

def physical1916CompositionDependentFallModel :=
  { physicalEinstein1916GravityModel with
      experiment :=
        { physical1916CompositionIndependentFreeFall with
            secondAcceleration := 4 } }

def physical1916SameBodyModel :=
  { physicalEinstein1916GravityModel with
      experiment :=
        { physical1916CompositionIndependentFreeFall with
            secondBody := .woodenSphere1916 } }

def physical1916ExtendedTidalSubstitutionModel :=
  { physicalEinstein1916GravityModel with
      experiment := physicalExtendedTidalBodyPair
      regime := physicalExtendedTidalRegime }

def PhysicalTidalDistinguishabilityAt
    (experiment : PhysicalGravityExperiment)
    (regime : PhysicalGravityRegime) : Prop :=
  experiment.resolvesTidalSeparation = true ∧
    0 < regime.tidalAccelerationDifference ∧
      experiment.firstAcceleration ≠ experiment.secondAcceleration

theorem physical_1911_homogeneous_gravity_comparison_is_nonvacuous :
    PhysicalSourceAcceleratedFrameGravityAt
      .einstein1911HomogeneousFieldMechanicalComparison
        physicalEinstein1911GravityModel := by
  simp [PhysicalSourceAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.NonvacuousAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.ComparisonSetup,
    AcceleratedFrameGravityModel.UniversalFreeFall,
    AcceleratedFrameGravityModel.AcceleratedDescriptionReproducesGravitationalMotion,
    AcceleratedFrameGravityModel.DescriptionsEquivalent,
    physicalEinstein1911GravityModel, physicalEinstein1911GravityContext,
    physicalAcceleratedGravityContext, modelAt,
    PhysicalAcceleratedGravityComparisonAt,
    PhysicalHomogeneousFirstOrderComparisonAt,
    PhysicalAcceleratedCoordinateComparisonAt,
    PhysicalCompositionIndependentFallAt,
    PhysicalScopedMechanicalEquivalenceAt,
    physicalMaterialBodyAt,
    physical1911GravitationalRestFrame,
    physical1911GravityFreeAcceleratedFrame,
    physical1911DistinctMaterialFreeFall,
    physical1911FirstOrderHomogeneousRegime,
    physicalAcceleratedGravitySourceReferenceAt,
    physicalAcceleratedGravitySourceAcceleratedFrameAt,
    physicalAcceleratedGravitySourceExperimentAt,
    physicalAcceleratedGravitySourceRegimeAt]

theorem physical_1916_composition_independent_coordinate_comparison_is_nonvacuous :
    PhysicalSourceAcceleratedFrameGravityAt
      .einstein1916CompositionIndependentAcceleratedCoordinates
        physicalEinstein1916GravityModel := by
  simp [PhysicalSourceAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.NonvacuousAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.ComparisonSetup,
    AcceleratedFrameGravityModel.UniversalFreeFall,
    AcceleratedFrameGravityModel.AcceleratedDescriptionReproducesGravitationalMotion,
    AcceleratedFrameGravityModel.DescriptionsEquivalent,
    physicalEinstein1916GravityModel, physicalEinstein1916GravityContext,
    physicalAcceleratedGravityContext, modelAt,
    PhysicalAcceleratedGravityComparisonAt,
    PhysicalHomogeneousFirstOrderComparisonAt,
    PhysicalAcceleratedCoordinateComparisonAt,
    PhysicalCompositionIndependentFallAt,
    PhysicalScopedMechanicalEquivalenceAt,
    physicalMaterialBodyAt,
    physical1916GalileanInertialFrame,
    physical1916UniformlyAcceleratedCoordinateFrame,
    physical1916CompositionIndependentFreeFall,
    physical1916SelectedFourDimensionalRegime,
    physicalAcceleratedGravitySourceReferenceAt,
    physicalAcceleratedGravitySourceAcceleratedFrameAt,
    physicalAcceleratedGravitySourceExperimentAt,
    physicalAcceleratedGravitySourceRegimeAt]

theorem an_extended_tidal_field_is_not_removed_by_uniform_acceleration :
    PhysicalTidalDistinguishabilityAt
        physicalExtendedTidalBodyPair physicalExtendedTidalRegime ∧
      physicalExtendedTidalBodyPair.firstAcceleration +
          physical1916UniformlyAcceleratedCoordinateFrame.coordinateAcceleration ≠
        physicalExtendedTidalBodyPair.secondAcceleration +
          physical1916UniformlyAcceleratedCoordinateFrame.coordinateAcceleration := by
  simp [PhysicalTidalDistinguishabilityAt, physicalExtendedTidalBodyPair,
    physicalExtendedTidalRegime,
    physical1916UniformlyAcceleratedCoordinateFrame]

theorem accelerated_gravity_source_overclaims_remain_epistemically_open :
    physicalGravityInterpretationPossibility.TentativeAt
          physicalGravityInterpretationEstablishment
            .allPhysicalProcessesEquivalentWithoutAdditionalHypothesis1911
              .einstein1911HomogeneousFieldMechanicalComparison ∧
      physicalGravityInterpretationPossibility.TentativeAt
          physicalGravityInterpretationEstablishment
            .exactPredictionBeyondFirstOrder1911
              .einstein1911HomogeneousFieldMechanicalComparison ∧
        physicalGravityInterpretationPossibility.TentativeAt
            physicalGravityInterpretationEstablishment
              .globalRemovalOfCurvedGravityByOneFrame1916
                .einstein1916CompositionIndependentAcceleratedCoordinates ∧
          physicalGravityInterpretationPossibility.TentativeAt
              physicalGravityInterpretationEstablishment
                .metricFieldEquationDerivedFromFrameComparison1916
                  .einstein1916CompositionIndependentAcceleratedCoordinates ∧
            physicalGravityInterpretationPossibility.TentativeAt
                physicalGravityInterpretationEstablishment
                  .strongEquivalenceForSelfGravitatingBodies1916
                    .einstein1916CompositionIndependentAcceleratedCoordinates := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalGravityInterpretationPossibility,
    physicalGravityInterpretationEstablishment]

theorem accelerated_gravity_distinguishes_homogeneous_fields_inertial_frames_compositions_tidal_scope_and_source_limits :
    physicalEinstein1911GravityModel.referenceFrame ≠
        physicalEinstein1916GravityModel.referenceFrame ∧
      physicalEinstein1911GravityModel.acceleratedFrame ≠
          physicalEinstein1916GravityModel.acceleratedFrame ∧
        physicalEinstein1911GravityModel.experiment.firstBody ≠
            physicalEinstein1911GravityModel.experiment.secondBody ∧
          physicalEinstein1916GravityModel.experiment.firstBody ≠
              physicalEinstein1916GravityModel.experiment.secondBody ∧
            physicalEinstein1911GravityModel.regime.firstOrderOnly = true ∧
              physicalEinstein1916GravityModel.regime.spacetimeDimension = 4 ∧
                physicalEinstein1911GravityModel.referenceFrame.gravitationalAcceleration =
                    physicalEinstein1911GravityModel.acceleratedFrame.coordinateAcceleration ∧
                  physicalAcceleratedGravitySourceBridgeAt
                      .einstein1911HomogeneousFieldMechanicalComparison
                        .matchedGravityAndFrameAcceleration1911 ∧
                    physicalAcceleratedGravitySourceBridgeAt
                        .einstein1911HomogeneousFieldMechanicalComparison
                          .arbitraryFieldNotRemovableByOneFrame1911 ∧
                      ¬physicalAcceleratedGravitySourceBridgeAt
                          .einstein1911HomogeneousFieldMechanicalComparison
                            .eotvosCompositionIndependenceEvidence1916 ∧
                        physicalAcceleratedGravitySourceBridgeAt
                            .einstein1916CompositionIndependentAcceleratedCoordinates
                              .eotvosCompositionIndependenceEvidence1916 ∧
                          physicalAcceleratedGravitySourceBridgeAt
                              .einstein1916CompositionIndependentAcceleratedCoordinates
                                .metricFieldEquationNeedsIndependentSelection1916 ∧
                            ¬physicalAcceleratedGravitySourceBridgeAt
                                .einstein1916CompositionIndependentAcceleratedCoordinates
                                  .firstOrderHomogeneousScope1911 ∧
                              ¬PhysicalSourceAcceleratedFrameGravityAt
                                  .einstein1911HomogeneousFieldMechanicalComparison
                                    physical1911MismatchedAccelerationModel ∧
                                ¬PhysicalSourceAcceleratedFrameGravityAt
                                    .einstein1911HomogeneousFieldMechanicalComparison
                                      physical1911SameCompositionModel ∧
                                  ¬PhysicalSourceAcceleratedFrameGravityAt
                                      .einstein1911HomogeneousFieldMechanicalComparison
                                        physical1911NonmaterialLightSubstitutionModel ∧
                                    ¬PhysicalSourceAcceleratedFrameGravityAt
                                        .einstein1911HomogeneousFieldMechanicalComparison
                                          physical1911BeyondFirstOrderModel ∧
                                      ¬PhysicalSourceAcceleratedFrameGravityAt
                                          .einstein1916CompositionIndependentAcceleratedCoordinates
                                            physical1916NoninertialReferenceModel ∧
                                        ¬PhysicalSourceAcceleratedFrameGravityAt
                                            .einstein1916CompositionIndependentAcceleratedCoordinates
                                              physical1916NonuniformAccelerationModel ∧
                                          ¬PhysicalSourceAcceleratedFrameGravityAt
                                              .einstein1916CompositionIndependentAcceleratedCoordinates
                                                physical1916CompositionDependentFallModel ∧
                                            ¬PhysicalSourceAcceleratedFrameGravityAt
                                                .einstein1916CompositionIndependentAcceleratedCoordinates
                                                  physical1916SameBodyModel ∧
                                              ¬PhysicalSourceAcceleratedFrameGravityAt
                                                  .einstein1916CompositionIndependentAcceleratedCoordinates
                                                    physical1916ExtendedTidalSubstitutionModel ∧
                                                ¬PhysicalSourceAcceleratedFrameGravityAt
                                                    .einstein1911HomogeneousFieldMechanicalComparison
                                                      physicalEinstein1916GravityModel ∧
                                                  ¬PhysicalSourceAcceleratedFrameGravityAt
                                                      .einstein1916CompositionIndependentAcceleratedCoordinates
                                                        physicalEinstein1911GravityModel ∧
                                                    PhysicalTidalDistinguishabilityAt
                                                        physicalExtendedTidalBodyPair
                                                          physicalExtendedTidalRegime ∧
                                                      PhysicalSourceAcceleratedFrameGravityAt
                                                          .einstein1911HomogeneousFieldMechanicalComparison
                                                            physicalEinstein1911GravityModel ∧
                                                        PhysicalSourceAcceleratedFrameGravityAt
                                                            .einstein1916CompositionIndependentAcceleratedCoordinates
                                                              physicalEinstein1916GravityModel := by
  simp [PhysicalSourceAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.NonvacuousAcceleratedFrameGravityAt,
    AcceleratedFrameGravityModel.ComparisonSetup,
    AcceleratedFrameGravityModel.UniversalFreeFall,
    AcceleratedFrameGravityModel.AcceleratedDescriptionReproducesGravitationalMotion,
    AcceleratedFrameGravityModel.DescriptionsEquivalent,
    physicalEinstein1911GravityModel, physicalEinstein1911GravityContext,
    physicalEinstein1916GravityModel, physicalEinstein1916GravityContext,
    physicalAcceleratedGravityContext, modelAt,
    PhysicalAcceleratedGravityComparisonAt,
    PhysicalHomogeneousFirstOrderComparisonAt,
    PhysicalAcceleratedCoordinateComparisonAt,
    PhysicalCompositionIndependentFallAt,
    PhysicalScopedMechanicalEquivalenceAt,
    PhysicalTidalDistinguishabilityAt,
    physicalMaterialBodyAt,
    physical1911GravitationalRestFrame,
    physical1911GravityFreeAcceleratedFrame,
    physical1916GalileanInertialFrame,
    physical1916UniformlyAcceleratedCoordinateFrame,
    physical1911DistinctMaterialFreeFall,
    physical1916CompositionIndependentFreeFall,
    physicalExtendedTidalBodyPair,
    physical1911FirstOrderHomogeneousRegime,
    physical1916SelectedFourDimensionalRegime,
    physicalExtendedTidalRegime,
    physicalAcceleratedGravitySourceBridgeAt,
    physicalAcceleratedGravitySourceBridges,
    physicalAcceleratedGravitySourceReferenceAt,
    physicalAcceleratedGravitySourceAcceleratedFrameAt,
    physicalAcceleratedGravitySourceExperimentAt,
    physicalAcceleratedGravitySourceRegimeAt,
    physical1911MismatchedAccelerationModel,
    physical1911SameCompositionModel,
    physical1911NonmaterialLightSubstitutionModel,
    physical1911BeyondFirstOrderModel,
    physical1916NoninertialReferenceModel,
    physical1916NonuniformAccelerationModel,
    physical1916CompositionDependentFallModel,
    physical1916SameBodyModel,
    physical1916ExtendedTidalSubstitutionModel]

end Countermodels

end AcceleratedFrameGravityContext

end PhysicsLogic.Framework
