import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.SpacetimeAndBackground
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Vacuum Metric Dynamics

Einstein 1916 and Schwarzschild 1916 independently use the same narrow
general-relativistic inference pattern. A physical metric is governed by a
field equation rather than fixed independently, the selected situation is
vacuum, the metric satisfies the vacuum equation, and a freely moving test
worldline satisfies the motion equation selected by that metric.

The proof-free shared model retains the selected metric, situation, worldline,
and all nine relation families used by this route. Each paper must therefore
certify that its named model has exactly its paper-local physical semantics
before the shared deductions apply.

This module does not define a Lorentzian metric, curvature, Einstein's
equations, a connection, spherical symmetry, a point mass, or a geodesic
calculation. Those meanings and the bridges establishing the equation and
motion claims remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uMetric uModel uWorldline uMotionEquation uTheory uWorld uDerivation

/--
Proof-free data and relation families selected by one exact vacuum metric
calculation.

No field supplies a proof that the metric is physical or dynamical, that the
situation is vacuum, that either bridge is valid, or that the route applies.
-/
structure VacuumMetricCalculationModel
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline)
    (MotionEquation : Type uMotionEquation) where
  metric : Metric
  situation : Model
  worldline : Worldline
  physicalMetric : Metric → Prop
  dynamicallyRelevant : Metric → Prop
  fixedIndependentlyOfSource : Metric → Prop
  governedByFieldEquation : Metric → Model → Prop
  matterAbsent : Model → Prop
  vacuumEquationSatisfied : Metric → Model → Prop
  freeTestWorldlineAt : Worldline → Model → Prop
  motionEquationOf : Metric → MotionEquation
  worldlineSatisfiesMotionEquation :
    Worldline → MotionEquation → Model → Prop

/--
Proof-free constraint selecting one exact vacuum-metric calculation.
It stores no route-applicability, field-equation, or free-motion proof.
-/
structure VacuumMetricDynamicsConstraint
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline)
    (MotionEquation : Type uMotionEquation) where
  calculation :
    VacuumMetricCalculationModel
      Metric Model Worldline MotionEquation

/--
Source-sensitive constraint pairing the selected calculation with one typed
paper-local derivation and its proposition-valued realization relation.
It contains no proof that the derivation or shared route obtains.
-/
structure VacuumMetricDynamicsDerivationConstraint
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline)
    (MotionEquation : Type uMotionEquation)
    (Derivation : Type uDerivation) where
  metricConstraint :
    VacuumMetricDynamicsConstraint
      Metric Model Worldline MotionEquation
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated dynamical-vacuum/free-motion phenomenon explained by the shared
route. The selected metric, situation, and worldline are data, not proofs.
-/
structure VacuumMetricDynamicsPhenomenon
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline) where
  metric : Metric
  situation : Model
  worldline : Worldline

/-- A paper-local gravitational theory paired with the exact selected model. -/
structure VacuumMetricTheory
    (Theory : Type uTheory)
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline)
    (MotionEquation : Type uMotionEquation) where
  theory : Theory
  model :
    VacuumMetricCalculationModel
      Metric Model Worldline MotionEquation

/-- A represented physical situation paired with the exact selected model. -/
structure VacuumMetricWorld
    (World : Type uWorld)
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline)
    (MotionEquation : Type uMotionEquation) where
  world : World
  model :
    VacuumMetricCalculationModel
      Metric Model Worldline MotionEquation

/-- Every proposition retained by the exact shared Einstein/Schwarzschild route. -/
inductive VacuumMetricDynamicsClaim where
  | selectedVacuumMetricSemantics
  | selectedVacuumMetricSetup
  | fieldEquationGovernance
  | vacuumEquationBridge
  | freeMotionBridge
  | routeApplicable
  | dynamicalMetric
  | vacuumMetricSolution
  | metricSelectedFreeMotion
  | establishedVacuumMetricDynamics
deriving DecidableEq, Repr

/--
Paper-local theory and world meanings for the selected exact model.

These predicates remain explicit bridges. The shared framework does not
identify a metric calculation with a gravitational theory or a physical
situation.
-/
structure VacuumMetricDynamicsInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline)
    (MotionEquation : Type uMotionEquation) where
  theoryUsesMetricModel :
    Theory →
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation →
      Prop
  metricModelRepresentsWorld :
    VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation →
      World → Prop
  theoryClaim :
    Theory →
      VacuumMetricCalculationModel
          Metric Model Worldline MotionEquation →
        VacuumMetricDynamicsClaim → Prop
  physicalClaim :
    World →
      VacuumMetricCalculationModel
          Metric Model Worldline MotionEquation →
        VacuumMetricDynamicsClaim → Prop

def vacuumMetricTheoryAt
    {Theory : Type uTheory}
    {Metric : Type uMetric}
    {Model : Type uModel}
    {Worldline : Type uWorldline}
    {MotionEquation : Type uMotionEquation}
    (theory : Theory)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    VacuumMetricTheory
      Theory Metric Model Worldline MotionEquation :=
  ⟨theory, model⟩

def vacuumMetricWorldAt
    {World : Type uWorld}
    {Metric : Type uMetric}
    {Model : Type uModel}
    {Worldline : Type uWorldline}
    {MotionEquation : Type uMotionEquation}
    (world : World)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    VacuumMetricWorld
      World Metric Model Worldline MotionEquation :=
  ⟨world, model⟩

/-- Paper-local physical vocabulary from which exact calculation models are built. -/
structure VacuumMetricDynamicsContext
    (Metric : Type uMetric)
    (Model : Type uModel)
    (Worldline : Type uWorldline)
    (MotionEquation : Type uMotionEquation) where
  selectedMetric : Metric
  selectedSituation : Model
  selectedWorldline : Worldline
  physicalMetric : Metric → Prop
  dynamicallyRelevant : Metric → Prop
  fixedIndependentlyOfSource : Metric → Prop
  governedByFieldEquation : Metric → Model → Prop
  matterAbsent : Model → Prop
  vacuumEquationSatisfied : Metric → Model → Prop
  freeTestWorldlineAt : Worldline → Model → Prop
  motionEquationOf : Metric → MotionEquation
  worldlineSatisfiesMotionEquation :
    Worldline → MotionEquation → Model → Prop

namespace VacuumMetricCalculationModel

variable
  {Metric : Type uMetric}
  {Model : Type uModel}
  {Worldline : Type uWorldline}
  {MotionEquation : Type uMotionEquation}
  (model :
    VacuumMetricCalculationModel
      Metric Model Worldline MotionEquation)

/-- The exact proof-free constraint selected by this calculation. -/
def selectedVacuumMetricDynamicsConstraint :
    VacuumMetricDynamicsConstraint
      Metric Model Worldline MotionEquation where
  calculation := model

/-- The selected source-sensitive version of the vacuum-metric constraint. -/
def selectedVacuumMetricDynamicsDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    VacuumMetricDynamicsDerivationConstraint
      Metric Model Worldline MotionEquation Derivation where
  metricConstraint := model.selectedVacuumMetricDynamicsConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated phenomenon selected by this calculation. -/
def selectedVacuumMetricDynamicsPhenomenon :
    VacuumMetricDynamicsPhenomenon Metric Model Worldline where
  metric := model.metric
  situation := model.situation
  worldline := model.worldline

def toBackgroundStructureContext :
    SpacetimeAndBackground.BackgroundStructureContext Metric Model where
  physicalStructure := model.physicalMetric
  dynamicallyRelevant := model.dynamicallyRelevant
  fixedIndependentlyOfSource :=
    model.fixedIndependentlyOfSource
  governedByFieldEquation := model.governedByFieldEquation

def VacuumEquationBridge : Prop :=
  model.matterAbsent model.situation →
    model.governedByFieldEquation model.metric model.situation →
      model.vacuumEquationSatisfied model.metric model.situation

def FreeMotionBridge : Prop :=
  model.freeTestWorldlineAt model.worldline model.situation →
    model.worldlineSatisfiesMotionEquation
      model.worldline (model.motionEquationOf model.metric) model.situation

def VacuumMetricSetup : Prop :=
  model.physicalMetric model.metric ∧
    model.dynamicallyRelevant model.metric ∧
      ¬model.fixedIndependentlyOfSource model.metric ∧
        model.matterAbsent model.situation ∧
          model.freeTestWorldlineAt model.worldline model.situation

def TechnicalRouteApplicable : Prop :=
  model.VacuumMetricSetup ∧
    model.governedByFieldEquation model.metric model.situation ∧
      model.VacuumEquationBridge ∧
        model.FreeMotionBridge

def DynamicalMetric : Prop :=
  model.toBackgroundStructureContext.DynamicalStructureIn
    model.metric model.situation

def VacuumMetricSolution : Prop :=
  model.matterAbsent model.situation ∧
    model.governedByFieldEquation model.metric model.situation ∧
      model.vacuumEquationSatisfied model.metric model.situation

def MetricFreeMotion : Prop :=
  model.freeTestWorldlineAt model.worldline model.situation ∧
    model.worldlineSatisfiesMotionEquation
      model.worldline (model.motionEquationOf model.metric) model.situation

/--
The complete realized vacuum-metric result at one proof-free model.

This direct proposition is stronger than the implication-valued bridge
contracts: the selected metric is actually physical, dynamical, and not a
fixed background; the selected situation is actually vacuum; the field
equation actually governs the metric and is actually satisfied there; and the
selected free worldline actually satisfies the metric-selected motion
equation.
-/
def NonvacuousVacuumMetricDynamicsAt : Prop :=
  model.VacuumMetricSetup ∧
    model.governedByFieldEquation model.metric model.situation ∧
      model.vacuumEquationSatisfied model.metric model.situation ∧
        model.worldlineSatisfiesMotionEquation
          model.worldline (model.motionEquationOf model.metric)
            model.situation ∧
          model.DynamicalMetric ∧
            model.VacuumMetricSolution ∧
              model.MetricFreeMotion

end VacuumMetricCalculationModel

namespace VacuumMetricDynamicsContext

variable
  {Metric : Type uMetric}
  {Model : Type uModel}
  {Worldline : Type uWorldline}
  {MotionEquation : Type uMotionEquation}
  (context :
    VacuumMetricDynamicsContext
      Metric Model Worldline MotionEquation)

/-- The unique exact proof-free model selected by a paper-local context. -/
def modelAt :
    VacuumMetricCalculationModel
      Metric Model Worldline MotionEquation :=
  {
    metric := context.selectedMetric
    situation := context.selectedSituation
    worldline := context.selectedWorldline
    physicalMetric := context.physicalMetric
    dynamicallyRelevant := context.dynamicallyRelevant
    fixedIndependentlyOfSource :=
      context.fixedIndependentlyOfSource
    governedByFieldEquation := context.governedByFieldEquation
    matterAbsent := context.matterAbsent
    vacuumEquationSatisfied := context.vacuumEquationSatisfied
    freeTestWorldlineAt := context.freeTestWorldlineAt
    motionEquationOf := context.motionEquationOf
    worldlineSatisfiesMotionEquation :=
      context.worldlineSatisfiesMotionEquation
  }

/-- The selected model retains the context's three indices and nine relations. -/
def SelectedVacuumMetricSemanticsAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  model = context.modelAt

def VacuumEquationBridgeAt
    (_context :
      VacuumMetricDynamicsContext
        Metric Model Worldline MotionEquation)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  model.VacuumEquationBridge

def FreeMotionBridgeAt
    (_context :
      VacuumMetricDynamicsContext
        Metric Model Worldline MotionEquation)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  model.FreeMotionBridge

def VacuumMetricSetupAt
    (_context :
      VacuumMetricDynamicsContext
        Metric Model Worldline MotionEquation)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  model.VacuumMetricSetup

/-- Exact selected semantics together with the physical vacuum-metric setup. -/
def SelectedVacuumMetricSetupAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  context.SelectedVacuumMetricSemanticsAt model ∧
    context.VacuumMetricSetupAt model

def VacuumMetricDynamicsRouteApplicableAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  context.SelectedVacuumMetricSemanticsAt model ∧
    model.TechnicalRouteApplicable

def DynamicalMetricAt
    (_context :
      VacuumMetricDynamicsContext
        Metric Model Worldline MotionEquation)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  model.DynamicalMetric

def VacuumMetricSolutionAt
    (_context :
      VacuumMetricDynamicsContext
        Metric Model Worldline MotionEquation)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  model.VacuumMetricSolution

def MetricFreeMotionAt
    (_context :
      VacuumMetricDynamicsContext
        Metric Model Worldline MotionEquation)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  model.MetricFreeMotion

/--
The output-led shared endpoint. It retains exact selected semantics and the
direct realized metric, vacuum-equation, and free-motion content, but not the
implication-valued bridges or route used to derive them.
-/
def EstablishedVacuumMetricDynamicsAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  context.SelectedVacuumMetricSemanticsAt model ∧
    model.NonvacuousVacuumMetricDynamicsAt

/-- Compatibility name for the established output-led endpoint. -/
def VacuumMetricDynamicsAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  context.EstablishedVacuumMetricDynamicsAt model

def toStructuralExplanationContext
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    StructuralExplanationContext
      (VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation)
      (VacuumMetricDynamicsConstraint
        Metric Model Worldline MotionEquation)
      (VacuumMetricDynamicsPhenomenon Metric Model Worldline)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedVacuumMetricDynamicsConstraint ∧
        regime = () ∧
          context.VacuumMetricDynamicsRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedVacuumMetricDynamicsPhenomenon ∧
        regime = () ∧
          candidate.NonvacuousVacuumMetricDynamicsAt

def DirectStructuralVacuumMetricDynamicsExplanationAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedVacuumMetricDynamicsPhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation)
      (VacuumMetricDynamicsDerivationConstraint
        Metric Model Worldline MotionEquation Derivation)
      (VacuumMetricDynamicsPhenomenon Metric Model Worldline)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedVacuumMetricDynamicsDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedVacuumMetricDynamicsConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralVacuumMetricDynamicsExplanationAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedVacuumMetricDynamicsPhenomenon ()

def ClaimHoldsAt
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    VacuumMetricDynamicsClaim → Prop
  | .selectedVacuumMetricSemantics =>
      context.SelectedVacuumMetricSemanticsAt model
  | .selectedVacuumMetricSetup =>
      context.VacuumMetricSetupAt model
  | .fieldEquationGovernance =>
      model.governedByFieldEquation model.metric model.situation
  | .vacuumEquationBridge =>
      context.VacuumEquationBridgeAt model
  | .freeMotionBridge =>
      context.FreeMotionBridgeAt model
  | .routeApplicable =>
      context.VacuumMetricDynamicsRouteApplicableAt model
  | .dynamicalMetric =>
      context.DynamicalMetricAt model
  | .vacuumMetricSolution =>
      context.VacuumMetricSolutionAt model
  | .metricSelectedFreeMotion =>
      context.MetricFreeMotionAt model
  | .establishedVacuumMetricDynamics =>
      context.EstablishedVacuumMetricDynamicsAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation) :
    TheoryModelContext
      (VacuumMetricWorld
        World Metric Model Worldline MotionEquation)
      (VacuumMetricTheory
        Theory Metric Model Worldline MotionEquation)
      (VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation)
      VacuumMetricDynamicsClaim
      Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedVacuumMetricSetupAt model ∧
        interpretation.theoryUsesMetricModel theory.theory model
  represents model world _regime :=
    world.model = model ∧
      context.SelectedVacuumMetricSetupAt model ∧
        interpretation.metricModelRepresentsWorld model world.world
  modelEntails model claim _regime :=
    context.SelectedVacuumMetricSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _regime :=
    interpretation.theoryUsesMetricModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _regime :=
    interpretation.metricModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation)
    (theory : Theory)
    (world : World)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (vacuumMetricTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (vacuumMetricWorldAt world model) ()

def TheoryModelGroundedVacuumMetricDynamicsAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation)
    (theory : Theory)
    (world : World)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation) :
    Prop :=
  context.EstablishedVacuumMetricDynamicsAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_and_bridges_make_vacuum_metric_route_applicable
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (selected :
      context.SelectedVacuumMetricSemanticsAt model)
    (setup : context.VacuumMetricSetupAt model)
    (governed :
      model.governedByFieldEquation model.metric model.situation)
    (vacuumBridge : context.VacuumEquationBridgeAt model)
    (motionBridge : context.FreeMotionBridgeAt model) :
    context.VacuumMetricDynamicsRouteApplicableAt model :=
  ⟨selected, setup, governed, vacuumBridge, motionBridge⟩

theorem applicable_route_establishes_vacuum_metric_dynamics
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (applicable :
      context.VacuumMetricDynamicsRouteApplicableAt model) :
    context.EstablishedVacuumMetricDynamicsAt model := by
  rcases applicable with
    ⟨selected, setup, governed, vacuumBridge, motionBridge⟩
  have vacuumEquation :=
    vacuumBridge setup.2.2.2.1 governed
  have motion := motionBridge setup.2.2.2.2
  exact
    ⟨selected, setup, governed, vacuumEquation, motion,
      ⟨setup.1, setup.2.1, governed, setup.2.2.1⟩,
      ⟨setup.2.2.2.1, governed, vacuumEquation⟩,
      ⟨setup.2.2.2.2, motion⟩⟩

/--
The raw selected route directly realizes the model-native phenomenon without
passing through the output-led established wrapper.
-/
theorem
    applicable_vacuum_metric_route_establishes_nonvacuous_vacuum_metric_dynamics
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (applicable :
      context.VacuumMetricDynamicsRouteApplicableAt model) :
    model.NonvacuousVacuumMetricDynamicsAt := by
  rcases applicable with
    ⟨_selected, setup, governed, vacuumBridge, motionBridge⟩
  have vacuumEquation :=
    vacuumBridge setup.2.2.2.1 governed
  have motion := motionBridge setup.2.2.2.2
  exact
    ⟨setup, governed, vacuumEquation, motion,
      ⟨setup.1, setup.2.1, governed, setup.2.2.1⟩,
      ⟨setup.2.2.2.1, governed, vacuumEquation⟩,
      ⟨setup.2.2.2.2, motion⟩⟩

/-- The raw selected route structurally explains the selected phenomenon. -/
theorem
    applicable_route_realizes_structural_vacuum_metric_dynamics_explanation
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (applicable :
      context.VacuumMetricDynamicsRouteApplicableAt model) :
    context.DirectStructuralVacuumMetricDynamicsExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedVacuumMetricDynamicsConstraint
      model.selectedVacuumMetricDynamicsPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_vacuum_metric_route_establishes_nonvacuous_vacuum_metric_dynamics
            candidateRoute⟩

/--
A realized paper derivation and the raw shared route explain the selected
phenomenon without consuming the established endpoint or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_vacuum_metric_dynamics_explanation
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.VacuumMetricDynamicsRouteApplicableAt model) :
    context.DirectSourceStructuralVacuumMetricDynamicsExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedVacuumMetricDynamicsDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedVacuumMetricDynamicsPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_vacuum_metric_route_establishes_nonvacuous_vacuum_metric_dynamics
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_vacuum_metric_dynamics_explanation_exposes_derivation
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralVacuumMetricDynamicsExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_vacuum_metric_dynamics_explanation_entails_ordinary_explanation
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralVacuumMetricDynamicsExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralVacuumMetricDynamicsExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_vacuum_metric_dynamics_explanation
        ordinarySatisfies.2.2.2

/-- Structural explanation entails the direct situated shared phenomenon. -/
theorem
    structural_vacuum_metric_dynamics_explanation_entails_nonvacuous_dynamics
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (explanation :
      context.DirectStructuralVacuumMetricDynamicsExplanationAt model) :
    model.NonvacuousVacuumMetricDynamicsAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedVacuumMetricDynamicsPhenomenon () explanation
  exact obtains.2.2.2

/-- The established endpoint is definitionally exact and output-led. -/
theorem established_dynamics_iff_selected_semantics_and_direct_outputs
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation} :
    context.EstablishedVacuumMetricDynamicsAt model ↔
      context.SelectedVacuumMetricSemanticsAt model ∧
        model.NonvacuousVacuumMetricDynamicsAt :=
  Iff.rfl

/-- Direct realized outputs reconstruct both paper-local bridge contracts. -/
theorem established_dynamics_reconstructs_complete_route
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.VacuumMetricDynamicsRouteApplicableAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    fun _vacuum _governed => established.2.2.2.1,
    fun _free => established.2.2.2.2.1⟩

theorem setup_and_bridges_establish_vacuum_metric_dynamics
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (selected :
      context.SelectedVacuumMetricSemanticsAt model)
    (setup : context.VacuumMetricSetupAt model)
    (governed :
      model.governedByFieldEquation model.metric model.situation)
    (vacuumBridge : context.VacuumEquationBridgeAt model)
    (motionBridge : context.FreeMotionBridgeAt model) :
    context.EstablishedVacuumMetricDynamicsAt model :=
  context.applicable_route_establishes_vacuum_metric_dynamics
    (context.setup_and_bridges_make_vacuum_metric_route_applicable
      selected setup governed vacuumBridge motionBridge)

theorem established_dynamics_realizes_every_shared_claim
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedVacuumMetricSemantics => exact established.1
  | selectedVacuumMetricSetup => exact established.2.1
  | fieldEquationGovernance => exact established.2.2.1
  | vacuumEquationBridge =>
      exact fun _vacuum _governed => established.2.2.2.1
  | freeMotionBridge =>
      exact fun _free => established.2.2.2.2.1
  | routeApplicable =>
      exact context.established_dynamics_reconstructs_complete_route established
  | dynamicalMetric => exact established.2.2.2.2.2.1
  | vacuumMetricSolution => exact established.2.2.2.2.2.2.1
  | metricSelectedFreeMotion => exact established.2.2.2.2.2.2.2
  | establishedVacuumMetricDynamics => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation)
    (theory : Theory)
    (world : World)
    (model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation)
    (selected : context.SelectedVacuumMetricSemanticsAt model)
    (setup : context.VacuumMetricSetupAt model)
    (theoryUses :
      interpretation.theoryUsesMetricModel theory model)
    (represents :
      interpretation.metricModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, ⟨selected, setup⟩, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, ⟨selected, setup⟩, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

/-- Theory/model grounding exposes the exact selected physical setup. -/
theorem theory_model_grounding_exposes_selected_vacuum_metric_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation}
    {theory : Theory}
    {world : World}
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedVacuumMetricSetupAt model :=
  grounding.1.1.2.1

theorem established_dynamics_and_grounding_establish_theory_model_grounded_dynamics
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation)
    {theory : Theory}
    {world : World}
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedVacuumMetricDynamicsAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_dynamics_exposes_selected_semantics
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.SelectedVacuumMetricSemanticsAt model :=
  established.1

theorem established_dynamics_exposes_dynamical_background
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.DynamicalMetricAt model :=
  established.2.2.2.2.2.1

theorem established_dynamics_exposes_vacuum_solution
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.VacuumMetricSolutionAt model :=
  established.2.2.2.2.2.2.1

theorem established_dynamics_exposes_metric_free_motion
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.MetricFreeMotionAt model :=
  established.2.2.2.2.2.2.2

theorem established_dynamics_exposes_vacuum_equation_bridge
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.VacuumEquationBridgeAt model :=
  fun _vacuum _governed => established.2.2.2.1

theorem established_dynamics_exposes_free_motion_bridge
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.FreeMotionBridgeAt model :=
  fun _free => established.2.2.2.2.1

theorem established_dynamics_exposes_setup_and_realized_equations
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.VacuumMetricSetupAt model ∧
      model.governedByFieldEquation model.metric model.situation ∧
        model.vacuumEquationSatisfied model.metric model.situation ∧
          model.worldlineSatisfiesMotionEquation
            model.worldline (model.motionEquationOf model.metric)
              model.situation := by
  exact
    ⟨established.2.1, established.2.2.1,
      established.2.2.2.1, established.2.2.2.2.1⟩

/--
An established output-led result directly exposes its model-native content,
not merely conditional bridge contracts. Exact selected semantics is retained
separately in the established endpoint.
-/
theorem established_dynamics_exhibits_nonvacuous_vacuum_metric_dynamics
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    model.NonvacuousVacuumMetricDynamicsAt := by
  exact established.2

theorem established_dynamics_exposes_complete_route
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (established :
      context.EstablishedVacuumMetricDynamicsAt model) :
    context.VacuumMetricDynamicsRouteApplicableAt model :=
  context.established_dynamics_reconstructs_complete_route established

theorem grounded_dynamics_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation}
    {theory : Theory}
    {world : World}
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (grounded :
      context.TheoryModelGroundedVacuumMetricDynamicsAt
        interpretation theory world model) :
    context.VacuumMetricDynamicsRouteApplicableAt model :=
  context.established_dynamics_reconstructs_complete_route grounded.1

theorem grounded_dynamics_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation}
    {theory : Theory}
    {world : World}
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (grounded :
      context.TheoryModelGroundedVacuumMetricDynamicsAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_dynamics_transfers_all_metric_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      VacuumMetricDynamicsInterpretation
        Theory World Metric Model Worldline MotionEquation}
    {theory : Theory}
    {world : World}
    {model :
      VacuumMetricCalculationModel
        Metric Model Worldline MotionEquation}
    (grounded :
      context.TheoryModelGroundedVacuumMetricDynamicsAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (vacuumMetricTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (vacuumMetricWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_dynamics_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim ⟨grounded.1.1, modelClaim⟩,
      grounded.2.2.2 claim ⟨grounded.1.1, modelClaim⟩⟩

namespace Countermodels

inductive TestMetric where
  | selected
  | fixed
deriving DecidableEq

inductive TestModel where
  | vacuum
deriving DecidableEq

inductive TestWorldline where
  | free
deriving DecidableEq

inductive TestMotionEquation where
  | selected
deriving DecidableEq

def setupWithoutBridges :
    VacuumMetricDynamicsContext
      TestMetric TestModel TestWorldline TestMotionEquation where
  selectedMetric := .selected
  selectedSituation := .vacuum
  selectedWorldline := .free
  physicalMetric := fun metric => metric = .selected
  dynamicallyRelevant := fun metric => metric = .selected
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun metric situation =>
    metric = .selected ∧ situation = .vacuum
  matterAbsent := fun situation => situation = .vacuum
  vacuumEquationSatisfied := fun _ _ => False
  freeTestWorldlineAt := fun worldline situation =>
    worldline = .free ∧ situation = .vacuum
  motionEquationOf := fun _ => .selected
  worldlineSatisfiesMotionEquation := fun _ _ _ => False

def setupWithoutBridgesModel :
    VacuumMetricCalculationModel
      TestMetric TestModel TestWorldline TestMotionEquation :=
  setupWithoutBridges.modelAt

theorem metric_vacuum_setup_does_not_supply_equation_or_motion :
    setupWithoutBridges.VacuumMetricSetupAt
        setupWithoutBridgesModel ∧
      setupWithoutBridgesModel.governedByFieldEquation
        setupWithoutBridgesModel.metric
          setupWithoutBridgesModel.situation ∧
      ¬setupWithoutBridges.VacuumMetricDynamicsAt
        setupWithoutBridgesModel := by
  refine
    ⟨⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩,
      ⟨rfl, rfl⟩, ?_⟩
  intro established
  exact established.2.2.2.1

def vacuumEquationWithoutMotion :
    VacuumMetricDynamicsContext
      TestMetric TestModel TestWorldline TestMotionEquation where
  selectedMetric := .selected
  selectedSituation := .vacuum
  selectedWorldline := .free
  physicalMetric := fun metric => metric = .selected
  dynamicallyRelevant := fun metric => metric = .selected
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun metric situation =>
    metric = .selected ∧ situation = .vacuum
  matterAbsent := fun situation => situation = .vacuum
  vacuumEquationSatisfied := fun metric situation =>
    metric = .selected ∧ situation = .vacuum
  freeTestWorldlineAt := fun worldline situation =>
    worldline = .free ∧ situation = .vacuum
  motionEquationOf := fun _ => .selected
  worldlineSatisfiesMotionEquation := fun _ _ _ => False

def vacuumEquationWithoutMotionModel :
    VacuumMetricCalculationModel
      TestMetric TestModel TestWorldline TestMotionEquation :=
  vacuumEquationWithoutMotion.modelAt

theorem vacuum_solution_does_not_supply_metric_motion :
    vacuumEquationWithoutMotion.VacuumMetricSolutionAt
        vacuumEquationWithoutMotionModel ∧
      ¬vacuumEquationWithoutMotion.MetricFreeMotionAt
        vacuumEquationWithoutMotionModel := by
  exact
    ⟨⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      fun motion => motion.2⟩

theorem vacuum_equation_bridge_does_not_supply_motion_bridge :
    vacuumEquationWithoutMotion.VacuumMetricSetupAt
        vacuumEquationWithoutMotionModel ∧
      vacuumEquationWithoutMotionModel.governedByFieldEquation
        vacuumEquationWithoutMotionModel.metric
          vacuumEquationWithoutMotionModel.situation ∧
      vacuumEquationWithoutMotion.VacuumEquationBridgeAt
        vacuumEquationWithoutMotionModel ∧
      ¬vacuumEquationWithoutMotion.FreeMotionBridgeAt
        vacuumEquationWithoutMotionModel ∧
      ¬vacuumEquationWithoutMotion.VacuumMetricDynamicsRouteApplicableAt
        vacuumEquationWithoutMotionModel := by
  refine
    ⟨⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩,
      ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro _vacuum _governed
    exact ⟨rfl, rfl⟩
  · intro bridge
    exact bridge ⟨rfl, rfl⟩
  · intro applicable
    exact applicable.2.2.2.2 ⟨rfl, rfl⟩

def motionWithoutVacuumEquation :
    VacuumMetricDynamicsContext
      TestMetric TestModel TestWorldline TestMotionEquation where
  selectedMetric := .selected
  selectedSituation := .vacuum
  selectedWorldline := .free
  physicalMetric := fun metric => metric = .selected
  dynamicallyRelevant := fun metric => metric = .selected
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun metric situation =>
    metric = .selected ∧ situation = .vacuum
  matterAbsent := fun situation => situation = .vacuum
  vacuumEquationSatisfied := fun _ _ => False
  freeTestWorldlineAt := fun worldline situation =>
    worldline = .free ∧ situation = .vacuum
  motionEquationOf := fun _ => .selected
  worldlineSatisfiesMotionEquation := fun worldline equation situation =>
    worldline = .free ∧ equation = .selected ∧ situation = .vacuum

def motionWithoutVacuumEquationModel :
    VacuumMetricCalculationModel
      TestMetric TestModel TestWorldline TestMotionEquation :=
  motionWithoutVacuumEquation.modelAt

theorem motion_bridge_does_not_supply_vacuum_equation_bridge :
    motionWithoutVacuumEquation.VacuumMetricSetupAt
        motionWithoutVacuumEquationModel ∧
      motionWithoutVacuumEquationModel.governedByFieldEquation
        motionWithoutVacuumEquationModel.metric
          motionWithoutVacuumEquationModel.situation ∧
      motionWithoutVacuumEquation.FreeMotionBridgeAt
        motionWithoutVacuumEquationModel ∧
      ¬motionWithoutVacuumEquation.VacuumEquationBridgeAt
        motionWithoutVacuumEquationModel ∧
      ¬motionWithoutVacuumEquation.VacuumMetricDynamicsRouteApplicableAt
        motionWithoutVacuumEquationModel := by
  refine
    ⟨⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩,
      ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro _free
    exact ⟨rfl, rfl, rfl⟩
  · intro bridge
    exact bridge rfl ⟨rfl, rfl⟩
  · intro applicable
    exact applicable.2.2.2.1 rfl ⟨rfl, rfl⟩

def bridgesWithoutGovernance :
    VacuumMetricDynamicsContext
      TestMetric TestModel TestWorldline TestMotionEquation where
  selectedMetric := .selected
  selectedSituation := .vacuum
  selectedWorldline := .free
  physicalMetric := fun metric => metric = .selected
  dynamicallyRelevant := fun metric => metric = .selected
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun _ _ => False
  matterAbsent := fun situation => situation = .vacuum
  vacuumEquationSatisfied := fun _ _ => False
  freeTestWorldlineAt := fun worldline situation =>
    worldline = .free ∧ situation = .vacuum
  motionEquationOf := fun _ => .selected
  worldlineSatisfiesMotionEquation := fun worldline equation situation =>
    worldline = .free ∧ equation = .selected ∧ situation = .vacuum

def bridgesWithoutGovernanceModel :
    VacuumMetricCalculationModel
      TestMetric TestModel TestWorldline TestMotionEquation :=
  bridgesWithoutGovernance.modelAt

theorem conditional_bridges_do_not_supply_field_equation_governance :
    bridgesWithoutGovernance.VacuumMetricSetupAt
        bridgesWithoutGovernanceModel ∧
      bridgesWithoutGovernance.VacuumEquationBridgeAt
        bridgesWithoutGovernanceModel ∧
      bridgesWithoutGovernance.FreeMotionBridgeAt
        bridgesWithoutGovernanceModel ∧
      ¬bridgesWithoutGovernanceModel.governedByFieldEquation
        bridgesWithoutGovernanceModel.metric
          bridgesWithoutGovernanceModel.situation ∧
      ¬bridgesWithoutGovernance.VacuumMetricDynamicsRouteApplicableAt
        bridgesWithoutGovernanceModel := by
  refine
    ⟨⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩, ?_, ?_, id, ?_⟩
  · intro _vacuum governed
    exact False.elim governed
  · intro _free
    exact ⟨rfl, rfl, rfl⟩
  · intro applicable
    exact applicable.2.2.1

def fixedMetricSolvingEquation :
    VacuumMetricDynamicsContext
      TestMetric TestModel TestWorldline TestMotionEquation where
  selectedMetric := .fixed
  selectedSituation := .vacuum
  selectedWorldline := .free
  physicalMetric := fun metric => metric = .fixed
  dynamicallyRelevant := fun metric => metric = .fixed
  fixedIndependentlyOfSource := fun metric => metric = .fixed
  governedByFieldEquation := fun metric situation =>
    metric = .fixed ∧ situation = .vacuum
  matterAbsent := fun situation => situation = .vacuum
  vacuumEquationSatisfied := fun metric situation =>
    metric = .fixed ∧ situation = .vacuum
  freeTestWorldlineAt := fun worldline situation =>
    worldline = .free ∧ situation = .vacuum
  motionEquationOf := fun _ => .selected
  worldlineSatisfiesMotionEquation := fun worldline _ situation =>
    worldline = .free ∧ situation = .vacuum

def fixedMetricSolvingEquationModel :
    VacuumMetricCalculationModel
      TestMetric TestModel TestWorldline TestMotionEquation :=
  fixedMetricSolvingEquation.modelAt

theorem equation_satisfaction_does_not_make_a_fixed_metric_dynamical :
    fixedMetricSolvingEquation.VacuumMetricSolutionAt
        fixedMetricSolvingEquationModel ∧
      fixedMetricSolvingEquation.MetricFreeMotionAt
        fixedMetricSolvingEquationModel ∧
      ¬fixedMetricSolvingEquation.VacuumMetricDynamicsAt
        fixedMetricSolvingEquationModel := by
  refine
    ⟨⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
  intro established
  exact established.2.1.2.2.1 rfl

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def completeTechnicalRoute :
    VacuumMetricDynamicsContext
      TestMetric TestModel TestWorldline TestMotionEquation where
  selectedMetric := .selected
  selectedSituation := .vacuum
  selectedWorldline := .free
  physicalMetric := fun metric => metric = .selected
  dynamicallyRelevant := fun metric => metric = .selected
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun metric situation =>
    metric = .selected ∧ situation = .vacuum
  matterAbsent := fun situation => situation = .vacuum
  vacuumEquationSatisfied := fun metric situation =>
    metric = .selected ∧ situation = .vacuum
  freeTestWorldlineAt := fun worldline situation =>
    worldline = .free ∧ situation = .vacuum
  motionEquationOf := fun _ => .selected
  worldlineSatisfiesMotionEquation := fun worldline equation situation =>
    worldline = .free ∧ equation = .selected ∧ situation = .vacuum

def completeTechnicalRouteModel :
    VacuumMetricCalculationModel
      TestMetric TestModel TestWorldline TestMotionEquation :=
  completeTechnicalRoute.modelAt

theorem complete_technical_route_is_applicable :
    completeTechnicalRoute.VacuumMetricDynamicsRouteApplicableAt
      completeTechnicalRouteModel := by
  refine
    ⟨rfl, ⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩,
      ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro _vacuum _governed
    exact ⟨rfl, rfl⟩
  · intro _free
    exact ⟨rfl, rfl, rfl⟩

theorem complete_technical_route_realizes_ordinary_structural_explanation :
    completeTechnicalRoute.DirectStructuralVacuumMetricDynamicsExplanationAt
      completeTechnicalRouteModel :=
  completeTechnicalRoute
    |>.applicable_route_realizes_structural_vacuum_metric_dynamics_explanation
      complete_technical_route_is_applicable

def absentVacuumMetricDynamicsDerivation : Unit → Prop :=
  fun _ => False

/--
A completed shared route and ordinary explanation do not manufacture a
paper-local derivation witness.
-/
theorem
    completed_vacuum_metric_dynamics_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completeTechnicalRoute.EstablishedVacuumMetricDynamicsAt
        completeTechnicalRouteModel ∧
      completeTechnicalRoute.DirectStructuralVacuumMetricDynamicsExplanationAt
          completeTechnicalRouteModel ∧
        ¬(completeTechnicalRoute
          |>.DirectSourceStructuralVacuumMetricDynamicsExplanationAt
            completeTechnicalRouteModel ()
              absentVacuumMetricDynamicsDerivation) := by
  refine
    ⟨completeTechnicalRoute
        |>.applicable_route_establishes_vacuum_metric_dynamics
          complete_technical_route_is_applicable,
      complete_technical_route_realizes_ordinary_structural_explanation,
      ?_⟩
  intro sourceExplanation
  exact
    completeTechnicalRoute
      |>.source_structural_vacuum_metric_dynamics_explanation_exposes_derivation
        sourceExplanation

def theoryRejectsDynamicalMetric :
    VacuumMetricDynamicsInterpretation
      TestTheory TestWorld TestMetric TestModel
        TestWorldline TestMotionEquation where
  theoryUsesMetricModel := fun _ _ => True
  metricModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .dynamicalMetric
  physicalClaim := fun _ _ _ => True

theorem established_technical_dynamics_does_not_supply_theory_model_grounding :
    completeTechnicalRoute.VacuumMetricDynamicsAt
        completeTechnicalRouteModel ∧
      ¬completeTechnicalRoute.TheoryModelGroundingAt
        theoryRejectsDynamicalMetric
        .selected .selected completeTechnicalRouteModel := by
  have applicable :
      completeTechnicalRoute.VacuumMetricDynamicsRouteApplicableAt
        completeTechnicalRouteModel := by
    refine
      ⟨rfl, ⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩,
        ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro _vacuum _governed
      exact ⟨rfl, rfl⟩
    · intro _free
      exact ⟨rfl, rfl, rfl⟩
  have established :=
    completeTechnicalRoute
      |>.applicable_route_establishes_vacuum_metric_dynamics
        applicable
  refine ⟨established, ?_⟩
  intro grounding
  have theoryConclusion :=
    grounding.1.2 .dynamicalMetric
      ⟨established.1, established.2.2.2.2.2.1⟩
  exact theoryConclusion.2 rfl

def physicalClaimsWithoutTechnicalRoute :
    VacuumMetricDynamicsContext
      TestMetric TestModel TestWorldline TestMotionEquation :=
  setupWithoutBridges

def physicalClaimsWithoutTechnicalRouteModel :
    VacuumMetricCalculationModel
      TestMetric TestModel TestWorldline TestMotionEquation :=
  physicalClaimsWithoutTechnicalRoute.modelAt

def physicalClaimsInterpretation :
    VacuumMetricDynamicsInterpretation
      TestTheory TestWorld TestMetric TestModel
        TestWorldline TestMotionEquation where
  theoryUsesMetricModel := fun _ _ => True
  metricModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutVacuumMetricRoute :
    physicalClaimsWithoutTechnicalRoute.TheoryModelGroundingAt
      physicalClaimsInterpretation
      .selected .selected physicalClaimsWithoutTechnicalRouteModel := by
  apply
    physicalClaimsWithoutTechnicalRoute
      |>.theory_model_inputs_establish_grounding
        physicalClaimsInterpretation
        .selected .selected physicalClaimsWithoutTechnicalRouteModel
  · rfl
  · exact ⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

def declaredGroundingWithVacuousBridges :
    bridgesWithoutGovernance.TheoryModelGroundingAt
      physicalClaimsInterpretation
      .selected .selected bridgesWithoutGovernanceModel := by
  apply
    bridgesWithoutGovernance
      |>.theory_model_inputs_establish_grounding
        physicalClaimsInterpretation
        .selected .selected bridgesWithoutGovernanceModel
  · rfl
  · exact ⟨rfl, rfl, id, rfl, ⟨rfl, rfl⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_vacuum_metric_route :
    physicalClaimsWithoutTechnicalRoute.TheoryModelGroundingAt
        physicalClaimsInterpretation
        .selected .selected physicalClaimsWithoutTechnicalRouteModel ∧
      ¬(physicalClaimsWithoutTechnicalRoute
        |>.VacuumMetricDynamicsRouteApplicableAt
          physicalClaimsWithoutTechnicalRouteModel) := by
  refine ⟨declaredGroundingWithoutVacuumMetricRoute, ?_⟩
  intro route
  exact route.2.2.2.1 rfl ⟨rfl, rfl⟩

theorem
    grounding_and_implication_valued_bridges_without_governance_do_not_exhibit_nonvacuous_vacuum_metric_dynamics :
    bridgesWithoutGovernance.TheoryModelGroundingAt
        physicalClaimsInterpretation
        .selected .selected bridgesWithoutGovernanceModel ∧
      bridgesWithoutGovernance.VacuumEquationBridgeAt
          bridgesWithoutGovernanceModel ∧
        bridgesWithoutGovernance.FreeMotionBridgeAt
            bridgesWithoutGovernanceModel ∧
          ¬bridgesWithoutGovernanceModel.NonvacuousVacuumMetricDynamicsAt := by
  refine
    ⟨declaredGroundingWithVacuousBridges, ?_, ?_, ?_⟩
  · intro _vacuum governed
    exact False.elim governed
  · intro _free
    exact ⟨rfl, rfl, rfl⟩
  · intro direct
    exact direct.2.1

/-- A model with no selected dynamical setup cannot be grounded by declarations. -/
theorem absent_vacuum_metric_setup_cannot_supply_theory_model_grounding :
    ¬fixedMetricSolvingEquation.TheoryModelGroundingAt
      physicalClaimsInterpretation
        .selected .selected fixedMetricSolvingEquationModel := by
  intro grounding
  have selectedSetup :=
    fixedMetricSolvingEquation
      |>.theory_model_grounding_exposes_selected_vacuum_metric_setup grounding
  exact selectedSetup.2.2.2.1 rfl

theorem physical_metric_truth_does_not_reconstruct_vacuum_metric_route :
    (physicalClaimsWithoutTechnicalRoute.toTheoryModelContext
        physicalClaimsInterpretation).trueIn
        (vacuumMetricWorldAt
          TestWorld.selected physicalClaimsWithoutTechnicalRouteModel)
        .establishedVacuumMetricDynamics () ∧
      ¬(physicalClaimsWithoutTechnicalRoute
        |>.VacuumMetricDynamicsRouteApplicableAt
          physicalClaimsWithoutTechnicalRouteModel) := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro route
  exact route.2.2.2.1 rfl ⟨rfl, rfl⟩

/--
A finite logical witness of the shared Einstein/Schwarzschild route.  The
selected metric is physical and dynamical, the selected situation is vacuum,
and the selected free worldline satisfies the motion equation chosen by the
metric.  This is not a differential-geometric solution of either paper.
-/
def selectedSemanticsContext :
    VacuumMetricDynamicsContext Bool Bool Bool Bool where
  selectedMetric := false
  selectedSituation := false
  selectedWorldline := false
  physicalMetric := fun metric => metric = false
  dynamicallyRelevant := fun metric => metric = false
  fixedIndependentlyOfSource := fun _ => False
  governedByFieldEquation := fun metric situation =>
    metric = false ∧ situation = false
  matterAbsent := fun situation => situation = false
  vacuumEquationSatisfied := fun metric situation =>
    metric = false ∧ situation = false
  freeTestWorldlineAt := fun worldline situation =>
    worldline = false ∧ situation = false
  motionEquationOf := fun metric => metric
  worldlineSatisfiesMotionEquation := fun worldline equation situation =>
    worldline = false ∧ equation = false ∧ situation = false

def selectedSemanticsModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  selectedSemanticsContext.modelAt

def changedMetricModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with metric := true }

def changedSituationModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with situation := true }

def changedWorldlineModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with worldline := true }

def changedPhysicalMetricModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with physicalMetric := fun _ => False }

def changedDynamicalRelevanceModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with dynamicallyRelevant := fun _ => False }

def changedFixedBackgroundModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    fixedIndependentlyOfSource := fun _ => True
  }

def changedFieldEquationGovernanceModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    governedByFieldEquation := fun _ _ => False
  }

def changedMatterAbsenceModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with matterAbsent := fun _ => False }

def changedVacuumEquationModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    vacuumEquationSatisfied := fun _ _ => False
  }

def changedFreeWorldlineModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    freeTestWorldlineAt := fun _ _ => False
  }

def changedMotionEquationSelectionModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with motionEquationOf := fun _ => true }

def changedMotionSatisfactionModel :
    VacuumMetricCalculationModel Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    worldlineSatisfiesMotionEquation := fun _ _ _ => False
  }

theorem selected_semantics_model_has_nonvacuous_vacuum_metric_dynamics :
    selectedSemanticsContext.VacuumMetricDynamicsAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.physicalMetric
          selectedSemanticsModel.metric ∧
        selectedSemanticsModel.matterAbsent
            selectedSemanticsModel.situation ∧
          selectedSemanticsModel.vacuumEquationSatisfied
              selectedSemanticsModel.metric
              selectedSemanticsModel.situation ∧
            selectedSemanticsModel.freeTestWorldlineAt
                selectedSemanticsModel.worldline
                selectedSemanticsModel.situation ∧
              selectedSemanticsModel.worldlineSatisfiesMotionEquation
                selectedSemanticsModel.worldline
                (selectedSemanticsModel.motionEquationOf
                  selectedSemanticsModel.metric)
                selectedSemanticsModel.situation := by
  simp [VacuumMetricDynamicsAt, EstablishedVacuumMetricDynamicsAt,
    VacuumMetricCalculationModel.NonvacuousVacuumMetricDynamicsAt,
    SelectedVacuumMetricSemanticsAt,
    VacuumMetricCalculationModel.VacuumMetricSetup,
    VacuumMetricCalculationModel.DynamicalMetric,
    VacuumMetricCalculationModel.VacuumMetricSolution,
    VacuumMetricCalculationModel.MetricFreeMotion,
    VacuumMetricCalculationModel.toBackgroundStructureContext,
    SpacetimeAndBackground.BackgroundStructureContext.DynamicalStructureIn,
    selectedSemanticsModel, selectedSemanticsContext, modelAt]

theorem selected_semantics_model_exhibits_nonvacuous_vacuum_metric_dynamics :
    selectedSemanticsModel.NonvacuousVacuumMetricDynamicsAt :=
  selectedSemanticsContext
    |>.established_dynamics_exhibits_nonvacuous_vacuum_metric_dynamics
      selected_semantics_model_has_nonvacuous_vacuum_metric_dynamics.1

theorem all_three_vacuum_metric_indices_change_route_used_semantics :
    selectedSemanticsModel.TechnicalRouteApplicable ∧
      (¬changedMetricModel.TechnicalRouteApplicable) ∧
      (¬changedSituationModel.TechnicalRouteApplicable) ∧
      ¬changedWorldlineModel.TechnicalRouteApplicable := by
  simp [VacuumMetricCalculationModel.TechnicalRouteApplicable,
    VacuumMetricCalculationModel.VacuumMetricSetup,
    VacuumMetricCalculationModel.VacuumEquationBridge,
    VacuumMetricCalculationModel.FreeMotionBridge,
    changedMetricModel, changedSituationModel, changedWorldlineModel,
    selectedSemanticsModel, selectedSemanticsContext, modelAt]

theorem
    all_three_vacuum_metric_indices_directly_change_nonvacuous_vacuum_metric_dynamics :
    selectedSemanticsModel.NonvacuousVacuumMetricDynamicsAt ∧
      (¬changedMetricModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedSituationModel.NonvacuousVacuumMetricDynamicsAt) ∧
      ¬changedWorldlineModel.NonvacuousVacuumMetricDynamicsAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_vacuum_metric_dynamics,
      ?_, ?_, ?_⟩ <;>
    simp [
      VacuumMetricCalculationModel.NonvacuousVacuumMetricDynamicsAt,
      VacuumMetricCalculationModel.VacuumMetricSetup,
      VacuumMetricCalculationModel.DynamicalMetric,
      VacuumMetricCalculationModel.VacuumMetricSolution,
      VacuumMetricCalculationModel.MetricFreeMotion,
      VacuumMetricCalculationModel.toBackgroundStructureContext,
      SpacetimeAndBackground.BackgroundStructureContext.DynamicalStructureIn,
      changedMetricModel, changedSituationModel, changedWorldlineModel,
      selectedSemanticsModel, selectedSemanticsContext, modelAt]

theorem all_nine_vacuum_metric_relations_change_route_used_semantics :
    selectedSemanticsModel.TechnicalRouteApplicable ∧
      (¬changedPhysicalMetricModel.TechnicalRouteApplicable) ∧
      (¬changedDynamicalRelevanceModel.TechnicalRouteApplicable) ∧
      (¬changedFixedBackgroundModel.TechnicalRouteApplicable) ∧
      (¬changedFieldEquationGovernanceModel.TechnicalRouteApplicable) ∧
      (¬changedMatterAbsenceModel.TechnicalRouteApplicable) ∧
      (¬changedVacuumEquationModel.TechnicalRouteApplicable) ∧
      (¬changedFreeWorldlineModel.TechnicalRouteApplicable) ∧
      (¬changedMotionEquationSelectionModel.TechnicalRouteApplicable) ∧
      ¬changedMotionSatisfactionModel.TechnicalRouteApplicable := by
  simp [VacuumMetricCalculationModel.TechnicalRouteApplicable,
    VacuumMetricCalculationModel.VacuumMetricSetup,
    VacuumMetricCalculationModel.VacuumEquationBridge,
    VacuumMetricCalculationModel.FreeMotionBridge,
    changedPhysicalMetricModel, changedDynamicalRelevanceModel,
    changedFixedBackgroundModel, changedFieldEquationGovernanceModel,
    changedMatterAbsenceModel, changedVacuumEquationModel,
    changedFreeWorldlineModel, changedMotionEquationSelectionModel,
    changedMotionSatisfactionModel, selectedSemanticsModel,
    selectedSemanticsContext, modelAt]

theorem
    all_nine_vacuum_metric_relations_directly_change_nonvacuous_vacuum_metric_dynamics :
    selectedSemanticsModel.NonvacuousVacuumMetricDynamicsAt ∧
      (¬changedPhysicalMetricModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedDynamicalRelevanceModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedFixedBackgroundModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedFieldEquationGovernanceModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedMatterAbsenceModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedVacuumEquationModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedFreeWorldlineModel.NonvacuousVacuumMetricDynamicsAt) ∧
      (¬changedMotionEquationSelectionModel.NonvacuousVacuumMetricDynamicsAt) ∧
      ¬changedMotionSatisfactionModel.NonvacuousVacuumMetricDynamicsAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_vacuum_metric_dynamics,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      VacuumMetricCalculationModel.NonvacuousVacuumMetricDynamicsAt,
      VacuumMetricCalculationModel.VacuumMetricSetup,
      VacuumMetricCalculationModel.DynamicalMetric,
      VacuumMetricCalculationModel.VacuumMetricSolution,
      VacuumMetricCalculationModel.MetricFreeMotion,
      VacuumMetricCalculationModel.toBackgroundStructureContext,
      SpacetimeAndBackground.BackgroundStructureContext.DynamicalStructureIn,
      changedPhysicalMetricModel, changedDynamicalRelevanceModel,
      changedFixedBackgroundModel, changedFieldEquationGovernanceModel,
      changedMatterAbsenceModel, changedVacuumEquationModel,
      changedFreeWorldlineModel, changedMotionEquationSelectionModel,
      changedMotionSatisfactionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt]

theorem selected_vacuum_metric_indices_are_distinct :
    selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMetricModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedSituationModel) ∧
      ¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedWorldlineModel := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.metric) equal
    simp [
      changedMetricModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.situation) equal
    simp [
      changedSituationModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.worldline) equal
    simp [
      changedWorldlineModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed

theorem selected_vacuum_metric_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedPhysicalMetricModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedDynamicalRelevanceModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedFixedBackgroundModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedFieldEquationGovernanceModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMatterAbsenceModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedVacuumEquationModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedFreeWorldlineModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMotionEquationSelectionModel) ∧
      ¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMotionSatisfactionModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.physicalMetric false) selected
    simp [
      changedPhysicalMetricModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.dynamicallyRelevant false) selected
    simp [
      changedDynamicalRelevanceModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.fixedIndependentlyOfSource false)
        selected
    simp [
      changedFixedBackgroundModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.governedByFieldEquation false false)
        selected
    simp [
      changedFieldEquationGovernanceModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.matterAbsent false) selected
    simp [
      changedMatterAbsenceModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.vacuumEquationSatisfied false false)
        selected
    simp [
      changedVacuumEquationModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.freeTestWorldlineAt false false)
        selected
    simp [
      changedFreeWorldlineModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.motionEquationOf false) selected
    simp [
      changedMotionEquationSelectionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.worldlineSatisfiesMotionEquation
            false false false)
        selected
    simp [
      changedMotionSatisfactionModel, selectedSemanticsModel,
      selectedSemanticsContext, modelAt] at changed

theorem
    selected_vacuum_metric_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMetricModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedSituationModel) ∧
      ¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedWorldlineModel) ∧
    ((¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedPhysicalMetricModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedDynamicalRelevanceModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedFixedBackgroundModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedFieldEquationGovernanceModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMatterAbsenceModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedVacuumEquationModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedFreeWorldlineModel) ∧
      (¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMotionEquationSelectionModel) ∧
      ¬selectedSemanticsContext.SelectedVacuumMetricSemanticsAt
        changedMotionSatisfactionModel) :=
  ⟨selected_vacuum_metric_indices_are_distinct,
    selected_vacuum_metric_relations_are_not_semantically_inert⟩

inductive PhysicalVacuumMetricSource where
  | einstein1916VacuumFieldSelection
  | schwarzschild1916ExactPointMassExterior
deriving DecidableEq, Repr

inductive PhysicalVacuumMetricCoordinatePresentation where
  | determinantOneGeneralChart
  | determinantPreservingPolarChart
  | unrestrictedCoordinateChart
deriving DecidableEq, Repr

inductive PhysicalVacuumMetricSourceBridge where
  | einsteinLocallyFlatReferenceDoesNotErasePhysicalCurvature
  | einsteinRicciContractionVanishingDoesNotRequireRiemannFlatness
  | einsteinDisplayedFieldEquationUsesDeterminantOneCoordinates
  | einsteinGeneralGeodesicExtensionIsIndependentAssumption
  | einsteinMatterCouplingIsNotFixedByRelativityPostulate
  | einsteinTraceAdjustedSourceRequiresIndependentEnergyCoupling
  | einsteinCoordinateEnergyComplexIsNotATensor
  | schwarzschildPointSourceIsExcludedFromExteriorVacuum
  | schwarzschildStaticSphericalAsymptoticProblemIsAssumed
  | schwarzschildPolarSubstitutionPreservesUnitJacobian
  | schwarzschildReducedEquationsExposeIndependentConstants
  | schwarzschildPointContinuityRelatesIntegrationConstants
  | schwarzschildArealRadiusCubedRetainsOriginalRadialSubstitution
  | schwarzschildPositiveOriginalRadiusStaysOutsideSourceBoundary
  | schwarzschildExactMetricRequiresIndependentFreeMotionBridge
  | schwarzschildFiniteApproximationDoesNotFixSecondConstant
  | schwarzschildExteriorChartDoesNotEstablishGlobalBlackHoleStructure
deriving DecidableEq, Repr

inductive PhysicalVacuumMetricInterpretiveClaim where
  | selectedRicciFlatNonflatVacuumIsEstablished
  | ricciFlatVacuumRequiresFlatRiemannTensor
  | generalCovarianceAloneSelectsMatterCoupling
  | vacuumFieldEquationAloneDeterminesFreeMotion
  | determinantGaugeAllowsArbitraryCoordinateJacobian
  | coordinateEnergyComplexTransformsAsTensor
  | finiteOrderApproximationFixesAllIntegrationConstants
  | exteriorPointMassChartEstablishesEventHorizon
  | exteriorPointMassChartEstablishesMaximalExtension
  | exteriorPointMassChartEstablishesBlackHoleInterpretation
deriving DecidableEq, Repr

structure PhysicalVacuumMetricReadout where
  source : PhysicalVacuumMetricSource
  presentation : PhysicalVacuumMetricCoordinatePresentation
  ricciContraction : Real
  riemannCurvature : Real
  ricciTensorComponent : Fin 4 → Fin 4 → Real
  riemannTensorComponent : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Real
  metricDeterminant : Real
  coordinateJacobian : Real
  unrestrictedCoordinateJacobian : Real
  massParameter : Real
  ordinaryRadialCoordinate : Real
  arealRadialCoordinate : Real
  firstIntegrationConstant : Real
  secondIntegrationConstant : Real
  alternativeApproximateSecondConstant : Real
  timeMetricCoefficient : Real
  radialMetricCoefficient : Real
  angularMetricCoefficient : Real
  perihelionArcsecondsPerCentury : Nat
  solarDeflectionTenthsArcsecond : Nat
  pointSourceExcludedFromDomain : Bool
  exteriorVacuumSelected : Bool
  staticityAssumed : Bool
  sphericalSymmetryAssumed : Bool
  asymptoticFlatnessAssumed : Bool
  continuityAtPointSourceEnforced : Bool
  massIdentificationMatched : Bool
  approximationLeavesSecondConstantIndependent : Bool
  generalGeodesicExtensionAssumed : Bool
  metricSelectedFreeMotion : Bool
  geodesicDerivedFromVacuumEquationAlone : Bool
  relativityPostulateAloneSelectsMatterCoupling : Bool
  matterEnergyCouplingIndependentlyAssumed : Bool
  traceAdjustedMatterSourceRetained : Bool
  coordinateEnergyComplexTensorial : Bool
  unrestrictedCoordinateTransformationAllowed : Bool
  eventHorizonEstablished : Bool
  maximalAnalyticExtensionEstablished : Bool
  blackHoleInterpretationEstablished : Bool

def physicalNonflatVacuumCurvatureComponent
    (first second third fourth : Fin 4) : Real :=
  if first = 1 ∧ second = 0 ∧ third = 1 ∧ fourth = 0 then 1
  else if first = 2 ∧ second = 0 ∧ third = 2 ∧ fourth = 0 then -1
  else 0

noncomputable def physicalEinstein1916VacuumReadout : PhysicalVacuumMetricReadout where
  source := .einstein1916VacuumFieldSelection
  presentation := .determinantOneGeneralChart
  ricciContraction := 0
  riemannCurvature := 1
  ricciTensorComponent := fun _ _ => 0
  riemannTensorComponent := physicalNonflatVacuumCurvatureComponent
  metricDeterminant := -1
  coordinateJacobian := 1
  unrestrictedCoordinateJacobian := 2
  massParameter := 1
  ordinaryRadialCoordinate := 1
  arealRadialCoordinate := 2
  firstIntegrationConstant := 1
  secondIntegrationConstant := 1
  alternativeApproximateSecondConstant := 2
  timeMetricCoefficient := 1 / 2
  radialMetricCoefficient := -2
  angularMetricCoefficient := -4
  perihelionArcsecondsPerCentury := 43
  solarDeflectionTenthsArcsecond := 17
  pointSourceExcludedFromDomain := true
  exteriorVacuumSelected := true
  staticityAssumed := false
  sphericalSymmetryAssumed := false
  asymptoticFlatnessAssumed := false
  continuityAtPointSourceEnforced := false
  massIdentificationMatched := false
  approximationLeavesSecondConstantIndependent := false
  generalGeodesicExtensionAssumed := true
  metricSelectedFreeMotion := true
  geodesicDerivedFromVacuumEquationAlone := false
  relativityPostulateAloneSelectsMatterCoupling := false
  matterEnergyCouplingIndependentlyAssumed := true
  traceAdjustedMatterSourceRetained := true
  coordinateEnergyComplexTensorial := false
  unrestrictedCoordinateTransformationAllowed := false
  eventHorizonEstablished := false
  maximalAnalyticExtensionEstablished := false
  blackHoleInterpretationEstablished := false

noncomputable def physicalSchwarzschild1916ExteriorReadout : PhysicalVacuumMetricReadout where
  source := .schwarzschild1916ExactPointMassExterior
  presentation := .determinantPreservingPolarChart
  ricciContraction := 0
  riemannCurvature := 1
  ricciTensorComponent := fun _ _ => 0
  riemannTensorComponent := physicalNonflatVacuumCurvatureComponent
  metricDeterminant := -1
  coordinateJacobian := 1
  unrestrictedCoordinateJacobian := 2
  massParameter := 1
  ordinaryRadialCoordinate := Real.rpow 7 (1 / 3 : Real)
  arealRadialCoordinate := 2
  firstIntegrationConstant := 1
  secondIntegrationConstant := 1
  alternativeApproximateSecondConstant := 2
  timeMetricCoefficient := 1 / 2
  radialMetricCoefficient := -2
  angularMetricCoefficient := -4
  perihelionArcsecondsPerCentury := 43
  solarDeflectionTenthsArcsecond := 0
  pointSourceExcludedFromDomain := true
  exteriorVacuumSelected := true
  staticityAssumed := true
  sphericalSymmetryAssumed := true
  asymptoticFlatnessAssumed := true
  continuityAtPointSourceEnforced := true
  massIdentificationMatched := true
  approximationLeavesSecondConstantIndependent := true
  generalGeodesicExtensionAssumed := true
  metricSelectedFreeMotion := true
  geodesicDerivedFromVacuumEquationAlone := false
  relativityPostulateAloneSelectsMatterCoupling := false
  matterEnergyCouplingIndependentlyAssumed := false
  traceAdjustedMatterSourceRetained := false
  coordinateEnergyComplexTensorial := false
  unrestrictedCoordinateTransformationAllowed := false
  eventHorizonEstablished := false
  maximalAnalyticExtensionEstablished := false
  blackHoleInterpretationEstablished := false

def PhysicalRicciFlatMetricFreeMotionAt
    (readout : PhysicalVacuumMetricReadout) : Prop :=
  readout.ricciContraction = 0 ∧
    (∀ first second : Fin 4, readout.ricciTensorComponent first second = 0) ∧
      readout.ricciTensorComponent 0 0 = readout.ricciContraction ∧
        readout.riemannCurvature ≠ 0 ∧
          readout.riemannTensorComponent 1 0 1 0 = readout.riemannCurvature ∧
            readout.riemannTensorComponent 1 0 1 0 +
                readout.riemannTensorComponent 2 0 2 0 =
              readout.ricciTensorComponent 0 0 ∧
              readout.metricDeterminant = -1 ∧ readout.coordinateJacobian = 1 ∧
                readout.unrestrictedCoordinateJacobian ≠ readout.coordinateJacobian ∧
                  0 < readout.massParameter ∧ readout.exteriorVacuumSelected = true ∧
                    readout.generalGeodesicExtensionAssumed = true ∧
                      readout.metricSelectedFreeMotion = true ∧
                        readout.geodesicDerivedFromVacuumEquationAlone = false ∧
                          selectedSemanticsModel.NonvacuousVacuumMetricDynamicsAt

def PhysicalEinsteinVacuumFieldSelectionAt
    (readout : PhysicalVacuumMetricReadout) : Prop :=
  readout.source = .einstein1916VacuumFieldSelection ∧
    readout.presentation = .determinantOneGeneralChart ∧
      PhysicalRicciFlatMetricFreeMotionAt readout ∧
        readout.relativityPostulateAloneSelectsMatterCoupling = false ∧
          readout.matterEnergyCouplingIndependentlyAssumed = true ∧
            readout.traceAdjustedMatterSourceRetained = true ∧
              readout.coordinateEnergyComplexTensorial = false ∧
                readout.unrestrictedCoordinateTransformationAllowed = false ∧
                  readout.perihelionArcsecondsPerCentury = 43 ∧
                    readout.solarDeflectionTenthsArcsecond = 17

def PhysicalSchwarzschildExactPointMassExteriorAt
    (readout : PhysicalVacuumMetricReadout) : Prop :=
  readout.source = .schwarzschild1916ExactPointMassExterior ∧
    readout.presentation = .determinantPreservingPolarChart ∧
      PhysicalRicciFlatMetricFreeMotionAt readout ∧
        readout.pointSourceExcludedFromDomain = true ∧
          readout.staticityAssumed = true ∧
            readout.sphericalSymmetryAssumed = true ∧
              readout.asymptoticFlatnessAssumed = true ∧
                readout.continuityAtPointSourceEnforced = true ∧
                  readout.massIdentificationMatched = true ∧
                    readout.firstIntegrationConstant = readout.massParameter ∧
                      readout.secondIntegrationConstant =
                        readout.firstIntegrationConstant ^ 3 ∧
                        readout.arealRadialCoordinate ^ 3 =
                          readout.ordinaryRadialCoordinate ^ 3 +
                            readout.massParameter ^ 3 ∧
                          0 < readout.ordinaryRadialCoordinate ∧
                            readout.massParameter < readout.arealRadialCoordinate ∧
                              readout.timeMetricCoefficient =
                                1 - readout.massParameter /
                                  readout.arealRadialCoordinate ∧
                                readout.radialMetricCoefficient =
                                  -(1 / readout.timeMetricCoefficient) ∧
                                  readout.angularMetricCoefficient =
                                    -(readout.arealRadialCoordinate ^ 2) ∧
                                    readout.approximationLeavesSecondConstantIndependent =
                                      true ∧
                                      readout.alternativeApproximateSecondConstant ≠
                                        readout.secondIntegrationConstant ∧
                                        readout.perihelionArcsecondsPerCentury = 43 ∧
                                          readout.unrestrictedCoordinateTransformationAllowed =
                                            false ∧
                                            readout.eventHorizonEstablished = false ∧
                                              readout.maximalAnalyticExtensionEstablished =
                                                false ∧
                                                readout.blackHoleInterpretationEstablished =
                                                  false

def PhysicalSourceVacuumMetricAt
    (source : PhysicalVacuumMetricSource)
    (readout : PhysicalVacuumMetricReadout) : Prop :=
  readout.source = source ∧ PhysicalRicciFlatMetricFreeMotionAt readout ∧
    ((source = .einstein1916VacuumFieldSelection ∧
        PhysicalEinsteinVacuumFieldSelectionAt readout) ∨
      (source = .schwarzschild1916ExactPointMassExterior ∧
        PhysicalSchwarzschildExactPointMassExteriorAt readout))

def physicalVacuumMetricSourceBridges :
    PhysicalVacuumMetricSource → List PhysicalVacuumMetricSourceBridge
  | .einstein1916VacuumFieldSelection =>
      [.einsteinLocallyFlatReferenceDoesNotErasePhysicalCurvature,
        .einsteinRicciContractionVanishingDoesNotRequireRiemannFlatness,
        .einsteinDisplayedFieldEquationUsesDeterminantOneCoordinates,
        .einsteinGeneralGeodesicExtensionIsIndependentAssumption,
        .einsteinMatterCouplingIsNotFixedByRelativityPostulate,
        .einsteinTraceAdjustedSourceRequiresIndependentEnergyCoupling,
        .einsteinCoordinateEnergyComplexIsNotATensor]
  | .schwarzschild1916ExactPointMassExterior =>
      [.schwarzschildPointSourceIsExcludedFromExteriorVacuum,
        .schwarzschildStaticSphericalAsymptoticProblemIsAssumed,
        .schwarzschildPolarSubstitutionPreservesUnitJacobian,
        .schwarzschildReducedEquationsExposeIndependentConstants,
        .schwarzschildPointContinuityRelatesIntegrationConstants,
        .schwarzschildArealRadiusCubedRetainsOriginalRadialSubstitution,
        .schwarzschildPositiveOriginalRadiusStaysOutsideSourceBoundary,
        .schwarzschildExactMetricRequiresIndependentFreeMotionBridge,
        .schwarzschildFiniteApproximationDoesNotFixSecondConstant,
        .schwarzschildExteriorChartDoesNotEstablishGlobalBlackHoleStructure]

def physicalVacuumMetricInterpretationPossibility :
    PossibilityStatusContext
      PhysicalVacuumMetricInterpretiveClaim PhysicalVacuumMetricSource where
  consideredPossibleAt
    | .ricciFlatVacuumRequiresFlatRiemannTensor,
        .einstein1916VacuumFieldSelection => True
    | .generalCovarianceAloneSelectsMatterCoupling,
        .einstein1916VacuumFieldSelection => True
    | .vacuumFieldEquationAloneDeterminesFreeMotion,
        .einstein1916VacuumFieldSelection => True
    | .coordinateEnergyComplexTransformsAsTensor,
        .einstein1916VacuumFieldSelection => True
    | .determinantGaugeAllowsArbitraryCoordinateJacobian,
        .schwarzschild1916ExactPointMassExterior => True
    | .finiteOrderApproximationFixesAllIntegrationConstants,
        .schwarzschild1916ExactPointMassExterior => True
    | .exteriorPointMassChartEstablishesEventHorizon,
        .schwarzschild1916ExactPointMassExterior => True
    | .exteriorPointMassChartEstablishesMaximalExtension,
        .schwarzschild1916ExactPointMassExterior => True
    | .exteriorPointMassChartEstablishesBlackHoleInterpretation,
        .schwarzschild1916ExactPointMassExterior => True
    | _, _ => False

def physicalVacuumMetricInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalVacuumMetricInterpretiveClaim PhysicalVacuumMetricSource where
  establishedAt claim _ :=
    claim = .selectedRicciFlatNonflatVacuumIsEstablished

noncomputable def physicalEinsteinFlatVacuumControl :=
  { physicalEinstein1916VacuumReadout with riemannCurvature := 0 }

noncomputable def physicalEinsteinNonzeroRicciTensorControl :=
  { physicalEinstein1916VacuumReadout with
    ricciTensorComponent := fun first second =>
      if first = 0 ∧ second = 0 then 1 else 0 }

noncomputable def physicalEinsteinUnbalancedCurvatureContractionControl :=
  { physicalEinstein1916VacuumReadout with
    riemannTensorComponent := fun first second third fourth =>
      if first = 1 ∧ second = 0 ∧ third = 1 ∧ fourth = 0 then 1 else 0 }

noncomputable def physicalEinsteinMissingGeodesicExtensionControl :=
  { physicalEinstein1916VacuumReadout with
    generalGeodesicExtensionAssumed := false }

noncomputable def physicalEinsteinRelativityAloneSourceControl :=
  { physicalEinstein1916VacuumReadout with
    relativityPostulateAloneSelectsMatterCoupling := true }

noncomputable def physicalEinsteinTensorialEnergyComplexControl :=
  { physicalEinstein1916VacuumReadout with
    coordinateEnergyComplexTensorial := true }

noncomputable def physicalEinsteinUnrestrictedJacobianControl :=
  { physicalEinstein1916VacuumReadout with coordinateJacobian := 2 }

noncomputable def physicalSchwarzschildWrongSecondConstantControl :=
  { physicalSchwarzschild1916ExteriorReadout with
    secondIntegrationConstant := 2 }

noncomputable def physicalSchwarzschildWrongArealRadiusControl :=
  { physicalSchwarzschild1916ExteriorReadout with arealRadialCoordinate := 1 }

noncomputable def physicalSchwarzschildIncludedPointSourceControl :=
  { physicalSchwarzschild1916ExteriorReadout with
    pointSourceExcludedFromDomain := false }

noncomputable def physicalSchwarzschildWrongTimeCoefficientControl :=
  { physicalSchwarzschild1916ExteriorReadout with timeMetricCoefficient := 1 }

noncomputable def physicalSchwarzschildFiniteApproximationUniquenessControl :=
  { physicalSchwarzschild1916ExteriorReadout with
    approximationLeavesSecondConstantIndependent := false }

noncomputable def physicalSchwarzschildHorizonControl :=
  { physicalSchwarzschild1916ExteriorReadout with
    eventHorizonEstablished := true }

noncomputable def physicalSchwarzschildMaximalExtensionControl :=
  { physicalSchwarzschild1916ExteriorReadout with
    maximalAnalyticExtensionEstablished := true }

noncomputable def physicalSchwarzschildBlackHoleControl :=
  { physicalSchwarzschild1916ExteriorReadout with
    blackHoleInterpretationEstablished := true }

theorem physical_schwarzschild_original_radial_coordinate_cube :
    (Real.rpow 7 (1 / 3 : Real)) ^ 3 = 7 := by
  convert Real.rpow_inv_natCast_pow
    (n := 3) (by norm_num : (0 : Real) ≤ 7) (by norm_num) using 1
  norm_num

theorem physical_einstein_ricci_flat_nonflat_vacuum_and_qualified_geodesic_are_nonvacuous :
    PhysicalSourceVacuumMetricAt .einstein1916VacuumFieldSelection
        physicalEinstein1916VacuumReadout ∧
      PhysicalEinsteinVacuumFieldSelectionAt physicalEinstein1916VacuumReadout := by
  have vacuum : PhysicalRicciFlatMetricFreeMotionAt
      physicalEinstein1916VacuumReadout := by
    have distinct : (2 : Fin 4) ≠ 1 := by decide
    norm_num [PhysicalRicciFlatMetricFreeMotionAt,
      physicalEinstein1916VacuumReadout,
      physicalNonflatVacuumCurvatureComponent, distinct]
    exact selected_semantics_model_exhibits_nonvacuous_vacuum_metric_dynamics
  have einstein : PhysicalEinsteinVacuumFieldSelectionAt
      physicalEinstein1916VacuumReadout := by
    refine ⟨rfl, rfl, vacuum, ?_⟩
    norm_num [physicalEinstein1916VacuumReadout]
  exact ⟨⟨rfl, vacuum, Or.inl ⟨rfl, einstein⟩⟩, einstein⟩

theorem physical_schwarzschild_unit_jacobian_point_mass_exterior_is_nonvacuous :
    PhysicalSourceVacuumMetricAt .schwarzschild1916ExactPointMassExterior
        physicalSchwarzschild1916ExteriorReadout ∧
      PhysicalSchwarzschildExactPointMassExteriorAt
        physicalSchwarzschild1916ExteriorReadout := by
  have vacuum : PhysicalRicciFlatMetricFreeMotionAt
      physicalSchwarzschild1916ExteriorReadout := by
    have distinct : (2 : Fin 4) ≠ 1 := by decide
    norm_num [PhysicalRicciFlatMetricFreeMotionAt,
      physicalSchwarzschild1916ExteriorReadout,
      physicalNonflatVacuumCurvatureComponent, distinct]
    exact selected_semantics_model_exhibits_nonvacuous_vacuum_metric_dynamics
  have radialPositive : 0 < Real.rpow 7 (1 / 3 : Real) := by
    exact Real.rpow_pos_of_pos (by norm_num : (0 : Real) < 7) _
  have radialCube := physical_schwarzschild_original_radial_coordinate_cube
  have normalizedRadialCube : ((7 : Real) ^ (1 / 3 : Real)) ^ 3 = 7 := by
    simpa only [Real.rpow_eq_pow] using radialCube
  have schwarzschild : PhysicalSchwarzschildExactPointMassExteriorAt
      physicalSchwarzschild1916ExteriorReadout := by
    refine ⟨rfl, rfl, vacuum, ?_⟩
    norm_num [physicalSchwarzschild1916ExteriorReadout]
    constructor
    · nlinarith [normalizedRadialCube]
    · simpa only [Real.rpow_eq_pow] using radialPositive
  exact ⟨⟨rfl, vacuum, Or.inr ⟨rfl, schwarzschild⟩⟩, schwarzschild⟩

theorem ricci_flat_vacuum_retains_curvature_without_deriving_free_motion :
    PhysicalEinsteinVacuumFieldSelectionAt physicalEinstein1916VacuumReadout ∧
      physicalEinstein1916VacuumReadout.ricciContraction = 0 ∧
        (∀ first second : Fin 4,
          physicalEinstein1916VacuumReadout.ricciTensorComponent first second = 0) ∧
          physicalEinstein1916VacuumReadout.riemannCurvature ≠ 0 ∧
            physicalEinstein1916VacuumReadout.riemannTensorComponent 1 0 1 0 ≠ 0 ∧
              physicalEinstein1916VacuumReadout.generalGeodesicExtensionAssumed =
                  true ∧
                ¬PhysicalRicciFlatMetricFreeMotionAt
                    physicalEinsteinFlatVacuumControl ∧
                  ¬PhysicalRicciFlatMetricFreeMotionAt
                      physicalEinsteinNonzeroRicciTensorControl ∧
                    ¬PhysicalRicciFlatMetricFreeMotionAt
                        physicalEinsteinUnbalancedCurvatureContractionControl ∧
                      ¬PhysicalRicciFlatMetricFreeMotionAt
                        physicalEinsteinMissingGeodesicExtensionControl := by
  obtain ⟨_, einstein⟩ :=
    physical_einstein_ricci_flat_nonflat_vacuum_and_qualified_geodesic_are_nonvacuous
  refine ⟨einstein, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [physicalEinstein1916VacuumReadout]
  · norm_num [physicalEinstein1916VacuumReadout]
  · norm_num [physicalEinstein1916VacuumReadout,
      physicalNonflatVacuumCurvatureComponent]
  · norm_num [PhysicalRicciFlatMetricFreeMotionAt,
      physicalEinsteinFlatVacuumControl, physicalEinstein1916VacuumReadout]
  · intro vacuum
    have ricciZero := vacuum.2.1 (0 : Fin 4) (0 : Fin 4)
    norm_num [physicalEinsteinNonzeroRicciTensorControl,
      physicalEinstein1916VacuumReadout] at ricciZero
  · norm_num [PhysicalRicciFlatMetricFreeMotionAt,
      physicalEinsteinUnbalancedCurvatureContractionControl,
      physicalEinstein1916VacuumReadout, show (2 : Fin 4) ≠ 1 by decide]
  · norm_num [PhysicalRicciFlatMetricFreeMotionAt,
      physicalEinsteinMissingGeodesicExtensionControl,
      physicalEinstein1916VacuumReadout]

theorem relativity_covariance_does_not_select_matter_coupling_or_tensorial_energy :
    PhysicalEinsteinVacuumFieldSelectionAt physicalEinstein1916VacuumReadout ∧
      physicalEinstein1916VacuumReadout.matterEnergyCouplingIndependentlyAssumed =
          true ∧
        physicalEinstein1916VacuumReadout.traceAdjustedMatterSourceRetained =
            true ∧
          ¬PhysicalEinsteinVacuumFieldSelectionAt
              physicalEinsteinRelativityAloneSourceControl ∧
            ¬PhysicalEinsteinVacuumFieldSelectionAt
              physicalEinsteinTensorialEnergyComplexControl := by
  obtain ⟨_, einstein⟩ :=
    physical_einstein_ricci_flat_nonflat_vacuum_and_qualified_geodesic_are_nonvacuous
  refine ⟨einstein, rfl, rfl, ?_, ?_⟩
  · norm_num [PhysicalEinsteinVacuumFieldSelectionAt,
      physicalEinsteinRelativityAloneSourceControl,
      physicalEinstein1916VacuumReadout]
  · norm_num [PhysicalEinsteinVacuumFieldSelectionAt,
      physicalEinsteinTensorialEnergyComplexControl,
      physicalEinstein1916VacuumReadout]

theorem unit_jacobian_presentation_rejects_unrestricted_coordinate_transformations :
    physicalEinstein1916VacuumReadout.coordinateJacobian = 1 ∧
      physicalEinstein1916VacuumReadout.unrestrictedCoordinateJacobian = 2 ∧
        physicalSchwarzschild1916ExteriorReadout.coordinateJacobian = 1 ∧
          ¬PhysicalRicciFlatMetricFreeMotionAt
            physicalEinsteinUnrestrictedJacobianControl := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalRicciFlatMetricFreeMotionAt,
    physicalEinsteinUnrestrictedJacobianControl,
    physicalEinstein1916VacuumReadout]

theorem point_source_continuity_fixes_second_constant_and_excludes_source :
    PhysicalSchwarzschildExactPointMassExteriorAt
        physicalSchwarzschild1916ExteriorReadout ∧
      physicalSchwarzschild1916ExteriorReadout.secondIntegrationConstant =
          physicalSchwarzschild1916ExteriorReadout.firstIntegrationConstant ^ 3 ∧
        physicalSchwarzschild1916ExteriorReadout.pointSourceExcludedFromDomain =
            true ∧
          ¬PhysicalSchwarzschildExactPointMassExteriorAt
              physicalSchwarzschildWrongSecondConstantControl ∧
            ¬PhysicalSchwarzschildExactPointMassExteriorAt
              physicalSchwarzschildIncludedPointSourceControl := by
  obtain ⟨_, schwarzschild⟩ :=
    physical_schwarzschild_unit_jacobian_point_mass_exterior_is_nonvacuous
  refine ⟨schwarzschild, ?_, rfl, ?_, ?_⟩
  · norm_num [physicalSchwarzschild1916ExteriorReadout]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildWrongSecondConstantControl,
      physicalSchwarzschild1916ExteriorReadout]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildIncludedPointSourceControl,
      physicalSchwarzschild1916ExteriorReadout]

theorem exact_exterior_radius_and_coefficients_are_not_finite_approximation :
    PhysicalSchwarzschildExactPointMassExteriorAt
        physicalSchwarzschild1916ExteriorReadout ∧
      physicalSchwarzschild1916ExteriorReadout.arealRadialCoordinate ^ 3 =
          physicalSchwarzschild1916ExteriorReadout.ordinaryRadialCoordinate ^ 3 +
            physicalSchwarzschild1916ExteriorReadout.massParameter ^ 3 ∧
        physicalSchwarzschild1916ExteriorReadout.timeMetricCoefficient = 1 / 2 ∧
          physicalSchwarzschild1916ExteriorReadout.radialMetricCoefficient = -2 ∧
            physicalSchwarzschild1916ExteriorReadout.angularMetricCoefficient = -4 ∧
              ¬PhysicalSchwarzschildExactPointMassExteriorAt
                  physicalSchwarzschildWrongArealRadiusControl ∧
                ¬PhysicalSchwarzschildExactPointMassExteriorAt
                    physicalSchwarzschildWrongTimeCoefficientControl ∧
                  ¬PhysicalSchwarzschildExactPointMassExteriorAt
                    physicalSchwarzschildFiniteApproximationUniquenessControl := by
  obtain ⟨_, schwarzschild⟩ :=
    physical_schwarzschild_unit_jacobian_point_mass_exterior_is_nonvacuous
  have radialCube := physical_schwarzschild_original_radial_coordinate_cube
  have normalizedRadialCube : ((7 : Real) ^ (1 / 3 : Real)) ^ 3 = 7 := by
    simpa only [Real.rpow_eq_pow] using radialCube
  refine ⟨schwarzschild, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [physicalSchwarzschild1916ExteriorReadout]
    nlinarith [normalizedRadialCube]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildWrongArealRadiusControl,
      physicalSchwarzschild1916ExteriorReadout, radialCube]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildWrongTimeCoefficientControl,
      physicalSchwarzschild1916ExteriorReadout, radialCube]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildFiniteApproximationUniquenessControl,
      physicalSchwarzschild1916ExteriorReadout, radialCube]

theorem exterior_point_mass_chart_does_not_establish_horizon_extension_or_black_hole :
    PhysicalSchwarzschildExactPointMassExteriorAt
        physicalSchwarzschild1916ExteriorReadout ∧
      physicalSchwarzschild1916ExteriorReadout.massParameter <
          physicalSchwarzschild1916ExteriorReadout.arealRadialCoordinate ∧
        physicalSchwarzschild1916ExteriorReadout.eventHorizonEstablished = false ∧
          physicalSchwarzschild1916ExteriorReadout.maximalAnalyticExtensionEstablished =
              false ∧
            physicalSchwarzschild1916ExteriorReadout.blackHoleInterpretationEstablished =
                false ∧
              ¬PhysicalSchwarzschildExactPointMassExteriorAt
                  physicalSchwarzschildHorizonControl ∧
                ¬PhysicalSchwarzschildExactPointMassExteriorAt
                    physicalSchwarzschildMaximalExtensionControl ∧
                  ¬PhysicalSchwarzschildExactPointMassExteriorAt
                    physicalSchwarzschildBlackHoleControl := by
  obtain ⟨_, schwarzschild⟩ :=
    physical_schwarzschild_unit_jacobian_point_mass_exterior_is_nonvacuous
  have radialCube := physical_schwarzschild_original_radial_coordinate_cube
  refine ⟨schwarzschild, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · norm_num [physicalSchwarzschild1916ExteriorReadout]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildHorizonControl,
      physicalSchwarzschild1916ExteriorReadout, radialCube]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildMaximalExtensionControl,
      physicalSchwarzschild1916ExteriorReadout, radialCube]
  · norm_num [PhysicalSchwarzschildExactPointMassExteriorAt,
      physicalSchwarzschildBlackHoleControl,
      physicalSchwarzschild1916ExteriorReadout, radialCube]

theorem vacuum_metric_source_overclaims_remain_epistemically_open :
    physicalVacuumMetricInterpretationPossibility.TentativeAt
        physicalVacuumMetricInterpretationEstablishment
          .ricciFlatVacuumRequiresFlatRiemannTensor
            .einstein1916VacuumFieldSelection ∧
      physicalVacuumMetricInterpretationPossibility.TentativeAt
          physicalVacuumMetricInterpretationEstablishment
            .generalCovarianceAloneSelectsMatterCoupling
              .einstein1916VacuumFieldSelection ∧
        physicalVacuumMetricInterpretationPossibility.TentativeAt
            physicalVacuumMetricInterpretationEstablishment
              .finiteOrderApproximationFixesAllIntegrationConstants
                .schwarzschild1916ExactPointMassExterior ∧
          physicalVacuumMetricInterpretationPossibility.TentativeAt
              physicalVacuumMetricInterpretationEstablishment
                .exteriorPointMassChartEstablishesEventHorizon
                  .schwarzschild1916ExactPointMassExterior ∧
            physicalVacuumMetricInterpretationPossibility.TentativeAt
                physicalVacuumMetricInterpretationEstablishment
                  .exteriorPointMassChartEstablishesMaximalExtension
                    .schwarzschild1916ExactPointMassExterior := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalVacuumMetricInterpretationPossibility,
    physicalVacuumMetricInterpretationEstablishment]

theorem
    vacuum_metric_dynamics_distinguishes_ricci_curvature_unit_jacobian_point_source_continuity_and_exterior_scope :
    PhysicalSourceVacuumMetricAt .einstein1916VacuumFieldSelection
        physicalEinstein1916VacuumReadout ∧
      PhysicalSourceVacuumMetricAt .schwarzschild1916ExactPointMassExterior
          physicalSchwarzschild1916ExteriorReadout ∧
        physicalEinstein1916VacuumReadout.ricciContraction = 0 ∧
          physicalEinstein1916VacuumReadout.riemannCurvature ≠ 0 ∧
            physicalSchwarzschild1916ExteriorReadout.coordinateJacobian = 1 ∧
              physicalSchwarzschild1916ExteriorReadout.secondIntegrationConstant =
                  physicalSchwarzschild1916ExteriorReadout.firstIntegrationConstant ^ 3 ∧
                physicalSchwarzschild1916ExteriorReadout.massParameter <
                    physicalSchwarzschild1916ExteriorReadout.arealRadialCoordinate ∧
                  physicalSchwarzschild1916ExteriorReadout.eventHorizonEstablished =
                    false := by
  obtain ⟨einstein, _⟩ :=
    physical_einstein_ricci_flat_nonflat_vacuum_and_qualified_geodesic_are_nonvacuous
  obtain ⟨schwarzschild, _⟩ :=
    physical_schwarzschild_unit_jacobian_point_mass_exterior_is_nonvacuous
  refine ⟨einstein, schwarzschild, rfl, ?_, rfl, ?_, ?_, rfl⟩
  · norm_num [physicalEinstein1916VacuumReadout]
  · norm_num [physicalSchwarzschild1916ExteriorReadout]
  · norm_num [physicalSchwarzschild1916ExteriorReadout]

end Countermodels

end VacuumMetricDynamicsContext

end PhysicsLogic.Framework
