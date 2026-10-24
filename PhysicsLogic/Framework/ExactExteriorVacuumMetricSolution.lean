import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Exact Exterior Vacuum-Metric Solutions

Schwarzschild 1916 and Kerr 1963 independently reach one narrow technical
conclusion. Each selects an exterior vacuum situation and a paper-local metric
construction, establishes that the resulting metric satisfies the empty-space
field equation, obtains an exact metric expression, matches an asymptotic
reference, and retains the exceptional source or ring locus delimiting the
exterior regularity claim. The shared component requires all four paper-local
certificates but deliberately does not order them: Schwarzschild states the
asymptotic condition in the original problem and obtains continuity with the
exact integration, while Kerr obtains vacuum satisfaction and the stationary
expression together, then obtains asymptotic flatness and ring scope together.

Their constructions remain different. Schwarzschild integrates a static
spherically symmetric coefficient family with boundary and continuity
conditions. Kerr specializes an algebraically special null-tetrad class to a
stationary axisymmetric solution. The paper-local `Construction` type and the
construction-indexed setup and calculation relations preserve that
distinction without a second route label.

This component does not define a metric, curvature, field equation,
coordinate system, point source, ring singularity, mass, angular momentum,
geodesic, horizon, uniqueness theorem, or global causal structure.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uMetric uSituation uBoundary uConstruction uTheory uWorld uDerivation

structure ExactExteriorVacuumMetricModel
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary)
    (Construction : Type uConstruction) where
  metric : Metric
  situation : Situation
  boundary : Boundary
  construction : Construction
  physicalMetric : Metric -> Prop
  governedByFieldEquation : Metric -> Situation -> Prop
  exteriorVacuumSelectedAt : Metric -> Situation -> Boundary -> Prop
  constructionSelectedAt : Construction -> Metric -> Situation -> Prop
  vacuumEquationCalculatedAt : Construction -> Metric -> Situation -> Prop
  exactMetricExpressionCalculatedAt : Metric -> Situation -> Prop
  asymptoticReferenceMatchedAt : Metric -> Situation -> Prop
  exteriorRegularityScopeRetainedAt : Metric -> Boundary -> Situation -> Prop

/--
The selected field-equation construction and exterior scope that constrain one
exact metric solution.
-/
structure ExteriorVacuumSolutionConstraint
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary)
    (Construction : Type uConstruction) where
  metric : Metric
  situation : Situation
  boundary : Boundary
  construction : Construction

/-!
The source-sensitive constraint retains the ordinary exterior-vacuum
constraint together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no proof of the
vacuum equation, exact expression, asymptotic match, or regularity scope.
-/
structure ExteriorVacuumSolutionDerivationConstraint
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary)
    (Construction : Type uConstruction)
    (Derivation : Type uDerivation) where
  solutionConstraint :
    ExteriorVacuumSolutionConstraint Metric Situation Boundary Construction
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The exact exterior metric phenomenon produced in the selected scope. -/
structure ExactExteriorMetricPhenomenon
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary) where
  metric : Metric
  situation : Situation
  boundary : Boundary

structure ExactExteriorVacuumMetricTheory
    (Theory : Type uTheory)
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary)
    (Construction : Type uConstruction) where
  theory : Theory
  model : ExactExteriorVacuumMetricModel
    Metric Situation Boundary Construction

structure ExactExteriorVacuumMetricWorld
    (World : Type uWorld)
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary)
    (Construction : Type uConstruction) where
  world : World
  model : ExactExteriorVacuumMetricModel
    Metric Situation Boundary Construction

inductive ExactExteriorVacuumMetricClaim where
  | selectedExteriorSolutionSemantics
  | selectedExteriorVacuumSetup
  | physicalMetric
  | fieldEquationGovernance
  | exteriorVacuumSelection
  | selectedConstruction
  | vacuumEquationVerificationCalculation
  | vacuumEquationCalculation
  | exactMetricExpressionCalculation
  | exactMetricExpression
  | asymptoticReferenceCalculation
  | asymptoticReferenceMatch
  | exteriorRegularityScopeCalculation
  | exteriorRegularityScope
  | routeApplicable
  | nonvacuousExactExteriorVacuumMetricSolution
  | establishedExactExteriorVacuumSolution
deriving DecidableEq, Repr

structure ExactExteriorVacuumMetricInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary)
    (Construction : Type uConstruction) where
  theoryUsesExteriorVacuumMetricModel :
    Theory -> ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction -> Prop
  exteriorVacuumMetricModelRepresentsWorld :
    ExactExteriorVacuumMetricModel
        Metric Situation Boundary Construction -> World -> Prop
  theoryClaim :
    Theory -> ExactExteriorVacuumMetricModel
        Metric Situation Boundary Construction ->
      ExactExteriorVacuumMetricClaim -> Prop
  physicalClaim :
    World -> ExactExteriorVacuumMetricModel
        Metric Situation Boundary Construction ->
      ExactExteriorVacuumMetricClaim -> Prop

structure ExactExteriorVacuumMetricContext
    (Metric : Type uMetric)
    (Situation : Type uSituation)
    (Boundary : Type uBoundary)
    (Construction : Type uConstruction) where
  selectedMetric : Metric
  selectedSituation : Situation
  selectedBoundary : Boundary
  selectedConstruction : Construction
  physicalMetric : Metric -> Prop
  governedByFieldEquation : Metric -> Situation -> Prop
  exteriorVacuumSelectedAt : Metric -> Situation -> Boundary -> Prop
  constructionSelectedAt : Construction -> Metric -> Situation -> Prop
  vacuumEquationCalculatedAt : Construction -> Metric -> Situation -> Prop
  exactMetricExpressionCalculatedAt : Metric -> Situation -> Prop
  asymptoticReferenceMatchedAt : Metric -> Situation -> Prop
  exteriorRegularityScopeRetainedAt : Metric -> Boundary -> Situation -> Prop

namespace ExactExteriorVacuumMetricModel

variable
  {Metric : Type uMetric}
  {Situation : Type uSituation}
  {Boundary : Type uBoundary}
  {Construction : Type uConstruction}

def selectedExteriorVacuumSolutionConstraint
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) :
    ExteriorVacuumSolutionConstraint
      Metric Situation Boundary Construction :=
  ⟨model.metric, model.situation, model.boundary, model.construction⟩

/-- The selected exterior constraint with one paper-local derivation. -/
def selectedExteriorVacuumSolutionDerivationConstraint
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ExteriorVacuumSolutionDerivationConstraint
      Metric Situation Boundary Construction Derivation where
  solutionConstraint := model.selectedExteriorVacuumSolutionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedExactExteriorMetricPhenomenon
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) :
    ExactExteriorMetricPhenomenon Metric Situation Boundary :=
  ⟨model.metric, model.situation, model.boundary⟩

def ExteriorVacuumSetup
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.physicalMetric model.metric ∧
    model.governedByFieldEquation model.metric model.situation ∧
      model.exteriorVacuumSelectedAt
          model.metric model.situation model.boundary ∧
        model.constructionSelectedAt
          model.construction model.metric model.situation

/-- Paper-local establishment of the vacuum equation for the construction. -/
def VacuumEquationVerificationCalculation
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExteriorVacuumSetup ->
    model.vacuumEquationCalculatedAt
      model.construction model.metric model.situation

/--
Paper-local establishment of the exact metric expression from the selected
exterior setup. No shared premise says that a separately named vacuum
certificate must have been produced first.
-/
def ExactMetricExpressionCalculation
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExteriorVacuumSetup ->
    model.exactMetricExpressionCalculatedAt model.metric model.situation

/--
Paper-local establishment of the selected asymptotic reference. Schwarzschild
retains this as a boundary condition on the problem, while Kerr obtains it
from a later coordinate transformation, so the shared contract imposes no
exact-expression predecessor.
-/
def AsymptoticReferenceCalculation
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExteriorVacuumSetup ->
    model.asymptoticReferenceMatchedAt model.metric model.situation

/--
Paper-local establishment of scoped regularity away from the exceptional
boundary. The source and ring scopes are retained without imposing a shared
dependency on the other three outputs.
-/
def ExteriorRegularityScopeCalculation
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExteriorVacuumSetup ->
    model.exteriorRegularityScopeRetainedAt
      model.metric model.boundary model.situation

/--
Complete technical route with four independently named paper-local
certificates. Their shared contract is sibling output from one selected
exterior setup, not a universal chronology of derivation.
-/
def ExactSolutionCalculation
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.VacuumEquationVerificationCalculation ∧
    model.ExactMetricExpressionCalculation ∧
      model.AsymptoticReferenceCalculation ∧
        model.ExteriorRegularityScopeCalculation

def ExactExteriorVacuumSolution
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExteriorVacuumSetup ∧
    model.ExactSolutionCalculation ∧
      model.vacuumEquationCalculatedAt
          model.construction model.metric model.situation ∧
        model.exactMetricExpressionCalculatedAt
            model.metric model.situation ∧
          model.asymptoticReferenceMatchedAt
              model.metric model.situation ∧
            model.exteriorRegularityScopeRetainedAt
              model.metric model.boundary model.situation

/--
The realized stopping point of the shared exterior-vacuum route, stated
directly on one model. It retains the physical setup and all four calculated
outputs without letting implication-valued calculation contracts become true
merely because the setup is absent.
-/
def NonvacuousExactExteriorVacuumMetricSolutionAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExteriorVacuumSetup ∧
    model.vacuumEquationCalculatedAt
        model.construction model.metric model.situation ∧
      model.exactMetricExpressionCalculatedAt model.metric model.situation ∧
        model.asymptoticReferenceMatchedAt model.metric model.situation ∧
          model.exteriorRegularityScopeRetainedAt
            model.metric model.boundary model.situation

end ExactExteriorVacuumMetricModel

namespace ExactExteriorVacuumMetricContext

variable
  {Metric : Type uMetric}
  {Situation : Type uSituation}
  {Boundary : Type uBoundary}
  {Construction : Type uConstruction}
  (context : ExactExteriorVacuumMetricContext
    Metric Situation Boundary Construction)

def modelAt
    (metric : Metric) (situation : Situation)
    (boundary : Boundary) (construction : Construction) :
    ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction :=
  { metric := metric
    situation := situation
    boundary := boundary
    construction := construction
    physicalMetric := context.physicalMetric
    governedByFieldEquation := context.governedByFieldEquation
    exteriorVacuumSelectedAt := context.exteriorVacuumSelectedAt
    constructionSelectedAt := context.constructionSelectedAt
    vacuumEquationCalculatedAt := context.vacuumEquationCalculatedAt
    exactMetricExpressionCalculatedAt :=
      context.exactMetricExpressionCalculatedAt
    asymptoticReferenceMatchedAt := context.asymptoticReferenceMatchedAt
    exteriorRegularityScopeRetainedAt :=
      context.exteriorRegularityScopeRetainedAt }

/-- The unique exterior-vacuum model fixed by the context's four selections. -/
def selectedModel :
    ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction :=
  context.modelAt context.selectedMetric context.selectedSituation
    context.selectedBoundary context.selectedConstruction

def SelectedExteriorSolutionSemanticsAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model = context.selectedModel

def ExteriorVacuumSetupAt
    (_context : ExactExteriorVacuumMetricContext
      Metric Situation Boundary Construction)
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExteriorVacuumSetup

/--
The exact pre-output setup used for theory/model/world grounding. It fixes the
context-selected model and requires an actual physical metric, governing field
equation, exterior-vacuum situation, and paper-local construction. It assumes
none of the four calculated solution outputs.
-/
def SelectedExteriorVacuumSetupAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  context.SelectedExteriorSolutionSemanticsAt model ∧
    context.ExteriorVacuumSetupAt model

def ExactSolutionCalculationAt
    (_context : ExactExteriorVacuumMetricContext
      Metric Situation Boundary Construction)
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExactSolutionCalculation

def ExactExteriorVacuumSolutionAt
    (_context : ExactExteriorVacuumMetricContext
      Metric Situation Boundary Construction)
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  model.ExactExteriorVacuumSolution

def ExactExteriorVacuumMetricRouteApplicableAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  context.SelectedExteriorSolutionSemanticsAt model ∧
    context.ExteriorVacuumSetupAt model ∧
      context.ExactSolutionCalculationAt model

def EstablishedExactExteriorVacuumMetricSolutionAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  context.SelectedExteriorSolutionSemanticsAt model ∧
    model.NonvacuousExactExteriorVacuumMetricSolutionAt

/--
Structural-explanation semantics for the complete selected exterior-solution
route. A candidate satisfies the constraint only when it is the exact selected
model and all four paper-local calculation branches are applicable.
-/
def toStructuralExplanationContext
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) :
    StructuralExplanationContext
      (ExactExteriorVacuumMetricModel
        Metric Situation Boundary Construction)
      (ExteriorVacuumSolutionConstraint
        Metric Situation Boundary Construction)
      (ExactExteriorMetricPhenomenon Metric Situation Boundary)
      Situation where
  satisfies := fun candidate constraint situation =>
    candidate = model ∧
      constraint = model.selectedExteriorVacuumSolutionConstraint ∧
        situation = model.situation ∧
          context.ExactExteriorVacuumMetricRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon situation =>
    candidate = model ∧
      phenomenon = model.selectedExactExteriorMetricPhenomenon ∧
        situation = model.situation ∧
          candidate.NonvacuousExactExteriorVacuumMetricSolutionAt

/-- The complete selected route structurally explains its exact exterior. -/
def DirectStructuralExactExteriorVacuumMetricExplanationAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedExactExteriorMetricPhenomenon model.situation

/-!
Source-sensitive structural semantics. The exact selected model, ordinary
exterior constraint, complete technical route, and explained phenomenon agree
with the neutral projection. Constraint satisfaction additionally requires
one independently realized paper-local derivation, so the common exterior
solution does not identify Schwarzschild's spherical integration with Kerr's
algebraically special stationary construction.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ExactExteriorVacuumMetricModel
        Metric Situation Boundary Construction)
      (ExteriorVacuumSolutionDerivationConstraint
        Metric Situation Boundary Construction Derivation)
      (ExactExteriorMetricPhenomenon Metric Situation Boundary)
      Situation where
  satisfies := fun candidate constraint situation =>
    candidate = model ∧
      constraint =
          model.selectedExteriorVacuumSolutionDerivationConstraint
            sourceDerivation derivationObtains ∧
        situation = model.situation ∧
          derivationObtains sourceDerivation ∧
            context.ExactExteriorVacuumMetricRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon situation =>
    candidate = model ∧
      phenomenon = model.selectedExactExteriorMetricPhenomenon ∧
        situation = model.situation ∧
          candidate.NonvacuousExactExteriorVacuumMetricSolutionAt

/-- A source-sensitive explanation of the selected exact exterior solution. -/
def DirectSourceStructuralExactExteriorVacuumMetricExplanationAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedExactExteriorMetricPhenomenon model.situation

theorem established_exterior_solution_iff_selected_and_nonvacuous
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction} :
    context.EstablishedExactExteriorVacuumMetricSolutionAt model ↔
      context.SelectedExteriorSolutionSemanticsAt model ∧
        model.NonvacuousExactExteriorVacuumMetricSolutionAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) :
    ExactExteriorVacuumMetricClaim -> Prop
  | .selectedExteriorSolutionSemantics =>
      context.SelectedExteriorSolutionSemanticsAt model
  | .selectedExteriorVacuumSetup => context.ExteriorVacuumSetupAt model
  | .physicalMetric => model.physicalMetric model.metric
  | .fieldEquationGovernance =>
      model.governedByFieldEquation model.metric model.situation
  | .exteriorVacuumSelection =>
      model.exteriorVacuumSelectedAt
        model.metric model.situation model.boundary
  | .selectedConstruction =>
      model.constructionSelectedAt
        model.construction model.metric model.situation
  | .vacuumEquationVerificationCalculation =>
      model.VacuumEquationVerificationCalculation
  | .vacuumEquationCalculation =>
      model.vacuumEquationCalculatedAt
        model.construction model.metric model.situation
  | .exactMetricExpressionCalculation =>
      model.ExactMetricExpressionCalculation
  | .exactMetricExpression =>
      model.exactMetricExpressionCalculatedAt model.metric model.situation
  | .asymptoticReferenceCalculation =>
      model.AsymptoticReferenceCalculation
  | .asymptoticReferenceMatch =>
      model.asymptoticReferenceMatchedAt model.metric model.situation
  | .exteriorRegularityScopeCalculation =>
      model.ExteriorRegularityScopeCalculation
  | .exteriorRegularityScope =>
      model.exteriorRegularityScopeRetainedAt
        model.metric model.boundary model.situation
  | .routeApplicable =>
      context.ExactExteriorVacuumMetricRouteApplicableAt model
  | .nonvacuousExactExteriorVacuumMetricSolution =>
      model.NonvacuousExactExteriorVacuumMetricSolutionAt
  | .establishedExactExteriorVacuumSolution =>
      context.EstablishedExactExteriorVacuumMetricSolutionAt model

def exteriorVacuumMetricTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) :
    ExactExteriorVacuumMetricTheory
      Theory Metric Situation Boundary Construction :=
  ⟨theory, model⟩

def exteriorVacuumMetricWorldAt
    {World : Type uWorld}
    (world : World)
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) :
    ExactExteriorVacuumMetricWorld
      World Metric Situation Boundary Construction :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ExactExteriorVacuumMetricInterpretation
      Theory World Metric Situation Boundary Construction) :
    TheoryModelContext
      (ExactExteriorVacuumMetricWorld
        World Metric Situation Boundary Construction)
      (ExactExteriorVacuumMetricTheory
        Theory Metric Situation Boundary Construction)
      (ExactExteriorVacuumMetricModel
        Metric Situation Boundary Construction)
      ExactExteriorVacuumMetricClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedExteriorVacuumSetupAt model ∧
        interpretation.theoryUsesExteriorVacuumMetricModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedExteriorVacuumSetupAt model ∧
        interpretation.exteriorVacuumMetricModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesExteriorVacuumMetricModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.exteriorVacuumMetricModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ExactExteriorVacuumMetricInterpretation
      Theory World Metric Situation Boundary Construction)
    (theory : Theory) (world : World)
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  let theoryUse := exteriorVacuumMetricTheoryAt theory model
  let representedWorld := exteriorVacuumMetricWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedExactExteriorVacuumMetricSolutionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ExactExteriorVacuumMetricInterpretation
      Theory World Metric Situation Boundary Construction)
    (theory : Theory) (world : World)
    (model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction) : Prop :=
  context.EstablishedExactExteriorVacuumMetricSolutionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_route_applicable
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (selected : context.SelectedExteriorSolutionSemanticsAt model)
    (setup : context.ExteriorVacuumSetupAt model)
    (calculation : context.ExactSolutionCalculationAt model) :
    context.ExactExteriorVacuumMetricRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

theorem technical_route_establishes_exact_exterior_vacuum_solution
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (applicable :
      context.ExactExteriorVacuumMetricRouteApplicableAt model) :
    context.ExactExteriorVacuumSolutionAt model := by
  rcases applicable with ⟨_selected, setup, calculation⟩
  rcases calculation with
    ⟨vacuumCalculation, expressionCalculation, asymptoticCalculation,
      regularityCalculation⟩
  have vacuum := vacuumCalculation setup
  have expression := expressionCalculation setup
  have asymptotic := asymptoticCalculation setup
  have regularity := regularityCalculation setup
  exact
    ⟨setup,
      ⟨vacuumCalculation, expressionCalculation, asymptoticCalculation,
        regularityCalculation⟩,
      vacuum, expression, asymptotic, regularity⟩

theorem applicable_route_establishes_exact_exterior_vacuum_solution
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (applicable :
      context.ExactExteriorVacuumMetricRouteApplicableAt model) :
    context.EstablishedExactExteriorVacuumMetricSolutionAt model := by
  have solution :=
    context.technical_route_establishes_exact_exterior_vacuum_solution
      applicable
  exact
    ⟨applicable.1, solution.1, solution.2.2.1,
      solution.2.2.2.1, solution.2.2.2.2.1,
      solution.2.2.2.2.2⟩

/-- Execute an applicable route directly into its inhabited exterior output. -/
theorem applicable_route_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (applicable :
      context.ExactExteriorVacuumMetricRouteApplicableAt model) :
    model.NonvacuousExactExteriorVacuumMetricSolutionAt := by
  have solution :=
    context.technical_route_establishes_exact_exterior_vacuum_solution
      applicable
  exact
    ⟨solution.1, solution.2.2.1, solution.2.2.2.1,
      solution.2.2.2.2.1, solution.2.2.2.2.2⟩

/--
An applicable exact-solution route is a satisfied structural constraint that
necessitates the direct exterior-vacuum solution for the exact selected model.
-/
theorem applicable_route_realizes_structural_exact_exterior_vacuum_metric_explanation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (applicable :
      context.ExactExteriorVacuumMetricRouteApplicableAt model) :
    context.DirectStructuralExactExteriorVacuumMetricExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedExteriorVacuumSolutionConstraint
        model.selectedExactExteriorMetricPhenomenon model.situation
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedSituation, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
            candidateRoute⟩

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive structural explanation directly, without consuming an
established exterior solution or the ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_exact_exterior_vacuum_metric_explanation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.ExactExteriorVacuumMetricRouteApplicableAt model) :
    context.DirectSourceStructuralExactExteriorVacuumMetricExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedExteriorVacuumSolutionDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedExactExteriorMetricPhenomenon model.situation
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedSituation, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_exact_exterior_explanation_exposes_derivation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactExteriorVacuumMetricExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary exact-
exterior structural explanation. The selected exterior route and direct
vacuum-metric phenomenon remain fixed; only the independently realized source
derivation is discarded.
-/
theorem
    source_structural_exact_exterior_explanation_entails_ordinary_explanation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralExactExteriorVacuumMetricExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralExactExteriorVacuumMetricExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_exact_exterior_vacuum_metric_explanation
        satisfies.2.2.2.2

theorem established_solution_exposes_complete_route
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    context.ExactExteriorVacuumMetricRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, vacuum, expression, asymptotic, regularity⟩
  exact
    ⟨selected, setup,
      ⟨(fun _setup => vacuum), (fun _setup => expression),
        (fun _setup => asymptotic), (fun _setup => regularity)⟩⟩

theorem established_solution_exposes_selected_semantics
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    context.SelectedExteriorSolutionSemanticsAt model :=
  established.1

theorem established_solution_exposes_selected_setup
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.ExteriorVacuumSetup :=
  established.2.1

theorem established_solution_exposes_vacuum_calculation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.VacuumEquationVerificationCalculation :=
  fun _setup => established.2.2.1

theorem established_solution_exposes_vacuum_output
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.vacuumEquationCalculatedAt
      model.construction model.metric model.situation :=
  established.2.2.1

theorem established_solution_exposes_expression_calculation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.ExactMetricExpressionCalculation :=
  fun _setup => established.2.2.2.1

theorem established_solution_exposes_exact_expression
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.exactMetricExpressionCalculatedAt model.metric model.situation :=
  established.2.2.2.1

theorem established_solution_exposes_asymptotic_calculation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.AsymptoticReferenceCalculation :=
  fun _setup => established.2.2.2.2.1

theorem established_solution_exposes_asymptotic_match
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.asymptoticReferenceMatchedAt model.metric model.situation :=
  established.2.2.2.2.1

theorem established_solution_exposes_regularity_calculation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.ExteriorRegularityScopeCalculation :=
  fun _setup => established.2.2.2.2.2

theorem established_solution_exposes_regularity_scope
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.exteriorRegularityScopeRetainedAt
      model.metric model.boundary model.situation :=
  established.2.2.2.2.2

theorem established_solution_exposes_vacuum_asymptotic_and_regularity_outputs
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.vacuumEquationCalculatedAt
          model.construction model.metric model.situation ∧
      model.exactMetricExpressionCalculatedAt model.metric model.situation ∧
        model.asymptoticReferenceMatchedAt model.metric model.situation ∧
          model.exteriorRegularityScopeRetainedAt
            model.metric model.boundary model.situation :=
  ⟨established.2.2.1, established.2.2.2.1,
    established.2.2.2.2.1, established.2.2.2.2.2⟩

theorem established_solution_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    model.NonvacuousExactExteriorVacuumMetricSolutionAt :=
  established.2

/-- An established exact exterior reconstructs its structural explanation. -/
theorem established_solution_realizes_structural_exact_exterior_vacuum_metric_explanation
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    context.DirectStructuralExactExteriorVacuumMetricExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_exact_exterior_vacuum_metric_explanation
      (context.established_solution_exposes_complete_route established)

/-- The structural explanation entails the direct exact exterior solution. -/
theorem structural_exact_exterior_vacuum_metric_explanation_entails_nonvacuous_solution
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (explanation :
      context.DirectStructuralExactExteriorVacuumMetricExplanationAt model) :
    model.NonvacuousExactExteriorVacuumMetricSolutionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedExactExteriorMetricPhenomenon model.situation explanation
  exact obtains.2.2.2

theorem established_solution_realizes_every_shared_claim
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  have route := context.established_solution_exposes_complete_route established
  intro claim
  cases claim with
  | selectedExteriorSolutionSemantics => exact established.1
  | selectedExteriorVacuumSetup => exact established.2.1
  | physicalMetric => exact established.2.1.1
  | fieldEquationGovernance => exact established.2.1.2.1
  | exteriorVacuumSelection => exact established.2.1.2.2.1
  | selectedConstruction => exact established.2.1.2.2.2
  | vacuumEquationVerificationCalculation => exact route.2.2.1
  | vacuumEquationCalculation => exact established.2.2.1
  | exactMetricExpressionCalculation => exact route.2.2.2.1
  | exactMetricExpression => exact established.2.2.2.1
  | asymptoticReferenceCalculation => exact route.2.2.2.2.1
  | asymptoticReferenceMatch => exact established.2.2.2.2.1
  | exteriorRegularityScopeCalculation => exact route.2.2.2.2.2
  | exteriorRegularityScope => exact established.2.2.2.2.2
  | routeApplicable => exact route
  | nonvacuousExactExteriorVacuumMetricSolution =>
      exact context
        |>.established_solution_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
          established
  | establishedExactExteriorVacuumSolution => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ExactExteriorVacuumMetricInterpretation
      Theory World Metric Situation Boundary Construction)
    {theory : Theory} {world : World}
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (selectedSetup : context.SelectedExteriorVacuumSetupAt model)
    (theoryUse :
      interpretation.theoryUsesExteriorVacuumMetricModel theory model)
    (worldRepresentation :
      interpretation.exteriorVacuumMetricModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (exteriorVacuumMetricTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (exteriorVacuumMetricWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : ExactExteriorVacuumMetricInterpretation
      Theory World Metric Situation Boundary Construction}
    {theory : Theory} {world : World}
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedExteriorVacuumSetupAt model :=
  grounding.1.1.2.1

theorem established_solution_and_grounding_establish_grounded_solution
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ExactExteriorVacuumMetricInterpretation
      Theory World Metric Situation Boundary Construction)
    {theory : Theory} {world : World}
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (established :
      context.EstablishedExactExteriorVacuumMetricSolutionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedExactExteriorVacuumMetricSolutionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_solution_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ExactExteriorVacuumMetricInterpretation
      Theory World Metric Situation Boundary Construction)
    {theory : Theory} {world : World}
    {model : ExactExteriorVacuumMetricModel
      Metric Situation Boundary Construction}
    (grounded :
      context.TheoryModelGroundedExactExteriorVacuumMetricSolutionAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (exteriorVacuumMetricTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (exteriorVacuumMetricWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_solution_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def setupWithoutCalculationContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit where
  selectedMetric := ()
  selectedSituation := ()
  selectedBoundary := ()
  selectedConstruction := ()
  physicalMetric := fun _ => True
  governedByFieldEquation := fun _ _ => True
  exteriorVacuumSelectedAt := fun _ _ _ => True
  constructionSelectedAt := fun _ _ _ => True
  vacuumEquationCalculatedAt := fun _ _ _ => False
  exactMetricExpressionCalculatedAt := fun _ _ => False
  asymptoticReferenceMatchedAt := fun _ _ => False
  exteriorRegularityScopeRetainedAt := fun _ _ _ => False

def setupWithoutCalculationModel := setupWithoutCalculationContext.selectedModel

theorem selected_exterior_setup_does_not_supply_vacuum_calculation :
    setupWithoutCalculationContext.SelectedExteriorSolutionSemanticsAt
        setupWithoutCalculationModel ∧
      setupWithoutCalculationContext.ExteriorVacuumSetupAt
          setupWithoutCalculationModel ∧
        ¬setupWithoutCalculationModel.VacuumEquationVerificationCalculation ∧
          ¬setupWithoutCalculationModel.vacuumEquationCalculatedAt
              setupWithoutCalculationModel.construction
              setupWithoutCalculationModel.metric
              setupWithoutCalculationModel.situation ∧
            ¬setupWithoutCalculationContext.ExactSolutionCalculationAt
                setupWithoutCalculationModel ∧
              ¬setupWithoutCalculationContext.ExactExteriorVacuumMetricRouteApplicableAt
                  setupWithoutCalculationModel ∧
                ¬setupWithoutCalculationContext.EstablishedExactExteriorVacuumMetricSolutionAt
                  setupWithoutCalculationModel := by
  simp [setupWithoutCalculationContext, setupWithoutCalculationModel,
    SelectedExteriorSolutionSemanticsAt, ExteriorVacuumSetupAt,
    ExactSolutionCalculationAt, ExactExteriorVacuumMetricRouteApplicableAt,
    EstablishedExactExteriorVacuumMetricSolutionAt,
    ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    selectedModel, modelAt]

def expressionWithoutVacuumContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit where
  selectedMetric := ()
  selectedSituation := ()
  selectedBoundary := ()
  selectedConstruction := ()
  physicalMetric := fun _ => True
  governedByFieldEquation := fun _ _ => True
  exteriorVacuumSelectedAt := fun _ _ _ => True
  constructionSelectedAt := fun _ _ _ => True
  vacuumEquationCalculatedAt := fun _ _ _ => False
  exactMetricExpressionCalculatedAt := fun _ _ => True
  asymptoticReferenceMatchedAt := fun _ _ => True
  exteriorRegularityScopeRetainedAt := fun _ _ _ => True

def expressionWithoutVacuumModel := expressionWithoutVacuumContext.selectedModel

theorem exact_expression_establishment_does_not_require_shared_vacuum_output :
    expressionWithoutVacuumContext.SelectedExteriorSolutionSemanticsAt
        expressionWithoutVacuumModel ∧
      expressionWithoutVacuumModel.ExteriorVacuumSetup ∧
        ¬expressionWithoutVacuumModel.VacuumEquationVerificationCalculation ∧
          ¬expressionWithoutVacuumModel.vacuumEquationCalculatedAt
              expressionWithoutVacuumModel.construction
              expressionWithoutVacuumModel.metric
              expressionWithoutVacuumModel.situation ∧
            expressionWithoutVacuumModel.ExactMetricExpressionCalculation ∧
              expressionWithoutVacuumModel.exactMetricExpressionCalculatedAt
                  expressionWithoutVacuumModel.metric
                  expressionWithoutVacuumModel.situation ∧
                ¬expressionWithoutVacuumContext.ExactExteriorVacuumMetricRouteApplicableAt
                    expressionWithoutVacuumModel := by
  simp [expressionWithoutVacuumContext, expressionWithoutVacuumModel,
    SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExactSolutionCalculationAt, ExactExteriorVacuumMetricRouteApplicableAt,
    selectedModel, modelAt]

def vacuumWithoutExpressionContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit where
  selectedMetric := ()
  selectedSituation := ()
  selectedBoundary := ()
  selectedConstruction := ()
  physicalMetric := fun _ => True
  governedByFieldEquation := fun _ _ => True
  exteriorVacuumSelectedAt := fun _ _ _ => True
  constructionSelectedAt := fun _ _ _ => True
  vacuumEquationCalculatedAt := fun _ _ _ => True
  exactMetricExpressionCalculatedAt := fun _ _ => False
  asymptoticReferenceMatchedAt := fun _ _ => True
  exteriorRegularityScopeRetainedAt := fun _ _ _ => True

def vacuumWithoutExpressionModel := vacuumWithoutExpressionContext.selectedModel

theorem vacuum_equation_verification_does_not_supply_exact_expression :
    vacuumWithoutExpressionContext.SelectedExteriorSolutionSemanticsAt
        vacuumWithoutExpressionModel ∧
      vacuumWithoutExpressionModel.ExteriorVacuumSetup ∧
        vacuumWithoutExpressionModel.VacuumEquationVerificationCalculation ∧
          vacuumWithoutExpressionModel.vacuumEquationCalculatedAt
              vacuumWithoutExpressionModel.construction
              vacuumWithoutExpressionModel.metric
              vacuumWithoutExpressionModel.situation ∧
            ¬vacuumWithoutExpressionModel.ExactMetricExpressionCalculation ∧
              ¬vacuumWithoutExpressionModel.exactMetricExpressionCalculatedAt
                  vacuumWithoutExpressionModel.metric
                  vacuumWithoutExpressionModel.situation ∧
                ¬vacuumWithoutExpressionContext.ExactExteriorVacuumMetricRouteApplicableAt
                    vacuumWithoutExpressionModel ∧
                  ¬vacuumWithoutExpressionContext.EstablishedExactExteriorVacuumMetricSolutionAt
                    vacuumWithoutExpressionModel := by
  simp [vacuumWithoutExpressionContext, vacuumWithoutExpressionModel,
    SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExteriorVacuumSetupAt, ExactSolutionCalculationAt,
    ExactExteriorVacuumMetricRouteApplicableAt,
    EstablishedExactExteriorVacuumMetricSolutionAt,
    ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    selectedModel, modelAt]

theorem asymptotic_establishment_does_not_require_shared_exact_expression :
    vacuumWithoutExpressionContext.SelectedExteriorSolutionSemanticsAt
        vacuumWithoutExpressionModel ∧
      vacuumWithoutExpressionModel.ExteriorVacuumSetup ∧
        ¬vacuumWithoutExpressionModel.exactMetricExpressionCalculatedAt
            vacuumWithoutExpressionModel.metric
            vacuumWithoutExpressionModel.situation ∧
          vacuumWithoutExpressionModel.AsymptoticReferenceCalculation ∧
            vacuumWithoutExpressionModel.asymptoticReferenceMatchedAt
                vacuumWithoutExpressionModel.metric
                vacuumWithoutExpressionModel.situation ∧
              vacuumWithoutExpressionModel.ExteriorRegularityScopeCalculation ∧
                ¬vacuumWithoutExpressionContext.ExactExteriorVacuumMetricRouteApplicableAt
                  vacuumWithoutExpressionModel := by
  simp [vacuumWithoutExpressionContext, vacuumWithoutExpressionModel,
    SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExactSolutionCalculationAt, ExactExteriorVacuumMetricRouteApplicableAt,
    selectedModel, modelAt]

def vacuumWithoutAsymptoticContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit where
  selectedMetric := ()
  selectedSituation := ()
  selectedBoundary := ()
  selectedConstruction := ()
  physicalMetric := fun _ => True
  governedByFieldEquation := fun _ _ => True
  exteriorVacuumSelectedAt := fun _ _ _ => True
  constructionSelectedAt := fun _ _ _ => True
  vacuumEquationCalculatedAt := fun _ _ _ => True
  exactMetricExpressionCalculatedAt := fun _ _ => True
  asymptoticReferenceMatchedAt := fun _ _ => False
  exteriorRegularityScopeRetainedAt := fun _ _ _ => True

def vacuumWithoutAsymptoticModel := vacuumWithoutAsymptoticContext.selectedModel

theorem vacuum_equation_and_exact_expression_do_not_supply_asymptotic_match :
    vacuumWithoutAsymptoticContext.SelectedExteriorSolutionSemanticsAt
        vacuumWithoutAsymptoticModel ∧
      vacuumWithoutAsymptoticModel.ExteriorVacuumSetup ∧
        vacuumWithoutAsymptoticModel.VacuumEquationVerificationCalculation ∧
          vacuumWithoutAsymptoticModel.vacuumEquationCalculatedAt
              vacuumWithoutAsymptoticModel.construction
              vacuumWithoutAsymptoticModel.metric
              vacuumWithoutAsymptoticModel.situation ∧
            vacuumWithoutAsymptoticModel.ExactMetricExpressionCalculation ∧
              vacuumWithoutAsymptoticModel.exactMetricExpressionCalculatedAt
                  vacuumWithoutAsymptoticModel.metric
                  vacuumWithoutAsymptoticModel.situation ∧
                ¬vacuumWithoutAsymptoticModel.AsymptoticReferenceCalculation ∧
                  ¬vacuumWithoutAsymptoticModel.asymptoticReferenceMatchedAt
                      vacuumWithoutAsymptoticModel.metric
                      vacuumWithoutAsymptoticModel.situation ∧
                    ¬vacuumWithoutAsymptoticContext.ExactExteriorVacuumMetricRouteApplicableAt
                        vacuumWithoutAsymptoticModel ∧
                      ¬vacuumWithoutAsymptoticContext.EstablishedExactExteriorVacuumMetricSolutionAt
                        vacuumWithoutAsymptoticModel := by
  simp [vacuumWithoutAsymptoticContext, vacuumWithoutAsymptoticModel,
    SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExactSolutionCalculationAt, ExactExteriorVacuumMetricRouteApplicableAt,
    EstablishedExactExteriorVacuumMetricSolutionAt,
    ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    selectedModel, modelAt]

theorem regularity_establishment_does_not_require_shared_asymptotic_match :
    vacuumWithoutAsymptoticContext.SelectedExteriorSolutionSemanticsAt
        vacuumWithoutAsymptoticModel ∧
      vacuumWithoutAsymptoticModel.ExteriorVacuumSetup ∧
        ¬vacuumWithoutAsymptoticModel.asymptoticReferenceMatchedAt
            vacuumWithoutAsymptoticModel.metric
            vacuumWithoutAsymptoticModel.situation ∧
          vacuumWithoutAsymptoticModel.ExteriorRegularityScopeCalculation ∧
            vacuumWithoutAsymptoticModel.exteriorRegularityScopeRetainedAt
                vacuumWithoutAsymptoticModel.metric
                vacuumWithoutAsymptoticModel.boundary
                vacuumWithoutAsymptoticModel.situation ∧
              ¬vacuumWithoutAsymptoticContext.ExactExteriorVacuumMetricRouteApplicableAt
                vacuumWithoutAsymptoticModel := by
  simp [vacuumWithoutAsymptoticContext, vacuumWithoutAsymptoticModel,
    SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExactSolutionCalculationAt, ExactExteriorVacuumMetricRouteApplicableAt,
    selectedModel, modelAt]

def matchedWithoutRegularityContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit where
  selectedMetric := ()
  selectedSituation := ()
  selectedBoundary := ()
  selectedConstruction := ()
  physicalMetric := fun _ => True
  governedByFieldEquation := fun _ _ => True
  exteriorVacuumSelectedAt := fun _ _ _ => True
  constructionSelectedAt := fun _ _ _ => True
  vacuumEquationCalculatedAt := fun _ _ _ => True
  exactMetricExpressionCalculatedAt := fun _ _ => True
  asymptoticReferenceMatchedAt := fun _ _ => True
  exteriorRegularityScopeRetainedAt := fun _ _ _ => False

def matchedWithoutRegularityModel := matchedWithoutRegularityContext.selectedModel

theorem asymptotic_match_does_not_supply_regularity_scope :
    matchedWithoutRegularityContext.SelectedExteriorSolutionSemanticsAt
        matchedWithoutRegularityModel ∧
      matchedWithoutRegularityModel.ExteriorVacuumSetup ∧
        matchedWithoutRegularityModel.VacuumEquationVerificationCalculation ∧
          matchedWithoutRegularityModel.vacuumEquationCalculatedAt
              matchedWithoutRegularityModel.construction
              matchedWithoutRegularityModel.metric
              matchedWithoutRegularityModel.situation ∧
            matchedWithoutRegularityModel.ExactMetricExpressionCalculation ∧
              matchedWithoutRegularityModel.exactMetricExpressionCalculatedAt
                  matchedWithoutRegularityModel.metric
                  matchedWithoutRegularityModel.situation ∧
                matchedWithoutRegularityModel.AsymptoticReferenceCalculation ∧
                  matchedWithoutRegularityModel.asymptoticReferenceMatchedAt
                      matchedWithoutRegularityModel.metric
                      matchedWithoutRegularityModel.situation ∧
                    ¬matchedWithoutRegularityModel.ExteriorRegularityScopeCalculation ∧
                      ¬matchedWithoutRegularityModel.exteriorRegularityScopeRetainedAt
                          matchedWithoutRegularityModel.metric
                          matchedWithoutRegularityModel.boundary
                          matchedWithoutRegularityModel.situation ∧
                        ¬matchedWithoutRegularityContext.ExactExteriorVacuumMetricRouteApplicableAt
                            matchedWithoutRegularityModel ∧
                          ¬matchedWithoutRegularityContext.EstablishedExactExteriorVacuumMetricSolutionAt
                            matchedWithoutRegularityModel := by
  simp [matchedWithoutRegularityContext, matchedWithoutRegularityModel,
    SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExactSolutionCalculationAt, ExactExteriorVacuumMetricRouteApplicableAt,
    EstablishedExactExteriorVacuumMetricSolutionAt,
    ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    selectedModel, modelAt]

def completedContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit where
  selectedMetric := ()
  selectedSituation := ()
  selectedBoundary := ()
  selectedConstruction := ()
  physicalMetric := fun _ => True
  governedByFieldEquation := fun _ _ => True
  exteriorVacuumSelectedAt := fun _ _ _ => True
  constructionSelectedAt := fun _ _ _ => True
  vacuumEquationCalculatedAt := fun _ _ _ => True
  exactMetricExpressionCalculatedAt := fun _ _ => True
  asymptoticReferenceMatchedAt := fun _ _ => True
  exteriorRegularityScopeRetainedAt := fun _ _ _ => True

def completedModel := completedContext.selectedModel

def completedResult :
    completedContext.EstablishedExactExteriorVacuumMetricSolutionAt
      completedModel :=
  completedContext.applicable_route_establishes_exact_exterior_vacuum_solution
    ⟨rfl,
      by simp [completedContext, completedModel, ExteriorVacuumSetupAt,
        ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
        selectedModel, modelAt],
      by simp [completedContext, completedModel, ExactSolutionCalculationAt,
        ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
        ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
        ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
        ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
        ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
        selectedModel, modelAt]⟩

def outputsWithoutSetupContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit :=
  { completedContext with physicalMetric := fun _ => False }

def outputsWithoutSetupModel := outputsWithoutSetupContext.selectedModel

theorem completed_exterior_outputs_without_setup_do_not_reconstruct_route :
    outputsWithoutSetupContext.SelectedExteriorSolutionSemanticsAt
        outputsWithoutSetupModel ∧
      ¬outputsWithoutSetupModel.ExteriorVacuumSetup ∧
        outputsWithoutSetupModel.ExactSolutionCalculation ∧
          outputsWithoutSetupModel.vacuumEquationCalculatedAt
              outputsWithoutSetupModel.construction
              outputsWithoutSetupModel.metric
              outputsWithoutSetupModel.situation ∧
            outputsWithoutSetupModel.exactMetricExpressionCalculatedAt
                outputsWithoutSetupModel.metric
                outputsWithoutSetupModel.situation ∧
              outputsWithoutSetupModel.asymptoticReferenceMatchedAt
                  outputsWithoutSetupModel.metric
                  outputsWithoutSetupModel.situation ∧
                outputsWithoutSetupModel.exteriorRegularityScopeRetainedAt
                    outputsWithoutSetupModel.metric
                    outputsWithoutSetupModel.boundary
                    outputsWithoutSetupModel.situation ∧
                  ¬outputsWithoutSetupContext.ExactExteriorVacuumMetricRouteApplicableAt
                      outputsWithoutSetupModel ∧
                    ¬outputsWithoutSetupContext.EstablishedExactExteriorVacuumMetricSolutionAt
                      outputsWithoutSetupModel := by
  simp [outputsWithoutSetupContext, outputsWithoutSetupModel,
    completedContext, SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    ExactExteriorVacuumMetricModel.VacuumEquationVerificationCalculation,
    ExactExteriorVacuumMetricModel.ExactMetricExpressionCalculation,
    ExactExteriorVacuumMetricModel.AsymptoticReferenceCalculation,
    ExactExteriorVacuumMetricModel.ExteriorRegularityScopeCalculation,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExteriorVacuumSetupAt, ExactSolutionCalculationAt,
    ExactExteriorVacuumMetricRouteApplicableAt,
    EstablishedExactExteriorVacuumMetricSolutionAt,
    ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    selectedModel, modelAt]

theorem completed_exterior_outputs_without_setup_do_not_exhibit_nonvacuous_solution :
    ¬outputsWithoutSetupModel.NonvacuousExactExteriorVacuumMetricSolutionAt := by
  simp [ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    outputsWithoutSetupModel, outputsWithoutSetupContext, completedContext,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup, selectedModel, modelAt]

theorem completed_exterior_outputs_without_setup_are_not_structural_explanation :
    ¬(outputsWithoutSetupContext
      |>.DirectStructuralExactExteriorVacuumMetricExplanationAt
        outputsWithoutSetupModel) := by
  intro explanation
  have nonvacuous :=
    outputsWithoutSetupContext
      |>.structural_exact_exterior_vacuum_metric_explanation_entails_nonvacuous_solution
        explanation
  exact
    completed_exterior_outputs_without_setup_do_not_exhibit_nonvacuous_solution
      nonvacuous

theorem completed_solution_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution :
    completedModel.NonvacuousExactExteriorVacuumMetricSolutionAt :=
  completedContext
    |>.established_solution_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution
      completedResult

theorem completed_solution_realizes_structural_exact_exterior_vacuum_metric_explanation :
    completedContext.DirectStructuralExactExteriorVacuumMetricExplanationAt
      completedModel :=
  completedContext
    |>.established_solution_realizes_structural_exact_exterior_vacuum_metric_explanation
      completedResult

/-!
The common selected route, established endpoint, and ordinary structural
explanation do not determine whether Schwarzschild's or Kerr's paper-local
derivation obtained.
-/
theorem
    completed_exterior_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedExactExteriorVacuumMetricSolutionAt
        completedModel ∧
      completedContext.ExactExteriorVacuumMetricRouteApplicableAt
          completedModel ∧
        completedContext.DirectStructuralExactExteriorVacuumMetricExplanationAt
            completedModel ∧
          ¬completedContext.DirectSourceStructuralExactExteriorVacuumMetricExplanationAt
            completedModel () (fun _ : Unit => False) := by
  have route :=
    completedContext.established_solution_exposes_complete_route completedResult
  refine
    ⟨completedResult, route,
      completed_solution_realizes_structural_exact_exterior_vacuum_metric_explanation,
      ?_⟩
  intro sourced
  exact
    completedContext
      |>.source_structural_exact_exterior_explanation_exposes_derivation sourced

def allClaimsDeclaredTrue :
    ExactExteriorVacuumMetricInterpretation
      Unit Unit Unit Unit Unit Unit where
  theoryUsesExteriorVacuumMetricModel := fun _ _ => True
  exteriorVacuumMetricModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem absent_exterior_vacuum_setup_cannot_supply_theory_model_grounding :
    ¬outputsWithoutSetupContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () outputsWithoutSetupModel := by
  intro grounding
  have selectedSetup :=
    outputsWithoutSetupContext
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

def groundingWithoutRouteContext :
    ExactExteriorVacuumMetricContext Unit Unit Unit Unit where
  selectedMetric := ()
  selectedSituation := ()
  selectedBoundary := ()
  selectedConstruction := ()
  physicalMetric := fun _ => True
  governedByFieldEquation := fun _ _ => True
  exteriorVacuumSelectedAt := fun _ _ _ => True
  constructionSelectedAt := fun _ _ _ => True
  vacuumEquationCalculatedAt := fun _ _ _ => False
  exactMetricExpressionCalculatedAt := fun _ _ => False
  asymptoticReferenceMatchedAt := fun _ _ => False
  exteriorRegularityScopeRetainedAt := fun _ _ _ => False

def groundingWithoutRouteModel := groundingWithoutRouteContext.selectedModel

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel :=
  groundingWithoutRouteContext.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue
      ⟨rfl, by
        simp [ExteriorVacuumSetupAt,
          ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
          groundingWithoutRouteModel, groundingWithoutRouteContext,
          selectedModel, modelAt]⟩
      trivial trivial
      (fun _ _ => trivial) (fun _ _ => trivial)

theorem theory_model_grounding_does_not_supply_exterior_solution_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.ExactExteriorVacuumMetricRouteApplicableAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact route.2.2.1 route.2.1

def rejectingInterpretation :
    ExactExteriorVacuumMetricInterpretation
      Unit Unit Unit Unit Unit Unit where
  theoryUsesExteriorVacuumMetricModel := fun _ _ => False
  exteriorVacuumMetricModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_solution_does_not_supply_theory_model_grounding :
    completedContext.EstablishedExactExteriorVacuumMetricSolutionAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

theorem theory_and_world_claims_do_not_reconstruct_vacuum_calculation :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬groundingWithoutRouteContext.ExactExteriorVacuumSolutionAt
        groundingWithoutRouteModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  simp [groundingWithoutRouteContext, groundingWithoutRouteModel,
    ExactExteriorVacuumSolutionAt,
    ExactExteriorVacuumMetricModel.ExactExteriorVacuumSolution,
    ExactExteriorVacuumMetricModel.ExactSolutionCalculation,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    selectedModel, modelAt]

namespace ModelSensitivity

def sensitivityContext :
    ExactExteriorVacuumMetricContext Bool Bool Bool Bool where
  selectedMetric := false
  selectedSituation := false
  selectedBoundary := false
  selectedConstruction := false
  physicalMetric := fun metric => metric = false
  governedByFieldEquation := fun _ situation => situation = false
  exteriorVacuumSelectedAt := fun _ _ boundary => boundary = false
  constructionSelectedAt := fun construction _ _ => construction = false
  vacuumEquationCalculatedAt := fun construction _ _ => construction = false
  exactMetricExpressionCalculatedAt := fun _ _ => True
  asymptoticReferenceMatchedAt := fun _ _ => True
  exteriorRegularityScopeRetainedAt := fun _ _ _ => True

def sensitivityModel := sensitivityContext.selectedModel

def changedMetricModel := { sensitivityModel with metric := true }
def changedSituationModel := { sensitivityModel with situation := true }
def changedBoundaryModel := { sensitivityModel with boundary := true }
def changedConstructionModel := { sensitivityModel with construction := true }

theorem all_four_selected_indices_are_observable :
    sensitivityContext.SelectedExteriorSolutionSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedMetricModel) ∧
      (¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedSituationModel) ∧
      (¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedBoundaryModel) ∧
      ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedConstructionModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedExteriorSolutionSemanticsAt at selected
    have changed := congrArg (fun model => model.metric) selected
    simp [changedMetricModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedExteriorSolutionSemanticsAt at selected
    have changed := congrArg (fun model => model.situation) selected
    simp [changedSituationModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedExteriorSolutionSemanticsAt at selected
    have changed := congrArg (fun model => model.boundary) selected
    simp [changedBoundaryModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedExteriorSolutionSemanticsAt at selected
    have changed := congrArg (fun model => model.construction) selected
    simp [changedConstructionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

/--
The selected construction is not metadata: it indexes both the physical setup
and the paper-local vacuum-equation output.
-/
theorem selected_construction_is_semantically_active :
    sensitivityModel.ExteriorVacuumSetup ∧
      sensitivityModel.vacuumEquationCalculatedAt
          sensitivityModel.construction sensitivityModel.metric
            sensitivityModel.situation ∧
        ¬changedConstructionModel.ExteriorVacuumSetup ∧
          ¬changedConstructionModel.vacuumEquationCalculatedAt
            changedConstructionModel.construction
              changedConstructionModel.metric changedConstructionModel.situation := by
  simp [sensitivityModel, changedConstructionModel, sensitivityContext,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup, selectedModel, modelAt]

def changedPhysicalMetricModel :=
  { sensitivityModel with physicalMetric := fun _ => False }
def changedGovernanceModel :=
  { sensitivityModel with governedByFieldEquation := fun _ _ => False }
def changedExteriorVacuumModel :=
  { sensitivityModel with exteriorVacuumSelectedAt := fun _ _ _ => False }
def changedConstructionSelectionModel :=
  { sensitivityModel with constructionSelectedAt := fun _ _ _ => False }
def changedVacuumCalculationModel :=
  { sensitivityModel with vacuumEquationCalculatedAt := fun _ _ _ => False }
def changedExactExpressionModel :=
  { sensitivityModel with
      exactMetricExpressionCalculatedAt := fun _ _ => False }
def changedAsymptoticModel :=
  { sensitivityModel with asymptoticReferenceMatchedAt := fun _ _ => False }
def changedRegularityModel :=
  { sensitivityModel with
      exteriorRegularityScopeRetainedAt := fun _ _ _ => False }

private theorem changed_relation_breaks_selected_semantics
    (changed : ExactExteriorVacuumMetricModel Bool Bool Bool Bool)
    (observe : ExactExteriorVacuumMetricModel Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue : observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt changed := by
  intro selected
  unfold SelectedExteriorSolutionSemanticsAt at selected
  apply changedFalse
  rw [selected]
  exact selectedTrue

theorem all_eight_relation_families_are_observable :
    ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedPhysicalMetricModel ∧
      ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
          changedGovernanceModel ∧
        ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
            changedExteriorVacuumModel ∧
          ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
              changedConstructionSelectionModel ∧
            ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                changedVacuumCalculationModel ∧
              ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                  changedExactExpressionModel ∧
                ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                    changedAsymptoticModel ∧
                  ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                    changedRegularityModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics
      changedPhysicalMetricModel (fun model => model.physicalMetric false)
    · simp [changedPhysicalMetricModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedGovernanceModel
        (fun model => model.governedByFieldEquation false false)
    · simp [changedGovernanceModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedExteriorVacuumModel
        (fun model => model.exteriorVacuumSelectedAt false false false)
    · simp [changedExteriorVacuumModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedConstructionSelectionModel
        (fun model => model.constructionSelectedAt false false false)
    · simp [changedConstructionSelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedVacuumCalculationModel
        (fun model => model.vacuumEquationCalculatedAt false false false)
    · simp [changedVacuumCalculationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedExactExpressionModel
        (fun model => model.exactMetricExpressionCalculatedAt false false)
    · simp [changedExactExpressionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedAsymptoticModel
        (fun model => model.asymptoticReferenceMatchedAt false false)
    · simp [changedAsymptoticModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedRegularityModel
        (fun model =>
          model.exteriorRegularityScopeRetainedAt false false false)
    · simp [changedRegularityModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]

theorem all_twelve_model_components_are_observable :
    (sensitivityContext.SelectedExteriorSolutionSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedMetricModel) ∧
      (¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedSituationModel) ∧
      (¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedBoundaryModel) ∧
      ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
        changedConstructionModel) ∧
      (¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
          changedPhysicalMetricModel ∧
        ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
            changedGovernanceModel ∧
          ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
              changedExteriorVacuumModel ∧
            ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                changedConstructionSelectionModel ∧
              ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                  changedVacuumCalculationModel ∧
                ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                    changedExactExpressionModel ∧
                  ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                      changedAsymptoticModel ∧
                    ¬sensitivityContext.SelectedExteriorSolutionSemanticsAt
                      changedRegularityModel) :=
  ⟨all_four_selected_indices_are_observable,
    all_eight_relation_families_are_observable⟩

theorem sensitivity_model_exhibits_nonvacuous_exact_exterior_vacuum_metric_solution :
    sensitivityModel.NonvacuousExactExteriorVacuumMetricSolutionAt := by
  simp [ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    sensitivityModel, sensitivityContext,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup, selectedModel, modelAt]

/--
Every selected physical value is used by the direct realized exterior-vacuum
proposition, not merely by exact whole-model equality.
-/
theorem all_four_selected_indices_directly_change_nonvacuous_exterior_solution :
    sensitivityModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
      (¬changedMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedSituationModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedBoundaryModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      ¬changedConstructionModel.NonvacuousExactExteriorVacuumMetricSolutionAt := by
  simp [ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    sensitivityModel, sensitivityContext, changedMetricModel,
    changedSituationModel, changedBoundaryModel, changedConstructionModel,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup, selectedModel, modelAt]

/--
Every retained proposition family is used by the direct realized
exterior-vacuum proposition, not merely by exact whole-model equality.
-/
theorem all_eight_relation_families_directly_change_nonvacuous_exterior_solution :
    sensitivityModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
      (¬changedPhysicalMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedGovernanceModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedExteriorVacuumModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedConstructionSelectionModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedVacuumCalculationModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedExactExpressionModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedAsymptoticModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      ¬changedRegularityModel.NonvacuousExactExteriorVacuumMetricSolutionAt := by
  simp [ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    sensitivityModel, sensitivityContext, changedPhysicalMetricModel,
    changedGovernanceModel, changedExteriorVacuumModel,
    changedConstructionSelectionModel, changedVacuumCalculationModel,
    changedExactExpressionModel, changedAsymptoticModel,
    changedRegularityModel, ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    selectedModel, modelAt]

theorem all_twelve_model_components_directly_change_nonvacuous_exterior_solution :
    (sensitivityModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
      (¬changedMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedSituationModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedBoundaryModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      ¬changedConstructionModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
    (sensitivityModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
      (¬changedPhysicalMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedGovernanceModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedExteriorVacuumModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedConstructionSelectionModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedVacuumCalculationModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedExactExpressionModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      (¬changedAsymptoticModel.NonvacuousExactExteriorVacuumMetricSolutionAt) ∧
      ¬changedRegularityModel.NonvacuousExactExteriorVacuumMetricSolutionAt) :=
  ⟨all_four_selected_indices_directly_change_nonvacuous_exterior_solution,
    all_eight_relation_families_directly_change_nonvacuous_exterior_solution⟩

end ModelSensitivity

inductive PhysicalExteriorMetric where
  | staticSphericalPointMassMetric
  | stationaryAxisymmetricRotatingMetric
deriving DecidableEq, Repr

inductive PhysicalExteriorSituation where
  | staticPointMassExteriorVacuum
  | rotatingMassExteriorVacuum
deriving DecidableEq, Repr

inductive PhysicalExteriorBoundary where
  | pointMassSourceLocus
  | exceptionalRotatingRingLocus
deriving DecidableEq, Repr

inductive PhysicalExteriorConstruction where
  | unitJacobianPolarCoefficientIntegration
  | algebraicallySpecialTwistingNullTetrad
deriving DecidableEq, Repr

inductive PhysicalExteriorSymmetry where
  | staticSphericalSymmetry
  | stationaryAxisymmetricSymmetry
deriving DecidableEq, Repr

inductive PhysicalExteriorParameter where
  | massMonopole
  | rotationAngularMomentum
deriving DecidableEq, Repr

inductive PhysicalExteriorCoordinatePresentation where
  | volumePreservingPolarCoordinates
  | asymptoticallyFlatRotatingCoordinates
deriving DecidableEq, Repr

def physicalExteriorSymmetryAt :
    PhysicalExteriorMetric → PhysicalExteriorSymmetry → Prop
  | .staticSphericalPointMassMetric, .staticSphericalSymmetry => True
  | .stationaryAxisymmetricRotatingMetric,
      .stationaryAxisymmetricSymmetry => True
  | _, _ => False

def physicalExteriorParameterRetainedAt :
    PhysicalExteriorMetric → PhysicalExteriorParameter → Prop
  | .staticSphericalPointMassMetric, .massMonopole => True
  | .stationaryAxisymmetricRotatingMetric, .massMonopole => True
  | .stationaryAxisymmetricRotatingMetric,
      .rotationAngularMomentum => True
  | _, _ => False

def physicalExteriorCoordinatePresentationAt :
    PhysicalExteriorMetric → PhysicalExteriorCoordinatePresentation → Prop
  | .staticSphericalPointMassMetric,
      .volumePreservingPolarCoordinates => True
  | .stationaryAxisymmetricRotatingMetric,
      .asymptoticallyFlatRotatingCoordinates => True
  | _, _ => False

def physicalSchwarzschildExteriorContext :
    ExactExteriorVacuumMetricContext
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction where
  selectedMetric := .staticSphericalPointMassMetric
  selectedSituation := .staticPointMassExteriorVacuum
  selectedBoundary := .pointMassSourceLocus
  selectedConstruction := .unitJacobianPolarCoefficientIntegration
  physicalMetric := fun _ => True
  governedByFieldEquation := fun metric situation =>
    match metric, situation with
    | .staticSphericalPointMassMetric,
        .staticPointMassExteriorVacuum => True
    | .stationaryAxisymmetricRotatingMetric,
        .rotatingMassExteriorVacuum => True
    | _, _ => False
  exteriorVacuumSelectedAt := fun metric situation boundary =>
    match metric, situation, boundary with
    | .staticSphericalPointMassMetric, .staticPointMassExteriorVacuum,
        .pointMassSourceLocus => True
    | .stationaryAxisymmetricRotatingMetric,
        .rotatingMassExteriorVacuum,
        .exceptionalRotatingRingLocus => True
    | _, _, _ => False
  constructionSelectedAt := fun construction metric situation =>
    match construction, metric, situation with
    | .unitJacobianPolarCoefficientIntegration,
        .staticSphericalPointMassMetric,
        .staticPointMassExteriorVacuum => True
    | .algebraicallySpecialTwistingNullTetrad,
        .stationaryAxisymmetricRotatingMetric,
        .rotatingMassExteriorVacuum => True
    | _, _, _ => False
  vacuumEquationCalculatedAt := fun construction metric situation =>
    match construction, metric, situation with
    | .unitJacobianPolarCoefficientIntegration,
        .staticSphericalPointMassMetric,
        .staticPointMassExteriorVacuum => True
    | .algebraicallySpecialTwistingNullTetrad,
        .stationaryAxisymmetricRotatingMetric,
        .rotatingMassExteriorVacuum => True
    | _, _, _ => False
  exactMetricExpressionCalculatedAt := fun metric situation =>
    match metric, situation with
    | .staticSphericalPointMassMetric,
        .staticPointMassExteriorVacuum => True
    | .stationaryAxisymmetricRotatingMetric,
        .rotatingMassExteriorVacuum => True
    | _, _ => False
  asymptoticReferenceMatchedAt := fun metric situation =>
    match metric, situation with
    | .staticSphericalPointMassMetric,
        .staticPointMassExteriorVacuum => True
    | .stationaryAxisymmetricRotatingMetric,
        .rotatingMassExteriorVacuum => True
    | _, _ => False
  exteriorRegularityScopeRetainedAt := fun metric boundary situation =>
    match metric, boundary, situation with
    | .staticSphericalPointMassMetric, .pointMassSourceLocus,
        .staticPointMassExteriorVacuum => True
    | .stationaryAxisymmetricRotatingMetric,
        .exceptionalRotatingRingLocus,
        .rotatingMassExteriorVacuum => True
    | _, _, _ => False

def physicalSchwarzschildExteriorModel :=
  physicalSchwarzschildExteriorContext.selectedModel

def physicalPointMetricWithoutVacuumVerificationContext :
    ExactExteriorVacuumMetricContext
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction :=
  { physicalSchwarzschildExteriorContext with
    vacuumEquationCalculatedAt := fun construction metric situation =>
      match construction, metric, situation with
      | .algebraicallySpecialTwistingNullTetrad,
          .stationaryAxisymmetricRotatingMetric,
          .rotatingMassExteriorVacuum => True
      | _, _, _ => False }

def physicalPointMetricWithoutVacuumVerificationModel :=
  physicalPointMetricWithoutVacuumVerificationContext.selectedModel

def physicalPointMetricWithoutExactExpressionContext :
    ExactExteriorVacuumMetricContext
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction :=
  { physicalSchwarzschildExteriorContext with
    exactMetricExpressionCalculatedAt := fun metric situation =>
      match metric, situation with
      | .stationaryAxisymmetricRotatingMetric,
          .rotatingMassExteriorVacuum => True
      | _, _ => False }

def physicalPointMetricWithoutExactExpressionModel :=
  physicalPointMetricWithoutExactExpressionContext.selectedModel

def physicalPointMetricWithoutAsymptoticReferenceContext :
    ExactExteriorVacuumMetricContext
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction :=
  { physicalSchwarzschildExteriorContext with
    asymptoticReferenceMatchedAt := fun metric situation =>
      match metric, situation with
      | .stationaryAxisymmetricRotatingMetric,
          .rotatingMassExteriorVacuum => True
      | _, _ => False }

def physicalPointMetricWithoutAsymptoticReferenceModel :=
  physicalPointMetricWithoutAsymptoticReferenceContext.selectedModel

def physicalPointMetricWithRotatingRingBoundaryContext :
    ExactExteriorVacuumMetricContext
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction :=
  { physicalSchwarzschildExteriorContext with
    selectedBoundary := .exceptionalRotatingRingLocus }

def physicalPointMetricWithRotatingRingBoundaryModel :=
  physicalPointMetricWithRotatingRingBoundaryContext.selectedModel

def physicalKerrRotatingExteriorControlContext :
    ExactExteriorVacuumMetricContext
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction :=
  { physicalSchwarzschildExteriorContext with
    selectedMetric := .stationaryAxisymmetricRotatingMetric
    selectedSituation := .rotatingMassExteriorVacuum
    selectedBoundary := .exceptionalRotatingRingLocus
    selectedConstruction := .algebraicallySpecialTwistingNullTetrad }

def physicalKerrRotatingExteriorControlModel :=
  physicalKerrRotatingExteriorControlContext.selectedModel

def physicalKerrWithoutRingRegularityContext :
    ExactExteriorVacuumMetricContext
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction :=
  { physicalKerrRotatingExteriorControlContext with
    exteriorRegularityScopeRetainedAt := fun metric boundary situation =>
      match metric, boundary, situation with
      | .staticSphericalPointMassMetric, .pointMassSourceLocus,
          .staticPointMassExteriorVacuum => True
      | _, _, _ => False }

def physicalKerrWithoutRingRegularityModel :=
  physicalKerrWithoutRingRegularityContext.selectedModel

theorem
    exterior_vacuum_metrics_distinguish_point_masses_rotating_rings_symmetries_and_scoped_outputs :
    physicalSchwarzschildExteriorModel.metric ≠
        physicalKerrRotatingExteriorControlModel.metric ∧
      physicalSchwarzschildExteriorModel.situation ≠
          physicalKerrRotatingExteriorControlModel.situation ∧
        physicalSchwarzschildExteriorModel.boundary ≠
            physicalKerrRotatingExteriorControlModel.boundary ∧
          physicalSchwarzschildExteriorModel.construction ≠
              physicalKerrRotatingExteriorControlModel.construction ∧
            physicalExteriorSymmetryAt
                .staticSphericalPointMassMetric
                  .staticSphericalSymmetry ∧
              physicalExteriorSymmetryAt
                  .stationaryAxisymmetricRotatingMetric
                    .stationaryAxisymmetricSymmetry ∧
                ¬physicalExteriorSymmetryAt
                    .staticSphericalPointMassMetric
                      .stationaryAxisymmetricSymmetry ∧
                  physicalExteriorParameterRetainedAt
                      .staticSphericalPointMassMetric .massMonopole ∧
                    physicalExteriorParameterRetainedAt
                        .stationaryAxisymmetricRotatingMetric .massMonopole ∧
                      physicalExteriorParameterRetainedAt
                          .stationaryAxisymmetricRotatingMetric
                            .rotationAngularMomentum ∧
                        ¬physicalExteriorParameterRetainedAt
                            .staticSphericalPointMassMetric
                              .rotationAngularMomentum ∧
                          physicalExteriorCoordinatePresentationAt
                              .staticSphericalPointMassMetric
                                .volumePreservingPolarCoordinates ∧
                            physicalExteriorCoordinatePresentationAt
                                .stationaryAxisymmetricRotatingMetric
                                  .asymptoticallyFlatRotatingCoordinates ∧
                              ¬physicalPointMetricWithoutVacuumVerificationModel.vacuumEquationCalculatedAt
                                  .unitJacobianPolarCoefficientIntegration
                                    .staticSphericalPointMassMetric
                                      .staticPointMassExteriorVacuum ∧
                                physicalPointMetricWithoutVacuumVerificationModel.exactMetricExpressionCalculatedAt
                                    .staticSphericalPointMassMetric
                                      .staticPointMassExteriorVacuum ∧
                                  ¬physicalPointMetricWithoutVacuumVerificationModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
                                    physicalPointMetricWithoutExactExpressionModel.vacuumEquationCalculatedAt
                                        .unitJacobianPolarCoefficientIntegration
                                          .staticSphericalPointMassMetric
                                            .staticPointMassExteriorVacuum ∧
                                      ¬physicalPointMetricWithoutExactExpressionModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
                                        physicalPointMetricWithoutAsymptoticReferenceModel.vacuumEquationCalculatedAt
                                            .unitJacobianPolarCoefficientIntegration
                                              .staticSphericalPointMassMetric
                                                .staticPointMassExteriorVacuum ∧
                                          ¬physicalPointMetricWithoutAsymptoticReferenceModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
                                            ¬physicalPointMetricWithRotatingRingBoundaryModel.ExteriorVacuumSetup ∧
                                              ¬physicalPointMetricWithRotatingRingBoundaryModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
                                                physicalKerrWithoutRingRegularityModel.vacuumEquationCalculatedAt
                                                    .algebraicallySpecialTwistingNullTetrad
                                                      .stationaryAxisymmetricRotatingMetric
                                                        .rotatingMassExteriorVacuum ∧
                                                  ¬physicalKerrWithoutRingRegularityModel.exteriorRegularityScopeRetainedAt
                                                      .stationaryAxisymmetricRotatingMetric
                                                        .exceptionalRotatingRingLocus
                                                          .rotatingMassExteriorVacuum ∧
                                                    ¬physicalKerrWithoutRingRegularityModel.NonvacuousExactExteriorVacuumMetricSolutionAt ∧
                                                      physicalSchwarzschildExteriorContext.EstablishedExactExteriorVacuumMetricSolutionAt
                                                          physicalSchwarzschildExteriorModel ∧
                                                        physicalKerrRotatingExteriorControlContext.EstablishedExactExteriorVacuumMetricSolutionAt
                                                          physicalKerrRotatingExteriorControlModel := by
  simp [physicalSchwarzschildExteriorModel,
    physicalSchwarzschildExteriorContext,
    physicalPointMetricWithoutVacuumVerificationModel,
    physicalPointMetricWithoutVacuumVerificationContext,
    physicalPointMetricWithoutExactExpressionModel,
    physicalPointMetricWithoutExactExpressionContext,
    physicalPointMetricWithoutAsymptoticReferenceModel,
    physicalPointMetricWithoutAsymptoticReferenceContext,
    physicalPointMetricWithRotatingRingBoundaryModel,
    physicalPointMetricWithRotatingRingBoundaryContext,
    physicalKerrRotatingExteriorControlModel,
    physicalKerrRotatingExteriorControlContext,
    physicalKerrWithoutRingRegularityModel,
    physicalKerrWithoutRingRegularityContext,
    physicalExteriorSymmetryAt,
    physicalExteriorParameterRetainedAt,
    physicalExteriorCoordinatePresentationAt,
    EstablishedExactExteriorVacuumMetricSolutionAt,
    SelectedExteriorSolutionSemanticsAt,
    ExactExteriorVacuumMetricModel.NonvacuousExactExteriorVacuumMetricSolutionAt,
    ExactExteriorVacuumMetricModel.ExteriorVacuumSetup,
    selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalExteriorMetricSource where
  | schwarzschild1916
  | kerr1963
deriving DecidableEq, Repr

inductive PhysicalExteriorMetricDerivation where
  | unitJacobianStaticSphericalVacuumIntegration
  | exactEquatorialPointMassOrbit
  | twistingStationaryAxisymmetricVacuumIntegration
  | asymptoticallyFlatKerrSchildTransformation
  | vanishingRotationSchwarzschildLimit
deriving DecidableEq, Repr

inductive PhysicalExteriorMetricBranch where
  | determinantGaugeAndRadialCubeTransformation
  | staticExteriorDiagonalLineElement
  | exactOrbitAndRelativisticCubicCorrection
  | stationaryTwistingRetardedLineElement
  | implicitCartesianRadialQuartic
  | cartesianKerrSchildOneFormAndMetric
  | massAngularMomentumAndQualifiedMultipoles
  | excludedRingAndUnconstructedInterior
  | zeroSpinSchwarzschildReduction
deriving DecidableEq, Repr

inductive PhysicalExteriorMetricScopeClaim where
  | determinantGaugeUsesAUnitJacobianCoordinateChange
  | exactPointMassOrbitRetainsTheRelativisticCubicTerm
  | twistingAxisymmetricMetricRetainsTwoIndependentParameters
  | kerrSchildOneFormAndRadialQuarticAreBothRequired
  | exceptionalRingIsExcludedFromTheExteriorRegularityClaim
  | zeroSpinKerrFamilyContainsTheSchwarzschildMetric
  | schwarzschild1916ConstructsTheGlobalBlackHoleEventHorizon
  | schwarzschild1916ProvidesACompleteInteriorMatterSolution
  | kerr1963ProvesAnExactInvariantMultipoleNoHairTheorem
  | kerr1963ConstructsTheInteriorMatterSolution
  | kerr1963EstablishesAMaximalGlobalHorizonExtension
deriving DecidableEq, Repr

structure PhysicalExteriorMetricSourceReadout where
  source : PhysicalExteriorMetricSource
  derivation : PhysicalExteriorMetricDerivation
  branch : PhysicalExteriorMetricBranch
  model :
    ExactExteriorVacuumMetricModel
      PhysicalExteriorMetric PhysicalExteriorSituation
      PhysicalExteriorBoundary PhysicalExteriorConstruction
  coordinateJacobianDeterminantValue : Real
  metricDeterminantValue : Real
  originalRadialCoordinateValue : Real
  staticMassParameterValue : Real
  transformedArealRadiusCubedValue : Real
  arealRadiusValue : Real
  polarAngleValue : Real
  staticTimeCoefficientValue : Real
  staticRadialCoefficientValue : Real
  staticPolarCoefficientValue : Real
  staticAzimuthalCoefficientValue : Real
  vacuumRicciResidualValue : Real
  reciprocalRadiusValue : Real
  reciprocalRadiusAzimuthDerivativeSquaredValue : Real
  orbitEnergyConstantValue : Real
  orbitAngularMomentumConstantValue : Real
  timeProperDerivativeValue : Real
  radialProperDerivativeSquaredValue : Real
  azimuthProperDerivativeValue : Real
  relativisticCubicCorrectionValue : Real
  kerrMassParameterValue : Real
  rotationParameterValue : Real
  kerrRadialCoordinateValue : Real
  kerrPolarAngleValue : Real
  retardedTimeDifferentialValue : Real
  kerrRadialDifferentialValue : Real
  kerrPolarDifferentialValue : Real
  kerrAzimuthalDifferentialValue : Real
  kerrRhoSquaredValue : Real
  stationaryLineElementValue : Real
  cartesianXValue : Real
  cartesianYValue : Real
  cartesianZValue : Real
  euclideanRadiusSquaredValue : Real
  cartesianXDifferentialValue : Real
  cartesianYDifferentialValue : Real
  cartesianZDifferentialValue : Real
  cartesianTimeDifferentialValue : Real
  kerrSchildOneFormValue : Real
  kerrSchildDenominatorValue : Real
  asymptoticLineElementValue : Real
  axialAngularMomentumValue : Real
  principalCongruenceTwistValue : Real
  petrovDiscriminantValue : Real
  weylCurvatureValue : Real
  asymptoticMultipoleAgreementOrderValue : Nat
  exactInvariantHigherMultipolesDefined : Bool
  sourceOrRingLocusExcluded : Bool
  interiorMatterSolutionConstructed : Bool
  globalEventHorizonConstructed : Bool
  maximalAnalyticExtensionConstructed : Bool

def PhysicalSchwarzschildDeterminantGaugeAndRadialTransformationAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .schwarzschild1916 ∧
    readout.derivation = .unitJacobianStaticSphericalVacuumIntegration ∧
      readout.branch = .determinantGaugeAndRadialCubeTransformation ∧
        readout.model = physicalSchwarzschildExteriorModel ∧
          readout.coordinateJacobianDeterminantValue = 1 ∧
            readout.metricDeterminantValue = -1 ∧
              0 < readout.staticMassParameterValue ∧
                readout.transformedArealRadiusCubedValue =
                    readout.originalRadialCoordinateValue ^ 3 +
                      readout.staticMassParameterValue ^ 3 ∧
                  readout.sourceOrRingLocusExcluded = true

def PhysicalSchwarzschildExteriorDiagonalLineElementAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .schwarzschild1916 ∧
    readout.derivation = .unitJacobianStaticSphericalVacuumIntegration ∧
      readout.branch = .staticExteriorDiagonalLineElement ∧
        readout.model = physicalSchwarzschildExteriorModel ∧
          readout.staticMassParameterValue < readout.arealRadiusValue ∧
            readout.staticTimeCoefficientValue =
                1 - readout.staticMassParameterValue / readout.arealRadiusValue ∧
              readout.staticRadialCoefficientValue =
                  -(1 / readout.staticTimeCoefficientValue) ∧
                readout.staticPolarCoefficientValue =
                    -(readout.arealRadiusValue ^ 2) ∧
                  readout.staticAzimuthalCoefficientValue =
                      -(readout.arealRadiusValue ^ 2 *
                        Real.sin readout.polarAngleValue ^ 2) ∧
                    readout.vacuumRicciResidualValue = 0 ∧
                      readout.sourceOrRingLocusExcluded = true

def PhysicalSchwarzschildExactEquatorialOrbitAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .schwarzschild1916 ∧
    readout.derivation = .exactEquatorialPointMassOrbit ∧
      readout.branch = .exactOrbitAndRelativisticCubicCorrection ∧
        readout.model = physicalSchwarzschildExteriorModel ∧
          readout.reciprocalRadiusValue = 1 / readout.arealRadiusValue ∧
            readout.arealRadiusValue ^ 2 *
                readout.azimuthProperDerivativeValue =
                  readout.orbitAngularMomentumConstantValue ∧
              (1 - readout.staticMassParameterValue / readout.arealRadiusValue) *
                  readout.timeProperDerivativeValue = 1 ∧
                readout.relativisticCubicCorrectionValue =
                    readout.staticMassParameterValue *
                      readout.reciprocalRadiusValue ^ 3 ∧
                  0 < readout.relativisticCubicCorrectionValue ∧
                    readout.reciprocalRadiusAzimuthDerivativeSquaredValue =
                      (1 - readout.orbitEnergyConstantValue) /
                          readout.orbitAngularMomentumConstantValue ^ 2 +
                        (readout.orbitEnergyConstantValue *
                            readout.staticMassParameterValue /
                              readout.orbitAngularMomentumConstantValue ^ 2) *
                          readout.reciprocalRadiusValue -
                        readout.reciprocalRadiusValue ^ 2 +
                          readout.relativisticCubicCorrectionValue

def PhysicalKerrTwistingStationaryRetardedLineElementAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .kerr1963 ∧
    readout.derivation = .twistingStationaryAxisymmetricVacuumIntegration ∧
      readout.branch = .stationaryTwistingRetardedLineElement ∧
        readout.model = physicalKerrRotatingExteriorControlModel ∧
          0 < readout.principalCongruenceTwistValue ∧
            readout.petrovDiscriminantValue = 0 ∧
              readout.weylCurvatureValue ≠ 0 ∧
                readout.kerrRhoSquaredValue =
                    readout.kerrRadialCoordinateValue ^ 2 +
                      readout.rotationParameterValue ^ 2 *
                        Real.cos readout.kerrPolarAngleValue ^ 2 ∧
                  readout.kerrRhoSquaredValue ≠ 0 ∧
                    readout.stationaryLineElementValue =
                      readout.kerrRhoSquaredValue *
                          (readout.kerrPolarDifferentialValue ^ 2 +
                            Real.sin readout.kerrPolarAngleValue ^ 2 *
                              readout.kerrAzimuthalDifferentialValue ^ 2) +
                        2 *
                          (readout.retardedTimeDifferentialValue +
                            readout.rotationParameterValue *
                              Real.sin readout.kerrPolarAngleValue ^ 2 *
                                readout.kerrAzimuthalDifferentialValue) *
                          (readout.kerrRadialDifferentialValue +
                            readout.rotationParameterValue *
                              Real.sin readout.kerrPolarAngleValue ^ 2 *
                                readout.kerrAzimuthalDifferentialValue) -
                        (1 - 2 * readout.kerrMassParameterValue *
                            readout.kerrRadialCoordinateValue /
                              readout.kerrRhoSquaredValue) *
                          (readout.retardedTimeDifferentialValue +
                            readout.rotationParameterValue *
                              Real.sin readout.kerrPolarAngleValue ^ 2 *
                                readout.kerrAzimuthalDifferentialValue) ^ 2

def PhysicalKerrImplicitCartesianRadialQuarticAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .kerr1963 ∧
    readout.derivation = .asymptoticallyFlatKerrSchildTransformation ∧
      readout.branch = .implicitCartesianRadialQuartic ∧
        readout.model = physicalKerrRotatingExteriorControlModel ∧
          readout.euclideanRadiusSquaredValue =
              readout.cartesianXValue ^ 2 +
                readout.cartesianYValue ^ 2 +
                  readout.cartesianZValue ^ 2 ∧
            readout.kerrRadialCoordinateValue ^ 4 -
                (readout.euclideanRadiusSquaredValue -
                  readout.rotationParameterValue ^ 2) *
                    readout.kerrRadialCoordinateValue ^ 2 -
                readout.rotationParameterValue ^ 2 *
                  readout.cartesianZValue ^ 2 = 0

def PhysicalKerrSchildOneFormAndCartesianMetricAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .kerr1963 ∧
    readout.derivation = .asymptoticallyFlatKerrSchildTransformation ∧
      readout.branch = .cartesianKerrSchildOneFormAndMetric ∧
        readout.model = physicalKerrRotatingExteriorControlModel ∧
          readout.kerrSchildDenominatorValue =
              readout.kerrRadialCoordinateValue ^ 4 +
                readout.rotationParameterValue ^ 2 *
                  readout.cartesianZValue ^ 2 ∧
            readout.kerrSchildDenominatorValue ≠ 0 ∧
              (readout.kerrRadialCoordinateValue ^ 2 +
                    readout.rotationParameterValue ^ 2) *
                  readout.kerrRadialCoordinateValue *
                    readout.kerrSchildOneFormValue =
                readout.kerrRadialCoordinateValue ^ 2 *
                    (readout.cartesianXValue *
                        readout.cartesianXDifferentialValue +
                      readout.cartesianYValue *
                        readout.cartesianYDifferentialValue) +
                  readout.rotationParameterValue *
                    readout.kerrRadialCoordinateValue *
                      (readout.cartesianXValue *
                          readout.cartesianYDifferentialValue -
                        readout.cartesianYValue *
                          readout.cartesianXDifferentialValue) +
                    (readout.kerrRadialCoordinateValue ^ 2 +
                      readout.rotationParameterValue ^ 2) *
                        (readout.cartesianZValue *
                            readout.cartesianZDifferentialValue +
                          readout.kerrRadialCoordinateValue *
                            readout.cartesianTimeDifferentialValue) ∧
                readout.asymptoticLineElementValue =
                    readout.cartesianXDifferentialValue ^ 2 +
                      readout.cartesianYDifferentialValue ^ 2 +
                        readout.cartesianZDifferentialValue ^ 2 -
                          readout.cartesianTimeDifferentialValue ^ 2 +
                      (2 * readout.kerrMassParameterValue *
                        readout.kerrRadialCoordinateValue ^ 3 /
                          readout.kerrSchildDenominatorValue) *
                        readout.kerrSchildOneFormValue ^ 2

def PhysicalKerrMassSpinAndQualifiedMultipolesAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .kerr1963 ∧
    readout.derivation = .twistingStationaryAxisymmetricVacuumIntegration ∧
      readout.branch = .massAngularMomentumAndQualifiedMultipoles ∧
        readout.model = physicalKerrRotatingExteriorControlModel ∧
          0 < readout.kerrMassParameterValue ∧
            readout.rotationParameterValue ≠ 0 ∧
              readout.axialAngularMomentumValue =
                  readout.kerrMassParameterValue *
                    readout.rotationParameterValue ∧
                readout.asymptoticMultipoleAgreementOrderValue = 3 ∧
                  readout.exactInvariantHigherMultipolesDefined = false

def PhysicalKerrExcludedRingAndUnconstructedInteriorAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .kerr1963 ∧
    readout.derivation = .asymptoticallyFlatKerrSchildTransformation ∧
      readout.branch = .excludedRingAndUnconstructedInterior ∧
        readout.model = physicalKerrRotatingExteriorControlModel ∧
          readout.euclideanRadiusSquaredValue ≠
              readout.rotationParameterValue ^ 2 ∧
            readout.sourceOrRingLocusExcluded = true ∧
              readout.interiorMatterSolutionConstructed = false ∧
                readout.globalEventHorizonConstructed = false ∧
                  readout.maximalAnalyticExtensionConstructed = false

def PhysicalKerrZeroSpinSchwarzschildReductionAt
    (readout : PhysicalExteriorMetricSourceReadout) : Prop :=
  readout.source = .kerr1963 ∧
    readout.derivation = .vanishingRotationSchwarzschildLimit ∧
      readout.branch = .zeroSpinSchwarzschildReduction ∧
        readout.model = physicalSchwarzschildExteriorModel ∧
          readout.rotationParameterValue = 0 ∧
            readout.axialAngularMomentumValue = 0 ∧
              0 < readout.kerrMassParameterValue

def physicalSchwarzschildDeterminantGaugeReadout :
    PhysicalExteriorMetricSourceReadout where
  source := .schwarzschild1916
  derivation := .unitJacobianStaticSphericalVacuumIntegration
  branch := .determinantGaugeAndRadialCubeTransformation
  model := physicalSchwarzschildExteriorModel
  coordinateJacobianDeterminantValue := 1
  metricDeterminantValue := -1
  originalRadialCoordinateValue := 1
  staticMassParameterValue := 2
  transformedArealRadiusCubedValue := 9
  arealRadiusValue := 4
  polarAngleValue := Real.pi / 2
  staticTimeCoefficientValue := 1 / 2
  staticRadialCoefficientValue := -2
  staticPolarCoefficientValue := -16
  staticAzimuthalCoefficientValue := -16
  vacuumRicciResidualValue := 0
  reciprocalRadiusValue := 1 / 4
  reciprocalRadiusAzimuthDerivativeSquaredValue := 3 / 32
  orbitEnergyConstantValue := 1
  orbitAngularMomentumConstantValue := 2
  timeProperDerivativeValue := 2
  radialProperDerivativeSquaredValue := 3 / 8
  azimuthProperDerivativeValue := 1 / 8
  relativisticCubicCorrectionValue := 1 / 32
  kerrMassParameterValue := 2
  rotationParameterValue := 1
  kerrRadialCoordinateValue := 2
  kerrPolarAngleValue := Real.pi / 2
  retardedTimeDifferentialValue := 1
  kerrRadialDifferentialValue := 0
  kerrPolarDifferentialValue := 0
  kerrAzimuthalDifferentialValue := 1
  kerrRhoSquaredValue := 4
  stationaryLineElementValue := 12
  cartesianXValue := 2
  cartesianYValue := 1
  cartesianZValue := 0
  euclideanRadiusSquaredValue := 5
  cartesianXDifferentialValue := 1
  cartesianYDifferentialValue := 0
  cartesianZDifferentialValue := 0
  cartesianTimeDifferentialValue := 0
  kerrSchildOneFormValue := 3 / 5
  kerrSchildDenominatorValue := 16
  asymptoticLineElementValue := 43 / 25
  axialAngularMomentumValue := 2
  principalCongruenceTwistValue := 1
  petrovDiscriminantValue := 0
  weylCurvatureValue := 1
  asymptoticMultipoleAgreementOrderValue := 3
  exactInvariantHigherMultipolesDefined := false
  sourceOrRingLocusExcluded := true
  interiorMatterSolutionConstructed := false
  globalEventHorizonConstructed := false
  maximalAnalyticExtensionConstructed := false

def physicalSchwarzschildExteriorLineElementReadout :=
  { physicalSchwarzschildDeterminantGaugeReadout with
    branch := .staticExteriorDiagonalLineElement }

def physicalSchwarzschildExactOrbitReadout :=
  { physicalSchwarzschildDeterminantGaugeReadout with
    derivation := .exactEquatorialPointMassOrbit
    branch := .exactOrbitAndRelativisticCubicCorrection }

def physicalKerrStationaryTwistingReadout :=
  { physicalSchwarzschildDeterminantGaugeReadout with
    source := .kerr1963
    derivation := .twistingStationaryAxisymmetricVacuumIntegration
    branch := .stationaryTwistingRetardedLineElement
    model := physicalKerrRotatingExteriorControlModel }

def physicalKerrImplicitQuarticReadout :=
  { physicalKerrStationaryTwistingReadout with
    derivation := .asymptoticallyFlatKerrSchildTransformation
    branch := .implicitCartesianRadialQuartic }

def physicalKerrSchildMetricReadout :=
  { physicalKerrImplicitQuarticReadout with
    branch := .cartesianKerrSchildOneFormAndMetric }

def physicalKerrMassSpinReadout :=
  { physicalKerrStationaryTwistingReadout with
    branch := .massAngularMomentumAndQualifiedMultipoles }

def physicalKerrExcludedRingReadout :=
  { physicalKerrImplicitQuarticReadout with
    branch := .excludedRingAndUnconstructedInterior }

def physicalKerrZeroSpinReadout :=
  { physicalKerrStationaryTwistingReadout with
    derivation := .vanishingRotationSchwarzschildLimit
    branch := .zeroSpinSchwarzschildReduction
    model := physicalSchwarzschildExteriorModel
    rotationParameterValue := 0
    axialAngularMomentumValue := 0 }

def physicalSchwarzschildWrongJacobianControl :=
  { physicalSchwarzschildDeterminantGaugeReadout with
    coordinateJacobianDeterminantValue := 2 }

def physicalSchwarzschildWrongRadialCubeControl :=
  { physicalSchwarzschildDeterminantGaugeReadout with
    transformedArealRadiusCubedValue := 8 }

def physicalSchwarzschildWrongRadialMetricCoefficientControl :=
  { physicalSchwarzschildExteriorLineElementReadout with
    staticRadialCoefficientValue := -1 / 2 }

def physicalSchwarzschildErasedRelativisticCubicControl :=
  { physicalSchwarzschildExactOrbitReadout with
    relativisticCubicCorrectionValue := 0 }

def physicalKerrNonTwistingCongruenceControl :=
  { physicalKerrStationaryTwistingReadout with
    principalCongruenceTwistValue := 0 }

def physicalKerrWrongImplicitRadialQuarticControl :=
  { physicalKerrImplicitQuarticReadout with
    euclideanRadiusSquaredValue := 4 }

def physicalKerrWrongSchildOneFormControl :=
  { physicalKerrSchildMetricReadout with
    kerrSchildOneFormValue := 1 / 2 }

def physicalKerrExactMultipoleOverclaimControl :=
  { physicalKerrMassSpinReadout with
    exactInvariantHigherMultipolesDefined := true }

def physicalKerrIncludedRingLocusControl :=
  { physicalKerrExcludedRingReadout with
    sourceOrRingLocusExcluded := false }

def physicalKerrUnbuiltInteriorOverclaimControl :=
  { physicalKerrExcludedRingReadout with
    interiorMatterSolutionConstructed := true }

def physicalKerrNonzeroSpinSchwarzschildControl :=
  { physicalKerrZeroSpinReadout with
    rotationParameterValue := 1 }

def physicalExteriorMetricPossibility :
    PossibilityStatusContext
      PhysicalExteriorMetricScopeClaim PhysicalExteriorMetricSource where
  consideredPossibleAt
    | .kerr1963ConstructsTheInteriorMatterSolution, .kerr1963 => True
    | _, _ => False

def physicalExteriorMetricEstablishment :
    EstablishmentStatusContext
      PhysicalExteriorMetricScopeClaim PhysicalExteriorMetricSource where
  establishedAt
    | .determinantGaugeUsesAUnitJacobianCoordinateChange,
        .schwarzschild1916 => True
    | .exactPointMassOrbitRetainsTheRelativisticCubicTerm,
        .schwarzschild1916 => True
    | .twistingAxisymmetricMetricRetainsTwoIndependentParameters,
        .kerr1963 => True
    | .kerrSchildOneFormAndRadialQuarticAreBothRequired,
        .kerr1963 => True
    | .exceptionalRingIsExcludedFromTheExteriorRegularityClaim,
        .kerr1963 => True
    | .zeroSpinKerrFamilyContainsTheSchwarzschildMetric,
        .kerr1963 => True
    | _, _ => False

theorem physical_schwarzschild_determinant_gauge_retains_the_original_radial_cube :
    PhysicalSchwarzschildDeterminantGaugeAndRadialTransformationAt
        physicalSchwarzschildDeterminantGaugeReadout ∧
      physicalSchwarzschildDeterminantGaugeReadout.transformedArealRadiusCubedValue = 9 := by
  norm_num [PhysicalSchwarzschildDeterminantGaugeAndRadialTransformationAt,
    physicalSchwarzschildDeterminantGaugeReadout]

theorem physical_schwarzschild_exterior_retains_all_four_line_element_coefficients :
    PhysicalSchwarzschildExteriorDiagonalLineElementAt
        physicalSchwarzschildExteriorLineElementReadout ∧
      physicalSchwarzschildExteriorLineElementReadout.staticTimeCoefficientValue *
        physicalSchwarzschildExteriorLineElementReadout.staticRadialCoefficientValue = -1 := by
  norm_num [PhysicalSchwarzschildExteriorDiagonalLineElementAt,
    physicalSchwarzschildExteriorLineElementReadout,
    physicalSchwarzschildDeterminantGaugeReadout]

theorem physical_schwarzschild_exact_orbit_retains_a_nonzero_relativistic_cubic :
    PhysicalSchwarzschildExactEquatorialOrbitAt
        physicalSchwarzschildExactOrbitReadout ∧
      physicalSchwarzschildExactOrbitReadout.relativisticCubicCorrectionValue = 1 / 32 := by
  norm_num [PhysicalSchwarzschildExactEquatorialOrbitAt,
    physicalSchwarzschildExactOrbitReadout,
    physicalSchwarzschildDeterminantGaugeReadout]
  change (2 : Real) = 2
  norm_num

theorem physical_kerr_twisting_type_d_retains_its_retarded_line_element :
    PhysicalKerrTwistingStationaryRetardedLineElementAt
        physicalKerrStationaryTwistingReadout ∧
      physicalKerrStationaryTwistingReadout.stationaryLineElementValue = 12 := by
  norm_num [PhysicalKerrTwistingStationaryRetardedLineElementAt,
    physicalKerrStationaryTwistingReadout,
    physicalSchwarzschildDeterminantGaugeReadout]
  change (12 : Real) = 8 - (1 - 2) * 4
  norm_num

theorem physical_kerr_cartesian_radius_retains_the_exact_implicit_quartic :
    PhysicalKerrImplicitCartesianRadialQuarticAt
        physicalKerrImplicitQuarticReadout ∧
      physicalKerrImplicitQuarticReadout.euclideanRadiusSquaredValue = 5 := by
  norm_num [PhysicalKerrImplicitCartesianRadialQuarticAt,
    physicalKerrImplicitQuarticReadout,
    physicalKerrStationaryTwistingReadout,
    physicalSchwarzschildDeterminantGaugeReadout]
  change (16 : Real) - 4 * 4 = 0
  norm_num

theorem physical_kerr_schild_one_form_retains_the_cartesian_line_element :
    PhysicalKerrSchildOneFormAndCartesianMetricAt
        physicalKerrSchildMetricReadout ∧
      physicalKerrSchildMetricReadout.asymptoticLineElementValue = 43 / 25 := by
  norm_num [PhysicalKerrSchildOneFormAndCartesianMetricAt,
    physicalKerrSchildMetricReadout, physicalKerrImplicitQuarticReadout,
    physicalKerrStationaryTwistingReadout,
    physicalSchwarzschildDeterminantGaugeReadout]
  constructor
  · change (6 : Real) = 6
    norm_num
  · change (43 / 25 : Real) = 1 + 2 * (9 / 25)
    norm_num

theorem physical_kerr_mass_spin_ring_scope_and_zero_spin_limit_are_distinct :
    PhysicalKerrMassSpinAndQualifiedMultipolesAt physicalKerrMassSpinReadout ∧
      PhysicalKerrExcludedRingAndUnconstructedInteriorAt
          physicalKerrExcludedRingReadout ∧
        PhysicalKerrZeroSpinSchwarzschildReductionAt physicalKerrZeroSpinReadout := by
  norm_num [PhysicalKerrMassSpinAndQualifiedMultipolesAt,
    PhysicalKerrExcludedRingAndUnconstructedInteriorAt,
    PhysicalKerrZeroSpinSchwarzschildReductionAt,
    physicalKerrMassSpinReadout, physicalKerrExcludedRingReadout,
    physicalKerrZeroSpinReadout, physicalKerrImplicitQuarticReadout,
    physicalKerrStationaryTwistingReadout,
    physicalSchwarzschildDeterminantGaugeReadout]

theorem exterior_metric_source_formula_mutations_are_independently_falsifiable :
    ¬PhysicalSchwarzschildDeterminantGaugeAndRadialTransformationAt
        physicalSchwarzschildWrongJacobianControl ∧
      ¬PhysicalSchwarzschildDeterminantGaugeAndRadialTransformationAt
          physicalSchwarzschildWrongRadialCubeControl ∧
        ¬PhysicalSchwarzschildExteriorDiagonalLineElementAt
            physicalSchwarzschildWrongRadialMetricCoefficientControl ∧
          ¬PhysicalSchwarzschildExactEquatorialOrbitAt
              physicalSchwarzschildErasedRelativisticCubicControl ∧
            ¬PhysicalKerrTwistingStationaryRetardedLineElementAt
                physicalKerrNonTwistingCongruenceControl ∧
              ¬PhysicalKerrImplicitCartesianRadialQuarticAt
                  physicalKerrWrongImplicitRadialQuarticControl ∧
                ¬PhysicalKerrSchildOneFormAndCartesianMetricAt
                    physicalKerrWrongSchildOneFormControl ∧
                  ¬PhysicalKerrMassSpinAndQualifiedMultipolesAt
                      physicalKerrExactMultipoleOverclaimControl ∧
                    ¬PhysicalKerrExcludedRingAndUnconstructedInteriorAt
                        physicalKerrIncludedRingLocusControl ∧
                      ¬PhysicalKerrExcludedRingAndUnconstructedInteriorAt
                          physicalKerrUnbuiltInteriorOverclaimControl ∧
                        ¬PhysicalKerrZeroSpinSchwarzschildReductionAt
                          physicalKerrNonzeroSpinSchwarzschildControl := by
  norm_num [PhysicalSchwarzschildDeterminantGaugeAndRadialTransformationAt,
    PhysicalSchwarzschildExteriorDiagonalLineElementAt,
    PhysicalSchwarzschildExactEquatorialOrbitAt,
    PhysicalKerrTwistingStationaryRetardedLineElementAt,
    PhysicalKerrImplicitCartesianRadialQuarticAt,
    PhysicalKerrSchildOneFormAndCartesianMetricAt,
    PhysicalKerrMassSpinAndQualifiedMultipolesAt,
    PhysicalKerrExcludedRingAndUnconstructedInteriorAt,
    PhysicalKerrZeroSpinSchwarzschildReductionAt,
    physicalSchwarzschildWrongJacobianControl,
    physicalSchwarzschildWrongRadialCubeControl,
    physicalSchwarzschildWrongRadialMetricCoefficientControl,
    physicalSchwarzschildErasedRelativisticCubicControl,
    physicalKerrNonTwistingCongruenceControl,
    physicalKerrWrongImplicitRadialQuarticControl,
    physicalKerrWrongSchildOneFormControl,
    physicalKerrExactMultipoleOverclaimControl,
    physicalKerrIncludedRingLocusControl,
    physicalKerrUnbuiltInteriorOverclaimControl,
    physicalKerrNonzeroSpinSchwarzschildControl,
    physicalSchwarzschildExteriorLineElementReadout,
    physicalSchwarzschildExactOrbitReadout,
    physicalKerrSchildMetricReadout, physicalKerrMassSpinReadout,
    physicalKerrExcludedRingReadout, physicalKerrZeroSpinReadout,
    physicalKerrImplicitQuarticReadout, physicalKerrStationaryTwistingReadout,
    physicalSchwarzschildDeterminantGaugeReadout]
  intro wrong
  change (5 : Real) = 6 at wrong
  norm_num at wrong

theorem exterior_metric_source_overclaims_remain_epistemically_unestablished :
    physicalExteriorMetricPossibility.consideredPossibleAt
        .kerr1963ConstructsTheInteriorMatterSolution .kerr1963 ∧
      ¬physicalExteriorMetricEstablishment.establishedAt
          .kerr1963ConstructsTheInteriorMatterSolution .kerr1963 ∧
        ¬physicalExteriorMetricEstablishment.establishedAt
            .schwarzschild1916ConstructsTheGlobalBlackHoleEventHorizon
              .schwarzschild1916 ∧
          ¬physicalExteriorMetricEstablishment.establishedAt
              .schwarzschild1916ProvidesACompleteInteriorMatterSolution
                .schwarzschild1916 ∧
            ¬physicalExteriorMetricEstablishment.establishedAt
                .kerr1963ProvesAnExactInvariantMultipoleNoHairTheorem
                  .kerr1963 ∧
              ¬physicalExteriorMetricEstablishment.establishedAt
                .kerr1963EstablishesAMaximalGlobalHorizonExtension
                  .kerr1963 := by
  simp [physicalExteriorMetricPossibility, physicalExteriorMetricEstablishment]

theorem
    exterior_metric_sources_distinguish_static_orbits_twisting_quartics_and_ring_scope :
    PhysicalSchwarzschildDeterminantGaugeAndRadialTransformationAt
        physicalSchwarzschildDeterminantGaugeReadout ∧
      PhysicalSchwarzschildExteriorDiagonalLineElementAt
          physicalSchwarzschildExteriorLineElementReadout ∧
        PhysicalSchwarzschildExactEquatorialOrbitAt
            physicalSchwarzschildExactOrbitReadout ∧
          PhysicalKerrTwistingStationaryRetardedLineElementAt
              physicalKerrStationaryTwistingReadout ∧
            PhysicalKerrImplicitCartesianRadialQuarticAt
                physicalKerrImplicitQuarticReadout ∧
              PhysicalKerrSchildOneFormAndCartesianMetricAt
                  physicalKerrSchildMetricReadout ∧
                PhysicalKerrMassSpinAndQualifiedMultipolesAt
                    physicalKerrMassSpinReadout ∧
                  PhysicalKerrExcludedRingAndUnconstructedInteriorAt
                      physicalKerrExcludedRingReadout ∧
                    PhysicalKerrZeroSpinSchwarzschildReductionAt
                      physicalKerrZeroSpinReadout :=
  ⟨physical_schwarzschild_determinant_gauge_retains_the_original_radial_cube.1,
    physical_schwarzschild_exterior_retains_all_four_line_element_coefficients.1,
    physical_schwarzschild_exact_orbit_retains_a_nonzero_relativistic_cubic.1,
    physical_kerr_twisting_type_d_retains_its_retarded_line_element.1,
    physical_kerr_cartesian_radius_retains_the_exact_implicit_quartic.1,
    physical_kerr_schild_one_form_retains_the_cartesian_line_element.1,
    physical_kerr_mass_spin_ring_scope_and_zero_spin_limit_are_distinct.1,
    physical_kerr_mass_spin_ring_scope_and_zero_spin_limit_are_distinct.2.1,
    physical_kerr_mass_spin_ring_scope_and_zero_spin_limit_are_distinct.2.2⟩

end

end Countermodels

end ExactExteriorVacuumMetricContext

end PhysicsLogic.Framework
