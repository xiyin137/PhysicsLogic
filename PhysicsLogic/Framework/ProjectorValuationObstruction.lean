import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.Contextuality
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Complete-Projector Valuation Obstructions

Bell 1966 and Kochen-Specker 1967 independently use the same narrow
technical inference.  A complete compatible context of rank-one propositions
must make exactly one proposition true, a context-independent hidden state
would therefore define one global binary coloring, and a paper-local
calculation excludes every such coloring.

The Boolean polarity is part of each paper-local adapter.  Bell uses truth of
a rank-one projection proposition.  Kochen-Specker's direct spin-one argument
uses the rank-one proposition that the spin component in a selected direction
is zero.  The shared layer never identifies that proposition with the
complementary squared-spin proposition that the component is nonzero.

The framework does not prove Gleason's theorem, construct a Kochen-Specker
graph, define Hilbert-space projectors, or identify a physical measurement.
Those objects and calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework.ProjectorValuationObstruction

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.Contextuality
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Philosophy.TheoryModel

universe uProjector uContext uModel uTheory uWorld uDerivation

/--
The shared technical data for binary valuations of rank-one projector
propositions.  `true` means that the paper-local proposition represented by
the projector is true.  A reference context is retained only to turn a
context-independent family of local values into an ordinary global coloring;
the shared route separately requires that each such reference context is a
complete compatible context containing its projector.
-/
structure ProjectorValuationScenario
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) where
  availableIn : Projector → Context → Prop
  completeCompatible : Context → Prop
  assignedValue : Model → Projector → Context → Bool
  referenceContext : Projector → Context

/--
The selected coloring calculation contains only the projector scenario. It
carries no proof of reference-context coverage, coloring obstruction,
theory use, measurement realization, or physical contextuality.
-/
structure ProjectorValuationCalculationModel
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) where
  scenario : ProjectorValuationScenario Projector Context Model

/--
Proof-free ordinary structure for one projector-contextuality argument. It
retains the exact selected scenario and calculation, but no paper-local
derivation and no contextuality conclusion.
-/
structure ProjectorContextualityConstraint
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) where
  scenario : ProjectorValuationScenario Projector Context Model
  calculation :
    ProjectorValuationCalculationModel Projector Context Model

/--
Source-sensitive refinement of the ordinary projector-contextuality
constraint. It adds one typed paper-local derivation and a proposition-valued
realization relation whose selected instance requires separate evidence.
-/
structure ProjectorContextualitySourceConstraint
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) (Derivation : Type uDerivation) where
  contextualityConstraint :
    ProjectorContextualityConstraint Projector Context Model
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The selected conditional contextuality conclusion, separated from the
paper-local derivation and no-coloring calculation that explain it.
-/
structure LocallyConsistentProjectorContextualityPhenomenon
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) where
  scenario : ProjectorValuationScenario Projector Context Model
  calculation :
    ProjectorValuationCalculationModel Projector Context Model

/-- The theory using the coloring calculation remains a distinct object. -/
structure ProjectorValuationTheory
    (Theory : Type uTheory)
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) where
  theory : Theory
  scenario : ProjectorValuationScenario Projector Context Model

/--
The represented quantum measurement situation remains distinct from both
the coloring calculation and its containing theory.
-/
structure ProjectorValuationWorld
    (World : Type uWorld)
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) where
  world : World
  scenario : ProjectorValuationScenario Projector Context Model

/--
The exact shared claims retained by the Bell and Kochen-Specker routes. No
Hilbert-space dimension, spin realization, apparatus, or experimental
interpretation belongs to this vocabulary.
-/
inductive ProjectorValuationClaim where
  | everyProjectorHasReferenceContext
  | noGlobalExactlyOneColoring
  | noContextIndependentModel
  | genericContextualObstruction
  | everyLocallyConsistentModelHasContextualValue
  | nonvacuousObstruction
deriving DecidableEq, Repr

/--
Paper-local interpretation of a selected projector-coloring calculation.
Theory use and physical representation remain explicit and independent.
-/
structure ProjectorValuationInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Projector : Type uProjector) (Context : Type uContext)
    (Model : Type uModel) where
  theoryUsesProjectorScenario :
    Theory → ProjectorValuationScenario Projector Context Model → Prop
  projectorScenarioRepresentsWorld :
    ProjectorValuationScenario Projector Context Model → World → Prop
  theoryEveryProjectorHasReferenceContext :
    Theory → ProjectorValuationScenario Projector Context Model → Prop
  theoryNoGlobalExactlyOneColoring :
    Theory → ProjectorValuationScenario Projector Context Model → Prop
  theoryNoContextIndependentModel :
    Theory → ProjectorValuationScenario Projector Context Model → Prop
  theoryGenericContextualObstruction :
    Theory → ProjectorValuationScenario Projector Context Model → Prop
  theoryEveryLocallyConsistentModelHasContextualValue :
    Theory → ProjectorValuationScenario Projector Context Model → Prop
  theoryNonvacuousObstruction :
    Theory → ProjectorValuationScenario Projector Context Model → Prop
  physicalEveryProjectorHasReferenceContext :
    World → ProjectorValuationScenario Projector Context Model → Prop
  physicalNoGlobalExactlyOneColoring :
    World → ProjectorValuationScenario Projector Context Model → Prop
  physicalNoContextIndependentModel :
    World → ProjectorValuationScenario Projector Context Model → Prop
  physicalGenericContextualObstruction :
    World → ProjectorValuationScenario Projector Context Model → Prop
  physicalEveryLocallyConsistentModelHasContextualValue :
    World → ProjectorValuationScenario Projector Context Model → Prop
  physicalNonvacuousObstruction :
    World → ProjectorValuationScenario Projector Context Model → Prop

namespace ProjectorValuationInterpretation

variable
  {Theory : Type uTheory} {World : Type uWorld}
  {Projector : Type uProjector} {Context : Type uContext}
  {Model : Type uModel}

def TheoryClaimHoldsAt
    (interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model)
    (theory : Theory)
    (scenario : ProjectorValuationScenario Projector Context Model) :
    ProjectorValuationClaim → Prop
  | .everyProjectorHasReferenceContext =>
      interpretation.theoryEveryProjectorHasReferenceContext theory scenario
  | .noGlobalExactlyOneColoring =>
      interpretation.theoryNoGlobalExactlyOneColoring theory scenario
  | .noContextIndependentModel =>
      interpretation.theoryNoContextIndependentModel theory scenario
  | .genericContextualObstruction =>
      interpretation.theoryGenericContextualObstruction theory scenario
  | .everyLocallyConsistentModelHasContextualValue =>
      interpretation.theoryEveryLocallyConsistentModelHasContextualValue
        theory scenario
  | .nonvacuousObstruction =>
      interpretation.theoryNonvacuousObstruction theory scenario

def PhysicalClaimHoldsAt
    (interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model)
    (world : World)
    (scenario : ProjectorValuationScenario Projector Context Model) :
    ProjectorValuationClaim → Prop
  | .everyProjectorHasReferenceContext =>
      interpretation.physicalEveryProjectorHasReferenceContext world scenario
  | .noGlobalExactlyOneColoring =>
      interpretation.physicalNoGlobalExactlyOneColoring world scenario
  | .noContextIndependentModel =>
      interpretation.physicalNoContextIndependentModel world scenario
  | .genericContextualObstruction =>
      interpretation.physicalGenericContextualObstruction world scenario
  | .everyLocallyConsistentModelHasContextualValue =>
      interpretation.physicalEveryLocallyConsistentModelHasContextualValue
        world scenario
  | .nonvacuousObstruction =>
      interpretation.physicalNonvacuousObstruction world scenario

end ProjectorValuationInterpretation

variable
  {Projector : Type uProjector} {Context : Type uContext}
  {Model : Type uModel}

def projectorValuationCalculationModelAt
    (scenario :
      ProjectorValuationScenario Projector Context Model) :
    ProjectorValuationCalculationModel Projector Context Model :=
  ⟨scenario⟩

/-- The exact ordinary constraint selected by one projector calculation. -/
def selectedProjectorContextualityConstraint
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) :
    ProjectorContextualityConstraint Projector Context Model where
  scenario := scenario
  calculation := calculation

/-- The exact source-sensitive constraint selected by one projector route. -/
def selectedProjectorContextualitySourceConstraint
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    ProjectorContextualitySourceConstraint
      Projector Context Model Derivation where
  contextualityConstraint :=
    selectedProjectorContextualityConstraint scenario calculation
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side contextuality phenomenon selected by one route. -/
def selectedLocallyConsistentProjectorContextualityPhenomenon
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) :
    LocallyConsistentProjectorContextualityPhenomenon
      Projector Context Model where
  scenario := scenario
  calculation := calculation

/--
Exact retention of all four scenario families: availability, completeness,
context-indexed values, and the reference-context choice.
-/
def SelectedProjectorValuationSemanticsAt
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  calculation = projectorValuationCalculationModelAt scenario

def projectorValuationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (scenario :
      ProjectorValuationScenario Projector Context Model) :
    ProjectorValuationTheory Theory Projector Context Model :=
  ⟨theory, scenario⟩

def projectorValuationWorldAt
    {World : Type uWorld}
    (world : World)
    (scenario :
      ProjectorValuationScenario Projector Context Model) :
    ProjectorValuationWorld World Projector Context Model :=
  ⟨world, scenario⟩

variable
  {Projector : Type uProjector} {Context : Type uContext}
  {Model : Type uModel}

namespace ProjectorValuationScenario

def ExactlyOneSelectedIn
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (context : Context) (assignment : Projector → Bool) : Prop :=
  ∃ projector,
    scenario.availableIn projector context ∧
      assignment projector = true ∧
        ∀ other,
          scenario.availableIn other context →
            assignment other = true →
              other = projector

def SatisfiesEveryCompleteContext
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (model : Model) : Prop :=
  ∀ context,
    scenario.completeCompatible context →
      scenario.ExactlyOneSelectedIn context
        (fun projector =>
          scenario.assignedValue model projector context)

def ContextIndependentAt
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (model : Model) : Prop :=
  ∀ projector firstContext secondContext,
    scenario.availableIn projector firstContext →
      scenario.availableIn projector secondContext →
        scenario.assignedValue model projector firstContext =
          scenario.assignedValue model projector secondContext

def EveryProjectorHasReferenceContext
    (scenario :
      ProjectorValuationScenario Projector Context Model) : Prop :=
  ∀ projector,
    scenario.completeCompatible (scenario.referenceContext projector) ∧
      scenario.availableIn projector
        (scenario.referenceContext projector)

/--
The no-coloring route must concern an actual projector in an actual complete
compatible context.  Without this witness, a no-coloring proposition can be
true merely because a declared complete context contains no available
projector.
-/
def HasAvailableProjectorInCompleteContext
    (scenario :
      ProjectorValuationScenario Projector Context Model) : Prop :=
  ∃ projector context,
    scenario.completeCompatible context ∧
      scenario.availableIn projector context

def HasContextIndependentModel
    (scenario :
      ProjectorValuationScenario Projector Context Model) : Prop :=
  ∃ model,
    scenario.SatisfiesEveryCompleteContext model ∧
      scenario.ContextIndependentAt model

def GlobalColoring
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (assignment : Projector → Bool) : Prop :=
  ∀ context,
    scenario.completeCompatible context →
      scenario.ExactlyOneSelectedIn context assignment

/--
The mathematical output imported from the paper-local Gleason or finite
coloring calculation.
-/
def ProjectorColoringObstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model) : Prop :=
  ∀ assignment, ¬scenario.GlobalColoring assignment

end ProjectorValuationScenario

namespace ProjectorValuationCalculationModel

/--
The direct stopping point of the shared no-go route.  It retains an inhabited
complete projector context, complete reference contexts, the paper-local
no-coloring calculation, and the two direct no-go conclusions.  It does not
assert that either primary paper constructs a locally consistent contextual
hidden-variable model.
-/
def NonvacuousProjectorValuationObstructionAt
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  calculation.scenario.HasAvailableProjectorInCompleteContext ∧
    calculation.scenario.EveryProjectorHasReferenceContext ∧
      calculation.scenario.ProjectorColoringObstruction ∧
        ¬calculation.scenario.HasContextIndependentModel

end ProjectorValuationCalculationModel

namespace ProjectorValuationScenario

/--
The pre-output setup shared by the Bell and Kochen--Specker adapters.  It
selects the exact projector scenario, exhibits an actual projector in an
actual complete context, and validates the chosen reference context for every
projector.  It contains neither a no-coloring calculation nor a no-go result.
-/
def SelectedProjectorValuationSetupAt
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  SelectedProjectorValuationSemanticsAt scenario calculation ∧
    calculation.scenario.HasAvailableProjectorInCompleteContext ∧
      calculation.scenario.EveryProjectorHasReferenceContext

def ProjectorValuationObstructionRouteApplicableAt
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  SelectedProjectorValuationSemanticsAt scenario calculation ∧
    calculation.scenario.HasAvailableProjectorInCompleteContext ∧
      calculation.scenario.EveryProjectorHasReferenceContext ∧
        calculation.scenario.ProjectorColoringObstruction

def EstablishedProjectorValuationObstructionAt
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  SelectedProjectorValuationSemanticsAt scenario calculation ∧
    calculation.NonvacuousProjectorValuationObstructionAt

theorem established_projector_valuation_obstruction_iff_selected_nonvacuous
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) :
    scenario.EstablishedProjectorValuationObstructionAt calculation ↔
      SelectedProjectorValuationSemanticsAt scenario calculation ∧
        calculation.NonvacuousProjectorValuationObstructionAt :=
  Iff.rfl

def toContextualityScenario
    (scenario :
      ProjectorValuationScenario Projector Context Model) :
    ContextualityScenario Projector Context Bool Model where
  availableIn := scenario.availableIn
  assignedValue := scenario.assignedValue
  contextConstraint := fun context assignment =>
    ¬scenario.completeCompatible context ∨
      scenario.ExactlyOneSelectedIn context assignment

/-- Every model satisfying all complete contexts has an explicit contextual value. -/
def EveryLocallyConsistentModelHasContextualValue
    (scenario :
      ProjectorValuationScenario Projector Context Model) : Prop :=
  ∀ model,
    scenario.SatisfiesEveryCompleteContext model →
      scenario.toContextualityScenario.HasContextualValue model

/--
Direct occurrence of the shared contextuality consequence. It remains
conditional on local complete-context consistency and asserts neither
indeterminism nor the nonexistence of contextual hidden-variable models.
-/
def SelectedLocallyConsistentProjectorContextualityPhenomenonAt
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  SelectedProjectorValuationSemanticsAt scenario calculation ∧
    ¬calculation.scenario.HasContextIndependentModel ∧
      calculation.scenario.EveryLocallyConsistentModelHasContextualValue

/--
The ordinary complete no-coloring route is an explanatory premise. The
resulting contextuality conclusions are not, and no paper provenance is
retained here.
-/
def toStructuralExplanationContext
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) :
    StructuralExplanationContext
      (ProjectorValuationCalculationModel Projector Context Model)
      (ProjectorContextualityConstraint Projector Context Model)
      (LocallyConsistentProjectorContextualityPhenomenon
        Projector Context Model)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint =
          selectedProjectorContextualityConstraint scenario calculation ∧
        regime = () ∧
          scenario.ProjectorValuationObstructionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = calculation ∧
      phenomenon =
          selectedLocallyConsistentProjectorContextualityPhenomenon
            scenario calculation ∧
        regime = () ∧
          SelectedLocallyConsistentProjectorContextualityPhenomenonAt
            scenario candidate

/--
Source-sensitive structural semantics retain the ordinary route while
independently requiring one typed paper-local derivation.
-/
def toSourceStructuralExplanationContext
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (ProjectorValuationCalculationModel Projector Context Model)
      (ProjectorContextualitySourceConstraint
        Projector Context Model Derivation)
      (LocallyConsistentProjectorContextualityPhenomenon
        Projector Context Model)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint =
          selectedProjectorContextualitySourceConstraint
            scenario calculation sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            (scenario.toStructuralExplanationContext calculation).satisfies
              candidate
                (selectedProjectorContextualityConstraint
                  scenario calculation)
                regime
  phenomenonObtains :=
    (scenario.toStructuralExplanationContext calculation).phenomenonObtains

/-- Ordinary explanation of the conditional contextuality result. -/
def DirectStructuralProjectorContextualityExplanationAt
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  (scenario.toStructuralExplanationContext calculation)
    |>.StructurallyExplains calculation
      (selectedLocallyConsistentProjectorContextualityPhenomenon
        scenario calculation) ()

/-- Source-sensitive explanation retaining one paper-local derivation. -/
def DirectSourceStructuralProjectorContextualityExplanationAt
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (scenario.toSourceStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    |>.StructurallyExplains calculation
      (selectedLocallyConsistentProjectorContextualityPhenomenon
        scenario calculation) ()

def ProjectorValuationClaimHoldsAt
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (claim : ProjectorValuationClaim) : Prop :=
  SelectedProjectorValuationSemanticsAt scenario calculation ∧
    match claim with
    | .everyProjectorHasReferenceContext =>
        calculation.scenario.EveryProjectorHasReferenceContext
    | .noGlobalExactlyOneColoring =>
        calculation.scenario.ProjectorColoringObstruction
    | .noContextIndependentModel =>
        ¬calculation.scenario.HasContextIndependentModel
    | .genericContextualObstruction =>
        calculation.scenario.toContextualityScenario
          |>.NoGlobalAssignmentSatisfiesConstraints
    | .everyLocallyConsistentModelHasContextualValue =>
        calculation.scenario
          |>.EveryLocallyConsistentModelHasContextualValue
    | .nonvacuousObstruction =>
        calculation.NonvacuousProjectorValuationObstructionAt

def toTheoryModelContext
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model) :
    TheoryModelContext
      (ProjectorValuationWorld World Projector Context Model)
      (ProjectorValuationTheory Theory Projector Context Model)
      (ProjectorValuationCalculationModel Projector Context Model)
      ProjectorValuationClaim
      Unit where
  modelOf calculation theory :=
    theory.scenario = scenario ∧
      scenario.SelectedProjectorValuationSetupAt calculation ∧
        interpretation.theoryUsesProjectorScenario
          theory.theory scenario
  represents calculation world _scope :=
    world.scenario = scenario ∧
      scenario.SelectedProjectorValuationSetupAt calculation ∧
        interpretation.projectorScenarioRepresentsWorld
          scenario world.world
  modelEntails calculation claim _scope :=
    scenario.ProjectorValuationClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesProjectorScenario
        theory.theory theory.scenario ∧
      interpretation.TheoryClaimHoldsAt
        theory.theory theory.scenario claim
  trueIn world claim _scope :=
    interpretation.projectorScenarioRepresentsWorld
        world.scenario world.world ∧
      interpretation.PhysicalClaimHoldsAt
        world.world world.scenario claim

def TheoryModelGroundingAt
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model)
    (theory : Theory)
    (world : World)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  (scenario.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        calculation
        (projectorValuationTheoryAt theory scenario)
        ()) ∧
    (scenario.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        calculation
        (projectorValuationWorldAt world scenario)
        ())

def TheoryModelGroundedProjectorValuationObstructionAt
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model)
    (theory : Theory)
    (world : World)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model) : Prop :=
  scenario.EstablishedProjectorValuationObstructionAt calculation ∧
    scenario.TheoryModelGroundingAt
      interpretation theory world calculation

theorem contextuality_constraints_are_extensional
    (scenario :
      ProjectorValuationScenario Projector Context Model) :
    scenario.toContextualityScenario
      |>.ConstraintsDependOnlyOnAvailableObservables := by
  intro context leftAssignment rightAssignment agreement constraint
  rcases constraint with incomplete | selected
  · exact Or.inl incomplete
  · right
    obtain ⟨projector, available, selectedValue, unique⟩ := selected
    refine ⟨projector, available, ?_, ?_⟩
    · exact (agreement projector available).symm.trans selectedValue
    · intro other otherAvailable otherSelected
      exact
        unique other otherAvailable
          ((agreement other otherAvailable).trans otherSelected)

theorem reference_contexts_cover_generic_contextuality_scenario
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (referenceAvailable :
      scenario.EveryProjectorHasReferenceContext) :
    scenario.toContextualityScenario
      |>.EveryObservableHasAvailableContext := by
  intro projector
  exact
    ⟨scenario.referenceContext projector,
      (referenceAvailable projector).2⟩

theorem complete_context_satisfaction_realizes_generic_satisfaction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (model : Model)
    (satisfies : scenario.SatisfiesEveryCompleteContext model) :
    scenario.toContextualityScenario.SatisfiesEveryContext model := by
  intro context
  by_cases complete : scenario.completeCompatible context
  · exact Or.inr (satisfies context complete)
  · exact Or.inl complete

theorem context_independent_model_realizes_generic_noncontextual_model
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (model : Model)
    (referenceAvailable :
      scenario.EveryProjectorHasReferenceContext)
    (satisfies : scenario.SatisfiesEveryCompleteContext model)
    (independent : scenario.ContextIndependentAt model) :
    scenario.toContextualityScenario.HasNoncontextualModel := by
  refine
    ⟨model,
      fun projector =>
        scenario.assignedValue model projector
          (scenario.referenceContext projector),
      ?_, ?_⟩
  · intro context
    by_cases complete : scenario.completeCompatible context
    · exact Or.inr (satisfies context complete)
    · exact Or.inl complete
  · intro projector context available
    exact
      independent projector context
        (scenario.referenceContext projector)
        available (referenceAvailable projector).2

theorem coloring_obstruction_realizes_generic_contextual_obstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (obstruction : scenario.ProjectorColoringObstruction) :
    scenario.toContextualityScenario
      |>.NoGlobalAssignmentSatisfiesConstraints := by
  intro assignment allContexts
  apply obstruction assignment
  intro context complete
  rcases allContexts context with incomplete | selected
  · exact False.elim (incomplete complete)
  · exact selected

theorem reference_contexts_and_coloring_obstruction_force_contextual_value
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (referenceAvailable :
      scenario.EveryProjectorHasReferenceContext)
    (obstruction : scenario.ProjectorColoringObstruction) :
    scenario.EveryLocallyConsistentModelHasContextualValue := by
  intro model satisfies
  exact
    contextual_obstruction_forces_contextual_value_in_satisfying_model
      scenario.toContextualityScenario
      (scenario.reference_contexts_cover_generic_contextuality_scenario
        referenceAvailable)
      scenario.contextuality_constraints_are_extensional
      (scenario.coloring_obstruction_realizes_generic_contextual_obstruction
        obstruction)
      model
      (scenario.complete_context_satisfaction_realizes_generic_satisfaction
        model satisfies)

theorem reference_contexts_and_coloring_obstruction_make_route_applicable
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (selected :
      SelectedProjectorValuationSemanticsAt scenario calculation)
    (inhabitedComplete :
      scenario.HasAvailableProjectorInCompleteContext)
    (referenceAvailable :
      scenario.EveryProjectorHasReferenceContext)
    (obstruction : scenario.ProjectorColoringObstruction) :
    scenario.ProjectorValuationObstructionRouteApplicableAt calculation := by
  refine ⟨selected, ?_, ?_, ?_⟩
  · rw [selected]
    exact inhabitedComplete
  · rw [selected]
    exact referenceAvailable
  · rw [selected]
    exact obstruction

/--
The source route directly yields both conditional contextuality conclusions
without passing through the established output-led endpoint.
-/
theorem applicable_route_exhibits_locally_consistent_projector_contextuality
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (route :
      scenario.ProjectorValuationObstructionRouteApplicableAt calculation) :
    scenario.SelectedLocallyConsistentProjectorContextualityPhenomenonAt
      calculation := by
  rcases route with
    ⟨selected, _inhabitedComplete, referenceAvailable, obstruction⟩
  refine ⟨selected, ?_, ?_⟩
  · intro candidate
    obtain ⟨model, satisfies, independent⟩ := candidate
    have noncontextual :=
      calculation.scenario
        |>.context_independent_model_realizes_generic_noncontextual_model
          model referenceAvailable satisfies independent
    exact
      contextual_obstruction_excludes_noncontextual_model
        calculation.scenario.toContextualityScenario
        calculation.scenario.contextuality_constraints_are_extensional
        (calculation.scenario
          |>.coloring_obstruction_realizes_generic_contextual_obstruction
            obstruction)
        noncontextual
  · exact
      calculation.scenario
        |>.reference_contexts_and_coloring_obstruction_force_contextual_value
          referenceAvailable obstruction

/--
The complete selected projector route ordinarily explains why locally
consistent values must be contextual, without retaining paper provenance.
-/
theorem applicable_route_realizes_structural_projector_contextuality
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (route :
      scenario.ProjectorValuationObstructionRouteApplicableAt calculation) :
    scenario.DirectStructuralProjectorContextualityExplanationAt
      calculation := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (scenario.toStructuralExplanationContext calculation)
      calculation
      (selectedProjectorContextualityConstraint scenario calculation)
      (selectedLocallyConsistentProjectorContextualityPhenomenon
        scenario calculation) ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        scenario
          |>.applicable_route_exhibits_locally_consistent_projector_contextuality
            calculation candidateRoute⟩

/--
A realized paper-local derivation and the complete selected projector route
source-sensitively explain why locally consistent values must be contextual.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_projector_contextuality
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      scenario.ProjectorValuationObstructionRouteApplicableAt calculation) :
    scenario.DirectSourceStructuralProjectorContextualityExplanationAt
      calculation sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (scenario.toSourceStructuralExplanationContext
        calculation sourceDerivation derivationObtains)
      calculation
      (selectedProjectorContextualitySourceConstraint
        scenario calculation sourceDerivation derivationObtains)
      (selectedLocallyConsistentProjectorContextualityPhenomenon
        scenario calculation) ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        scenario
          |>.applicable_route_exhibits_locally_consistent_projector_contextuality
            calculation candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_projector_contextuality_explanation_exposes_derivation
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      scenario.DirectSourceStructuralProjectorContextualityExplanationAt
        calculation sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem source_structural_projector_contextuality_explanation_entails_ordinary_explanation
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      scenario.DirectSourceStructuralProjectorContextualityExplanationAt
        calculation sourceDerivation derivationObtains) :
    scenario.DirectStructuralProjectorContextualityExplanationAt
      calculation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies :
      (scenario.toStructuralExplanationContext calculation).satisfies
        calculation
          (selectedProjectorContextualityConstraint scenario calculation)
          () :=
    satisfies.2.2.2.2
  exact
    scenario.applicable_route_realizes_structural_projector_contextuality
      calculation ordinarySatisfies.2.2.2

/-- An ordinary structural explanation entails the selected result. -/
theorem structural_explanation_entails_projector_contextuality_phenomenon
    (scenario : ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (explanation :
      scenario.DirectStructuralProjectorContextualityExplanationAt
        calculation) :
    scenario.SelectedLocallyConsistentProjectorContextualityPhenomenonAt
      calculation := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (scenario.toStructuralExplanationContext calculation)
      calculation
      (selectedLocallyConsistentProjectorContextualityPhenomenon
        scenario calculation) () explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_projector_valuation_obstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (applicable :
      scenario.ProjectorValuationObstructionRouteApplicableAt calculation) :
    scenario.EstablishedProjectorValuationObstructionAt calculation := by
  rcases applicable with
    ⟨selected, inhabitedComplete, referenceAvailable, obstruction⟩
  refine ⟨selected, inhabitedComplete, referenceAvailable, obstruction, ?_⟩
  intro candidate
  obtain ⟨model, satisfies, independent⟩ := candidate
  have noncontextual :=
    calculation.scenario
      |>.context_independent_model_realizes_generic_noncontextual_model
      model referenceAvailable satisfies independent
  exact
    contextual_obstruction_excludes_noncontextual_model
      calculation.scenario.toContextualityScenario
      calculation.scenario.contextuality_constraints_are_extensional
      (calculation.scenario
        |>.coloring_obstruction_realizes_generic_contextual_obstruction
          obstruction)
      noncontextual

theorem coloring_obstruction_excludes_context_independent_model
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (referenceAvailable :
      scenario.EveryProjectorHasReferenceContext)
    (obstruction : scenario.ProjectorColoringObstruction) :
    ¬scenario.HasContextIndependentModel := by
  intro candidate
  obtain ⟨model, satisfies, independent⟩ := candidate
  have noncontextual :=
    scenario.context_independent_model_realizes_generic_noncontextual_model
      model referenceAvailable satisfies independent
  exact
    contextual_obstruction_excludes_noncontextual_model
      scenario.toContextualityScenario
      scenario.contextuality_constraints_are_extensional
      (scenario.coloring_obstruction_realizes_generic_contextual_obstruction
        obstruction)
      noncontextual

theorem established_route_exposes_complete_route
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    scenario.ProjectorValuationObstructionRouteApplicableAt calculation :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1⟩

theorem established_route_exposes_selected_semantics
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    SelectedProjectorValuationSemanticsAt scenario calculation :=
  established.1

/--
An established projector no-go exposes an actual complete projector context
and direct no-coloring conclusions, rather than only an implication about a
possibly empty family of complete contexts.
-/
theorem established_obstruction_exhibits_nonvacuous_projector_valuation_obstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    calculation.NonvacuousProjectorValuationObstructionAt :=
  established.2

theorem established_obstruction_realizes_every_shared_claim
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    ∀ claim, scenario.ProjectorValuationClaimHoldsAt calculation claim := by
  rcases established with
    ⟨selected, inhabitedComplete, referenceAvailable, obstruction,
      noContextIndependentModel⟩
  intro claim
  cases claim with
  | everyProjectorHasReferenceContext =>
      exact ⟨selected, referenceAvailable⟩
  | noGlobalExactlyOneColoring =>
      exact ⟨selected, obstruction⟩
  | noContextIndependentModel =>
      exact ⟨selected, noContextIndependentModel⟩
  | genericContextualObstruction =>
      exact ⟨selected,
        calculation.scenario
          |>.coloring_obstruction_realizes_generic_contextual_obstruction
            obstruction⟩
  | everyLocallyConsistentModelHasContextualValue =>
      exact
        ⟨selected,
          calculation.scenario
            |>.reference_contexts_and_coloring_obstruction_force_contextual_value
              referenceAvailable obstruction⟩
  | nonvacuousObstruction =>
      exact
        ⟨selected,
          ⟨inhabitedComplete, referenceAvailable, obstruction,
            noContextIndependentModel⟩⟩

/--
Ground the exactly selected, inhabited projector setup from paper-local theory
use, world representation, and explicit claim-transfer bridges.  The
no-coloring calculation and every resulting no-go conclusion remain in the
technical route.
-/
theorem theory_model_inputs_establish_grounding
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model)
    (theory : Theory)
    (world : World)
    (selectedSetup :
      scenario.SelectedProjectorValuationSetupAt calculation)
    (theoryUses :
      interpretation.theoryUsesProjectorScenario theory scenario)
    (represents :
      interpretation.projectorScenarioRepresentsWorld scenario world)
    (theoryTransfer :
      ∀ claim,
        scenario.ProjectorValuationClaimHoldsAt calculation claim →
          interpretation.TheoryClaimHoldsAt theory scenario claim)
    (physicalTransfer :
      ∀ claim,
        scenario.ProjectorValuationClaimHoldsAt calculation claim →
          interpretation.PhysicalClaimHoldsAt world scenario claim) :
    scenario.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := scenario.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation
        (projectorValuationTheoryAt theory scenario) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation
        (projectorValuationWorldAt world scenario) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_projector_setup
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model}
    {theory : Theory}
    {world : World}
    (grounding :
      scenario.TheoryModelGroundingAt
        interpretation theory world calculation) :
    scenario.SelectedProjectorValuationSetupAt calculation :=
  grounding.1.1.2.1

theorem established_obstruction_and_grounding_establish_theory_model_grounded_obstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model)
    {theory : Theory}
    {world : World}
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation)
    (grounding :
      scenario.TheoryModelGroundingAt
        interpretation theory world calculation) :
    scenario.TheoryModelGroundedProjectorValuationObstructionAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem grounded_obstruction_exposes_complete_technical_route
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model}
    {theory : Theory}
    {world : World}
    (grounded :
      scenario.TheoryModelGroundedProjectorValuationObstructionAt
        interpretation theory world calculation) :
    scenario.ProjectorValuationObstructionRouteApplicableAt calculation :=
  scenario.established_route_exposes_complete_route calculation grounded.1

theorem grounded_obstruction_exposes_theory_and_world_bridges
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model}
    {theory : Theory}
    {world : World}
    (grounded :
      scenario.TheoryModelGroundedProjectorValuationObstructionAt
        interpretation theory world calculation) :
    scenario.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_obstruction_transfers_all_claims_to_theory_and_world
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ProjectorValuationInterpretation
        Theory World Projector Context Model}
    {theory : Theory}
    {world : World}
    (grounded :
      scenario.TheoryModelGroundedProjectorValuationObstructionAt
        interpretation theory world calculation) :
    ∀ claim,
      (scenario.toTheoryModelContext interpretation
          |>.theoryEntails
            (projectorValuationTheoryAt theory scenario)
            claim ()) ∧
        (scenario.toTheoryModelContext interpretation
          |>.trueIn
            (projectorValuationWorldAt world scenario)
            claim ()) := by
  intro claim
  have modelConclusion :
      scenario.toTheoryModelContext interpretation
        |>.modelEntails
          calculation
          claim () :=
    scenario.established_obstruction_realizes_every_shared_claim
      calculation grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (scenario.toTheoryModelContext interpretation)
        calculation
        (projectorValuationTheoryAt theory scenario)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (scenario.toTheoryModelContext interpretation)
        calculation
        (projectorValuationWorldAt world scenario)
        claim () modelConclusion grounded.2.2⟩

theorem established_route_exposes_reference_contexts
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    calculation.scenario.EveryProjectorHasReferenceContext :=
  (scenario.established_route_exposes_complete_route calculation established)
    |>.2.2.1

theorem established_route_exposes_available_projector_in_complete_context
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    calculation.scenario.HasAvailableProjectorInCompleteContext :=
  (scenario.established_route_exposes_complete_route calculation established)
    |>.2.1

theorem established_route_exposes_coloring_obstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    calculation.scenario.ProjectorColoringObstruction :=
  (scenario.established_route_exposes_complete_route calculation established)
    |>.2.2.2

theorem established_route_exposes_reference_contexts_and_obstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    calculation.scenario.EveryProjectorHasReferenceContext ∧
      calculation.scenario.ProjectorColoringObstruction :=
  ⟨established.2.2.1, established.2.2.2.1⟩

theorem established_route_excludes_context_independent_model
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    ¬calculation.scenario.HasContextIndependentModel :=
  established.2.2.2.2

theorem established_route_realizes_generic_contextual_obstruction
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    calculation.scenario.toContextualityScenario
      |>.NoGlobalAssignmentSatisfiesConstraints :=
  calculation.scenario
    |>.coloring_obstruction_realizes_generic_contextual_obstruction
      (scenario.established_route_exposes_coloring_obstruction
        calculation established)

theorem established_route_forces_contextual_value_in_every_locally_consistent_model
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (calculation :
      ProjectorValuationCalculationModel Projector Context Model)
    (established :
      scenario.EstablishedProjectorValuationObstructionAt calculation) :
    calculation.scenario.EveryLocallyConsistentModelHasContextualValue :=
  calculation.scenario
    |>.reference_contexts_and_coloring_obstruction_force_contextual_value
      established.2.2.1 established.2.2.2.1

theorem established_local_model_must_be_contextual
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (model : Model)
    (referenceAvailable :
      scenario.EveryProjectorHasReferenceContext)
    (satisfies : scenario.SatisfiesEveryCompleteContext model)
    (obstruction : scenario.ProjectorColoringObstruction) :
    ¬scenario.ContextIndependentAt model := by
  intro independent
  exact
    scenario.coloring_obstruction_excludes_context_independent_model
      referenceAvailable obstruction ⟨model, satisfies, independent⟩

theorem established_local_model_has_contextual_projector
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (model : Model)
    (referenceAvailable :
      scenario.EveryProjectorHasReferenceContext)
    (satisfies : scenario.SatisfiesEveryCompleteContext model)
    (obstruction : scenario.ProjectorColoringObstruction) :
    scenario.toContextualityScenario.HasContextualValue model :=
  scenario.reference_contexts_and_coloring_obstruction_force_contextual_value
    referenceAvailable obstruction model satisfies

theorem selected_projector_has_unselected_companions
    (scenario :
      ProjectorValuationScenario Projector Context Model)
    (context : Context) (assignment : Projector → Bool)
    (exactlyOne :
      scenario.ExactlyOneSelectedIn context assignment)
    {selected other : Projector}
    (selectedAvailable : scenario.availableIn selected context)
    (selectedValue : assignment selected = true)
    (otherAvailable : scenario.availableIn other context)
    (distinct : other ≠ selected) :
    assignment other = false := by
  obtain ⟨projector, _, projectorSelected, unique⟩ := exactlyOne
  have selectedIdentified :=
    unique selected selectedAvailable selectedValue
  have otherNotSelected : assignment other ≠ true := by
    intro otherSelected
    have otherIdentified :=
      unique other otherAvailable otherSelected
    exact distinct (otherIdentified.trans selectedIdentified.symm)
  cases value : assignment other
  · rfl
  · exact False.elim (otherNotSelected value)

end ProjectorValuationScenario

namespace Countermodels

inductive TriangleProjector where
  | first
  | second
  | third
deriving DecidableEq

inductive TriangleContext where
  | firstSecond
  | secondThird
  | firstThird
deriving DecidableEq

def triangleScenario :
    ProjectorValuationScenario
      TriangleProjector TriangleContext Unit where
  availableIn
    | .first, .firstSecond => True
    | .second, .firstSecond => True
    | .second, .secondThird => True
    | .third, .secondThird => True
    | .first, .firstThird => True
    | .third, .firstThird => True
    | _, _ => False
  completeCompatible := fun _ => True
  assignedValue := fun _ projector context =>
    match context, projector with
    | .firstSecond, .first => true
    | .secondThird, .second => true
    | .firstThird, .third => true
    | _, _ => false
  referenceContext
    | .first => .firstSecond
    | .second => .secondThird
    | .third => .firstThird

def triangleCalculationModel :
    ProjectorValuationCalculationModel
      TriangleProjector TriangleContext Unit :=
  projectorValuationCalculationModelAt triangleScenario

theorem triangle_reference_contexts_are_available :
    triangleScenario.EveryProjectorHasReferenceContext := by
  intro projector
  cases projector <;> exact ⟨trivial, trivial⟩

theorem triangle_has_available_projector_in_complete_context :
    triangleScenario.HasAvailableProjectorInCompleteContext :=
  ⟨.first, .firstSecond, trivial, trivial⟩

theorem triangle_local_values_satisfy_every_complete_context :
    triangleScenario.SatisfiesEveryCompleteContext () := by
  intro context _
  cases context with
  | firstSecond =>
      refine ⟨.first, trivial, rfl, ?_⟩
      intro other available selected
      cases other with
      | first => rfl
      | second => cases selected
      | third => exact False.elim available
  | secondThird =>
      refine ⟨.second, trivial, rfl, ?_⟩
      intro other available selected
      cases other with
      | first => exact False.elim available
      | second => rfl
      | third => cases selected
  | firstThird =>
      refine ⟨.third, trivial, rfl, ?_⟩
      intro other available selected
      cases other with
      | first => cases selected
      | second => exact False.elim available
      | third => rfl

theorem triangle_has_no_global_coloring :
    triangleScenario.ProjectorColoringObstruction := by
  intro assignment global
  have firstSecond := global .firstSecond trivial
  have secondThird := global .secondThird trivial
  have firstThird := global .firstThird trivial
  have firstNeSecond :
      assignment .first ≠ assignment .second := by
    obtain ⟨projector, available, selected, unique⟩ := firstSecond
    have exactOne :
        triangleScenario.ExactlyOneSelectedIn
          .firstSecond assignment :=
      ⟨projector, available, selected, unique⟩
    cases projector with
    | first =>
        have otherFalse :=
          triangleScenario.selected_projector_has_unselected_companions
            .firstSecond assignment exactOne
            (selected := .first) (other := .second)
            trivial selected trivial (by decide)
        simp [selected, otherFalse]
    | second =>
        have otherFalse :=
          triangleScenario.selected_projector_has_unselected_companions
            .firstSecond assignment exactOne
            (selected := .second) (other := .first)
            trivial selected trivial (by decide)
        simp [selected, otherFalse]
    | third => exact False.elim available
  have secondNeThird :
      assignment .second ≠ assignment .third := by
    obtain ⟨projector, available, selected, unique⟩ := secondThird
    have exactOne :
        triangleScenario.ExactlyOneSelectedIn
          .secondThird assignment :=
      ⟨projector, available, selected, unique⟩
    cases projector with
    | first => exact False.elim available
    | second =>
        have otherFalse :=
          triangleScenario.selected_projector_has_unselected_companions
            .secondThird assignment exactOne
            (selected := .second) (other := .third)
            trivial selected trivial (by decide)
        simp [selected, otherFalse]
    | third =>
        have otherFalse :=
          triangleScenario.selected_projector_has_unselected_companions
            .secondThird assignment exactOne
            (selected := .third) (other := .second)
            trivial selected trivial (by decide)
        simp [selected, otherFalse]
  have firstNeThird :
      assignment .first ≠ assignment .third := by
    obtain ⟨projector, available, selected, unique⟩ := firstThird
    have exactOne :
        triangleScenario.ExactlyOneSelectedIn
          .firstThird assignment :=
      ⟨projector, available, selected, unique⟩
    cases projector with
    | first =>
        have otherFalse :=
          triangleScenario.selected_projector_has_unselected_companions
            .firstThird assignment exactOne
            (selected := .first) (other := .third)
            trivial selected trivial (by decide)
        simp [selected, otherFalse]
    | second => exact False.elim available
    | third =>
        have otherFalse :=
          triangleScenario.selected_projector_has_unselected_companions
            .firstThird assignment exactOne
            (selected := .third) (other := .first)
            trivial selected trivial (by decide)
        simp [selected, otherFalse]
  cases firstValue : assignment .first <;>
    cases secondValue : assignment .second <;>
      cases thirdValue : assignment .third <;>
        simp_all

theorem locally_satisfied_projector_contexts_need_not_glue_globally :
    triangleScenario.SatisfiesEveryCompleteContext () ∧
      triangleScenario.ProjectorColoringObstruction ∧
        ¬triangleScenario.ContextIndependentAt () := by
  refine
    ⟨triangle_local_values_satisfy_every_complete_context,
      triangle_has_no_global_coloring, ?_⟩
  exact
    triangleScenario.established_local_model_must_be_contextual
      () triangle_reference_contexts_are_available
        triangle_local_values_satisfy_every_complete_context
        triangle_has_no_global_coloring

theorem locally_satisfied_triangle_has_explicit_contextual_value :
    triangleScenario.toContextualityScenario.HasContextualValue () :=
  triangleScenario.established_local_model_has_contextual_projector
    () triangle_reference_contexts_are_available
      triangle_local_values_satisfy_every_complete_context
      triangle_has_no_global_coloring

def misreferencedTriangleScenario :
    ProjectorValuationScenario
      TriangleProjector TriangleContext Unit :=
  { triangleScenario with
    referenceContext := fun _ => .firstSecond }

def misreferencedTriangleCalculationModel :
    ProjectorValuationCalculationModel
      TriangleProjector TriangleContext Unit :=
  projectorValuationCalculationModelAt misreferencedTriangleScenario

theorem misreferenced_triangle_has_no_global_coloring :
    misreferencedTriangleScenario.ProjectorColoringObstruction := by
  simpa [misreferencedTriangleScenario] using
    triangle_has_no_global_coloring

theorem misreferenced_triangle_lacks_selected_reference_contexts :
    ¬misreferencedTriangleScenario.EveryProjectorHasReferenceContext := by
  intro referenceAvailable
  have thirdAvailable := (referenceAvailable .third).2
  exact thirdAvailable

theorem coloring_obstruction_alone_does_not_make_selected_route_applicable :
    misreferencedTriangleScenario.ProjectorColoringObstruction ∧
      ¬misreferencedTriangleScenario.EveryProjectorHasReferenceContext ∧
        ¬(misreferencedTriangleScenario
          |>.ProjectorValuationObstructionRouteApplicableAt
            misreferencedTriangleCalculationModel) ∧
        ¬(misreferencedTriangleScenario
          |>.EstablishedProjectorValuationObstructionAt
            misreferencedTriangleCalculationModel) := by
  have noReference :
      ¬misreferencedTriangleScenario.EveryProjectorHasReferenceContext :=
    misreferenced_triangle_lacks_selected_reference_contexts
  refine
    ⟨misreferenced_triangle_has_no_global_coloring,
      noReference, ?_, ?_⟩
  · intro applicable
    exact noReference applicable.2.2.1
  · intro established
    exact noReference
      (misreferencedTriangleScenario
        |>.established_route_exposes_reference_contexts
          misreferencedTriangleCalculationModel established)

/--
An empty projector family can make a no-coloring statement true merely
because a declared complete context has no selectable projector.  The direct
route rejects this shape through its inhabited-complete-context premise.
-/
def emptyCompleteScenario :
    ProjectorValuationScenario Empty Unit Unit where
  availableIn := fun projector _ => nomatch projector
  completeCompatible := fun _ => True
  assignedValue := fun _ projector _ => nomatch projector
  referenceContext := fun projector => nomatch projector

def emptyCompleteCalculationModel :
    ProjectorValuationCalculationModel Empty Unit Unit :=
  projectorValuationCalculationModelAt emptyCompleteScenario

theorem empty_complete_scenario_has_no_global_coloring :
    emptyCompleteScenario.ProjectorColoringObstruction := by
  intro assignment global
  obtain ⟨projector, _available, _selected, _unique⟩ :=
    global () trivial
  exact nomatch projector

theorem empty_complete_scenario_has_vacuous_reference_contexts :
    emptyCompleteScenario.EveryProjectorHasReferenceContext := by
  intro projector
  exact nomatch projector

theorem empty_complete_context_obstruction_is_not_nonvacuous :
    emptyCompleteScenario.ProjectorColoringObstruction ∧
      emptyCompleteScenario.EveryProjectorHasReferenceContext ∧
        ¬emptyCompleteScenario.HasAvailableProjectorInCompleteContext ∧
          ¬(emptyCompleteScenario
            |>.ProjectorValuationObstructionRouteApplicableAt
              emptyCompleteCalculationModel) ∧
            ¬(emptyCompleteCalculationModel
              |>.NonvacuousProjectorValuationObstructionAt) := by
  have noInhabited :
      ¬emptyCompleteScenario.HasAvailableProjectorInCompleteContext := by
    intro inhabited
    obtain ⟨projector, _context, _complete, _available⟩ := inhabited
    exact nomatch projector
  refine
    ⟨empty_complete_scenario_has_no_global_coloring,
      empty_complete_scenario_has_vacuous_reference_contexts,
      noInhabited, ?_, ?_⟩
  · intro applicable
    exact noInhabited applicable.2.1
  · intro direct
    exact noInhabited direct.1

inductive SingleProjector where
  | selected
deriving DecidableEq

inductive SingleContext where
  | complete
deriving DecidableEq

def globallyColorableScenario :
    ProjectorValuationScenario SingleProjector SingleContext Unit where
  availableIn := fun _ _ => True
  completeCompatible := fun _ => True
  assignedValue := fun _ _ _ => true
  referenceContext := fun _ => .complete

def globallyColorableCalculationModel :
    ProjectorValuationCalculationModel
      SingleProjector SingleContext Unit :=
  projectorValuationCalculationModelAt globallyColorableScenario

theorem globally_colorable_reference_context_is_available :
    globallyColorableScenario.EveryProjectorHasReferenceContext :=
  fun _ => ⟨trivial, trivial⟩

theorem globally_colorable_has_available_projector_in_complete_context :
    globallyColorableScenario.HasAvailableProjectorInCompleteContext :=
  ⟨.selected, .complete, trivial, trivial⟩

theorem globally_colorable_calculation_has_selected_projector_setup :
    globallyColorableScenario.SelectedProjectorValuationSetupAt
      globallyColorableCalculationModel :=
  ⟨rfl, globally_colorable_has_available_projector_in_complete_context,
    globally_colorable_reference_context_is_available⟩

theorem context_independent_values_do_not_supply_an_obstruction :
    globallyColorableScenario.HasContextIndependentModel ∧
      ¬globallyColorableScenario.ProjectorColoringObstruction := by
  constructor
  · refine ⟨(), ?_, ?_⟩
    · intro context _
      cases context
      refine ⟨.selected, trivial, rfl, ?_⟩
      intro other _ _
      cases other
      rfl
    · intro projector firstContext secondContext _ _
      cases projector
      cases firstContext
      cases secondContext
      rfl
  · intro obstruction
    apply obstruction (fun _ => true)
    intro context _
    cases context
    refine ⟨.selected, trivial, rfl, ?_⟩
    intro other _ _
    cases other
    rfl

theorem reference_contexts_do_not_supply_an_obstruction_route :
    globallyColorableScenario.EveryProjectorHasReferenceContext ∧
      ¬(globallyColorableScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          globallyColorableCalculationModel) ∧
      ¬(globallyColorableScenario
        |>.EstablishedProjectorValuationObstructionAt
          globallyColorableCalculationModel) := by
  have noObstruction :
      ¬globallyColorableScenario.ProjectorColoringObstruction :=
    context_independent_values_do_not_supply_an_obstruction.2
  refine
    ⟨globally_colorable_reference_context_is_available, ?_, ?_⟩
  · intro applicable
    exact noObstruction applicable.2.2.2
  · intro established
    exact noObstruction established.2.2.2.1

theorem local_context_satisfaction_does_not_force_contextuality :
    globallyColorableScenario.SatisfiesEveryCompleteContext () ∧
      globallyColorableScenario.ContextIndependentAt () := by
  constructor
  · intro context _
    cases context
    refine ⟨.selected, trivial, rfl, ?_⟩
    intro other _ _
    cases other
    rfl
  · intro projector firstContext secondContext _ _
    cases projector
    cases firstContext
    cases secondContext
    rfl

theorem local_context_satisfaction_without_obstruction_has_no_contextual_value :
    globallyColorableScenario.SatisfiesEveryCompleteContext () ∧
      ¬(globallyColorableScenario.toContextualityScenario
        |>.HasContextualValue ()) := by
  constructor
  · exact local_context_satisfaction_does_not_force_contextuality.1
  · intro contextualValue
    exact
      ((contextual_value_iff_not_context_independent
        globallyColorableScenario.toContextualityScenario ()).1
          contextualValue)
        local_context_satisfaction_does_not_force_contextuality.2

def triangleEstablished :
    triangleScenario.EstablishedProjectorValuationObstructionAt
      triangleCalculationModel :=
  triangleScenario.applicable_route_establishes_projector_valuation_obstruction
    triangleCalculationModel
    (triangleScenario
      |>.reference_contexts_and_coloring_obstruction_make_route_applicable
        triangleCalculationModel rfl
          triangle_has_available_projector_in_complete_context
            triangle_reference_contexts_are_available
            triangle_has_no_global_coloring)

/--
The complete output-led obstruction and its ordinary explanation do not
reconstruct a missing paper-local derivation.
-/
theorem
    completed_projector_contextuality_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    triangleScenario.EstablishedProjectorValuationObstructionAt
        triangleCalculationModel ∧
      triangleScenario.DirectStructuralProjectorContextualityExplanationAt
          triangleCalculationModel ∧
        ¬triangleScenario.DirectSourceStructuralProjectorContextualityExplanationAt
          triangleCalculationModel () (fun _ : Unit => False) := by
  have route :
      triangleScenario.ProjectorValuationObstructionRouteApplicableAt
        triangleCalculationModel :=
    triangleScenario.established_route_exposes_complete_route
      triangleCalculationModel triangleEstablished
  have ordinary :
      triangleScenario.DirectStructuralProjectorContextualityExplanationAt
        triangleCalculationModel :=
    triangleScenario
      |>.applicable_route_realizes_structural_projector_contextuality
        triangleCalculationModel route
  have noSourceExplanation :
      ¬triangleScenario.DirectSourceStructuralProjectorContextualityExplanationAt
        triangleCalculationModel () (fun _ : Unit => False) := by
    intro explanation
    exact
      triangleScenario
        |>.source_structural_projector_contextuality_explanation_exposes_derivation
          triangleCalculationModel explanation
  exact ⟨triangleEstablished, ordinary, noSourceExplanation⟩

theorem triangle_calculation_exhibits_nonvacuous_projector_valuation_obstruction :
    triangleCalculationModel.NonvacuousProjectorValuationObstructionAt :=
  triangleScenario
    |>.established_obstruction_exhibits_nonvacuous_projector_valuation_obstruction
      triangleCalculationModel triangleEstablished

/--
The finite triangle is a logical witness for every part of the shared route,
including locally consistent context-indexed values.  It is not asserted to be
a Hilbert-space realization of either primary paper's projector family.
-/
theorem triangle_model_realizes_nonvacuous_projector_obstruction :
    SelectedProjectorValuationSemanticsAt
        triangleScenario triangleCalculationModel ∧
      triangleScenario.ProjectorValuationObstructionRouteApplicableAt
          triangleCalculationModel ∧
        triangleScenario.EstablishedProjectorValuationObstructionAt
            triangleCalculationModel ∧
          triangleScenario.SatisfiesEveryCompleteContext () ∧
            triangleScenario.toContextualityScenario.HasContextualValue () :=
  ⟨rfl,
    triangleScenario.established_route_exposes_complete_route
      triangleCalculationModel triangleEstablished,
    triangleEstablished,
    triangle_local_values_satisfy_every_complete_context,
    locally_satisfied_triangle_has_explicit_contextual_value⟩

def unavailableTriangleScenario :
    ProjectorValuationScenario
      TriangleProjector TriangleContext Unit :=
  { triangleScenario with availableIn := fun _ _ => False }

def unavailableTriangleCalculationModel :
    ProjectorValuationCalculationModel
      TriangleProjector TriangleContext Unit :=
  projectorValuationCalculationModelAt unavailableTriangleScenario

theorem availability_family_controls_reference_coverage_and_route :
    (¬unavailableTriangleScenario.EveryProjectorHasReferenceContext) ∧
      ¬(unavailableTriangleScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          unavailableTriangleCalculationModel) := by
  have noReference :
      ¬unavailableTriangleScenario.EveryProjectorHasReferenceContext := by
    intro referenceAvailable
    exact (referenceAvailable .first).2
  refine ⟨noReference, ?_⟩
  intro applicable
  exact noReference applicable.2.2.1

def noCompleteContextsTriangleScenario :
    ProjectorValuationScenario
      TriangleProjector TriangleContext Unit :=
  { triangleScenario with completeCompatible := fun _ => False }

def noCompleteContextsTriangleCalculationModel :
    ProjectorValuationCalculationModel
      TriangleProjector TriangleContext Unit :=
  projectorValuationCalculationModelAt noCompleteContextsTriangleScenario

theorem completeness_family_controls_coloring_obstruction_and_route :
    (¬noCompleteContextsTriangleScenario.ProjectorColoringObstruction) ∧
      ¬(noCompleteContextsTriangleScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          noCompleteContextsTriangleCalculationModel) := by
  have noObstruction :
      ¬noCompleteContextsTriangleScenario.ProjectorColoringObstruction := by
    intro obstruction
    apply obstruction (fun _ => false)
    intro context complete
    exact False.elim complete
  refine ⟨noObstruction, ?_⟩
  intro applicable
  exact noObstruction applicable.2.2.2

theorem missing_projector_setup_routes_are_not_directly_nonvacuous :
    triangleCalculationModel.NonvacuousProjectorValuationObstructionAt ∧
      ¬(unavailableTriangleCalculationModel
        |>.NonvacuousProjectorValuationObstructionAt) ∧
      ¬(noCompleteContextsTriangleCalculationModel
        |>.NonvacuousProjectorValuationObstructionAt) ∧
      ¬(misreferencedTriangleCalculationModel
        |>.NonvacuousProjectorValuationObstructionAt) := by
  refine
    ⟨triangle_calculation_exhibits_nonvacuous_projector_valuation_obstruction,
      ?_, ?_, ?_⟩
  · intro direct
    exact
      availability_family_controls_reference_coverage_and_route.1
        direct.2.1
  · intro direct
    exact
      completeness_family_controls_coloring_obstruction_and_route.1
        direct.2.2.1
  · intro direct
    exact
      misreferenced_triangle_lacks_selected_reference_contexts
        direct.2.1

def allTrueAssignedTriangleScenario :
    ProjectorValuationScenario
      TriangleProjector TriangleContext Unit :=
  { triangleScenario with assignedValue := fun _ _ _ => true }

def allTrueAssignedTriangleCalculationModel :
    ProjectorValuationCalculationModel
      TriangleProjector TriangleContext Unit :=
  projectorValuationCalculationModelAt allTrueAssignedTriangleScenario

theorem assigned_value_family_controls_local_consistency_not_coloring_route :
    (allTrueAssignedTriangleScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          allTrueAssignedTriangleCalculationModel) ∧
      (allTrueAssignedTriangleScenario
          |>.EstablishedProjectorValuationObstructionAt
            allTrueAssignedTriangleCalculationModel) ∧
        ¬allTrueAssignedTriangleScenario.SatisfiesEveryCompleteContext () := by
  have referenceAvailable :
      allTrueAssignedTriangleScenario.EveryProjectorHasReferenceContext := by
    simpa [allTrueAssignedTriangleScenario] using
      triangle_reference_contexts_are_available
  have obstruction :
      allTrueAssignedTriangleScenario.ProjectorColoringObstruction := by
    simpa [allTrueAssignedTriangleScenario] using
      triangle_has_no_global_coloring
  have inhabitedComplete :
      allTrueAssignedTriangleScenario
        |>.HasAvailableProjectorInCompleteContext := by
    simpa [allTrueAssignedTriangleScenario] using
      triangle_has_available_projector_in_complete_context
  have applicable :
      allTrueAssignedTriangleScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          allTrueAssignedTriangleCalculationModel :=
    allTrueAssignedTriangleScenario
      |>.reference_contexts_and_coloring_obstruction_make_route_applicable
        allTrueAssignedTriangleCalculationModel rfl
          inhabitedComplete referenceAvailable obstruction
  have established :
      allTrueAssignedTriangleScenario
        |>.EstablishedProjectorValuationObstructionAt
          allTrueAssignedTriangleCalculationModel :=
    allTrueAssignedTriangleScenario
      |>.applicable_route_establishes_projector_valuation_obstruction
        allTrueAssignedTriangleCalculationModel applicable
  refine ⟨applicable, established, ?_⟩
  intro locallyConsistent
  obtain ⟨projector, available, _selected, unique⟩ :=
    locallyConsistent .firstSecond trivial
  cases projector with
  | first =>
      have equal : TriangleProjector.second = .first :=
        unique .second trivial rfl
      cases equal
  | second =>
      have equal : TriangleProjector.first = .second :=
        unique .first trivial rfl
      cases equal
  | third =>
      exact False.elim available

theorem assigned_value_change_preserves_direct_obstruction_but_breaks_local_consistency :
    (allTrueAssignedTriangleCalculationModel
        |>.NonvacuousProjectorValuationObstructionAt) ∧
      ¬allTrueAssignedTriangleScenario.SatisfiesEveryCompleteContext () := by
  constructor
  · exact
      allTrueAssignedTriangleScenario
        |>.established_obstruction_exhibits_nonvacuous_projector_valuation_obstruction
          allTrueAssignedTriangleCalculationModel
            assigned_value_family_controls_local_consistency_not_coloring_route.2.1
  · exact
      assigned_value_family_controls_local_consistency_not_coloring_route.2.2

theorem all_four_projector_scenario_families_have_direct_logical_activity :
    ((¬unavailableTriangleScenario.EveryProjectorHasReferenceContext) ∧
      ¬(unavailableTriangleScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          unavailableTriangleCalculationModel)) ∧
    ((¬noCompleteContextsTriangleScenario.ProjectorColoringObstruction) ∧
      ¬(noCompleteContextsTriangleScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          noCompleteContextsTriangleCalculationModel)) ∧
    ((allTrueAssignedTriangleScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          allTrueAssignedTriangleCalculationModel) ∧
      ¬allTrueAssignedTriangleScenario.SatisfiesEveryCompleteContext ()) ∧
    (misreferencedTriangleScenario.ProjectorColoringObstruction ∧
      ¬misreferencedTriangleScenario.EveryProjectorHasReferenceContext ∧
        ¬(misreferencedTriangleScenario
          |>.ProjectorValuationObstructionRouteApplicableAt
            misreferencedTriangleCalculationModel)) := by
  exact
    ⟨availability_family_controls_reference_coverage_and_route,
      completeness_family_controls_coloring_obstruction_and_route,
      ⟨assigned_value_family_controls_local_consistency_not_coloring_route.1,
        assigned_value_family_controls_local_consistency_not_coloring_route.2.2⟩,
      ⟨coloring_obstruction_alone_does_not_make_selected_route_applicable.1,
        coloring_obstruction_alone_does_not_make_selected_route_applicable.2.1,
        coloring_obstruction_alone_does_not_make_selected_route_applicable.2.2.1⟩⟩

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsContextualObstruction :
    ProjectorValuationInterpretation
      TestTheory TestWorld
      TriangleProjector TriangleContext Unit where
  theoryUsesProjectorScenario := fun _ _ => True
  projectorScenarioRepresentsWorld := fun _ _ => True
  theoryEveryProjectorHasReferenceContext := fun _ _ => True
  theoryNoGlobalExactlyOneColoring := fun _ _ => True
  theoryNoContextIndependentModel := fun _ _ => True
  theoryGenericContextualObstruction := fun _ _ => False
  theoryEveryLocallyConsistentModelHasContextualValue := fun _ _ => True
  theoryNonvacuousObstruction := fun _ _ => True
  physicalEveryProjectorHasReferenceContext := fun _ _ => True
  physicalNoGlobalExactlyOneColoring := fun _ _ => True
  physicalNoContextIndependentModel := fun _ _ => True
  physicalGenericContextualObstruction := fun _ _ => True
  physicalEveryLocallyConsistentModelHasContextualValue := fun _ _ => True
  physicalNonvacuousObstruction := fun _ _ => True

theorem completed_projector_obstruction_does_not_supply_theory_model_grounding :
    triangleScenario.EstablishedProjectorValuationObstructionAt
        triangleCalculationModel ∧
      ¬triangleScenario.TheoryModelGroundingAt
        theoryRejectsContextualObstruction .selected .selected
          triangleCalculationModel := by
  refine ⟨triangleEstablished, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      ProjectorValuationClaim.genericContextualObstruction
      (triangleScenario
        |>.established_obstruction_realizes_every_shared_claim
          triangleCalculationModel triangleEstablished
            .genericContextualObstruction)
  exact transferred.2

def allProjectorClaimsDeclaredTrue :
    ProjectorValuationInterpretation
      TestTheory TestWorld
      SingleProjector SingleContext Unit where
  theoryUsesProjectorScenario := fun _ _ => True
  projectorScenarioRepresentsWorld := fun _ _ => True
  theoryEveryProjectorHasReferenceContext := fun _ _ => True
  theoryNoGlobalExactlyOneColoring := fun _ _ => True
  theoryNoContextIndependentModel := fun _ _ => True
  theoryGenericContextualObstruction := fun _ _ => True
  theoryEveryLocallyConsistentModelHasContextualValue := fun _ _ => True
  theoryNonvacuousObstruction := fun _ _ => True
  physicalEveryProjectorHasReferenceContext := fun _ _ => True
  physicalNoGlobalExactlyOneColoring := fun _ _ => True
  physicalNoContextIndependentModel := fun _ _ => True
  physicalGenericContextualObstruction := fun _ _ => True
  physicalEveryLocallyConsistentModelHasContextualValue := fun _ _ => True
  physicalNonvacuousObstruction := fun _ _ => True

def declaredGroundingWithoutProjectorObstructionRoute :
    globallyColorableScenario.TheoryModelGroundingAt
      allProjectorClaimsDeclaredTrue .selected .selected
        globallyColorableCalculationModel := by
  apply
    globallyColorableScenario.theory_model_inputs_establish_grounding
      globallyColorableCalculationModel
        allProjectorClaimsDeclaredTrue .selected .selected
  · exact globally_colorable_calculation_has_selected_projector_setup
  · trivial
  · trivial
  · intro claim _modelConclusion
    cases claim <;> trivial
  · intro claim _modelConclusion
    cases claim <;> trivial

theorem exact_selection_without_projector_setup_cannot_ground :
    SelectedProjectorValuationSemanticsAt
        unavailableTriangleScenario unavailableTriangleCalculationModel ∧
      ¬unavailableTriangleScenario.TheoryModelGroundingAt
        theoryRejectsContextualObstruction .selected .selected
          unavailableTriangleCalculationModel := by
  constructor
  · rfl
  · intro grounding
    exact
      availability_family_controls_reference_coverage_and_route.1
        (unavailableTriangleScenario
          |>.theory_model_grounding_exposes_selected_projector_setup
            unavailableTriangleCalculationModel grounding).2.2

theorem theory_model_grounding_does_not_supply_projector_obstruction_route :
    globallyColorableScenario.TheoryModelGroundingAt
        allProjectorClaimsDeclaredTrue .selected .selected
          globallyColorableCalculationModel ∧
      ¬(globallyColorableScenario
        |>.ProjectorValuationObstructionRouteApplicableAt
          globallyColorableCalculationModel) := by
  refine ⟨declaredGroundingWithoutProjectorObstructionRoute, ?_⟩
  intro route
  exact
    context_independent_values_do_not_supply_an_obstruction.2
      route.2.2.2

theorem theory_and_world_contextuality_do_not_reconstruct_coloring_route :
    let semantic :=
      globallyColorableScenario.toTheoryModelContext
        allProjectorClaimsDeclaredTrue
    let theory :=
      projectorValuationTheoryAt
        TestTheory.selected globallyColorableScenario
    let world :=
      projectorValuationWorldAt
        TestWorld.selected globallyColorableScenario
    semantic.theoryEntails
        theory .genericContextualObstruction () ∧
      semantic.trueIn
          world .genericContextualObstruction () ∧
        ¬globallyColorableScenario.EstablishedProjectorValuationObstructionAt
          globallyColorableCalculationModel := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro established
  exact
    context_independent_values_do_not_supply_an_obstruction.2
      established.2.2.2.1

inductive PhysicalProjectorSource where
  | bellHiddenVariables1966
  | kochenSpeckerHiddenVariables1967
deriving DecidableEq, Repr

inductive PhysicalProjectorSystem where
  | bellDimensionGreaterThanTwoProjectorApparatus
  | bellTwoDimensionalSpinHalfControl
  | kochenSpeckerOrthoheliumSpinOne
  | nickelSaltFixedCrystalFieldControl
deriving DecidableEq, Repr

inductive PhysicalProjectorProposition where
  | bellRankOneProjectionIsTrue
  | spinOneRankOneComponentIsZero
  | spinOneRankTwoSquaredComponentIsNonzero
deriving DecidableEq, Repr

inductive PhysicalProjectorMeasurementContext where
  | bellFirstCompleteOrderedApparatus
  | bellSecondCompleteOrderedApparatus
  | orthoheliumRotatableRhombicOrthogonalFrame
  | nickelSaltNonrotatableCrystalField
deriving DecidableEq, Repr

inductive PhysicalProjectorDerivation where
  | bellDimensionGreaterThanTwoGleasonProjectorCorollary
  | bellOrderedUniformHiddenParameterConstruction
  | kochenSpeckerFinite117DirectionNoHomomorphism
  | kochenSpeckerSeparate17DirectionNonembedding
  | kochenSpeckerSpinOneRhombicMeasurementBridge
deriving DecidableEq, Repr

inductive PhysicalTwoDimensionalHiddenVariableConstruction where
  | bellUniformSpinHalfInterval
  | kochenSpeckerSphereHemisphereProbabilityMeasure
deriving DecidableEq, Repr

inductive PhysicalProjectorSourceBridge where
  | bellSpinHalfDimensionTwoHasDeterministicDispersionFreeModel
  | bellUniformAveragingRecoversSelectedQuantumExpectation
  | bellGleasonCorollaryRequiresAtLeastThreeDimensions
  | bellCompatibleAdditivityDoesNotImposeIncompatibleAdditivity
  | bellProjectorOutcomeDependsOnCompleteApparatusDisposition
  | bellFixedProjectorProbabilitySurvivesChangedApparatusInterval
  | bellContextualValuesRemainDeterministic
  | bellNoProofOfUniversalHiddenVariableNonlocality
  | kochenSpecker117DirectionsExcludeAllGlobalBinaryColorings
  | kochenSpecker17DirectionsOnlyExcludeBooleanEmbedding
  | kochenSpeckerOrthogonalSpinSquaresSumToTwo
  | kochenSpeckerExactlyOneZeroSpinProjectorHasRankOne
  | kochenSpeckerComplementaryNonzeroSpinProjectorHasRankTwo
  | kochenSpeckerOperatorCommutationNeedsPhysicalMeasurementBridge
  | kochenSpeckerDistinctRhombicEnergiesIdentifyOneZeroComponent
  | kochenSpeckerDirectOrthoheliumExperimentWasOnlyProposed
  | kochenSpeckerNickelSaltEvidenceHasFixedNonrotatableField
  | kochenSpeckerPositiveTwoDimensionalSphereModelRemainsInScope
  | kochenSpeckerFiniteNoGoDoesNotConstructContextualModel
deriving DecidableEq, Repr

inductive PhysicalProjectorInterpretiveClaim where
  | sourceQualifiedNoncontextualValuationObstructionEstablished
  | gleasonObstructionAlreadyExcludesTwoDimensionalSpinHalfModels
  | contextualOutcomeDependenceImpliesIndeterminism
  | incompatibleAdditivityFollowsFromCompatibleAdditivity
  | bellProvedEveryHiddenVariableCompletionMustBeNonlocal
  | seventeenDirectionNonembeddingAlreadyExcludesEveryBinaryHomomorphism
  | zeroSpinAndNonzeroSquaredSpinProjectorsHaveTheSamePolarity
  | commutingOperatorsAloneGuaranteePhysicalJointMeasurement
  | nickelSaltEvidenceMeansTheOrthoheliumExperimentWasPerformed
  | finiteNoColoringConstructsADeterministicContextualCompletion
deriving DecidableEq, Repr

structure PhysicalProjectorValuationReadout where
  source : PhysicalProjectorSource
  system : PhysicalProjectorSystem
  selectedProposition : PhysicalProjectorProposition
  obstructionDimension : Nat
  positiveHiddenModelDimension : Nat
  completeContextProjectorCount : Nat
  finiteNoColoringDirectionCount : Nat
  smallerNonembeddingDirectionCount : Nat
  continuumGleasonCorollaryUsed : Bool
  continuumAlternativeMentioned : Bool
  finiteNoColoringCalculated : Bool
  smallerGraphNonembeddingCalculated : Bool
  smallerGraphNoGlobalColoringCalculated : Bool
  referenceContextsCompleteAndAvailable : Bool
  globalContextIndependentValuationExcluded : Bool
  explicitContextualModelConstructed : Bool
  contextualOutcomesDeterministic : Bool
  compatibleAdditivityPreserved : Bool
  unrestrictedAdditivityPreserved : Bool
  fixedApparatusPermutationInvariant : Bool
  twoDimensionalConstruction :
    PhysicalTwoDimensionalHiddenVariableConstruction
  positiveTwoDimensionalModelExists : Bool
  spinHalfAlphaValue : Real
  spinHalfBetaXValue : Real
  spinHalfBetaYValue : Real
  spinHalfBetaZValue : Real
  spinHalfBetaNormValue : Real
  spinHalfLowerEigenvalue : Real
  spinHalfUpperEigenvalue : Real
  spinHalfQuantumExpectationValue : Real
  spinHalfUniformAverageValue : Real
  spinHalfHiddenParameterValue : Real
  projectorProbabilityValue : Real
  projectorHiddenParameterValue : Real
  firstApparatusIntervalLower : Real
  firstApparatusIntervalUpper : Real
  secondApparatusIntervalLower : Real
  secondApparatusIntervalUpper : Real
  firstApparatusSelectedValue : Bool
  secondApparatusSelectedValue : Bool
  firstAxisX : Real
  firstAxisY : Real
  firstAxisZ : Real
  secondAxisX : Real
  secondAxisY : Real
  secondAxisZ : Real
  thirdAxisX : Real
  thirdAxisY : Real
  thirdAxisZ : Real
  firstSpinSquaredValue : Nat
  secondSpinSquaredValue : Nat
  thirdSpinSquaredValue : Nat
  firstZeroSpinProjectorValue : Bool
  secondZeroSpinProjectorValue : Bool
  thirdZeroSpinProjectorValue : Bool
  firstNonzeroSpinProjectorValue : Bool
  secondNonzeroSpinProjectorValue : Bool
  thirdNonzeroSpinProjectorValue : Bool
  zeroSpinProjectorRank : Nat
  nonzeroSquaredSpinProjectorRank : Nat
  squaredOrthogonalComponentsCommute : Bool
  physicalJointMeasurementBridgeAvailable : Bool
  firstRhombicCoefficient : Real
  secondRhombicCoefficient : Real
  thirdRhombicCoefficient : Real
  firstRhombicEnergy : Real
  secondRhombicEnergy : Real
  thirdRhombicEnergy : Real
  selectedRhombicEnergy : Real
  directOrthoheliumExperimentProposed : Bool
  directOrthoheliumExperimentPerformed : Bool
  relatedNickelSaltEvidenceAvailable : Bool
  orthoheliumElectricFieldRotatable : Bool
  nickelCrystalFieldRotatable : Bool
  universalHiddenVariableNonlocalityProved : Bool

noncomputable def physicalBellProjectorValuationReadout :
    PhysicalProjectorValuationReadout where
  source := .bellHiddenVariables1966
  system := .bellDimensionGreaterThanTwoProjectorApparatus
  selectedProposition := .bellRankOneProjectionIsTrue
  obstructionDimension := 3
  positiveHiddenModelDimension := 2
  completeContextProjectorCount := 3
  finiteNoColoringDirectionCount := 0
  smallerNonembeddingDirectionCount := 0
  continuumGleasonCorollaryUsed := true
  continuumAlternativeMentioned := false
  finiteNoColoringCalculated := false
  smallerGraphNonembeddingCalculated := false
  smallerGraphNoGlobalColoringCalculated := false
  referenceContextsCompleteAndAvailable := true
  globalContextIndependentValuationExcluded := true
  explicitContextualModelConstructed := true
  contextualOutcomesDeterministic := true
  compatibleAdditivityPreserved := true
  unrestrictedAdditivityPreserved := false
  fixedApparatusPermutationInvariant := true
  twoDimensionalConstruction := .bellUniformSpinHalfInterval
  positiveTwoDimensionalModelExists := true
  spinHalfAlphaValue := 2
  spinHalfBetaXValue := 1
  spinHalfBetaYValue := 0
  spinHalfBetaZValue := 0
  spinHalfBetaNormValue := 1
  spinHalfLowerEigenvalue := 1
  spinHalfUpperEigenvalue := 3
  spinHalfQuantumExpectationValue := 2
  spinHalfUniformAverageValue := 2
  spinHalfHiddenParameterValue := 1 / 4
  projectorProbabilityValue := 1 / 2
  projectorHiddenParameterValue := 5 / 8
  firstApparatusIntervalLower := 1 / 4
  firstApparatusIntervalUpper := 3 / 4
  secondApparatusIntervalLower := 0
  secondApparatusIntervalUpper := 1 / 2
  firstApparatusSelectedValue := true
  secondApparatusSelectedValue := false
  firstAxisX := 0
  firstAxisY := 0
  firstAxisZ := 0
  secondAxisX := 0
  secondAxisY := 0
  secondAxisZ := 0
  thirdAxisX := 0
  thirdAxisY := 0
  thirdAxisZ := 0
  firstSpinSquaredValue := 0
  secondSpinSquaredValue := 0
  thirdSpinSquaredValue := 0
  firstZeroSpinProjectorValue := false
  secondZeroSpinProjectorValue := false
  thirdZeroSpinProjectorValue := false
  firstNonzeroSpinProjectorValue := false
  secondNonzeroSpinProjectorValue := false
  thirdNonzeroSpinProjectorValue := false
  zeroSpinProjectorRank := 0
  nonzeroSquaredSpinProjectorRank := 0
  squaredOrthogonalComponentsCommute := false
  physicalJointMeasurementBridgeAvailable := false
  firstRhombicCoefficient := 0
  secondRhombicCoefficient := 0
  thirdRhombicCoefficient := 0
  firstRhombicEnergy := 0
  secondRhombicEnergy := 0
  thirdRhombicEnergy := 0
  selectedRhombicEnergy := 0
  directOrthoheliumExperimentProposed := false
  directOrthoheliumExperimentPerformed := false
  relatedNickelSaltEvidenceAvailable := false
  orthoheliumElectricFieldRotatable := false
  nickelCrystalFieldRotatable := false
  universalHiddenVariableNonlocalityProved := false

noncomputable def physicalKochenSpeckerSpinOneValuationReadout :
    PhysicalProjectorValuationReadout where
  source := .kochenSpeckerHiddenVariables1967
  system := .kochenSpeckerOrthoheliumSpinOne
  selectedProposition := .spinOneRankOneComponentIsZero
  obstructionDimension := 3
  positiveHiddenModelDimension := 2
  completeContextProjectorCount := 3
  finiteNoColoringDirectionCount := 117
  smallerNonembeddingDirectionCount := 17
  continuumGleasonCorollaryUsed := false
  continuumAlternativeMentioned := true
  finiteNoColoringCalculated := true
  smallerGraphNonembeddingCalculated := true
  smallerGraphNoGlobalColoringCalculated := false
  referenceContextsCompleteAndAvailable := true
  globalContextIndependentValuationExcluded := true
  explicitContextualModelConstructed := false
  contextualOutcomesDeterministic := false
  compatibleAdditivityPreserved := true
  unrestrictedAdditivityPreserved := false
  fixedApparatusPermutationInvariant := false
  twoDimensionalConstruction :=
    .kochenSpeckerSphereHemisphereProbabilityMeasure
  positiveTwoDimensionalModelExists := true
  spinHalfAlphaValue := 0
  spinHalfBetaXValue := 0
  spinHalfBetaYValue := 0
  spinHalfBetaZValue := 0
  spinHalfBetaNormValue := 0
  spinHalfLowerEigenvalue := 0
  spinHalfUpperEigenvalue := 0
  spinHalfQuantumExpectationValue := 0
  spinHalfUniformAverageValue := 0
  spinHalfHiddenParameterValue := 0
  projectorProbabilityValue := 0
  projectorHiddenParameterValue := 0
  firstApparatusIntervalLower := 0
  firstApparatusIntervalUpper := 0
  secondApparatusIntervalLower := 0
  secondApparatusIntervalUpper := 0
  firstApparatusSelectedValue := false
  secondApparatusSelectedValue := false
  firstAxisX := 1
  firstAxisY := 0
  firstAxisZ := 0
  secondAxisX := 0
  secondAxisY := 1
  secondAxisZ := 0
  thirdAxisX := 0
  thirdAxisY := 0
  thirdAxisZ := 1
  firstSpinSquaredValue := 1
  secondSpinSquaredValue := 1
  thirdSpinSquaredValue := 0
  firstZeroSpinProjectorValue := false
  secondZeroSpinProjectorValue := false
  thirdZeroSpinProjectorValue := true
  firstNonzeroSpinProjectorValue := true
  secondNonzeroSpinProjectorValue := true
  thirdNonzeroSpinProjectorValue := false
  zeroSpinProjectorRank := 1
  nonzeroSquaredSpinProjectorRank := 2
  squaredOrthogonalComponentsCommute := true
  physicalJointMeasurementBridgeAvailable := true
  firstRhombicCoefficient := 1
  secondRhombicCoefficient := 2
  thirdRhombicCoefficient := 4
  firstRhombicEnergy := 3
  secondRhombicEnergy := 6
  thirdRhombicEnergy := 5
  selectedRhombicEnergy := 3
  directOrthoheliumExperimentProposed := true
  directOrthoheliumExperimentPerformed := false
  relatedNickelSaltEvidenceAvailable := true
  orthoheliumElectricFieldRotatable := true
  nickelCrystalFieldRotatable := false
  universalHiddenVariableNonlocalityProved := false

noncomputable def physicalProjectorReadoutAt :
    PhysicalProjectorSource → PhysicalProjectorValuationReadout
  | .bellHiddenVariables1966 => physicalBellProjectorValuationReadout
  | .kochenSpeckerHiddenVariables1967 =>
      physicalKochenSpeckerSpinOneValuationReadout

def PhysicalDimensionThreeNoncontextualObstructionAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  3 ≤ readout.obstructionDimension ∧
    readout.completeContextProjectorCount = 3 ∧
      readout.referenceContextsCompleteAndAvailable = true ∧
        readout.globalContextIndependentValuationExcluded = true

def PhysicalPositiveTwoDimensionalHiddenModelAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  readout.positiveHiddenModelDimension = 2 ∧
    readout.positiveTwoDimensionalModelExists = true

def PhysicalBellSpinHalfModelAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  readout.source = .bellHiddenVariables1966 ∧
    readout.twoDimensionalConstruction = .bellUniformSpinHalfInterval ∧
      PhysicalPositiveTwoDimensionalHiddenModelAt readout ∧
        0 < readout.spinHalfBetaNormValue ∧
          readout.spinHalfBetaNormValue ^ 2 =
            readout.spinHalfBetaXValue ^ 2 +
              readout.spinHalfBetaYValue ^ 2 +
                readout.spinHalfBetaZValue ^ 2 ∧
            readout.spinHalfLowerEigenvalue =
              readout.spinHalfAlphaValue - readout.spinHalfBetaNormValue ∧
              readout.spinHalfUpperEigenvalue =
                readout.spinHalfAlphaValue + readout.spinHalfBetaNormValue ∧
                readout.spinHalfLowerEigenvalue <
                  readout.spinHalfQuantumExpectationValue ∧
                  readout.spinHalfQuantumExpectationValue <
                    readout.spinHalfUpperEigenvalue ∧
                    readout.spinHalfUniformAverageValue =
                      readout.spinHalfAlphaValue + readout.spinHalfBetaZValue ∧
                      readout.spinHalfQuantumExpectationValue =
                        readout.spinHalfUniformAverageValue ∧
                        -(1 / 2 : Real) ≤ readout.spinHalfHiddenParameterValue ∧
                          readout.spinHalfHiddenParameterValue ≤ 1 / 2

def PhysicalBellContextualApparatusConstructionAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  readout.source = .bellHiddenVariables1966 ∧
    readout.system = .bellDimensionGreaterThanTwoProjectorApparatus ∧
      readout.selectedProposition = .bellRankOneProjectionIsTrue ∧
        PhysicalDimensionThreeNoncontextualObstructionAt readout ∧
          readout.continuumGleasonCorollaryUsed = true ∧
            readout.finiteNoColoringCalculated = false ∧
              0 < readout.projectorProbabilityValue ∧
                readout.projectorProbabilityValue < 1 ∧
                  readout.firstApparatusIntervalUpper -
                      readout.firstApparatusIntervalLower =
                    readout.projectorProbabilityValue ∧
                    readout.secondApparatusIntervalUpper -
                        readout.secondApparatusIntervalLower =
                      readout.projectorProbabilityValue ∧
                      (readout.firstApparatusSelectedValue = true ↔
                        readout.firstApparatusIntervalLower ≤
                            readout.projectorHiddenParameterValue ∧
                          readout.projectorHiddenParameterValue <
                            readout.firstApparatusIntervalUpper) ∧
                        (readout.secondApparatusSelectedValue = true ↔
                          readout.secondApparatusIntervalLower ≤
                              readout.projectorHiddenParameterValue ∧
                            readout.projectorHiddenParameterValue <
                              readout.secondApparatusIntervalUpper) ∧
                          readout.firstApparatusSelectedValue ≠
                            readout.secondApparatusSelectedValue ∧
                            readout.explicitContextualModelConstructed = true ∧
                              readout.contextualOutcomesDeterministic = true ∧
                                readout.compatibleAdditivityPreserved = true ∧
                                  readout.unrestrictedAdditivityPreserved = false ∧
                                    readout.fixedApparatusPermutationInvariant = true ∧
                                      readout.universalHiddenVariableNonlocalityProved =
                                        false

def projectorBoolIndicator (value : Bool) : Nat :=
  if value then 1 else 0

def PhysicalKochenSpeckerFiniteGraphObstructionAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  readout.source = .kochenSpeckerHiddenVariables1967 ∧
    PhysicalDimensionThreeNoncontextualObstructionAt readout ∧
      readout.finiteNoColoringDirectionCount = 117 ∧
        readout.finiteNoColoringCalculated = true ∧
          readout.smallerNonembeddingDirectionCount = 17 ∧
            readout.smallerGraphNonembeddingCalculated = true ∧
              readout.smallerGraphNoGlobalColoringCalculated = false ∧
                readout.continuumGleasonCorollaryUsed = false ∧
                  readout.continuumAlternativeMentioned = true ∧
                    readout.explicitContextualModelConstructed = false

def PhysicalSpinOneOrthogonalFrameAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  readout.obstructionDimension = 3 ∧
    readout.completeContextProjectorCount = 3 ∧
      readout.firstAxisX ^ 2 + readout.firstAxisY ^ 2 +
          readout.firstAxisZ ^ 2 = 1 ∧
        readout.secondAxisX ^ 2 + readout.secondAxisY ^ 2 +
            readout.secondAxisZ ^ 2 = 1 ∧
          readout.thirdAxisX ^ 2 + readout.thirdAxisY ^ 2 +
              readout.thirdAxisZ ^ 2 = 1 ∧
            readout.firstAxisX * readout.secondAxisX +
                readout.firstAxisY * readout.secondAxisY +
                  readout.firstAxisZ * readout.secondAxisZ = 0 ∧
              readout.firstAxisX * readout.thirdAxisX +
                  readout.firstAxisY * readout.thirdAxisY +
                    readout.firstAxisZ * readout.thirdAxisZ = 0 ∧
                readout.secondAxisX * readout.thirdAxisX +
                    readout.secondAxisY * readout.thirdAxisY +
                      readout.secondAxisZ * readout.thirdAxisZ = 0 ∧
                  readout.firstSpinSquaredValue +
                      readout.secondSpinSquaredValue +
                        readout.thirdSpinSquaredValue = 2 ∧
                    (readout.firstZeroSpinProjectorValue = true ↔
                      readout.firstSpinSquaredValue = 0) ∧
                      (readout.secondZeroSpinProjectorValue = true ↔
                        readout.secondSpinSquaredValue = 0) ∧
                        (readout.thirdZeroSpinProjectorValue = true ↔
                          readout.thirdSpinSquaredValue = 0) ∧
                          (readout.firstNonzeroSpinProjectorValue = true ↔
                            readout.firstSpinSquaredValue = 1) ∧
                            (readout.secondNonzeroSpinProjectorValue = true ↔
                              readout.secondSpinSquaredValue = 1) ∧
                              (readout.thirdNonzeroSpinProjectorValue = true ↔
                                readout.thirdSpinSquaredValue = 1) ∧
                                projectorBoolIndicator
                                    readout.firstZeroSpinProjectorValue +
                                  projectorBoolIndicator
                                      readout.secondZeroSpinProjectorValue +
                                    projectorBoolIndicator
                                        readout.thirdZeroSpinProjectorValue = 1 ∧
                                  projectorBoolIndicator
                                      readout.firstNonzeroSpinProjectorValue +
                                    projectorBoolIndicator
                                        readout.secondNonzeroSpinProjectorValue +
                                      projectorBoolIndicator
                                          readout.thirdNonzeroSpinProjectorValue = 2 ∧
                                    readout.zeroSpinProjectorRank = 1 ∧
                                      readout.nonzeroSquaredSpinProjectorRank = 2 ∧
                                        readout.squaredOrthogonalComponentsCommute =
                                          true

def PhysicalKochenSpeckerRhombicMeasurementAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  readout.system = .kochenSpeckerOrthoheliumSpinOne ∧
    readout.selectedProposition = .spinOneRankOneComponentIsZero ∧
      PhysicalSpinOneOrthogonalFrameAt readout ∧
        readout.physicalJointMeasurementBridgeAvailable = true ∧
          readout.firstRhombicCoefficient ≠
              readout.secondRhombicCoefficient ∧
            readout.secondRhombicCoefficient ≠
                readout.thirdRhombicCoefficient ∧
              readout.firstRhombicCoefficient ≠
                  readout.thirdRhombicCoefficient ∧
                readout.firstRhombicEnergy =
                    readout.firstRhombicCoefficient +
                      readout.secondRhombicCoefficient ∧
                  readout.secondRhombicEnergy =
                      readout.secondRhombicCoefficient +
                        readout.thirdRhombicCoefficient ∧
                    readout.thirdRhombicEnergy =
                        readout.thirdRhombicCoefficient +
                          readout.firstRhombicCoefficient ∧
                      readout.firstRhombicEnergy ≠
                          readout.secondRhombicEnergy ∧
                        readout.secondRhombicEnergy ≠
                            readout.thirdRhombicEnergy ∧
                          readout.firstRhombicEnergy ≠
                              readout.thirdRhombicEnergy ∧
                            readout.selectedRhombicEnergy =
                                readout.firstRhombicCoefficient *
                                    (readout.firstSpinSquaredValue : Real) +
                                  readout.secondRhombicCoefficient *
                                      (readout.secondSpinSquaredValue : Real) +
                                    readout.thirdRhombicCoefficient *
                                      (readout.thirdSpinSquaredValue : Real)

def PhysicalKochenSpeckerExperimentalQualificationAt
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  PhysicalKochenSpeckerRhombicMeasurementAt readout ∧
    readout.directOrthoheliumExperimentProposed = true ∧
      readout.directOrthoheliumExperimentPerformed = false ∧
        readout.relatedNickelSaltEvidenceAvailable = true ∧
          readout.orthoheliumElectricFieldRotatable = true ∧
            readout.nickelCrystalFieldRotatable = false

def PhysicalSourceProjectorValuationReadoutAt
    (source : PhysicalProjectorSource)
    (readout : PhysicalProjectorValuationReadout) : Prop :=
  match source with
  | .bellHiddenVariables1966 =>
      PhysicalBellSpinHalfModelAt readout ∧
        PhysicalBellContextualApparatusConstructionAt readout
  | .kochenSpeckerHiddenVariables1967 =>
      PhysicalKochenSpeckerFiniteGraphObstructionAt readout ∧
        PhysicalKochenSpeckerExperimentalQualificationAt readout ∧
          PhysicalPositiveTwoDimensionalHiddenModelAt readout ∧
            readout.twoDimensionalConstruction =
              .kochenSpeckerSphereHemisphereProbabilityMeasure

def physicalProjectorSourceBridges :
    PhysicalProjectorSource → List PhysicalProjectorSourceBridge
  | .bellHiddenVariables1966 =>
      [.bellSpinHalfDimensionTwoHasDeterministicDispersionFreeModel,
        .bellUniformAveragingRecoversSelectedQuantumExpectation,
        .bellGleasonCorollaryRequiresAtLeastThreeDimensions,
        .bellCompatibleAdditivityDoesNotImposeIncompatibleAdditivity,
        .bellProjectorOutcomeDependsOnCompleteApparatusDisposition,
        .bellFixedProjectorProbabilitySurvivesChangedApparatusInterval,
        .bellContextualValuesRemainDeterministic,
        .bellNoProofOfUniversalHiddenVariableNonlocality]
  | .kochenSpeckerHiddenVariables1967 =>
      [.kochenSpecker117DirectionsExcludeAllGlobalBinaryColorings,
        .kochenSpecker17DirectionsOnlyExcludeBooleanEmbedding,
        .kochenSpeckerOrthogonalSpinSquaresSumToTwo,
        .kochenSpeckerExactlyOneZeroSpinProjectorHasRankOne,
        .kochenSpeckerComplementaryNonzeroSpinProjectorHasRankTwo,
        .kochenSpeckerOperatorCommutationNeedsPhysicalMeasurementBridge,
        .kochenSpeckerDistinctRhombicEnergiesIdentifyOneZeroComponent,
        .kochenSpeckerDirectOrthoheliumExperimentWasOnlyProposed,
        .kochenSpeckerNickelSaltEvidenceHasFixedNonrotatableField,
        .kochenSpeckerPositiveTwoDimensionalSphereModelRemainsInScope,
        .kochenSpeckerFiniteNoGoDoesNotConstructContextualModel]

def physicalProjectorSourceBridgeAt
    (source : PhysicalProjectorSource)
    (bridge : PhysicalProjectorSourceBridge) : Prop :=
  bridge ∈ physicalProjectorSourceBridges source

def physicalProjectorInterpretationPossibility :
    PossibilityStatusContext
      PhysicalProjectorInterpretiveClaim PhysicalProjectorSource where
  consideredPossibleAt := fun claim source =>
    (claim = .gleasonObstructionAlreadyExcludesTwoDimensionalSpinHalfModels ∧
        source = .bellHiddenVariables1966) ∨
      (claim = .contextualOutcomeDependenceImpliesIndeterminism ∧
          source = .bellHiddenVariables1966) ∨
        (claim = .incompatibleAdditivityFollowsFromCompatibleAdditivity ∧
            source = .bellHiddenVariables1966) ∨
          (claim = .bellProvedEveryHiddenVariableCompletionMustBeNonlocal ∧
              source = .bellHiddenVariables1966) ∨
            (claim =
                .seventeenDirectionNonembeddingAlreadyExcludesEveryBinaryHomomorphism ∧
              source = .kochenSpeckerHiddenVariables1967) ∨
              (claim =
                  .zeroSpinAndNonzeroSquaredSpinProjectorsHaveTheSamePolarity ∧
                source = .kochenSpeckerHiddenVariables1967) ∨
                (claim = .commutingOperatorsAloneGuaranteePhysicalJointMeasurement ∧
                    source = .kochenSpeckerHiddenVariables1967) ∨
                  (claim =
                      .nickelSaltEvidenceMeansTheOrthoheliumExperimentWasPerformed ∧
                    source = .kochenSpeckerHiddenVariables1967) ∨
                    (claim =
                        .finiteNoColoringConstructsADeterministicContextualCompletion ∧
                      source = .kochenSpeckerHiddenVariables1967)

def physicalProjectorInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalProjectorInterpretiveClaim PhysicalProjectorSource where
  establishedAt := fun claim _source =>
    claim = .sourceQualifiedNoncontextualValuationObstructionEstablished

theorem physical_bell_contextual_apparatus_and_two_dimensional_model_are_nonvacuous :
    PhysicalSourceProjectorValuationReadoutAt .bellHiddenVariables1966
      physicalBellProjectorValuationReadout := by
  norm_num [PhysicalSourceProjectorValuationReadoutAt,
    PhysicalBellSpinHalfModelAt,
    PhysicalBellContextualApparatusConstructionAt,
    PhysicalDimensionThreeNoncontextualObstructionAt,
    PhysicalPositiveTwoDimensionalHiddenModelAt,
    physicalBellProjectorValuationReadout]
  rfl

theorem physical_kochen_specker_finite_spin_one_and_rhombic_measurement_are_nonvacuous :
    PhysicalSourceProjectorValuationReadoutAt
      .kochenSpeckerHiddenVariables1967
        physicalKochenSpeckerSpinOneValuationReadout := by
  norm_num [PhysicalSourceProjectorValuationReadoutAt,
    PhysicalKochenSpeckerFiniteGraphObstructionAt,
    PhysicalKochenSpeckerExperimentalQualificationAt,
    PhysicalKochenSpeckerRhombicMeasurementAt,
    PhysicalSpinOneOrthogonalFrameAt,
    PhysicalDimensionThreeNoncontextualObstructionAt,
    PhysicalPositiveTwoDimensionalHiddenModelAt,
    projectorBoolIndicator,
    physicalKochenSpeckerSpinOneValuationReadout]

noncomputable def physicalBellDimensionTwoNoGoControl :=
  { physicalBellProjectorValuationReadout with obstructionDimension := 2 }

noncomputable def physicalBellMissingReferenceContext :=
  { physicalBellProjectorValuationReadout with
    referenceContextsCompleteAndAvailable := false }

noncomputable def physicalBellNoncontextualApparatusValue :=
  { physicalBellProjectorValuationReadout with
    secondApparatusSelectedValue := true }

noncomputable def physicalBellWrongUniformInterval :=
  { physicalBellProjectorValuationReadout with
    secondApparatusIntervalUpper := 1 / 4 }

noncomputable def physicalBellUnrestrictedAdditivity :=
  { physicalBellProjectorValuationReadout with
    unrestrictedAdditivityPreserved := true }

noncomputable def physicalBellUnprovedUniversalNonlocality :=
  { physicalBellProjectorValuationReadout with
    universalHiddenVariableNonlocalityProved := true }

noncomputable def physicalKochenWrongFiniteDirectionCount :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    finiteNoColoringDirectionCount := 17 }

noncomputable def physicalKochenWrongSeventeenDirectionClaim :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    smallerGraphNoGlobalColoringCalculated := true }

noncomputable def physicalKochenWrongZeroSpinPolarity :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    thirdZeroSpinProjectorValue := false
    thirdNonzeroSpinProjectorValue := true }

noncomputable def physicalKochenWrongSquaredSpinSum :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    thirdSpinSquaredValue := 1 }

noncomputable def physicalKochenCommutationWithoutMeasurementBridge :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    physicalJointMeasurementBridgeAvailable := false }

noncomputable def physicalKochenDegenerateRhombicCoefficients :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    secondRhombicCoefficient := 1 }

noncomputable def physicalKochenClaimedDirectExperiment :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    directOrthoheliumExperimentPerformed := true }

noncomputable def physicalKochenClaimedRotatableNickelField :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    nickelCrystalFieldRotatable := true }

noncomputable def physicalKochenClaimedConstructedContextualModel :=
  { physicalKochenSpeckerSpinOneValuationReadout with
    explicitContextualModelConstructed := true }

theorem bell_dimension_additivity_intervals_contextuality_and_nonlocal_scope_are_independent :
    PhysicalBellSpinHalfModelAt physicalBellProjectorValuationReadout ∧
      PhysicalBellContextualApparatusConstructionAt
          physicalBellProjectorValuationReadout ∧
        ¬PhysicalDimensionThreeNoncontextualObstructionAt
            physicalBellDimensionTwoNoGoControl ∧
          ¬PhysicalBellContextualApparatusConstructionAt
              physicalBellMissingReferenceContext ∧
            ¬PhysicalBellContextualApparatusConstructionAt
                physicalBellNoncontextualApparatusValue ∧
              ¬PhysicalBellContextualApparatusConstructionAt
                  physicalBellWrongUniformInterval ∧
                ¬PhysicalBellContextualApparatusConstructionAt
                    physicalBellUnrestrictedAdditivity ∧
                  ¬PhysicalBellContextualApparatusConstructionAt
                    physicalBellUnprovedUniversalNonlocality := by
  norm_num [PhysicalBellSpinHalfModelAt,
    PhysicalBellContextualApparatusConstructionAt,
    PhysicalDimensionThreeNoncontextualObstructionAt,
    PhysicalPositiveTwoDimensionalHiddenModelAt,
    physicalBellProjectorValuationReadout,
    physicalBellDimensionTwoNoGoControl,
    physicalBellMissingReferenceContext,
    physicalBellNoncontextualApparatusValue,
    physicalBellWrongUniformInterval,
    physicalBellUnrestrictedAdditivity,
    physicalBellUnprovedUniversalNonlocality]
  rfl

theorem kochen_specker_direction_counts_zero_polarity_and_spin_squared_values_are_independent :
    PhysicalKochenSpeckerFiniteGraphObstructionAt
        physicalKochenSpeckerSpinOneValuationReadout ∧
      ¬PhysicalKochenSpeckerFiniteGraphObstructionAt
          physicalKochenWrongFiniteDirectionCount ∧
        ¬PhysicalKochenSpeckerFiniteGraphObstructionAt
            physicalKochenWrongSeventeenDirectionClaim ∧
          ¬PhysicalKochenSpeckerFiniteGraphObstructionAt
              physicalKochenClaimedConstructedContextualModel ∧
            PhysicalSpinOneOrthogonalFrameAt
                physicalKochenSpeckerSpinOneValuationReadout ∧
              ¬PhysicalSpinOneOrthogonalFrameAt
                  physicalKochenWrongZeroSpinPolarity ∧
                ¬PhysicalSpinOneOrthogonalFrameAt
                  physicalKochenWrongSquaredSpinSum := by
  norm_num [PhysicalKochenSpeckerFiniteGraphObstructionAt,
    PhysicalDimensionThreeNoncontextualObstructionAt,
    PhysicalSpinOneOrthogonalFrameAt, projectorBoolIndicator,
    physicalKochenSpeckerSpinOneValuationReadout,
    physicalKochenWrongFiniteDirectionCount,
    physicalKochenWrongSeventeenDirectionClaim,
    physicalKochenClaimedConstructedContextualModel,
    physicalKochenWrongZeroSpinPolarity,
    physicalKochenWrongSquaredSpinSum]

theorem rhombic_measurement_and_proposed_experiment_do_not_follow_from_commutation :
    PhysicalSpinOneOrthogonalFrameAt
        physicalKochenCommutationWithoutMeasurementBridge ∧
      ¬PhysicalKochenSpeckerRhombicMeasurementAt
          physicalKochenCommutationWithoutMeasurementBridge ∧
        ¬PhysicalKochenSpeckerRhombicMeasurementAt
            physicalKochenDegenerateRhombicCoefficients ∧
          PhysicalKochenSpeckerRhombicMeasurementAt
              physicalKochenClaimedDirectExperiment ∧
            ¬PhysicalKochenSpeckerExperimentalQualificationAt
                physicalKochenClaimedDirectExperiment ∧
              ¬PhysicalKochenSpeckerExperimentalQualificationAt
                physicalKochenClaimedRotatableNickelField := by
  norm_num [PhysicalSpinOneOrthogonalFrameAt,
    PhysicalKochenSpeckerRhombicMeasurementAt,
    PhysicalKochenSpeckerExperimentalQualificationAt,
    projectorBoolIndicator,
    physicalKochenSpeckerSpinOneValuationReadout,
    physicalKochenCommutationWithoutMeasurementBridge,
    physicalKochenDegenerateRhombicCoefficients,
    physicalKochenClaimedDirectExperiment,
    physicalKochenClaimedRotatableNickelField]

theorem contextual_no_go_preserves_deterministic_bell_and_positive_dimension_two_models :
    PhysicalDimensionThreeNoncontextualObstructionAt
        physicalBellProjectorValuationReadout ∧
      PhysicalPositiveTwoDimensionalHiddenModelAt
          physicalBellProjectorValuationReadout ∧
        physicalBellProjectorValuationReadout.explicitContextualModelConstructed =
            true ∧
          physicalBellProjectorValuationReadout.contextualOutcomesDeterministic =
              true ∧
            PhysicalDimensionThreeNoncontextualObstructionAt
                physicalKochenSpeckerSpinOneValuationReadout ∧
              PhysicalPositiveTwoDimensionalHiddenModelAt
                  physicalKochenSpeckerSpinOneValuationReadout ∧
                physicalKochenSpeckerSpinOneValuationReadout.explicitContextualModelConstructed =
                  false := by
  norm_num [PhysicalDimensionThreeNoncontextualObstructionAt,
    PhysicalPositiveTwoDimensionalHiddenModelAt,
    physicalBellProjectorValuationReadout,
    physicalKochenSpeckerSpinOneValuationReadout]

theorem projector_valuation_source_overclaims_remain_epistemically_open :
    physicalProjectorInterpretationPossibility.TentativeAt
        physicalProjectorInterpretationEstablishment
          .gleasonObstructionAlreadyExcludesTwoDimensionalSpinHalfModels
            .bellHiddenVariables1966 ∧
      physicalProjectorInterpretationPossibility.TentativeAt
          physicalProjectorInterpretationEstablishment
            .contextualOutcomeDependenceImpliesIndeterminism
              .bellHiddenVariables1966 ∧
        physicalProjectorInterpretationPossibility.TentativeAt
            physicalProjectorInterpretationEstablishment
              .incompatibleAdditivityFollowsFromCompatibleAdditivity
                .bellHiddenVariables1966 ∧
          physicalProjectorInterpretationPossibility.TentativeAt
              physicalProjectorInterpretationEstablishment
                .bellProvedEveryHiddenVariableCompletionMustBeNonlocal
                  .bellHiddenVariables1966 ∧
            physicalProjectorInterpretationPossibility.TentativeAt
                physicalProjectorInterpretationEstablishment
                  .seventeenDirectionNonembeddingAlreadyExcludesEveryBinaryHomomorphism
                    .kochenSpeckerHiddenVariables1967 ∧
              physicalProjectorInterpretationPossibility.TentativeAt
                  physicalProjectorInterpretationEstablishment
                    .zeroSpinAndNonzeroSquaredSpinProjectorsHaveTheSamePolarity
                      .kochenSpeckerHiddenVariables1967 ∧
                physicalProjectorInterpretationPossibility.TentativeAt
                    physicalProjectorInterpretationEstablishment
                      .commutingOperatorsAloneGuaranteePhysicalJointMeasurement
                        .kochenSpeckerHiddenVariables1967 ∧
                  physicalProjectorInterpretationPossibility.TentativeAt
                      physicalProjectorInterpretationEstablishment
                        .nickelSaltEvidenceMeansTheOrthoheliumExperimentWasPerformed
                          .kochenSpeckerHiddenVariables1967 ∧
                    physicalProjectorInterpretationPossibility.TentativeAt
                        physicalProjectorInterpretationEstablishment
                          .finiteNoColoringConstructsADeterministicContextualCompletion
                            .kochenSpeckerHiddenVariables1967 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalProjectorInterpretationPossibility,
    physicalProjectorInterpretationEstablishment]

theorem projector_valuations_distinguish_gleason_contextual_apparatus_finite_117_spin_one_polarity_and_experimental_scope :
    PhysicalSourceProjectorValuationReadoutAt .bellHiddenVariables1966
        physicalBellProjectorValuationReadout ∧
      PhysicalSourceProjectorValuationReadoutAt
          .kochenSpeckerHiddenVariables1967
            physicalKochenSpeckerSpinOneValuationReadout ∧
        physicalBellProjectorValuationReadout.selectedProposition ≠
            physicalKochenSpeckerSpinOneValuationReadout.selectedProposition ∧
          physicalBellProjectorValuationReadout.twoDimensionalConstruction ≠
              physicalKochenSpeckerSpinOneValuationReadout.twoDimensionalConstruction ∧
            physicalKochenSpeckerSpinOneValuationReadout.finiteNoColoringDirectionCount =
                117 ∧
              physicalKochenSpeckerSpinOneValuationReadout.smallerNonembeddingDirectionCount =
                  17 ∧
                physicalKochenSpeckerSpinOneValuationReadout.zeroSpinProjectorRank =
                    1 ∧
                  physicalKochenSpeckerSpinOneValuationReadout.nonzeroSquaredSpinProjectorRank =
                      2 ∧
                    physicalProjectorSourceBridgeAt
                        .bellHiddenVariables1966
                          .bellProjectorOutcomeDependsOnCompleteApparatusDisposition ∧
                      ¬physicalProjectorSourceBridgeAt
                          .kochenSpeckerHiddenVariables1967
                            .bellProjectorOutcomeDependsOnCompleteApparatusDisposition ∧
                        physicalProjectorSourceBridgeAt
                            .kochenSpeckerHiddenVariables1967
                              .kochenSpecker117DirectionsExcludeAllGlobalBinaryColorings ∧
                          ¬physicalProjectorSourceBridgeAt
                              .bellHiddenVariables1966
                                .kochenSpecker117DirectionsExcludeAllGlobalBinaryColorings ∧
                            physicalProjectorSourceBridgeAt
                                .kochenSpeckerHiddenVariables1967
                                  .kochenSpeckerDirectOrthoheliumExperimentWasOnlyProposed := by
  refine
    ⟨physical_bell_contextual_apparatus_and_two_dimensional_model_are_nonvacuous,
      physical_kochen_specker_finite_spin_one_and_rhombic_measurement_are_nonvacuous,
      ?_⟩
  simp [physicalBellProjectorValuationReadout,
    physicalKochenSpeckerSpinOneValuationReadout,
    physicalProjectorSourceBridgeAt, physicalProjectorSourceBridges]

end Countermodels

namespace ModelSensitivity

def retainedScenario : ProjectorValuationScenario Bool Bool Bool where
  availableIn := fun _ _ => True
  completeCompatible := fun _ => True
  assignedValue := fun _ _ _ => false
  referenceContext := fun _ => false

def retainedCalculationModel :
    ProjectorValuationCalculationModel Bool Bool Bool :=
  projectorValuationCalculationModelAt retainedScenario

def changedAvailableInCalculationModel :
    ProjectorValuationCalculationModel Bool Bool Bool :=
  { retainedCalculationModel with
    scenario :=
      { retainedScenario with
        availableIn := fun _ _ => False } }

def changedCompleteCompatibleCalculationModel :
    ProjectorValuationCalculationModel Bool Bool Bool :=
  { retainedCalculationModel with
    scenario :=
      { retainedScenario with
        completeCompatible := fun _ => False } }

def changedAssignedValueCalculationModel :
    ProjectorValuationCalculationModel Bool Bool Bool :=
  { retainedCalculationModel with
    scenario :=
      { retainedScenario with
        assignedValue := fun _ _ _ => true } }

def changedReferenceContextCalculationModel :
    ProjectorValuationCalculationModel Bool Bool Bool :=
  { retainedCalculationModel with
    scenario :=
      { retainedScenario with
        referenceContext := fun _ => true } }

theorem available_in_family_is_retained :
    ¬SelectedProjectorValuationSemanticsAt retainedScenario
      changedAvailableInCalculationModel := by
  intro selected
  have scenarioEquality :
      changedAvailableInCalculationModel.scenario = retainedScenario := by
    simpa [SelectedProjectorValuationSemanticsAt,
      projectorValuationCalculationModelAt] using
      congrArg
        (fun calculation => calculation.scenario)
        selected
  have functionEquality :=
    congrArg ProjectorValuationScenario.availableIn scenarioEquality
  have pointEquality :=
    congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality trivial

theorem complete_compatible_family_is_retained :
    ¬SelectedProjectorValuationSemanticsAt retainedScenario
      changedCompleteCompatibleCalculationModel := by
  intro selected
  have scenarioEquality :
      changedCompleteCompatibleCalculationModel.scenario = retainedScenario := by
    simpa [SelectedProjectorValuationSemanticsAt,
      projectorValuationCalculationModelAt] using
      congrArg
        (fun calculation => calculation.scenario)
        selected
  have functionEquality :=
    congrArg ProjectorValuationScenario.completeCompatible scenarioEquality
  have pointEquality := congrFun functionEquality false
  exact Eq.mpr pointEquality trivial

theorem assigned_value_family_is_retained :
    ¬SelectedProjectorValuationSemanticsAt retainedScenario
      changedAssignedValueCalculationModel := by
  intro selected
  have scenarioEquality :
      changedAssignedValueCalculationModel.scenario = retainedScenario := by
    simpa [SelectedProjectorValuationSemanticsAt,
      projectorValuationCalculationModelAt] using
      congrArg
        (fun calculation => calculation.scenario)
        selected
  have functionEquality :=
    congrArg ProjectorValuationScenario.assignedValue scenarioEquality
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Bool.noConfusion pointEquality

theorem reference_context_family_is_retained :
    ¬SelectedProjectorValuationSemanticsAt retainedScenario
      changedReferenceContextCalculationModel := by
  intro selected
  have scenarioEquality :
      changedReferenceContextCalculationModel.scenario = retainedScenario := by
    simpa [SelectedProjectorValuationSemanticsAt,
      projectorValuationCalculationModelAt] using
      congrArg
        (fun calculation => calculation.scenario)
        selected
  have functionEquality :=
    congrArg ProjectorValuationScenario.referenceContext scenarioEquality
  have pointEquality := congrFun functionEquality false
  exact Bool.noConfusion pointEquality

theorem all_four_projector_scenario_families_are_observable :
    (¬SelectedProjectorValuationSemanticsAt retainedScenario
        changedAvailableInCalculationModel) ∧
      (¬SelectedProjectorValuationSemanticsAt retainedScenario
        changedCompleteCompatibleCalculationModel) ∧
      (¬SelectedProjectorValuationSemanticsAt retainedScenario
        changedAssignedValueCalculationModel) ∧
      (¬SelectedProjectorValuationSemanticsAt retainedScenario
        changedReferenceContextCalculationModel) := by
  exact
    ⟨available_in_family_is_retained,
      complete_compatible_family_is_retained,
      assigned_value_family_is_retained,
      reference_context_family_is_retained⟩

end ModelSensitivity

end PhysicsLogic.Framework.ProjectorValuationObstruction
