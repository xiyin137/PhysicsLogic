import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Cosmological Perturbation Collapse Criteria

Press and Schechter 1974 and Weinberg 1987 independently use the same narrow
technical inference. A cosmological background and one perturbation are placed
in a stated regime, a paper-local gravitational calculation is supplied, and
the calculation identifies gravitational collapse with an explicit
paper-local criterion.

The generic calculation interface intentionally leaves full Friedmann
equations, Gaussian integrals, spherical dynamics, and observational
calculations paper-local. Its source-qualified finite readouts nevertheless
retain the physical distinctions required to reuse Press--Schechter's
maximum-variance Gaussian counting and separate accretion correction, or
Weinberg's positive-vacuum nonlinear spherical-collapse bound, without
identifying either argument with the other or claiming its unresolved
assumptions as conclusions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uBackground uPerturbation uRegime uTheory uWorld uDerivation

/--
The criterion role selected by one scoped cosmological-collapse calculation.
It retains the background and perturbation without identifying the criterion
with the collapse phenomenon it constrains.
-/
structure CosmologicalCollapseConstraint
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation) where
  background : Background
  perturbation : Perturbation

/--
The gravitational-collapse phenomenon selected by the same calculation. It
is typed separately from the criterion even though both retain the same
background and perturbation indices.
-/
structure GravitationalCollapsePhenomenon
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation) where
  background : Background
  perturbation : Perturbation

/--
A reduced value readout for the boundary between an exact collapse criterion,
an actual perturbation distribution, and a thresholded abundance. Support,
normalization, selected density, maximum strength, raw tail fraction, and
abundance residual are separate data. Gaussianity, a particular tail
integral, mass accounting, and observer weighting remain paper-local.
-/
structure CosmologicalCollapseDistributionBoundaryReadout
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation) where
  background : Background
  perturbation : Perturbation
  perturbationStrength : Real
  collapseThreshold : Real
  distributionSupportCount : Nat
  selectedPerturbationDensity : Real
  totalProbability : Real
  maximumPerturbationStrength : Real
  distributionResidual : Real
  rawCollapsedTailFraction : Real
  abundanceResidual : Real

namespace CosmologicalCollapseDistributionBoundaryReadout

variable
  {Background : Type uBackground}
  {Perturbation : Type uPerturbation}

def HasWellFormedCriterionValuesAt
    (readout :
      CosmologicalCollapseDistributionBoundaryReadout
        Background Perturbation) : Prop :=
  0 ≤ readout.perturbationStrength ∧
    0 ≤ readout.collapseThreshold

def HasSatisfiedCollapseCriterionAt
    (readout :
      CosmologicalCollapseDistributionBoundaryReadout
        Background Perturbation) : Prop :=
  readout.HasWellFormedCriterionValuesAt ∧
    readout.collapseThreshold < readout.perturbationStrength

def HasPerturbationDistributionAt
    (readout :
      CosmologicalCollapseDistributionBoundaryReadout
        Background Perturbation) : Prop :=
  readout.HasWellFormedCriterionValuesAt ∧
    0 < readout.distributionSupportCount ∧
      0 ≤ readout.selectedPerturbationDensity ∧
        readout.totalProbability = 1 ∧
          0 < readout.maximumPerturbationStrength ∧
            readout.perturbationStrength ≤
              readout.maximumPerturbationStrength ∧
              readout.distributionResidual = 0

def HasThresholdedAbundanceAt
    (readout :
      CosmologicalCollapseDistributionBoundaryReadout
        Background Perturbation) : Prop :=
  readout.HasPerturbationDistributionAt ∧
    0 ≤ readout.rawCollapsedTailFraction ∧
      readout.rawCollapsedTailFraction ≤ 1 ∧
        readout.abundanceResidual = 0

end CosmologicalCollapseDistributionBoundaryReadout

structure CosmologicalPerturbationCollapseModel
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation)
    (Regime : Type uRegime) where
  background : Background
  perturbation : Perturbation
  regime : Regime
  backgroundModelValidAt : Background → Regime → Prop
  perturbationRepresentedAt :
    Perturbation → Background → Regime → Prop
  expansionAndGravityApplicableAt :
    Perturbation → Background → Regime → Prop
  collapseCriterionAt :
    Perturbation → Background → Regime → Prop
  gravitationallyCollapsesAt :
    Perturbation → Background → Regime → Prop

/--
Proof-free provenance for one paper-local cosmological-collapse derivation.
It retains the exact shared calculation model, a typed source token, and the
paper-owned proposition saying whether that derivation obtains. It stores no
proof, criterion satisfaction, collapse output, abundance, or observer claim.
-/
structure CosmologicalPerturbationCollapseSourceConstraint
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    CosmologicalPerturbationCollapseModel
      Background Perturbation Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace CosmologicalPerturbationCollapseModel

variable
  {Background : Type uBackground}
  {Perturbation : Type uPerturbation}
  {Regime : Type uRegime}

/--
The reduced distribution readout describes the same selected background and
perturbation as the technical model and interprets its collapse predicate by
the retained strength/threshold inequality. Distribution and abundance
remain independent of this exact criterion-value bridge.
-/
def MatchesCollapseModelAt
    (readout :
      CosmologicalCollapseDistributionBoundaryReadout
        Background Perturbation)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  readout.background = model.background ∧
    readout.perturbation = model.perturbation ∧
      readout.HasWellFormedCriterionValuesAt ∧
        (model.collapseCriterionAt model.perturbation model.background
            model.regime ↔
          readout.collapseThreshold < readout.perturbationStrength)

/--
The model-native stopping point of the shared criterion calculation. It keeps
the physical setup and exact criterion together, without asserting that the
criterion is satisfied or that a perturbation distribution exists.
-/
def NonvacuousExactCollapseCriterionAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  model.backgroundModelValidAt model.background model.regime ∧
    model.perturbationRepresentedAt
        model.perturbation model.background model.regime ∧
      model.expansionAndGravityApplicableAt
          model.perturbation model.background model.regime ∧
        (model.gravitationallyCollapsesAt
            model.perturbation model.background model.regime ↔
          model.collapseCriterionAt
            model.perturbation model.background model.regime)

/-- The criterion selected by this model. -/
def selectedCollapseConstraint
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) :
    CosmologicalCollapseConstraint Background Perturbation where
  background := model.background
  perturbation := model.perturbation

/-- The exact selected collapse model paired with one source derivation. -/
def selectedCosmologicalPerturbationCollapseSourceConstraint
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    CosmologicalPerturbationCollapseSourceConstraint
      Background Perturbation Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The collapse phenomenon selected by this model. -/
def selectedCollapsePhenomenon
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) :
    GravitationalCollapsePhenomenon Background Perturbation where
  background := model.background
  perturbation := model.perturbation

/--
Structural-explanation semantics for one scoped collapse calculation. A model
satisfies the selected constraint only when its cosmological setup is active
and its collapse criterion is actually satisfied. The explained phenomenon
is the corresponding gravitational collapse, not the criterion itself.
-/
def toStructuralExplanationContext
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) :
    StructuralExplanationContext
      (CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
      (CosmologicalCollapseConstraint Background Perturbation)
      (GravitationalCollapsePhenomenon Background Perturbation)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedCollapseConstraint ∧
        regime = model.regime ∧
          candidate.backgroundModelValidAt
              candidate.background regime ∧
            candidate.perturbationRepresentedAt
                candidate.perturbation candidate.background regime ∧
              candidate.expansionAndGravityApplicableAt
                  candidate.perturbation candidate.background regime ∧
                candidate.collapseCriterionAt
                  constraint.perturbation constraint.background regime
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedCollapsePhenomenon ∧
        regime = model.regime ∧
          candidate.gravitationallyCollapsesAt
            phenomenon.perturbation phenomenon.background regime

/--
The selected satisfied criterion structurally explains the selected
gravitational-collapse phenomenon.
-/
def DirectStructuralCollapseExplanationAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  model.toStructuralExplanationContext.StructurallyExplains
    model model.selectedCollapsePhenomenon model.regime

theorem nonvacuous_exact_criterion_and_satisfaction_realize_structural_explanation
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
    (exactCriterion : model.NonvacuousExactCollapseCriterionAt)
    (criterionSatisfied :
      model.collapseCriterionAt
        model.perturbation model.background model.regime) :
    model.DirectStructuralCollapseExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    model.toStructuralExplanationContext model
      model.selectedCollapseConstraint model.selectedCollapsePhenomenon
        model.regime
  · exact
      ⟨rfl, rfl, rfl, exactCriterion.1, exactCriterion.2.1,
        exactCriterion.2.2.1, criterionSatisfied⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _valid, _represented, _applicable,
        criterion⟩
    exact ⟨rfl, rfl, rfl, exactCriterion.2.2.2.mpr criterion⟩

end CosmologicalPerturbationCollapseModel

structure CosmologicalPerturbationCollapseTheory
    (Theory : Type uTheory)
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    CosmologicalPerturbationCollapseModel
      Background Perturbation Regime

structure CosmologicalPerturbationCollapseWorld
    (World : Type uWorld)
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation)
    (Regime : Type uRegime) where
  world : World
  model :
    CosmologicalPerturbationCollapseModel
      Background Perturbation Regime

inductive CosmologicalPerturbationCollapseClaim where
  | selectedCollapseSemantics
  | backgroundModelValid
  | perturbationRepresented
  | expansionAndGravityApplicable
  | collapseSetup
  | collapseCalculation
  | routeApplicable
  | exactCollapseCriterion
  | nonvacuousExactCollapseCriterion
  | establishedCollapseCriterion
deriving DecidableEq, Repr

structure CosmologicalPerturbationCollapseInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation)
    (Regime : Type uRegime) where
  theoryUsesCollapseModel :
    Theory →
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime →
      Prop
  collapseModelRepresentsWorld :
    CosmologicalPerturbationCollapseModel
        Background Perturbation Regime →
      World → Prop
  theoryClaim :
    Theory →
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime →
      CosmologicalPerturbationCollapseClaim → Prop
  physicalClaim :
    World →
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime →
      CosmologicalPerturbationCollapseClaim → Prop

/--
Shared semantics for the repeated calculation of a cosmological collapse
criterion. Each paper supplies the content of the background, perturbation,
applicability, collapse, and criterion predicates.
-/
structure CosmologicalPerturbationCollapseContext
    (Background : Type uBackground)
    (Perturbation : Type uPerturbation)
    (Regime : Type uRegime) where
  selectedBackground : Background
  selectedPerturbation : Perturbation
  selectedRegime : Regime
  backgroundModelValidAt : Background → Regime → Prop
  perturbationRepresentedAt :
    Perturbation → Background → Regime → Prop
  expansionAndGravityApplicableAt :
    Perturbation → Background → Regime → Prop
  collapseCriterionAt :
    Perturbation → Background → Regime → Prop
  gravitationallyCollapsesAt :
    Perturbation → Background → Regime → Prop

namespace CosmologicalPerturbationCollapseContext

variable
  {Background : Type uBackground}
  {Perturbation : Type uPerturbation}
  {Regime : Type uRegime}
  (context :
    CosmologicalPerturbationCollapseContext
      Background Perturbation Regime)

def calculationModel :
    CosmologicalPerturbationCollapseModel
      Background Perturbation Regime where
  background := context.selectedBackground
  perturbation := context.selectedPerturbation
  regime := context.selectedRegime
  backgroundModelValidAt := context.backgroundModelValidAt
  perturbationRepresentedAt := context.perturbationRepresentedAt
  expansionAndGravityApplicableAt :=
    context.expansionAndGravityApplicableAt
  collapseCriterionAt := context.collapseCriterionAt
  gravitationallyCollapsesAt := context.gravitationallyCollapsesAt

def SelectedCosmologicalPerturbationCollapseSemanticsAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  model = context.calculationModel

def CollapseSetupAt
    (_context :
      CosmologicalPerturbationCollapseContext
        Background Perturbation Regime)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  model.backgroundModelValidAt model.background model.regime ∧
    model.perturbationRepresentedAt
      model.perturbation model.background model.regime ∧
      model.expansionAndGravityApplicableAt
        model.perturbation model.background model.regime

def SelectedCosmologicalPerturbationCollapseSetupAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  context.SelectedCosmologicalPerturbationCollapseSemanticsAt model ∧
    context.CollapseSetupAt model

def ExactCollapseCriterionAt
    (_context :
      CosmologicalPerturbationCollapseContext
        Background Perturbation Regime)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  model.gravitationallyCollapsesAt
      model.perturbation model.background model.regime ↔
    model.collapseCriterionAt
      model.perturbation model.background model.regime

def CollapseCriterionCalculationAt
    (_context :
      CosmologicalPerturbationCollapseContext
        Background Perturbation Regime)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  _context.CollapseSetupAt model →
    _context.ExactCollapseCriterionAt model

def CollapseCriterionRouteApplicableAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  context.SelectedCosmologicalPerturbationCollapseSemanticsAt model ∧
    context.CollapseSetupAt model ∧
      context.CollapseCriterionCalculationAt model

def EstablishedCollapseCriterionAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  context.SelectedCosmologicalPerturbationCollapseSetupAt model ∧
    context.ExactCollapseCriterionAt model

/--
Source-sensitive structural semantics for the collapse criterion. A satisfying
candidate must be the context-selected model, realize the exact paper-local
derivation relation, and satisfy the ordinary collapse constraint at the same
regime. The explained phenomenon remains the selected gravitational collapse.
-/
def toSourceStructuralExplanationContext
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
      (CosmologicalPerturbationCollapseSourceConstraint
        Background Perturbation Regime Derivation)
      (GravitationalCollapsePhenomenon Background Perturbation)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      candidate = context.calculationModel ∧
        constraint =
            model.selectedCosmologicalPerturbationCollapseSourceConstraint
              sourceDerivation derivationObtains ∧
          regime = model.regime ∧
            derivationObtains sourceDerivation ∧
              model.toStructuralExplanationContext.satisfies
                candidate model.selectedCollapseConstraint regime
  phenomenonObtains :=
    model.toStructuralExplanationContext.phenomenonObtains

/-- Structural collapse explanation retaining its paper-local derivation. -/
def SourceStructuralCollapseExplanationAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains
      model model.selectedCollapsePhenomenon model.regime

def ClaimHoldsAt
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
    (claim : CosmologicalPerturbationCollapseClaim) : Prop :=
  match claim with
  | .selectedCollapseSemantics =>
      context.SelectedCosmologicalPerturbationCollapseSemanticsAt model
  | .backgroundModelValid =>
      model.backgroundModelValidAt
        model.background model.regime
  | .perturbationRepresented =>
      model.perturbationRepresentedAt
        model.perturbation model.background model.regime
  | .expansionAndGravityApplicable =>
      model.expansionAndGravityApplicableAt
        model.perturbation model.background model.regime
  | .collapseSetup =>
      context.CollapseSetupAt model
  | .collapseCalculation =>
      context.CollapseCriterionCalculationAt model
  | .routeApplicable =>
      context.CollapseCriterionRouteApplicableAt model
  | .exactCollapseCriterion =>
      context.ExactCollapseCriterionAt model
  | .nonvacuousExactCollapseCriterion =>
      model.NonvacuousExactCollapseCriterionAt
  | .establishedCollapseCriterion =>
      context.EstablishedCollapseCriterionAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime) :
    TheoryModelContext
      (CosmologicalPerturbationCollapseWorld
        World Background Perturbation Regime)
      (CosmologicalPerturbationCollapseTheory
        Theory Background Perturbation Regime)
      (CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
      CosmologicalPerturbationCollapseClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedCosmologicalPerturbationCollapseSetupAt model ∧
        interpretation.theoryUsesCollapseModel theoryUse.theory model
  represents model representedWorld _scope :=
    representedWorld.model = model ∧
      context.SelectedCosmologicalPerturbationCollapseSetupAt model ∧
        interpretation.collapseModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _scope :=
    context.SelectedCosmologicalPerturbationCollapseSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theoryUse claim _scope :=
    interpretation.theoryUsesCollapseModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _scope :=
    interpretation.collapseModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def collapseTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) :
    CosmologicalPerturbationCollapseTheory
      Theory Background Perturbation Regime :=
  ⟨theory, model⟩

def collapseWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) :
    CosmologicalPerturbationCollapseWorld
      World Background Perturbation Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime)
    (theory : Theory)
    (world : World)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (collapseTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (collapseWorldAt world model) ()

def TheoryModelGroundedCollapseCriterionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime)
    (theory : Theory)
    (world : World)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime) : Prop :=
  context.EstablishedCollapseCriterionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_and_calculation_make_route_applicable
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (setup :
      context.SelectedCosmologicalPerturbationCollapseSetupAt model)
    (calculation : context.CollapseCriterionCalculationAt model) :
    context.CollapseCriterionRouteApplicableAt model :=
  ⟨setup.1, setup.2, calculation⟩

theorem applicable_route_establishes_exact_collapse_criterion
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (applicable :
      context.CollapseCriterionRouteApplicableAt model) :
    context.EstablishedCollapseCriterionAt model :=
  ⟨⟨applicable.1, applicable.2.1⟩,
    applicable.2.2 applicable.2.1⟩

/--
The raw applicable route exhibits the direct model-local exact criterion. It
does not pass through the packaged established endpoint.
-/
theorem applicable_route_exhibits_nonvacuous_exact_collapse_criterion
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (applicable :
      context.CollapseCriterionRouteApplicableAt model) :
    model.NonvacuousExactCollapseCriterionAt :=
  ⟨applicable.2.1.1, applicable.2.1.2.1,
    applicable.2.1.2.2, applicable.2.2 applicable.2.1⟩

/--
The raw route plus actual criterion satisfaction realizes the ordinary
structural collapse explanation without consuming an established result.
-/
theorem applicable_route_and_satisfaction_realize_structural_collapse_explanation
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (applicable :
      context.CollapseCriterionRouteApplicableAt model)
    (criterionSatisfied :
      model.collapseCriterionAt
        model.perturbation model.background model.regime) :
    model.DirectStructuralCollapseExplanationAt :=
  model.nonvacuous_exact_criterion_and_satisfaction_realize_structural_explanation
    (context
      |>.applicable_route_exhibits_nonvacuous_exact_collapse_criterion
        applicable)
    criterionSatisfied

/--
An independently realized paper-local derivation, the raw applicable route,
and actual criterion satisfaction yield source-sensitive structural collapse
explanation. No established, nonvacuous, or ordinary structural endpoint is
an input.
-/
theorem
    source_derivation_applicable_route_and_satisfaction_realize_source_structural_collapse_explanation
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.CollapseCriterionRouteApplicableAt model)
    (criterionSatisfied :
      model.collapseCriterionAt
        model.perturbation model.background model.regime) :
    context.SourceStructuralCollapseExplanationAt
      model sourceDerivation derivationObtains := by
  have exactCriterion :=
    context
      |>.applicable_route_exhibits_nonvacuous_exact_collapse_criterion
        applicable
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedCosmologicalPerturbationCollapseSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedCollapsePhenomenon model.regime
  · exact
      ⟨rfl, applicable.1, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, exactCriterion.1, exactCriterion.2.1,
          exactCriterion.2.2.1, criterionSatisfied⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedCandidate, _sourceConstraint, _sourceRegime,
        _sourceRealized, _ordinaryCandidate, _ordinaryConstraint,
          _ordinaryRegime, _valid, _represented, _applicable, criterion⟩
    exact ⟨rfl, rfl, rfl, exactCriterion.2.2.2.mpr criterion⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_collapse_explanation_exposes_derivation
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCollapseExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_sourceConstraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.2.1

/-- Forgetting source provenance recovers the ordinary structural explanation. -/
theorem source_structural_collapse_explanation_entails_ordinary_explanation
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralCollapseExplanationAt
        model sourceDerivation derivationObtains) :
    model.DirectStructuralCollapseExplanationAt := by
  rcases explanation with
    ⟨_sourceConstraint, sourceSatisfies, sourceNecessitates⟩
  rcases sourceSatisfies with
    ⟨_sameModel, selectedModel, _selectedSourceConstraint, _sourceRegime,
      sourceRealized, ordinarySatisfies⟩
  refine ⟨model.selectedCollapseConstraint, ordinarySatisfies, ?_⟩
  intro candidate satisfies
  apply sourceNecessitates candidate
  exact
    ⟨satisfies.1, satisfies.1.trans selectedModel,
      _selectedSourceConstraint,
      satisfies.2.2.1, sourceRealized, satisfies⟩

theorem established_criterion_iff_selected_setup_and_exact_equivalence
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime} :
    context.EstablishedCollapseCriterionAt model ↔
      context.SelectedCosmologicalPerturbationCollapseSetupAt model ∧
        context.ExactCollapseCriterionAt model :=
  Iff.rfl

theorem established_criterion_reconstructs_complete_route
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model) :
    context.CollapseCriterionRouteApplicableAt model :=
  ⟨established.1.1, established.1.2, fun _setup => established.2⟩

theorem established_criterion_exhibits_nonvacuous_exact_collapse_criterion
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model) :
    model.NonvacuousExactCollapseCriterionAt :=
  ⟨established.1.2.1, established.1.2.2.1,
    established.1.2.2.2, established.2⟩

theorem established_criterion_exposes_selected_semantics
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model) :
    context.SelectedCosmologicalPerturbationCollapseSemanticsAt model :=
  established.1.1

theorem established_criterion_exposes_complete_route
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model) :
    context.CollapseCriterionRouteApplicableAt model :=
  context.established_criterion_reconstructs_complete_route established

theorem established_criterion_exposes_exact_equivalence
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model) :
    model.gravitationallyCollapsesAt
        model.perturbation model.background model.regime ↔
      model.collapseCriterionAt
        model.perturbation model.background model.regime :=
  established.2

theorem established_criterion_and_satisfied_condition_yield_collapse
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model)
    (criterion :
      model.collapseCriterionAt
        model.perturbation model.background model.regime) :
    model.gravitationallyCollapsesAt
      model.perturbation model.background model.regime :=
  established.2.mpr criterion

theorem established_criterion_and_satisfaction_realize_structural_explanation
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model)
    (criterionSatisfied :
      model.collapseCriterionAt
        model.perturbation model.background model.regime) :
    model.DirectStructuralCollapseExplanationAt :=
  model.nonvacuous_exact_criterion_and_satisfaction_realize_structural_explanation
    (context.established_criterion_exhibits_nonvacuous_exact_collapse_criterion
      established)
    criterionSatisfied

theorem established_criterion_realizes_every_shared_claim
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedCollapseSemantics => exact established.1.1
  | backgroundModelValid => exact established.1.2.1
  | perturbationRepresented => exact established.1.2.2.1
  | expansionAndGravityApplicable => exact established.1.2.2.2
  | collapseSetup => exact established.1.2
  | collapseCalculation => exact fun _setup => established.2
  | routeApplicable =>
      exact context.established_criterion_reconstructs_complete_route established
  | exactCollapseCriterion => exact established.2
  | nonvacuousExactCollapseCriterion =>
      exact context
        |>.established_criterion_exhibits_nonvacuous_exact_collapse_criterion
          established
  | establishedCollapseCriterion => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime)
    (theory : Theory)
    (world : World)
    (model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime)
    (setup :
      context.SelectedCosmologicalPerturbationCollapseSetupAt model)
    (theoryUses :
      interpretation.theoryUsesCollapseModel theory model)
    (represents :
      interpretation.collapseModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (collapseTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (collapseWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_collapse_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime}
    {theory : Theory}
    {world : World}
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedCosmologicalPerturbationCollapseSetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime}
    {theory : Theory}
    {world : World}
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (established : context.EstablishedCollapseCriterionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedCollapseCriterionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_collapse_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime}
    {theory : Theory}
    {world : World}
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (grounded :
      context.TheoryModelGroundedCollapseCriterionAt
        interpretation theory world model) :
    context.CollapseCriterionRouteApplicableAt model :=
  context.established_criterion_reconstructs_complete_route grounded.1

theorem grounded_collapse_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime}
    {theory : Theory}
    {world : World}
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (grounded :
      context.TheoryModelGroundedCollapseCriterionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_collapse_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime}
    {theory : Theory}
    {world : World}
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (grounded :
      context.TheoryModelGroundedCollapseCriterionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (collapseTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (collapseWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1.1,
      context.established_criterion_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (collapseTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (collapseWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem grounded_result_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CosmologicalPerturbationCollapseInterpretation
        Theory World Background Perturbation Regime}
    {theory : Theory}
    {world : World}
    {model :
      CosmologicalPerturbationCollapseModel
        Background Perturbation Regime}
    (grounded :
      context.TheoryModelGroundedCollapseCriterionAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedCollapseCriterion ∧
      interpretation.physicalClaim
        world model .establishedCollapseCriterion := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model .establishedCollapseCriterion () :=
    ⟨grounded.1.1.1, grounded.1⟩
  have theoryConclusion :=
    model_conclusion_transfers_to_theory_through_soundness_bridge
      (context.toTheoryModelContext interpretation)
      model (collapseTheoryAt theory model)
      .establishedCollapseCriterion () modelConclusion grounded.2.1
  have worldConclusion :=
    model_conclusion_transfers_to_world_through_representation_bridge
      (context.toTheoryModelContext interpretation)
      model (collapseWorldAt world model)
      .establishedCollapseCriterion () modelConclusion grounded.2.2
  exact ⟨theoryConclusion.2, worldConclusion.2⟩

namespace Countermodels

def criterionWithoutSatisfaction :
    CosmologicalPerturbationCollapseContext Unit Unit Unit where
  selectedBackground := ()
  selectedPerturbation := ()
  selectedRegime := ()
  backgroundModelValidAt := fun _ _ => True
  perturbationRepresentedAt := fun _ _ _ => True
  expansionAndGravityApplicableAt := fun _ _ _ => True
  collapseCriterionAt := fun _ _ _ => False
  gravitationallyCollapsesAt := fun _ _ _ => False

def criterionWithoutSatisfactionModel :=
  criterionWithoutSatisfaction.calculationModel

theorem an_exact_collapse_criterion_does_not_show_that_collapse_occurs :
    criterionWithoutSatisfaction.EstablishedCollapseCriterionAt
        criterionWithoutSatisfactionModel ∧
      ¬criterionWithoutSatisfactionModel.gravitationallyCollapsesAt
        criterionWithoutSatisfactionModel.perturbation
          criterionWithoutSatisfactionModel.background
            criterionWithoutSatisfactionModel.regime := by
  have setup :
      criterionWithoutSatisfaction.CollapseSetupAt
        criterionWithoutSatisfactionModel :=
    ⟨trivial, trivial, trivial⟩
  have calculation :
      criterionWithoutSatisfaction.CollapseCriterionCalculationAt
        criterionWithoutSatisfactionModel := by
    intro _
    simp [criterionWithoutSatisfaction,
      criterionWithoutSatisfactionModel, calculationModel,
      CosmologicalPerturbationCollapseContext.ExactCollapseCriterionAt]
  have established :=
    criterionWithoutSatisfaction
      |>.applicable_route_establishes_exact_collapse_criterion
        (criterionWithoutSatisfaction
          |>.setup_and_calculation_make_route_applicable
            ⟨rfl, setup⟩ calculation)
  exact
    ⟨established,
      by
        simp [criterionWithoutSatisfactionModel,
          criterionWithoutSatisfaction, calculationModel]⟩

/--
An exact but unsatisfied collapse criterion does not structurally explain an
actual collapse. The additional satisfaction witness in the positive bridge
is therefore logically active.
-/
theorem exact_unsatisfied_criterion_does_not_realize_structural_explanation :
    criterionWithoutSatisfaction.EstablishedCollapseCriterionAt
        criterionWithoutSatisfactionModel ∧
      ¬criterionWithoutSatisfactionModel.DirectStructuralCollapseExplanationAt := by
  constructor
  · exact
      ⟨⟨rfl, trivial, trivial, trivial⟩,
        ⟨fun impossible => impossible, fun impossible => impossible⟩⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact satisfies.2.2.2.2.2.2

def vacuousCalculationWithoutSetup :
    CosmologicalPerturbationCollapseContext Unit Unit Unit where
  selectedBackground := ()
  selectedPerturbation := ()
  selectedRegime := ()
  backgroundModelValidAt := fun _ _ => False
  perturbationRepresentedAt := fun _ _ _ => False
  expansionAndGravityApplicableAt := fun _ _ _ => False
  collapseCriterionAt := fun _ _ _ => False
  gravitationallyCollapsesAt := fun _ _ _ => False

def vacuousCalculationWithoutSetupModel :=
  vacuousCalculationWithoutSetup.calculationModel

theorem an_implication_valued_calculation_without_setup_is_not_applicable :
    vacuousCalculationWithoutSetup.CollapseCriterionCalculationAt
        vacuousCalculationWithoutSetupModel ∧
      ¬vacuousCalculationWithoutSetup.CollapseCriterionRouteApplicableAt
        vacuousCalculationWithoutSetupModel := by
  constructor
  · intro setup
    exact False.elim setup.1
  · intro applicable
    exact applicable.2.1.1

theorem implication_valued_calculation_without_setup_is_not_directly_nonvacuous :
    vacuousCalculationWithoutSetup.CollapseCriterionCalculationAt
        vacuousCalculationWithoutSetupModel ∧
      ¬(vacuousCalculationWithoutSetupModel
        |>.NonvacuousExactCollapseCriterionAt) := by
  simp [vacuousCalculationWithoutSetupModel,
    vacuousCalculationWithoutSetup, calculationModel,
    CosmologicalPerturbationCollapseContext.CollapseSetupAt,
    CosmologicalPerturbationCollapseContext.CollapseCriterionCalculationAt,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt]

noncomputable def exactCriterionWithoutPerturbationDistribution :
    CosmologicalCollapseDistributionBoundaryReadout Unit Unit where
  background := ()
  perturbation := ()
  perturbationStrength := 0
  collapseThreshold := 1
  distributionSupportCount := 0
  selectedPerturbationDensity := 0
  totalProbability := 0
  maximumPerturbationStrength := 0
  distributionResidual := 1
  rawCollapsedTailFraction := 0
  abundanceResidual := 1

noncomputable def distributionWithoutSatisfiedCollapse :
    CosmologicalCollapseDistributionBoundaryReadout Unit Unit where
  background := ()
  perturbation := ()
  perturbationStrength := 0
  collapseThreshold := 1
  distributionSupportCount := 1
  selectedPerturbationDensity := 1
  totalProbability := 1
  maximumPerturbationStrength := 1
  distributionResidual := 0
  rawCollapsedTailFraction := 0
  abundanceResidual := 1

theorem a_collapse_criterion_does_not_supply_a_perturbation_distribution :
    criterionWithoutSatisfaction.EstablishedCollapseCriterionAt
        criterionWithoutSatisfactionModel ∧
      CosmologicalPerturbationCollapseModel.MatchesCollapseModelAt
          exactCriterionWithoutPerturbationDistribution
            criterionWithoutSatisfactionModel ∧
        ¬exactCriterionWithoutPerturbationDistribution.HasPerturbationDistributionAt := by
  refine
    ⟨an_exact_collapse_criterion_does_not_show_that_collapse_occurs.1,
      ?_, ?_⟩
  all_goals
    norm_num [CosmologicalPerturbationCollapseModel.MatchesCollapseModelAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasWellFormedCriterionValuesAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasPerturbationDistributionAt,
      exactCriterionWithoutPerturbationDistribution,
      criterionWithoutSatisfactionModel, criterionWithoutSatisfaction,
      calculationModel]

theorem a_perturbation_distribution_does_not_satisfy_the_selected_collapse_criterion :
    criterionWithoutSatisfaction.EstablishedCollapseCriterionAt
        criterionWithoutSatisfactionModel ∧
      CosmologicalPerturbationCollapseModel.MatchesCollapseModelAt
          distributionWithoutSatisfiedCollapse
            criterionWithoutSatisfactionModel ∧
        distributionWithoutSatisfiedCollapse.HasPerturbationDistributionAt ∧
          ¬distributionWithoutSatisfiedCollapse.HasSatisfiedCollapseCriterionAt := by
  refine
    ⟨an_exact_collapse_criterion_does_not_show_that_collapse_occurs.1,
      ?_, ?_, ?_⟩
  all_goals
    norm_num [CosmologicalPerturbationCollapseModel.MatchesCollapseModelAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasWellFormedCriterionValuesAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasSatisfiedCollapseCriterionAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasPerturbationDistributionAt,
      distributionWithoutSatisfiedCollapse,
      criterionWithoutSatisfactionModel, criterionWithoutSatisfaction,
      calculationModel]

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsEstablishedCriterion :
    CosmologicalPerturbationCollapseInterpretation
      TestTheory TestWorld Unit Unit Unit where
  theoryUsesCollapseModel := fun _ _ => True
  collapseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .establishedCollapseCriterion => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem a_completed_technical_route_does_not_supply_theory_model_grounding :
    criterionWithoutSatisfaction.EstablishedCollapseCriterionAt
        criterionWithoutSatisfactionModel ∧
      ¬criterionWithoutSatisfaction.TheoryModelGroundingAt
        theoryRejectsEstablishedCriterion
          .selected .selected criterionWithoutSatisfactionModel := by
  have established :=
    an_exact_collapse_criterion_does_not_show_that_collapse_occurs.1
  refine
    ⟨established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      .establishedCollapseCriterion
      ⟨established.1.1, established⟩
  exact transferred.2

def declaredCollapseClaimsInterpretation :
    CosmologicalPerturbationCollapseInterpretation
      TestTheory TestWorld Unit Unit Unit where
  theoryUsesCollapseModel := fun _ _ => True
  collapseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutCollapseCalculation :
    CosmologicalPerturbationCollapseContext Unit Unit Unit where
  selectedBackground := ()
  selectedPerturbation := ()
  selectedRegime := ()
  backgroundModelValidAt := fun _ _ => True
  perturbationRepresentedAt := fun _ _ _ => True
  expansionAndGravityApplicableAt := fun _ _ _ => True
  collapseCriterionAt := fun _ _ _ => True
  gravitationallyCollapsesAt := fun _ _ _ => False

def setupWithoutCollapseCalculationModel :=
  setupWithoutCollapseCalculation.calculationModel

def groundedSetupWithoutCollapseCalculation :
    setupWithoutCollapseCalculation.TheoryModelGroundingAt
      declaredCollapseClaimsInterpretation
        .selected .selected setupWithoutCollapseCalculationModel := by
  apply
    setupWithoutCollapseCalculation.theory_model_inputs_establish_grounding
      declaredCollapseClaimsInterpretation
        .selected .selected setupWithoutCollapseCalculationModel
  · exact ⟨rfl, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_collapse_route :
    setupWithoutCollapseCalculation.TheoryModelGroundingAt
        declaredCollapseClaimsInterpretation
          .selected .selected setupWithoutCollapseCalculationModel ∧
      ¬setupWithoutCollapseCalculation.CollapseCriterionRouteApplicableAt
        setupWithoutCollapseCalculationModel := by
  refine ⟨groundedSetupWithoutCollapseCalculation, ?_⟩
  intro route
  have collapsed := (route.2.2 route.2.1).mpr trivial
  exact collapsed

theorem theory_and_world_collapse_claims_do_not_reconstruct_route :
    (∀ claim,
      (vacuousCalculationWithoutSetup.toTheoryModelContext
        declaredCollapseClaimsInterpretation
        |>.theoryEntails
          (collapseTheoryAt TestTheory.selected
            vacuousCalculationWithoutSetupModel) claim ()) ∧
        (vacuousCalculationWithoutSetup.toTheoryModelContext
          declaredCollapseClaimsInterpretation
          |>.trueIn
            (collapseWorldAt TestWorld.selected
              vacuousCalculationWithoutSetupModel) claim ())) ∧
      ¬(vacuousCalculationWithoutSetup
        |>.CollapseCriterionRouteApplicableAt
          vacuousCalculationWithoutSetupModel) := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.2.1.1

theorem exact_collapse_outputs_without_selected_setup_cannot_ground :
    vacuousCalculationWithoutSetup.ExactCollapseCriterionAt
        vacuousCalculationWithoutSetupModel ∧
      ¬(vacuousCalculationWithoutSetup
        |>.SelectedCosmologicalPerturbationCollapseSetupAt
          vacuousCalculationWithoutSetupModel) ∧
      ¬vacuousCalculationWithoutSetup.TheoryModelGroundingAt
        declaredCollapseClaimsInterpretation
          .selected .selected vacuousCalculationWithoutSetupModel := by
  constructor
  · simp [vacuousCalculationWithoutSetupModel,
      vacuousCalculationWithoutSetup, calculationModel,
      CosmologicalPerturbationCollapseContext.ExactCollapseCriterionAt]
  constructor
  · intro setup
    exact setup.2.1
  · intro grounding
    exact
      (vacuousCalculationWithoutSetup
        |>.theory_model_grounding_exposes_selected_collapse_setup
          grounding).2.1

/--
A finite witness of the shared spherical-collapse route.  The selected
background, perturbation, and regime satisfy the complete scoped setup, and
the paper-local collapse criterion is both exact and satisfied.
-/
def selectedSemanticsContext :
    CosmologicalPerturbationCollapseContext Bool Bool Bool where
  selectedBackground := false
  selectedPerturbation := false
  selectedRegime := false
  backgroundModelValidAt := fun background regime =>
    background = false ∧ regime = false
  perturbationRepresentedAt := fun perturbation background regime =>
    perturbation = false ∧ background = false ∧ regime = false
  expansionAndGravityApplicableAt := fun perturbation background regime =>
    perturbation = false ∧ background = false ∧ regime = false
  collapseCriterionAt := fun perturbation background regime =>
    perturbation = false ∧ background = false ∧ regime = false
  gravitationallyCollapsesAt := fun perturbation background regime =>
    perturbation = false ∧ background = false ∧ regime = false

def selectedSemanticsModel := selectedSemanticsContext.calculationModel

def changedBackgroundModel :=
  { selectedSemanticsModel with background := true }

def changedPerturbationModel :=
  { selectedSemanticsModel with perturbation := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedBackgroundValidityModel :=
  { selectedSemanticsModel with backgroundModelValidAt := fun _ _ => False }

def changedPerturbationRepresentationModel :=
  { selectedSemanticsModel with
      perturbationRepresentedAt := fun _ _ _ => False }

def changedExpansionGravityModel :=
  { selectedSemanticsModel with
      expansionAndGravityApplicableAt := fun _ _ _ => False }

def changedCollapseCriterionModel :=
  { selectedSemanticsModel with collapseCriterionAt := fun _ _ _ => False }

def changedGravitationalCollapseModel :=
  { selectedSemanticsModel with
      gravitationallyCollapsesAt := fun _ _ _ => False }

theorem selected_semantics_model_has_nonvacuous_satisfied_collapse_criterion :
    selectedSemanticsContext.EstablishedCollapseCriterionAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.collapseCriterionAt
        selectedSemanticsModel.perturbation selectedSemanticsModel.background
          selectedSemanticsModel.regime ∧
      selectedSemanticsModel.gravitationallyCollapsesAt
        selectedSemanticsModel.perturbation selectedSemanticsModel.background
          selectedSemanticsModel.regime := by
  simp [CosmologicalPerturbationCollapseContext.EstablishedCollapseCriterionAt,
    CosmologicalPerturbationCollapseContext.SelectedCosmologicalPerturbationCollapseSetupAt,
    CosmologicalPerturbationCollapseContext.CollapseSetupAt,
    CosmologicalPerturbationCollapseContext.ExactCollapseCriterionAt,
    CosmologicalPerturbationCollapseContext.SelectedCosmologicalPerturbationCollapseSemanticsAt,
    selectedSemanticsModel, selectedSemanticsContext, calculationModel]

noncomputable def collapseWithDistributionAndAbundance :
    CosmologicalCollapseDistributionBoundaryReadout Bool Bool where
  background := false
  perturbation := false
  perturbationStrength := 1
  collapseThreshold := 0
  distributionSupportCount := 1
  selectedPerturbationDensity := 1
  totalProbability := 1
  maximumPerturbationStrength := 1
  distributionResidual := 0
  rawCollapsedTailFraction := 1 / 2
  abundanceResidual := 0

theorem a_satisfied_collapse_criterion_can_support_thresholded_abundance :
    selectedSemanticsContext.EstablishedCollapseCriterionAt
        selectedSemanticsModel ∧
      CosmologicalPerturbationCollapseModel.MatchesCollapseModelAt
          collapseWithDistributionAndAbundance selectedSemanticsModel ∧
        collapseWithDistributionAndAbundance.HasSatisfiedCollapseCriterionAt ∧
          collapseWithDistributionAndAbundance.HasThresholdedAbundanceAt := by
  refine
    ⟨selected_semantics_model_has_nonvacuous_satisfied_collapse_criterion.1,
      ?_, ?_, ?_⟩
  all_goals
    norm_num [CosmologicalPerturbationCollapseModel.MatchesCollapseModelAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasWellFormedCriterionValuesAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasSatisfiedCollapseCriterionAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasPerturbationDistributionAt,
      CosmologicalCollapseDistributionBoundaryReadout.HasThresholdedAbundanceAt,
      collapseWithDistributionAndAbundance, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel]

/--
The complete selected route, a satisfied criterion, actual collapse, and the
ordinary structural explanation do not determine which paper-local
derivation produced the criterion.
-/
theorem
    complete_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_collapse_explanation :
    selectedSemanticsContext.CollapseCriterionRouteApplicableAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.collapseCriterionAt
          selectedSemanticsModel.perturbation selectedSemanticsModel.background
            selectedSemanticsModel.regime ∧
        selectedSemanticsModel.DirectStructuralCollapseExplanationAt ∧
          ¬selectedSemanticsContext.SourceStructuralCollapseExplanationAt
            selectedSemanticsModel () (fun _ : Unit => False) := by
  have established :=
    selected_semantics_model_has_nonvacuous_satisfied_collapse_criterion.1
  have criterion :=
    selected_semantics_model_has_nonvacuous_satisfied_collapse_criterion.2.1
  have route :=
    selectedSemanticsContext
      |>.established_criterion_reconstructs_complete_route established
  have ordinary :=
    selectedSemanticsContext
      |>.applicable_route_and_satisfaction_realize_structural_collapse_explanation
        route criterion
  refine ⟨route, criterion, ordinary, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with
    ⟨_sourceConstraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.2.1

theorem selected_semantics_model_exhibits_nonvacuous_exact_collapse_criterion :
    selectedSemanticsModel.NonvacuousExactCollapseCriterionAt := by
  simp [CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    selectedSemanticsModel, selectedSemanticsContext, calculationModel]

theorem all_three_selected_collapse_indices_directly_change_nonvacuous_exact_criterion :
    selectedSemanticsModel.NonvacuousExactCollapseCriterionAt ∧
      ¬changedBackgroundModel.NonvacuousExactCollapseCriterionAt ∧
        ¬changedPerturbationModel.NonvacuousExactCollapseCriterionAt ∧
          ¬changedRegimeModel.NonvacuousExactCollapseCriterionAt := by
  simp [CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    changedBackgroundModel, changedPerturbationModel, changedRegimeModel,
    selectedSemanticsModel, selectedSemanticsContext, calculationModel]

theorem all_five_collapse_relations_directly_change_nonvacuous_exact_criterion :
    selectedSemanticsModel.NonvacuousExactCollapseCriterionAt ∧
      ¬changedBackgroundValidityModel.NonvacuousExactCollapseCriterionAt ∧
        ¬changedPerturbationRepresentationModel.NonvacuousExactCollapseCriterionAt ∧
          ¬changedExpansionGravityModel.NonvacuousExactCollapseCriterionAt ∧
            ¬changedCollapseCriterionModel.NonvacuousExactCollapseCriterionAt ∧
              ¬(changedGravitationalCollapseModel
                |>.NonvacuousExactCollapseCriterionAt) := by
  simp [CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    changedBackgroundValidityModel, changedPerturbationRepresentationModel,
    changedExpansionGravityModel, changedCollapseCriterionModel,
    changedGravitationalCollapseModel, selectedSemanticsModel,
    selectedSemanticsContext, calculationModel]

theorem all_eight_collapse_model_components_directly_change_nonvacuous_exact_criterion :
    (selectedSemanticsModel.NonvacuousExactCollapseCriterionAt ∧
      ¬changedBackgroundModel.NonvacuousExactCollapseCriterionAt ∧
        ¬changedPerturbationModel.NonvacuousExactCollapseCriterionAt ∧
          ¬changedRegimeModel.NonvacuousExactCollapseCriterionAt) ∧
      (selectedSemanticsModel.NonvacuousExactCollapseCriterionAt ∧
        ¬changedBackgroundValidityModel.NonvacuousExactCollapseCriterionAt ∧
          ¬changedPerturbationRepresentationModel.NonvacuousExactCollapseCriterionAt ∧
            ¬changedExpansionGravityModel.NonvacuousExactCollapseCriterionAt ∧
              ¬changedCollapseCriterionModel.NonvacuousExactCollapseCriterionAt ∧
                ¬(changedGravitationalCollapseModel
                  |>.NonvacuousExactCollapseCriterionAt)) :=
  ⟨all_three_selected_collapse_indices_directly_change_nonvacuous_exact_criterion,
    all_five_collapse_relations_directly_change_nonvacuous_exact_criterion⟩

theorem all_three_selected_collapse_indices_are_semantically_active :
    selectedSemanticsContext.CollapseCriterionRouteApplicableAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.CollapseSetupAt changedBackgroundModel) ∧
      (¬selectedSemanticsContext.CollapseSetupAt changedPerturbationModel) ∧
      ¬selectedSemanticsContext.CollapseSetupAt changedRegimeModel := by
  simp [CosmologicalPerturbationCollapseContext.CollapseCriterionRouteApplicableAt,
    CosmologicalPerturbationCollapseContext.CollapseSetupAt,
    CosmologicalPerturbationCollapseContext.CollapseCriterionCalculationAt,
    CosmologicalPerturbationCollapseContext.ExactCollapseCriterionAt,
    CosmologicalPerturbationCollapseContext.SelectedCosmologicalPerturbationCollapseSemanticsAt,
    changedBackgroundModel, changedPerturbationModel, changedRegimeModel,
    selectedSemanticsModel, selectedSemanticsContext, calculationModel]

theorem all_five_collapse_relations_change_route_used_semantics :
    selectedSemanticsContext.CollapseCriterionRouteApplicableAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.CollapseSetupAt
        changedBackgroundValidityModel) ∧
      (¬selectedSemanticsContext.CollapseSetupAt
        changedPerturbationRepresentationModel) ∧
      (¬selectedSemanticsContext.CollapseSetupAt
        changedExpansionGravityModel) ∧
      (¬selectedSemanticsContext.CollapseCriterionCalculationAt
        changedCollapseCriterionModel) ∧
      ¬selectedSemanticsContext.CollapseCriterionCalculationAt
        changedGravitationalCollapseModel := by
  simp [CosmologicalPerturbationCollapseContext.CollapseCriterionRouteApplicableAt,
    CosmologicalPerturbationCollapseContext.CollapseSetupAt,
    CosmologicalPerturbationCollapseContext.CollapseCriterionCalculationAt,
    CosmologicalPerturbationCollapseContext.ExactCollapseCriterionAt,
    CosmologicalPerturbationCollapseContext.SelectedCosmologicalPerturbationCollapseSemanticsAt,
    changedBackgroundValidityModel, changedPerturbationRepresentationModel,
    changedExpansionGravityModel, changedCollapseCriterionModel,
    changedGravitationalCollapseModel, selectedSemanticsModel,
    selectedSemanticsContext, calculationModel]

theorem selected_collapse_indices_and_relations_are_not_semantically_inert :
    selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedBackgroundModel) ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedPerturbationModel) ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedRegimeModel) ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedBackgroundValidityModel) ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedPerturbationRepresentationModel) ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedExpansionGravityModel) ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedCollapseCriterionModel) ∧
      (¬selectedSemanticsContext.SelectedCosmologicalPerturbationCollapseSemanticsAt
        changedGravitationalCollapseModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.background) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.perturbation) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    cases changed
  · intro selected
    have changed :=
      congrArg (fun model => model.backgroundModelValidAt false false) selected
    simp [changedBackgroundValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.perturbationRepresentedAt false false false)
        selected
    simp [changedPerturbationRepresentationModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.expansionAndGravityApplicableAt false false false)
        selected
    simp [changedExpansionGravityModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.collapseCriterionAt false false false) selected
    simp [changedCollapseCriterionModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.gravitationallyCollapsesAt false false false)
        selected
    simp [changedGravitationalCollapseModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed

inductive PhysicalCosmicCollapseBackground where
  | weinbergVacuumEnergyBackground
  | pressSchechterFriedmannGas
deriving DecidableEq

inductive PhysicalCosmicPerturbation where
  | vacuumBoundOverdensity
  | sphericalCondensingAggregate
  | subcriticalOverdensity
deriving DecidableEq

inductive PhysicalCosmicCollapseRegime where
  | vacuumEnergyStructureFormation
  | selfSimilarSphericalRecollapse
deriving DecidableEq

def physicalWeinbergCollapseContext :
    CosmologicalPerturbationCollapseContext
      PhysicalCosmicCollapseBackground PhysicalCosmicPerturbation
      PhysicalCosmicCollapseRegime where
  selectedBackground := .weinbergVacuumEnergyBackground
  selectedPerturbation := .vacuumBoundOverdensity
  selectedRegime := .vacuumEnergyStructureFormation
  backgroundModelValidAt := fun background regime =>
    match background, regime with
    | .weinbergVacuumEnergyBackground,
        .vacuumEnergyStructureFormation => True
    | .pressSchechterFriedmannGas,
        .selfSimilarSphericalRecollapse => True
    | _, _ => False
  perturbationRepresentedAt := fun perturbation background regime =>
    match perturbation, background, regime with
    | .vacuumBoundOverdensity, .weinbergVacuumEnergyBackground,
        .vacuumEnergyStructureFormation => True
    | .subcriticalOverdensity, .weinbergVacuumEnergyBackground,
        .vacuumEnergyStructureFormation => True
    | .sphericalCondensingAggregate, .pressSchechterFriedmannGas,
        .selfSimilarSphericalRecollapse => True
    | _, _, _ => False
  expansionAndGravityApplicableAt := fun perturbation background regime =>
    match perturbation, background, regime with
    | .vacuumBoundOverdensity, .weinbergVacuumEnergyBackground,
        .vacuumEnergyStructureFormation => True
    | .subcriticalOverdensity, .weinbergVacuumEnergyBackground,
        .vacuumEnergyStructureFormation => True
    | .sphericalCondensingAggregate, .pressSchechterFriedmannGas,
        .selfSimilarSphericalRecollapse => True
    | _, _, _ => False
  collapseCriterionAt := fun perturbation background regime =>
    match perturbation, background, regime with
    | .vacuumBoundOverdensity, .weinbergVacuumEnergyBackground,
        .vacuumEnergyStructureFormation => True
    | .sphericalCondensingAggregate, .pressSchechterFriedmannGas,
        .selfSimilarSphericalRecollapse => True
    | _, _, _ => False
  gravitationallyCollapsesAt := fun perturbation background regime =>
    match perturbation, background, regime with
    | .vacuumBoundOverdensity, .weinbergVacuumEnergyBackground,
        .vacuumEnergyStructureFormation => True
    | .sphericalCondensingAggregate, .pressSchechterFriedmannGas,
        .selfSimilarSphericalRecollapse => True
    | _, _, _ => False

def physicalWeinbergCollapseModel :=
  physicalWeinbergCollapseContext.calculationModel

def physicalSubcriticalExactCriterionContext :
    CosmologicalPerturbationCollapseContext
      PhysicalCosmicCollapseBackground PhysicalCosmicPerturbation
      PhysicalCosmicCollapseRegime :=
  { physicalWeinbergCollapseContext with
    selectedPerturbation := .subcriticalOverdensity }

def physicalSubcriticalExactCriterionModel :=
  physicalSubcriticalExactCriterionContext.calculationModel

def physicalCriterionWithoutDynamicalCollapseContext :=
  { physicalWeinbergCollapseContext with
    gravitationallyCollapsesAt := fun perturbation background regime =>
      match perturbation, background, regime with
      | .sphericalCondensingAggregate, .pressSchechterFriedmannGas,
          .selfSimilarSphericalRecollapse => True
      | _, _, _ => False }

def physicalCriterionWithoutDynamicalCollapseModel :=
  physicalCriterionWithoutDynamicalCollapseContext.calculationModel

def pressSchechterSphericalCollapseControlContext :
    CosmologicalPerturbationCollapseContext
      PhysicalCosmicCollapseBackground PhysicalCosmicPerturbation
      PhysicalCosmicCollapseRegime :=
  { physicalWeinbergCollapseContext with
    selectedBackground := .pressSchechterFriedmannGas
    selectedPerturbation := .sphericalCondensingAggregate
    selectedRegime := .selfSimilarSphericalRecollapse }

def pressSchechterSphericalCollapseControlModel :=
  pressSchechterSphericalCollapseControlContext.calculationModel

theorem
    cosmological_collapse_distinguishes_backgrounds_perturbations_thresholds_and_spherical_controls :
    physicalWeinbergCollapseModel.background ≠
        pressSchechterSphericalCollapseControlModel.background ∧
      physicalWeinbergCollapseModel.perturbation ≠
          pressSchechterSphericalCollapseControlModel.perturbation ∧
        physicalWeinbergCollapseModel.regime ≠
            pressSchechterSphericalCollapseControlModel.regime ∧
          physicalSubcriticalExactCriterionContext.EstablishedCollapseCriterionAt
              physicalSubcriticalExactCriterionModel ∧
            ¬physicalSubcriticalExactCriterionModel.gravitationallyCollapsesAt
                .subcriticalOverdensity .weinbergVacuumEnergyBackground
                  .vacuumEnergyStructureFormation ∧
              physicalCriterionWithoutDynamicalCollapseModel.collapseCriterionAt
                  .vacuumBoundOverdensity .weinbergVacuumEnergyBackground
                    .vacuumEnergyStructureFormation ∧
                ¬physicalCriterionWithoutDynamicalCollapseModel.gravitationallyCollapsesAt
                    .vacuumBoundOverdensity .weinbergVacuumEnergyBackground
                      .vacuumEnergyStructureFormation ∧
                  ¬physicalCriterionWithoutDynamicalCollapseModel.NonvacuousExactCollapseCriterionAt ∧
                    physicalWeinbergCollapseContext.EstablishedCollapseCriterionAt
                        physicalWeinbergCollapseModel ∧
                      pressSchechterSphericalCollapseControlContext.EstablishedCollapseCriterionAt
                          pressSchechterSphericalCollapseControlModel := by
  simp [physicalWeinbergCollapseModel,
    pressSchechterSphericalCollapseControlModel,
    physicalSubcriticalExactCriterionModel,
    physicalCriterionWithoutDynamicalCollapseModel,
    physicalWeinbergCollapseContext,
    pressSchechterSphericalCollapseControlContext,
    physicalSubcriticalExactCriterionContext,
    physicalCriterionWithoutDynamicalCollapseContext,
    EstablishedCollapseCriterionAt,
    SelectedCosmologicalPerturbationCollapseSetupAt,
    SelectedCosmologicalPerturbationCollapseSemanticsAt,
    ExactCollapseCriterionAt, CollapseSetupAt,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalCosmologicalCollapseSource where
  | pressSchechter1974SelfSimilarCondensation
  | weinberg1987PositiveVacuumBound
deriving DecidableEq, Repr

inductive PhysicalCosmicCollapseMechanism where
  | maximumVarianceGaussianCountingAndUnderdenseAccretion
  | nonlinearPositiveVacuumSphericalTurnaround
deriving DecidableEq, Repr

inductive PhysicalCosmicBackgroundRole where
  | expandingMatterDominatedFriedmannGas
  | flatPositiveVacuumMatterDominatedUniverse
  | negativeVacuumRecollapsingUniverse
deriving DecidableEq, Repr

inductive PhysicalCosmicPerturbationRole where
  | maximumVarianceLargeVolumeDensityContrast
  | orderedMinimumVarianceDensityContrast
  | earlyTimeSphericalVacuumOverdensity
  | unsupportedObserverMeasure
deriving DecidableEq, Repr

inductive PhysicalCosmicCollapseOutcome where
  | rawGaussianTailCount
  | accretionCompletedCollapsedMass
  | finiteNumericalBootstrap
  | positiveVacuumBoundStructure
  | vacuumPreventedTurnaround
deriving DecidableEq, Repr

inductive PhysicalCosmicInferenceRole where
  | gaussianTailPlusSeparateAccretionAccounting
  | finiteThousandBodyComparativeEvidence
  | nonlinearConditionalVacuumUpperBound
  | necessaryBoundStructureObserverCondition
  | derivedObserverProbabilityPrediction
deriving DecidableEq, Repr

inductive PhysicalCosmicDistributionRole where
  | centeredMaximumVarianceGaussian
  | earlyPerturbationStrengthEnvelope
  | conditionalIntrinsicVacuumPrior
  | derivedObserverWeightMeasure
deriving DecidableEq, Repr

inductive PhysicalCosmicCollapseScopeClaim where
  | gaussianMaximumVarianceCounting
  | separateUnderdenseAccretionMassAccounting
  | correctedOrderedCaseScaling
  | finiteComparativeNumericalBootstrapEvidence
  | approximateIsothermalSeedMassRequirement
  | exactNonlinearPositiveVacuumCollapseCoefficient
  | conditionalIndependentPerturbationEnvelope
  | necessaryBoundStructureAnthropicCondition
  | conditionalSmoothIntrinsicVacuumPrior
  | exactUniversalHaloMassFunction
  | rigorousBoundaryOverlapOrCloudAccounting
  | modernSphericalCollapseThresholdDerivedInOriginal
  | infiniteParticleNumericalConvergenceProved
  | exactGalaxySeedOriginExplained
  | orderedCaseRetractedScalingEstablished
  | linearEstimateEqualsNonlinearCollapseBound
  | anthropicUpperBoundPredictsObservedVacuumDensity
  | observerProbabilityMeasureDerived
  | uniqueIntrinsicVacuumPriorDerived
  | negativeVacuumOrRecollapsingCasesCovered
  | boundStructureSufficesForObservers
deriving DecidableEq, Repr

structure PhysicalSourceCosmologicalCollapseReadout where
  source : PhysicalCosmologicalCollapseSource
  mechanism : PhysicalCosmicCollapseMechanism
  model :
    CosmologicalPerturbationCollapseModel
      PhysicalCosmicCollapseBackground PhysicalCosmicPerturbation
        PhysicalCosmicCollapseRegime
  backgroundRole : PhysicalCosmicBackgroundRole
  perturbationRole : PhysicalCosmicPerturbationRole
  comparisonPerturbationRole : PhysicalCosmicPerturbationRole
  collapsedOutcome : PhysicalCosmicCollapseOutcome
  comparisonOutcome : PhysicalCosmicCollapseOutcome
  inferenceRole : PhysicalCosmicInferenceRole
  primaryDistributionRole : PhysicalCosmicDistributionRole
  comparisonDistributionRole : PhysicalCosmicDistributionRole
  spatialDimensionValue : Nat
  maximumVarianceParticleCount : Nat
  orderedParticleCount : Nat
  selectedVolumeValue : Real
  selectedMassValue : Real
  meanMatterDensityValue : Real
  selectedMassVarianceValue : Real
  variancePerVolumeValue : Real
  varianceSigmaValue : Real
  densityContrastWidthValue : Real
  positiveDensityContrastValue : Real
  negativeDensityContrastValue : Real
  gaussianDensityAtPositiveContrastValue : Real
  gaussianDensityAtNegativeContrastValue : Real
  gaussianDensityAtZeroValue : Real
  initialExpansionScaleValue : Real
  laterExpansionScaleValue : Real
  originalSphericalCollapseThresholdValue : Real
  complementaryErrorFunctionValue : Real
  rawGaussianTailFractionValue : Real
  accretionMassAccountingFactorValue : Real
  completedCollapsedMassFractionValue : Real
  differentiatedTailValue : Real
  selectedSpectrumNumberDensityValue : Real
  condensationFinderOverdensityValue : Real
  selectedFinderOverlapRatioValue : Real
  finderOverlapStoppingRatioValue : Real
  linearPredictedOrderedGrowthValue : Real
  numericalOrderedBootstrapGrowthValue : Real
  initialIsothermalSeedMassSolarValue : Real
  galaxySeedMassSolarValue : Real
  cosmologicalConstantValue : Real
  vacuumEnergyDensityValue : Real
  earlyPerturbationStrengthValue : Real
  maximumPerturbationStrengthValue : Real
  minimumPerturbedMatterDensityValue : Real
  minimumFriedmannRightHandSideValue : Real
  positiveCurvatureIncrementValue : Real
  nonlinearCollapseNumeratorValue : Real
  nonlinearCollapseDenominatorValue : Real
  rejectedLinearCoefficientNumeratorValue : Real
  rejectedLinearCoefficientDenominatorValue : Real
  nonlinearVacuumUpperBoundValue : Real
  rejectedLinearVacuumUpperBoundValue : Real
  linearOnlyAdmittedVacuumDensityValue : Real
  presentMatterDensityValue : Real
  quasarEmpiricalLowerBoundFactorValue : Real
  observationalVacuumDensityValue : Real
  minimumStarFormingBoundMassValue : Real
  selectedGravitationallyBoundMassValue : Real
  independentRandomPositionsAssumed : Bool
  gaussianLargeVolumeApproximationAssumed : Bool
  maximumVarianceScalingRetained : Bool
  rawTailAndAccretionDistinguished : Bool
  underdenseAccretionAssumed : Bool
  boundaryOverlapErrorControlledExactly : Bool
  spectrumShapePreservedByAccretionAssumed : Bool
  selfSimilarMomentReproductionRetained : Bool
  orderedCaseAnalyticScalingRetracted : Bool
  correctedOrderedCaseScalingRetained : Bool
  finiteNumericalEvidenceOnly : Bool
  numericalBootstrapTentative : Bool
  numericalInfiniteParticleConvergenceEstablished : Bool
  isothermalSeedMassApproximate : Bool
  seedOriginExplained : Bool
  modernUniversalHaloMassFunctionEstablished : Bool
  modernCollapseThresholdDerived : Bool
  flatBackgroundAssumed : Bool
  positiveVacuumEnergyAssumed : Bool
  matterDominatedSinceRecombinationAssumed : Bool
  earlyGrowingPerturbationBranchAssumed : Bool
  vacuumIndependentPerturbationEnvelopeAssumed : Bool
  nonlinearSphericalCalculationRetained : Bool
  rejectedLinearEstimateDistinguished : Bool
  boundStructureNecessaryForObservers : Bool
  boundStructureSufficientForObservers : Bool
  vacuumIrrelevantAfterBoundFormationAssumed : Bool
  intrinsicVacuumPriorSmoothAssumed : Bool
  intrinsicVacuumPriorDerived : Bool
  nearBoundLikelihoodConditionalOnPrior : Bool
  observerProbabilityMeasureDerived : Bool
  observationalVacuumDensityPredictedByBound : Bool
  negativeVacuumCasesAnalyzed : Bool
  recollapsingCosmologiesAnalyzed : Bool

noncomputable section

def physicalPressSchechter1974CondensationReadout :
    PhysicalSourceCosmologicalCollapseReadout where
  source := .pressSchechter1974SelfSimilarCondensation
  mechanism := .maximumVarianceGaussianCountingAndUnderdenseAccretion
  model := pressSchechterSphericalCollapseControlModel
  backgroundRole := .expandingMatterDominatedFriedmannGas
  perturbationRole := .maximumVarianceLargeVolumeDensityContrast
  comparisonPerturbationRole := .orderedMinimumVarianceDensityContrast
  collapsedOutcome := .rawGaussianTailCount
  comparisonOutcome := .accretionCompletedCollapsedMass
  inferenceRole := .gaussianTailPlusSeparateAccretionAccounting
  primaryDistributionRole := .centeredMaximumVarianceGaussian
  comparisonDistributionRole := .earlyPerturbationStrengthEnvelope
  spatialDimensionValue := 3
  maximumVarianceParticleCount := 1000
  orderedParticleCount := 1000
  selectedVolumeValue := 4
  selectedMassValue := 4
  meanMatterDensityValue := 1
  selectedMassVarianceValue := 4
  variancePerVolumeValue := 1
  varianceSigmaValue := 1
  densityContrastWidthValue := 1 / 2
  positiveDensityContrastValue := 1 / 2
  negativeDensityContrastValue := -(1 / 2)
  gaussianDensityAtPositiveContrastValue := 1
  gaussianDensityAtNegativeContrastValue := 1
  gaussianDensityAtZeroValue := 2
  initialExpansionScaleValue := 1
  laterExpansionScaleValue := 2
  originalSphericalCollapseThresholdValue := 1 / 2
  complementaryErrorFunctionValue := 1 / 2
  rawGaussianTailFractionValue := 1 / 4
  accretionMassAccountingFactorValue := 2
  completedCollapsedMassFractionValue := 1 / 2
  differentiatedTailValue := 1
  selectedSpectrumNumberDensityValue := 1 / 16
  condensationFinderOverdensityValue := 10
  selectedFinderOverlapRatioValue := 1
  finderOverlapStoppingRatioValue := 6 / 5
  linearPredictedOrderedGrowthValue := 1
  numericalOrderedBootstrapGrowthValue := 2
  initialIsothermalSeedMassSolarValue := 30000000
  galaxySeedMassSolarValue := 100000000000
  cosmologicalConstantValue := 0
  vacuumEnergyDensityValue := 0
  earlyPerturbationStrengthValue := 0
  maximumPerturbationStrengthValue := 0
  minimumPerturbedMatterDensityValue := 0
  minimumFriedmannRightHandSideValue := 0
  positiveCurvatureIncrementValue := 0
  nonlinearCollapseNumeratorValue := 0
  nonlinearCollapseDenominatorValue := 1
  rejectedLinearCoefficientNumeratorValue := 0
  rejectedLinearCoefficientDenominatorValue := 1
  nonlinearVacuumUpperBoundValue := 0
  rejectedLinearVacuumUpperBoundValue := 0
  linearOnlyAdmittedVacuumDensityValue := 0
  presentMatterDensityValue := 1
  quasarEmpiricalLowerBoundFactorValue := 0
  observationalVacuumDensityValue := 0
  minimumStarFormingBoundMassValue := 0
  selectedGravitationallyBoundMassValue := 0
  independentRandomPositionsAssumed := true
  gaussianLargeVolumeApproximationAssumed := true
  maximumVarianceScalingRetained := true
  rawTailAndAccretionDistinguished := true
  underdenseAccretionAssumed := true
  boundaryOverlapErrorControlledExactly := false
  spectrumShapePreservedByAccretionAssumed := true
  selfSimilarMomentReproductionRetained := true
  orderedCaseAnalyticScalingRetracted := true
  correctedOrderedCaseScalingRetained := true
  finiteNumericalEvidenceOnly := true
  numericalBootstrapTentative := true
  numericalInfiniteParticleConvergenceEstablished := false
  isothermalSeedMassApproximate := true
  seedOriginExplained := false
  modernUniversalHaloMassFunctionEstablished := false
  modernCollapseThresholdDerived := false
  flatBackgroundAssumed := false
  positiveVacuumEnergyAssumed := false
  matterDominatedSinceRecombinationAssumed := true
  earlyGrowingPerturbationBranchAssumed := false
  vacuumIndependentPerturbationEnvelopeAssumed := false
  nonlinearSphericalCalculationRetained := true
  rejectedLinearEstimateDistinguished := false
  boundStructureNecessaryForObservers := false
  boundStructureSufficientForObservers := false
  vacuumIrrelevantAfterBoundFormationAssumed := false
  intrinsicVacuumPriorSmoothAssumed := false
  intrinsicVacuumPriorDerived := false
  nearBoundLikelihoodConditionalOnPrior := false
  observerProbabilityMeasureDerived := false
  observationalVacuumDensityPredictedByBound := false
  negativeVacuumCasesAnalyzed := false
  recollapsingCosmologiesAnalyzed := false

def physicalWeinberg1987ConditionalVacuumBoundReadout :
    PhysicalSourceCosmologicalCollapseReadout :=
  { physicalPressSchechter1974CondensationReadout with
      source := .weinberg1987PositiveVacuumBound
      mechanism := .nonlinearPositiveVacuumSphericalTurnaround
      model := physicalWeinbergCollapseModel
      backgroundRole := .flatPositiveVacuumMatterDominatedUniverse
      perturbationRole := .earlyTimeSphericalVacuumOverdensity
      comparisonPerturbationRole := .unsupportedObserverMeasure
      collapsedOutcome := .positiveVacuumBoundStructure
      comparisonOutcome := .vacuumPreventedTurnaround
      inferenceRole := .necessaryBoundStructureObserverCondition
      primaryDistributionRole := .earlyPerturbationStrengthEnvelope
      comparisonDistributionRole := .conditionalIntrinsicVacuumPrior
      maximumVarianceParticleCount := 0
      orderedParticleCount := 0
      selectedVolumeValue := 1
      selectedMassValue := 1
      meanMatterDensityValue := 1
      selectedMassVarianceValue := 0
      variancePerVolumeValue := 0
      varianceSigmaValue := 0
      densityContrastWidthValue := 0
      positiveDensityContrastValue := 0
      negativeDensityContrastValue := 0
      gaussianDensityAtPositiveContrastValue := 0
      gaussianDensityAtNegativeContrastValue := 0
      gaussianDensityAtZeroValue := 0
      initialExpansionScaleValue := 0
      laterExpansionScaleValue := 0
      originalSphericalCollapseThresholdValue := 0
      complementaryErrorFunctionValue := 0
      rawGaussianTailFractionValue := 0
      accretionMassAccountingFactorValue := 0
      completedCollapsedMassFractionValue := 0
      differentiatedTailValue := 0
      selectedSpectrumNumberDensityValue := 0
      condensationFinderOverdensityValue := 0
      selectedFinderOverlapRatioValue := 0
      finderOverlapStoppingRatioValue := 0
      linearPredictedOrderedGrowthValue := 0
      numericalOrderedBootstrapGrowthValue := 0
      initialIsothermalSeedMassSolarValue := 0
      galaxySeedMassSolarValue := 0
      cosmologicalConstantValue := 100
      vacuumEnergyDensityValue := 100
      earlyPerturbationStrengthValue := 7290
      maximumPerturbationStrengthValue := 7290
      minimumPerturbedMatterDensityValue := 200
      minimumFriedmannRightHandSideValue := 1
      positiveCurvatureIncrementValue := 2
      nonlinearCollapseNumeratorValue := 500
      nonlinearCollapseDenominatorValue := 729
      rejectedLinearCoefficientNumeratorValue := 297
      rejectedLinearCoefficientDenominatorValue := 100
      nonlinearVacuumUpperBoundValue := 5000
      rejectedLinearVacuumUpperBoundValue := 216513 / 10
      linearOnlyAdmittedVacuumDensityValue := 10000
      presentMatterDensityValue := 1
      quasarEmpiricalLowerBoundFactorValue := 550
      observationalVacuumDensityValue := 1
      minimumStarFormingBoundMassValue := 10
      selectedGravitationallyBoundMassValue := 100
      independentRandomPositionsAssumed := false
      gaussianLargeVolumeApproximationAssumed := false
      maximumVarianceScalingRetained := false
      rawTailAndAccretionDistinguished := false
      underdenseAccretionAssumed := false
      boundaryOverlapErrorControlledExactly := false
      spectrumShapePreservedByAccretionAssumed := false
      selfSimilarMomentReproductionRetained := false
      orderedCaseAnalyticScalingRetracted := false
      correctedOrderedCaseScalingRetained := false
      finiteNumericalEvidenceOnly := false
      numericalBootstrapTentative := false
      numericalInfiniteParticleConvergenceEstablished := false
      isothermalSeedMassApproximate := false
      seedOriginExplained := false
      modernUniversalHaloMassFunctionEstablished := false
      modernCollapseThresholdDerived := false
      flatBackgroundAssumed := true
      positiveVacuumEnergyAssumed := true
      matterDominatedSinceRecombinationAssumed := true
      earlyGrowingPerturbationBranchAssumed := true
      vacuumIndependentPerturbationEnvelopeAssumed := true
      nonlinearSphericalCalculationRetained := true
      rejectedLinearEstimateDistinguished := true
      boundStructureNecessaryForObservers := true
      boundStructureSufficientForObservers := false
      vacuumIrrelevantAfterBoundFormationAssumed := true
      intrinsicVacuumPriorSmoothAssumed := true
      intrinsicVacuumPriorDerived := false
      nearBoundLikelihoodConditionalOnPrior := true
      observerProbabilityMeasureDerived := false
      observationalVacuumDensityPredictedByBound := false
      negativeVacuumCasesAnalyzed := false
      recollapsingCosmologiesAnalyzed := false }

def PhysicalPressSchechterMaximumVarianceCountingAt
    (readout : PhysicalSourceCosmologicalCollapseReadout) : Prop :=
  readout.source = .pressSchechter1974SelfSimilarCondensation ∧
    readout.mechanism =
        .maximumVarianceGaussianCountingAndUnderdenseAccretion ∧
      readout.model.NonvacuousExactCollapseCriterionAt ∧
        readout.model.background = .pressSchechterFriedmannGas ∧
          readout.backgroundRole = .expandingMatterDominatedFriedmannGas ∧
            readout.perturbationRole =
                .maximumVarianceLargeVolumeDensityContrast ∧
              readout.primaryDistributionRole =
                  .centeredMaximumVarianceGaussian ∧
                readout.spatialDimensionValue = 3 ∧
                  0 < readout.selectedVolumeValue ∧
                    0 < readout.meanMatterDensityValue ∧
                      readout.selectedMassValue =
                          readout.meanMatterDensityValue *
                            readout.selectedVolumeValue ∧
                        readout.selectedMassVarianceValue =
                            readout.variancePerVolumeValue *
                              readout.selectedVolumeValue ∧
                          readout.varianceSigmaValue ^ 2 =
                              readout.variancePerVolumeValue ∧
                            0 < readout.densityContrastWidthValue ∧
                              readout.densityContrastWidthValue ^ 2 *
                                  readout.selectedMassValue ^ 2 =
                                readout.selectedMassVarianceValue ∧
                                readout.negativeDensityContrastValue =
                                    -readout.positiveDensityContrastValue ∧
                                  readout.gaussianDensityAtNegativeContrastValue =
                                      readout.gaussianDensityAtPositiveContrastValue ∧
                                    readout.gaussianDensityAtPositiveContrastValue <
                                      readout.gaussianDensityAtZeroValue ∧
                                      readout.independentRandomPositionsAssumed = true ∧
                                        readout.gaussianLargeVolumeApproximationAssumed = true ∧
                                          readout.maximumVarianceScalingRetained = true

def PhysicalPressSchechterAccretionCompletedSpectrumAt
    (readout : PhysicalSourceCosmologicalCollapseReadout) : Prop :=
  PhysicalPressSchechterMaximumVarianceCountingAt readout ∧
    0 < readout.initialExpansionScaleValue ∧
      readout.initialExpansionScaleValue < readout.laterExpansionScaleValue ∧
        readout.originalSphericalCollapseThresholdValue =
            readout.initialExpansionScaleValue /
              readout.laterExpansionScaleValue ∧
          readout.rawGaussianTailFractionValue =
              (1 / 2 : Real) * readout.complementaryErrorFunctionValue ∧
            0 < readout.rawGaussianTailFractionValue ∧
              readout.rawGaussianTailFractionValue <
                  readout.completedCollapsedMassFractionValue ∧
                readout.accretionMassAccountingFactorValue = 2 ∧
                  readout.completedCollapsedMassFractionValue =
                      readout.accretionMassAccountingFactorValue *
                        readout.rawGaussianTailFractionValue ∧
                    readout.completedCollapsedMassFractionValue ≤ 1 ∧
                      readout.selectedSpectrumNumberDensityValue =
                        (2 / readout.selectedMassValue) *
                          readout.meanMatterDensityValue *
                            (readout.initialExpansionScaleValue /
                              readout.laterExpansionScaleValue) ^ 3 *
                                readout.differentiatedTailValue ∧
                        readout.collapsedOutcome = .rawGaussianTailCount ∧
                          readout.comparisonOutcome =
                              .accretionCompletedCollapsedMass ∧
                            readout.inferenceRole =
                                .gaussianTailPlusSeparateAccretionAccounting ∧
                              readout.rawTailAndAccretionDistinguished = true ∧
                                readout.underdenseAccretionAssumed = true ∧
                                  readout.spectrumShapePreservedByAccretionAssumed =
                                      true ∧
                                    readout.boundaryOverlapErrorControlledExactly =
                                      false

def PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt
    (readout : PhysicalSourceCosmologicalCollapseReadout) : Prop :=
  PhysicalPressSchechterAccretionCompletedSpectrumAt readout ∧
    readout.comparisonPerturbationRole =
        .orderedMinimumVarianceDensityContrast ∧
      readout.maximumVarianceParticleCount = 1000 ∧
        readout.orderedParticleCount = 1000 ∧
          readout.condensationFinderOverdensityValue = 10 ∧
            readout.selectedFinderOverlapRatioValue <
                readout.finderOverlapStoppingRatioValue ∧
              readout.finderOverlapStoppingRatioValue = (6 / 5 : Real) ∧
                readout.linearPredictedOrderedGrowthValue <
                    readout.numericalOrderedBootstrapGrowthValue ∧
                  readout.initialIsothermalSeedMassSolarValue = 30000000 ∧
                    readout.initialIsothermalSeedMassSolarValue <
                        readout.galaxySeedMassSolarValue ∧
                      readout.selfSimilarMomentReproductionRetained = true ∧
                        readout.orderedCaseAnalyticScalingRetracted = true ∧
                          readout.correctedOrderedCaseScalingRetained = true ∧
                            readout.finiteNumericalEvidenceOnly = true ∧
                              readout.numericalBootstrapTentative = true ∧
                                readout.numericalInfiniteParticleConvergenceEstablished =
                                    false ∧
                                  readout.isothermalSeedMassApproximate = true ∧
                                    readout.seedOriginExplained = false ∧
                                      readout.modernUniversalHaloMassFunctionEstablished =
                                          false ∧
                                        readout.modernCollapseThresholdDerived = false

def PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt
    (readout : PhysicalSourceCosmologicalCollapseReadout) : Prop :=
  readout.source = .weinberg1987PositiveVacuumBound ∧
    readout.mechanism = .nonlinearPositiveVacuumSphericalTurnaround ∧
      readout.model.NonvacuousExactCollapseCriterionAt ∧
        readout.model.background = .weinbergVacuumEnergyBackground ∧
          readout.backgroundRole = .flatPositiveVacuumMatterDominatedUniverse ∧
            readout.perturbationRole = .earlyTimeSphericalVacuumOverdensity ∧
              0 < readout.vacuumEnergyDensityValue ∧
                0 < readout.earlyPerturbationStrengthValue ∧
                  readout.minimumPerturbedMatterDensityValue =
                      2 * readout.vacuumEnergyDensityValue ∧
                    readout.minimumFriedmannRightHandSideValue <
                        readout.positiveCurvatureIncrementValue ∧
                      readout.nonlinearCollapseNumeratorValue = 500 ∧
                        readout.nonlinearCollapseDenominatorValue = 729 ∧
                          readout.nonlinearVacuumUpperBoundValue =
                            (readout.nonlinearCollapseNumeratorValue /
                              readout.nonlinearCollapseDenominatorValue) *
                                readout.earlyPerturbationStrengthValue ∧
                            readout.vacuumEnergyDensityValue <
                                readout.nonlinearVacuumUpperBoundValue ∧
                              readout.flatBackgroundAssumed = true ∧
                                readout.positiveVacuumEnergyAssumed = true ∧
                                  readout.matterDominatedSinceRecombinationAssumed =
                                      true ∧
                                    readout.earlyGrowingPerturbationBranchAssumed =
                                        true ∧
                                      readout.nonlinearSphericalCalculationRetained =
                                        true

def PhysicalWeinbergConditionalAnthropicEnvelopeAt
    (readout : PhysicalSourceCosmologicalCollapseReadout) : Prop :=
  PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt readout ∧
    readout.primaryDistributionRole = .earlyPerturbationStrengthEnvelope ∧
      readout.comparisonDistributionRole = .conditionalIntrinsicVacuumPrior ∧
        readout.earlyPerturbationStrengthValue ≤
            readout.maximumPerturbationStrengthValue ∧
          readout.nonlinearVacuumUpperBoundValue ≤
              (readout.nonlinearCollapseNumeratorValue /
                readout.nonlinearCollapseDenominatorValue) *
                  readout.maximumPerturbationStrengthValue ∧
            readout.presentMatterDensityValue > 0 ∧
              readout.quasarEmpiricalLowerBoundFactorValue = 550 ∧
                readout.quasarEmpiricalLowerBoundFactorValue *
                    readout.presentMatterDensityValue <
                  readout.nonlinearVacuumUpperBoundValue ∧
                  readout.minimumStarFormingBoundMassValue <
                      readout.selectedGravitationallyBoundMassValue ∧
                    readout.inferenceRole =
                        .necessaryBoundStructureObserverCondition ∧
                      readout.vacuumIndependentPerturbationEnvelopeAssumed =
                          true ∧
                        readout.boundStructureNecessaryForObservers = true ∧
                          readout.boundStructureSufficientForObservers = false ∧
                            readout.vacuumIrrelevantAfterBoundFormationAssumed =
                                true ∧
                              readout.intrinsicVacuumPriorSmoothAssumed = true ∧
                                readout.intrinsicVacuumPriorDerived = false ∧
                                  readout.nearBoundLikelihoodConditionalOnPrior =
                                      true ∧
                                    readout.observerProbabilityMeasureDerived =
                                      false

def PhysicalWeinbergRejectedLinearAndObservationalScopeAt
    (readout : PhysicalSourceCosmologicalCollapseReadout) : Prop :=
  PhysicalWeinbergConditionalAnthropicEnvelopeAt readout ∧
    readout.rejectedLinearCoefficientNumeratorValue = 297 ∧
      readout.rejectedLinearCoefficientDenominatorValue = 100 ∧
        readout.rejectedLinearVacuumUpperBoundValue =
            (readout.rejectedLinearCoefficientNumeratorValue /
              readout.rejectedLinearCoefficientDenominatorValue) *
                readout.earlyPerturbationStrengthValue ∧
          readout.nonlinearVacuumUpperBoundValue <
              readout.linearOnlyAdmittedVacuumDensityValue ∧
            readout.linearOnlyAdmittedVacuumDensityValue <
                readout.rejectedLinearVacuumUpperBoundValue ∧
              readout.observationalVacuumDensityValue <
                  readout.vacuumEnergyDensityValue ∧
                readout.vacuumEnergyDensityValue <
                    readout.nonlinearVacuumUpperBoundValue ∧
                  readout.rejectedLinearEstimateDistinguished = true ∧
                    readout.observationalVacuumDensityPredictedByBound =
                        false ∧
                      readout.negativeVacuumCasesAnalyzed = false ∧
                        readout.recollapsingCosmologiesAnalyzed = false

def physicalPressSchechterRawTailWithoutAccretionControl :=
  { physicalPressSchechter1974CondensationReadout with
      completedCollapsedMassFractionValue := 1 / 4 }

def physicalPressSchechterErasedAccretionFactorControl :=
  { physicalPressSchechter1974CondensationReadout with
      accretionMassAccountingFactorValue := 1 }

def physicalPressSchechterModernThresholdInsertedControl :=
  { physicalPressSchechter1974CondensationReadout with
      originalSphericalCollapseThresholdValue := 1686 / 1000 }

def physicalPressSchechterGaussianSymmetryErasedControl :=
  { physicalPressSchechter1974CondensationReadout with
      gaussianDensityAtNegativeContrastValue := 2 }

def physicalPressSchechterVarianceVolumeScalingErasedControl :=
  { physicalPressSchechter1974CondensationReadout with
      selectedMassVarianceValue := 2 }

def physicalPressSchechterOrderedCorrectionRetractedControl :=
  { physicalPressSchechter1974CondensationReadout with
      orderedCaseAnalyticScalingRetracted := false }

def physicalPressSchechterExactOverlapClaimedControl :=
  { physicalPressSchechter1974CondensationReadout with
      boundaryOverlapErrorControlledExactly := true }

def physicalPressSchechterInfiniteSimulationClaimedControl :=
  { physicalPressSchechter1974CondensationReadout with
      numericalInfiniteParticleConvergenceEstablished := true }

def physicalPressSchechterSeedOriginExplainedControl :=
  { physicalPressSchechter1974CondensationReadout with
      seedOriginExplained := true }

def physicalWeinbergWrongLinearCoefficientControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      nonlinearCollapseNumeratorValue := 297
      nonlinearCollapseDenominatorValue := 100 }

def physicalWeinbergVacuumTurnaroundMinimumErasedControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      minimumPerturbedMatterDensityValue := 100 }

def physicalWeinbergMissingVacuumIndependentEnvelopeControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      vacuumIndependentPerturbationEnvelopeAssumed := false }

def physicalWeinbergPerturbationAndPriorConflatedControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      comparisonDistributionRole := .earlyPerturbationStrengthEnvelope }

def physicalWeinbergObserverMeasureClaimedControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      observerProbabilityMeasureDerived := true }

def physicalWeinbergObserversMadeSufficientControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      boundStructureSufficientForObservers := true }

def physicalWeinbergObservedVacuumPredictedControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      observationalVacuumDensityPredictedByBound := true }

def physicalWeinbergNegativeVacuumIncludedControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      negativeVacuumCasesAnalyzed := true }

def physicalWeinbergRecollapsingUniverseIncludedControl :=
  { physicalWeinberg1987ConditionalVacuumBoundReadout with
      recollapsingCosmologiesAnalyzed := true }

def physicalCosmologicalCollapsePossibility :
    PossibilityStatusContext
      PhysicalCosmicCollapseScopeClaim PhysicalCosmologicalCollapseSource where
  consideredPossibleAt claim source :=
    match claim, source with
    | .exactUniversalHaloMassFunction,
        .pressSchechter1974SelfSimilarCondensation => True
    | .rigorousBoundaryOverlapOrCloudAccounting,
        .pressSchechter1974SelfSimilarCondensation => True
    | .infiniteParticleNumericalConvergenceProved,
        .pressSchechter1974SelfSimilarCondensation => True
    | .exactGalaxySeedOriginExplained,
        .pressSchechter1974SelfSimilarCondensation => True
    | .anthropicUpperBoundPredictsObservedVacuumDensity,
        .weinberg1987PositiveVacuumBound => True
    | .observerProbabilityMeasureDerived,
        .weinberg1987PositiveVacuumBound => True
    | .uniqueIntrinsicVacuumPriorDerived,
        .weinberg1987PositiveVacuumBound => True
    | .negativeVacuumOrRecollapsingCasesCovered,
        .weinberg1987PositiveVacuumBound => True
    | _, _ => False

def physicalCosmologicalCollapseEstablishment :
    EstablishmentStatusContext
      PhysicalCosmicCollapseScopeClaim PhysicalCosmologicalCollapseSource where
  establishedAt claim source :=
    match claim, source with
    | .gaussianMaximumVarianceCounting,
        .pressSchechter1974SelfSimilarCondensation => True
    | .separateUnderdenseAccretionMassAccounting,
        .pressSchechter1974SelfSimilarCondensation => True
    | .correctedOrderedCaseScaling,
        .pressSchechter1974SelfSimilarCondensation => True
    | .finiteComparativeNumericalBootstrapEvidence,
        .pressSchechter1974SelfSimilarCondensation => True
    | .approximateIsothermalSeedMassRequirement,
        .pressSchechter1974SelfSimilarCondensation => True
    | .exactNonlinearPositiveVacuumCollapseCoefficient,
        .weinberg1987PositiveVacuumBound => True
    | .conditionalIndependentPerturbationEnvelope,
        .weinberg1987PositiveVacuumBound => True
    | .necessaryBoundStructureAnthropicCondition,
        .weinberg1987PositiveVacuumBound => True
    | .conditionalSmoothIntrinsicVacuumPrior,
        .weinberg1987PositiveVacuumBound => True
    | _, _ => False

theorem physical_press_schechter_maximum_variance_gaussian_counting_is_nonvacuous :
    PhysicalPressSchechterMaximumVarianceCountingAt
        physicalPressSchechter1974CondensationReadout ∧
      physicalPressSchechter1974CondensationReadout.selectedMassVarianceValue = 4 := by
  norm_num [PhysicalPressSchechterMaximumVarianceCountingAt,
    physicalPressSchechter1974CondensationReadout,
    pressSchechterSphericalCollapseControlModel,
    pressSchechterSphericalCollapseControlContext,
    physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]
  aesop

theorem physical_press_schechter_separate_accretion_and_spectrum_are_nonvacuous :
    PhysicalPressSchechterAccretionCompletedSpectrumAt
        physicalPressSchechter1974CondensationReadout ∧
      physicalPressSchechter1974CondensationReadout.completedCollapsedMassFractionValue =
        2 * physicalPressSchechter1974CondensationReadout.rawGaussianTailFractionValue := by
  norm_num [PhysicalPressSchechterAccretionCompletedSpectrumAt,
    PhysicalPressSchechterMaximumVarianceCountingAt,
    physicalPressSchechter1974CondensationReadout,
    pressSchechterSphericalCollapseControlModel,
    pressSchechterSphericalCollapseControlContext,
    physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]
  aesop

theorem physical_press_schechter_finite_bootstrap_and_approximate_seed_are_nonvacuous :
    PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt
        physicalPressSchechter1974CondensationReadout ∧
      physicalPressSchechter1974CondensationReadout.maximumVarianceParticleCount =
        1000 ∧
        physicalPressSchechter1974CondensationReadout.orderedParticleCount =
          1000 := by
  norm_num [PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt,
    PhysicalPressSchechterAccretionCompletedSpectrumAt,
    PhysicalPressSchechterMaximumVarianceCountingAt,
    physicalPressSchechter1974CondensationReadout,
    pressSchechterSphericalCollapseControlModel,
    pressSchechterSphericalCollapseControlContext,
    physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]
  aesop

theorem physical_weinberg_nonlinear_positive_vacuum_turnaround_is_nonvacuous :
    PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt
        physicalWeinberg1987ConditionalVacuumBoundReadout ∧
      physicalWeinberg1987ConditionalVacuumBoundReadout.nonlinearVacuumUpperBoundValue =
        5000 := by
  norm_num [PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout,
    physicalWeinbergCollapseModel, physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]
  aesop

theorem physical_weinberg_conditional_anthropic_envelope_is_nonvacuous :
    PhysicalWeinbergConditionalAnthropicEnvelopeAt
        physicalWeinberg1987ConditionalVacuumBoundReadout ∧
      physicalWeinberg1987ConditionalVacuumBoundReadout.observerProbabilityMeasureDerived =
        false := by
  norm_num [PhysicalWeinbergConditionalAnthropicEnvelopeAt,
    PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout,
    physicalWeinbergCollapseModel, physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]
  aesop

theorem physical_weinberg_rejected_linear_estimate_and_observational_scope_are_nonvacuous :
    PhysicalWeinbergRejectedLinearAndObservationalScopeAt
        physicalWeinberg1987ConditionalVacuumBoundReadout ∧
      physicalWeinberg1987ConditionalVacuumBoundReadout.nonlinearVacuumUpperBoundValue <
        physicalWeinberg1987ConditionalVacuumBoundReadout.rejectedLinearVacuumUpperBoundValue := by
  norm_num [PhysicalWeinbergRejectedLinearAndObservationalScopeAt,
    PhysicalWeinbergConditionalAnthropicEnvelopeAt,
    PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout,
    physicalWeinbergCollapseModel, physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]
  aesop

theorem press_schechter_gaussian_tail_does_not_supply_underdense_accretion :
    PhysicalPressSchechterMaximumVarianceCountingAt
        physicalPressSchechterRawTailWithoutAccretionControl ∧
      ¬PhysicalPressSchechterAccretionCompletedSpectrumAt
        physicalPressSchechterRawTailWithoutAccretionControl := by
  norm_num [PhysicalPressSchechterMaximumVarianceCountingAt,
    PhysicalPressSchechterAccretionCompletedSpectrumAt,
    physicalPressSchechterRawTailWithoutAccretionControl,
    physicalPressSchechter1974CondensationReadout,
    pressSchechterSphericalCollapseControlModel,
    pressSchechterSphericalCollapseControlContext,
    physicalWeinbergCollapseContext,
    CosmologicalPerturbationCollapseModel.NonvacuousExactCollapseCriterionAt,
    calculationModel]
  aesop

theorem press_schechter_accretion_factor_cannot_be_erased :
    ¬PhysicalPressSchechterAccretionCompletedSpectrumAt
      physicalPressSchechterErasedAccretionFactorControl := by
  norm_num [PhysicalPressSchechterAccretionCompletedSpectrumAt,
    physicalPressSchechterErasedAccretionFactorControl,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_original_threshold_is_not_modern_delta_c :
    physicalPressSchechter1974CondensationReadout.originalSphericalCollapseThresholdValue =
        physicalPressSchechter1974CondensationReadout.initialExpansionScaleValue /
          physicalPressSchechter1974CondensationReadout.laterExpansionScaleValue ∧
      ¬PhysicalPressSchechterAccretionCompletedSpectrumAt
        physicalPressSchechterModernThresholdInsertedControl := by
  norm_num [PhysicalPressSchechterAccretionCompletedSpectrumAt,
    physicalPressSchechterModernThresholdInsertedControl,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_centered_gaussian_symmetry_cannot_be_erased :
    ¬PhysicalPressSchechterMaximumVarianceCountingAt
      physicalPressSchechterGaussianSymmetryErasedControl := by
  norm_num [PhysicalPressSchechterMaximumVarianceCountingAt,
    physicalPressSchechterGaussianSymmetryErasedControl,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_maximum_variance_volume_scaling_cannot_be_erased :
    ¬PhysicalPressSchechterMaximumVarianceCountingAt
      physicalPressSchechterVarianceVolumeScalingErasedControl := by
  norm_num [PhysicalPressSchechterMaximumVarianceCountingAt,
    physicalPressSchechterVarianceVolumeScalingErasedControl,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_ordered_case_correction_cannot_be_retracted :
    ¬PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt
      physicalPressSchechterOrderedCorrectionRetractedControl := by
  norm_num [PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt,
    physicalPressSchechterOrderedCorrectionRetractedControl,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_overlap_accounting_is_not_rigorous :
    physicalPressSchechter1974CondensationReadout.boundaryOverlapErrorControlledExactly =
        false ∧
      ¬PhysicalPressSchechterAccretionCompletedSpectrumAt
        physicalPressSchechterExactOverlapClaimedControl := by
  norm_num [PhysicalPressSchechterAccretionCompletedSpectrumAt,
    physicalPressSchechterExactOverlapClaimedControl,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_finite_nbody_bootstrap_does_not_prove_continuum_convergence :
    physicalPressSchechter1974CondensationReadout.numericalBootstrapTentative =
        true ∧
      physicalPressSchechter1974CondensationReadout.numericalInfiniteParticleConvergenceEstablished =
          false ∧
        ¬PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt
          physicalPressSchechterInfiniteSimulationClaimedControl := by
  norm_num [PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt,
    physicalPressSchechterInfiniteSimulationClaimedControl,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_approximate_seed_mass_does_not_explain_seed_origin :
    physicalPressSchechter1974CondensationReadout.initialIsothermalSeedMassSolarValue =
        30000000 ∧
      physicalPressSchechter1974CondensationReadout.seedOriginExplained = false ∧
        ¬PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt
          physicalPressSchechterSeedOriginExplainedControl := by
  norm_num [PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt,
    physicalPressSchechterSeedOriginExplainedControl,
    physicalPressSchechter1974CondensationReadout]

theorem weinberg_exact_nonlinear_coefficient_rejects_linear_substitution :
    physicalWeinberg1987ConditionalVacuumBoundReadout.nonlinearCollapseNumeratorValue /
        physicalWeinberg1987ConditionalVacuumBoundReadout.nonlinearCollapseDenominatorValue =
          (500 / 729 : Real) ∧
      ¬PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt
        physicalWeinbergWrongLinearCoefficientControl := by
  norm_num [PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt,
    physicalWeinbergWrongLinearCoefficientControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]

theorem weinberg_turnaround_requires_twice_vacuum_matter_density :
    physicalWeinberg1987ConditionalVacuumBoundReadout.minimumPerturbedMatterDensityValue =
        2 * physicalWeinberg1987ConditionalVacuumBoundReadout.vacuumEnergyDensityValue ∧
      ¬PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt
        physicalWeinbergVacuumTurnaroundMinimumErasedControl := by
  norm_num [PhysicalWeinbergNonlinearPositiveVacuumTurnaroundAt,
    physicalWeinbergVacuumTurnaroundMinimumErasedControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]

theorem weinberg_anthropic_bound_requires_vacuum_independent_early_envelope :
    ¬PhysicalWeinbergConditionalAnthropicEnvelopeAt
      physicalWeinbergMissingVacuumIndependentEnvelopeControl := by
  norm_num [PhysicalWeinbergConditionalAnthropicEnvelopeAt,
    physicalWeinbergMissingVacuumIndependentEnvelopeControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]

theorem weinberg_perturbation_envelope_is_not_intrinsic_vacuum_prior :
    physicalWeinberg1987ConditionalVacuumBoundReadout.primaryDistributionRole ≠
        physicalWeinberg1987ConditionalVacuumBoundReadout.comparisonDistributionRole ∧
      ¬PhysicalWeinbergConditionalAnthropicEnvelopeAt
        physicalWeinbergPerturbationAndPriorConflatedControl := by
  norm_num [PhysicalWeinbergConditionalAnthropicEnvelopeAt,
    physicalWeinbergPerturbationAndPriorConflatedControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]
  aesop

theorem weinberg_anthropic_condition_does_not_derive_observer_measure :
    physicalWeinberg1987ConditionalVacuumBoundReadout.boundStructureNecessaryForObservers =
        true ∧
      physicalWeinberg1987ConditionalVacuumBoundReadout.observerProbabilityMeasureDerived =
          false ∧
        ¬PhysicalWeinbergConditionalAnthropicEnvelopeAt
          physicalWeinbergObserverMeasureClaimedControl := by
  norm_num [PhysicalWeinbergConditionalAnthropicEnvelopeAt,
    physicalWeinbergObserverMeasureClaimedControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]

theorem weinberg_bound_structure_is_necessary_not_biologically_sufficient :
    physicalWeinberg1987ConditionalVacuumBoundReadout.boundStructureNecessaryForObservers =
        true ∧
      physicalWeinberg1987ConditionalVacuumBoundReadout.boundStructureSufficientForObservers =
          false ∧
        ¬PhysicalWeinbergConditionalAnthropicEnvelopeAt
          physicalWeinbergObserversMadeSufficientControl := by
  norm_num [PhysicalWeinbergConditionalAnthropicEnvelopeAt,
    physicalWeinbergObserversMadeSufficientControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]

theorem weinberg_upper_bound_does_not_predict_observed_vacuum_density :
    physicalWeinberg1987ConditionalVacuumBoundReadout.observationalVacuumDensityValue <
        physicalWeinberg1987ConditionalVacuumBoundReadout.nonlinearVacuumUpperBoundValue ∧
      ¬PhysicalWeinbergRejectedLinearAndObservationalScopeAt
        physicalWeinbergObservedVacuumPredictedControl := by
  norm_num [PhysicalWeinbergRejectedLinearAndObservationalScopeAt,
    physicalWeinbergObservedVacuumPredictedControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]

theorem weinberg_positive_vacuum_argument_does_not_cover_negative_or_recollapsing_cases :
    ¬PhysicalWeinbergRejectedLinearAndObservationalScopeAt
        physicalWeinbergNegativeVacuumIncludedControl ∧
      ¬PhysicalWeinbergRejectedLinearAndObservationalScopeAt
        physicalWeinbergRecollapsingUniverseIncludedControl := by
  norm_num [PhysicalWeinbergRejectedLinearAndObservationalScopeAt,
    physicalWeinbergNegativeVacuumIncludedControl,
    physicalWeinbergRecollapsingUniverseIncludedControl,
    physicalWeinberg1987ConditionalVacuumBoundReadout,
    physicalPressSchechter1974CondensationReadout]

theorem press_schechter_and_weinberg_collapse_mechanisms_are_physically_distinct :
    physicalPressSchechter1974CondensationReadout.source ≠
        physicalWeinberg1987ConditionalVacuumBoundReadout.source ∧
      physicalPressSchechter1974CondensationReadout.mechanism ≠
          physicalWeinberg1987ConditionalVacuumBoundReadout.mechanism ∧
        physicalPressSchechter1974CondensationReadout.primaryDistributionRole ≠
            physicalWeinberg1987ConditionalVacuumBoundReadout.primaryDistributionRole ∧
          physicalPressSchechter1974CondensationReadout.inferenceRole ≠
            physicalWeinberg1987ConditionalVacuumBoundReadout.inferenceRole := by
  simp [physicalPressSchechter1974CondensationReadout,
    physicalWeinberg1987ConditionalVacuumBoundReadout]

theorem cosmological_collapse_source_overclaims_remain_epistemically_open :
    physicalCosmologicalCollapsePossibility.TentativeAt
        physicalCosmologicalCollapseEstablishment
        .rigorousBoundaryOverlapOrCloudAccounting
          .pressSchechter1974SelfSimilarCondensation ∧
      physicalCosmologicalCollapsePossibility.TentativeAt
          physicalCosmologicalCollapseEstablishment
          .infiniteParticleNumericalConvergenceProved
            .pressSchechter1974SelfSimilarCondensation ∧
        physicalCosmologicalCollapsePossibility.TentativeAt
            physicalCosmologicalCollapseEstablishment
            .exactGalaxySeedOriginExplained
              .pressSchechter1974SelfSimilarCondensation ∧
          physicalCosmologicalCollapsePossibility.TentativeAt
              physicalCosmologicalCollapseEstablishment
              .anthropicUpperBoundPredictsObservedVacuumDensity
                .weinberg1987PositiveVacuumBound ∧
            physicalCosmologicalCollapsePossibility.TentativeAt
                physicalCosmologicalCollapseEstablishment
                .observerProbabilityMeasureDerived
                  .weinberg1987PositiveVacuumBound ∧
              physicalCosmologicalCollapsePossibility.TentativeAt
                  physicalCosmologicalCollapseEstablishment
                  .negativeVacuumOrRecollapsingCasesCovered
                    .weinberg1987PositiveVacuumBound := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCosmologicalCollapsePossibility,
    physicalCosmologicalCollapseEstablishment]

theorem cosmological_collapse_sources_distinguish_gaussian_accretion_nonlinear_vacuum_and_anthropic_scope :
    PhysicalPressSchechterFiniteBootstrapAndSeedScopeAt
        physicalPressSchechter1974CondensationReadout ∧
      PhysicalWeinbergRejectedLinearAndObservationalScopeAt
          physicalWeinberg1987ConditionalVacuumBoundReadout ∧
        physicalPressSchechter1974CondensationReadout.completedCollapsedMassFractionValue =
            2 * physicalPressSchechter1974CondensationReadout.rawGaussianTailFractionValue ∧
          physicalWeinberg1987ConditionalVacuumBoundReadout.minimumPerturbedMatterDensityValue =
              2 * physicalWeinberg1987ConditionalVacuumBoundReadout.vacuumEnergyDensityValue ∧
            physicalWeinberg1987ConditionalVacuumBoundReadout.nonlinearVacuumUpperBoundValue <
                physicalWeinberg1987ConditionalVacuumBoundReadout.rejectedLinearVacuumUpperBoundValue ∧
              ¬physicalCosmologicalCollapseEstablishment.establishedAt
                  .observerProbabilityMeasureDerived
                    .weinberg1987PositiveVacuumBound := by
  refine ⟨
    physical_press_schechter_finite_bootstrap_and_approximate_seed_are_nonvacuous.1,
    physical_weinberg_rejected_linear_estimate_and_observational_scope_are_nonvacuous.1,
    ?_, ?_, ?_, ?_⟩
  · norm_num [physicalPressSchechter1974CondensationReadout]
  · norm_num [physicalWeinberg1987ConditionalVacuumBoundReadout,
      physicalPressSchechter1974CondensationReadout]
  · norm_num [physicalWeinberg1987ConditionalVacuumBoundReadout,
      physicalPressSchechter1974CondensationReadout]
  · simp [physicalCosmologicalCollapseEstablishment]

end

end Countermodels

end CosmologicalPerturbationCollapseContext

end PhysicsLogic.Framework
