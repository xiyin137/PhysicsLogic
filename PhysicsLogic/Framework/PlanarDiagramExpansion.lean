import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.LargeRankLimit

/-!
# Planar Diagram Expansion

't Hooft 1974 and Witten 1979 use the same narrow large-rank inference.
After the gauge coupling is normalized so that the rescaled coupling remains
fixed, double-line color counting gives two diagram-selection rules:

* a nonplanar crossing costs two powers of the rank;
* an additional internal quark boundary costs one power of the rank.

Consequently, in a selected observable sector, planar diagrams with the
minimum allowed number of quark boundaries are the leading diagrams.

The nonplanar part of a completed route composes with the mature large-rank
paradigm only when the rank-indexed family genuinely varies and the paper
identifies `nonplanar` with failure of planarity. Additional-boundary
suppression remains a distinct technical output.

This module extracts only that repeated route. It does not define gauge
fields, Feynman rules, Euler-characteristic counting, amplitudes, convergence
of the rank expansion, confinement, mesons, baryons, or a string
interpretation. Those meanings and calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.LargeRankLimit

universe
  uDescription uCoupling uRegime uObservable uDiagram
  uTheory uWorld uDerivation

/--
Proof-free data selected from one planar-diagram calculation.

The model retains the physical indices, the two large-rank families, and every
relation used by the shared selection route. It contains no proof that the
setup applies, that either selection rule follows, or that the selected
diagram is leading.

Handle counts, boundary counts, and explicit rank exponents remain paper-local
until two papers require the same relation connecting those values to the
shared conclusion. Storing them here without a route that consumes them would
turn calculated physics into decorative metadata.
-/
structure PlanarDiagramCalculationModel
    (Description : Type uDescription) (Coupling : Type uCoupling)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Diagram : Type uDiagram) where
  diagram : Diagram
  rankIndexedTheory : Nat -> Description
  rescaledCouplingAt : Nat -> Coupling
  fixedRescaledCoupling : Coupling
  selectedRegime : Regime
  selectedObservable : Observable
  observableIn : Observable -> Regime -> Prop
  contributesTo : Diagram -> Description -> Observable -> Prop
  connectedDiagram : Diagram -> Prop
  doubleLineRepresentation : Diagram -> Prop
  eachClosedColorLoopContributesRank : Diagram -> Prop
  verticesNormalizedAtFixedRescaledCoupling : Diagram -> Prop
  planarDiagram : Diagram -> Prop
  nonplanarDiagram : Diagram -> Prop
  hasAdditionalQuarkBoundary : Diagram -> Prop
  hasMinimumQuarkBoundariesFor : Diagram -> Observable -> Prop
  nonplanarSuppressedByTwoRankPowers : Diagram -> Observable -> Prop
  additionalQuarkBoundarySuppressedByOneRankPower :
    Diagram -> Observable -> Prop
  leadingAtLargeRank : Diagram -> Observable -> Prop

structure PlanarDiagramTheory
    (Theory : Type uTheory) (Description : Type uDescription)
    (Coupling : Type uCoupling) (Regime : Type uRegime)
    (Observable : Type uObservable) (Diagram : Type uDiagram) where
  theory : Theory
  model :
    PlanarDiagramCalculationModel
      Description Coupling Regime Observable Diagram

structure PlanarDiagramWorld
    (World : Type uWorld) (Description : Type uDescription)
    (Coupling : Type uCoupling) (Regime : Type uRegime)
    (Observable : Type uObservable) (Diagram : Type uDiagram) where
  world : World
  model :
    PlanarDiagramCalculationModel
      Description Coupling Regime Observable Diagram

inductive PlanarDiagramClaim where
  | selectedPlanarDiagramSemantics
  | doubleLineSetup
  | selectionCalculation
  | selectionRules
  | nonplanarContributionWitness
  | additionalBoundaryContributionWitness
  | witnessedNonplanarSuppression
  | witnessedAdditionalBoundarySuppression
  | largeRankTrajectory
  | planarMinimalBoundarySetup
  | leadingCalculation
  | routeApplicable
  | leadingDiagram
  | establishedSelection
deriving DecidableEq, Repr

/-- Explicit paper-local bridges from the selected model to theory and world. -/
structure PlanarDiagramInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Description : Type uDescription) (Coupling : Type uCoupling)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Diagram : Type uDiagram) where
  theoryUsesPlanarDiagramModel :
    Theory ->
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram ->
      Prop
  planarDiagramModelRepresentsWorld :
    PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram ->
      World -> Prop
  theoryClaim :
    Theory ->
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram ->
      PlanarDiagramClaim -> Prop
  physicalClaim :
    World ->
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram ->
      PlanarDiagramClaim -> Prop

/-- Shared context for the repeated large-rank diagram-selection route. -/
structure PlanarDiagramExpansionContext
    (Description : Type uDescription) (Coupling : Type uCoupling)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Diagram : Type uDiagram) where
  rankIndexedTheory : Nat -> Description
  rescaledCouplingAt : Nat -> Coupling
  fixedRescaledCoupling : Coupling
  selectedRegime : Regime
  selectedObservable : Observable
  selectedDiagram : Diagram

  observableIn : Observable -> Regime -> Prop
  contributesTo : Diagram -> Description -> Observable -> Prop

  connectedDiagram : Diagram -> Prop
  doubleLineRepresentation : Diagram -> Prop
  eachClosedColorLoopContributesRank : Diagram -> Prop
  verticesNormalizedAtFixedRescaledCoupling : Diagram -> Prop

  planarDiagram : Diagram -> Prop
  nonplanarDiagram : Diagram -> Prop
  hasAdditionalQuarkBoundary : Diagram -> Prop
  hasMinimumQuarkBoundariesFor : Diagram -> Observable -> Prop
  nonplanarSuppressedByTwoRankPowers : Diagram -> Observable -> Prop
  additionalQuarkBoundarySuppressedByOneRankPower :
    Diagram -> Observable -> Prop
  leadingAtLargeRank : Diagram -> Observable -> Prop

/--
Proof-free data naming one selected planar large-rank comparison.

The constraint retains the selected rank family, coupling trajectory, regime,
observable, and diagram, but stores no proof that double-line counting,
suppression, or leading-order selection succeeds.
-/
structure PlanarSelectionConstraint
    (Description : Type uDescription) (Coupling : Type uCoupling)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Diagram : Type uDiagram) where
  rankIndexedTheory : Nat -> Description
  rescaledCouplingAt : Nat -> Coupling
  fixedRescaledCoupling : Coupling
  selectedRegime : Regime
  selectedObservable : Observable
  selectedDiagram : Diagram

/--
The situated output explained by the repeated route: diagram-wide suppression
rules, two actually suppressed correction classes, and one selected
planar-minimum-boundary leading conclusion. The setup and calculations that
explain those outputs are deliberately omitted.
-/
structure ScopedPlanarSelectionPhenomenon
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Diagram : Type uDiagram) where
  regime : Regime
  observable : Observable
  diagram : Diagram

/--
The ordinary planar-selection constraint together with one typed paper-local
derivation relation. The relation is proposition-valued and stores no proof.
-/
structure PlanarSelectionExplanationSourceConstraint
    (Description : Type uDescription) (Coupling : Type uCoupling)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Diagram : Type uDiagram) (Derivation : Type uDerivation) where
  selectionConstraint :
    PlanarSelectionConstraint Description Coupling Regime Observable Diagram
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace PlanarDiagramCalculationModel

variable
  {Description : Type uDescription}
  {Coupling : Type uCoupling}
  {Regime : Type uRegime}
  {Observable : Type uObservable}
  {Diagram : Type uDiagram}

def LargeRankTrajectory
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  forall rank,
    model.rescaledCouplingAt rank = model.fixedRescaledCoupling

def DoubleLineSetup
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.connectedDiagram model.diagram /\
    model.doubleLineRepresentation model.diagram /\
      model.eachClosedColorLoopContributesRank model.diagram /\
        model.verticesNormalizedAtFixedRescaledCoupling model.diagram /\
          model.observableIn model.selectedObservable model.selectedRegime /\
            forall rank,
              model.contributesTo
                model.diagram (model.rankIndexedTheory rank)
                  model.selectedObservable

def SelectionRules
  (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  (forall diagram,
      model.nonplanarDiagram diagram ->
        model.nonplanarSuppressedByTwoRankPowers
          diagram model.selectedObservable) /\
    forall diagram,
      model.hasAdditionalQuarkBoundary diagram ->
        model.additionalQuarkBoundarySuppressedByOneRankPower
          diagram model.selectedObservable

/--
An actual contributing diagram to which the nonplanar selection rule applies.
The witness is separate from the selected leading diagram: otherwise the rule
could be true only because its antecedent is false for the planar diagram.
-/
def NonplanarContributionWitness
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  exists rank diagram,
    model.contributesTo
        diagram (model.rankIndexedTheory rank) model.selectedObservable /\
      model.nonplanarDiagram diagram

/--
An actual contributing diagram with an additional quark boundary. Both source
papers exhibit such a correction separately from their selected leading
diagram.
-/
def AdditionalBoundaryContributionWitness
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  exists rank diagram,
    model.contributesTo
        diagram (model.rankIndexedTheory rank) model.selectedObservable /\
      model.hasAdditionalQuarkBoundary diagram

/-- The realized nonplanar correction together with its suppression output. -/
def WitnessedNonplanarSuppressionAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  exists rank diagram,
    model.contributesTo
        diagram (model.rankIndexedTheory rank) model.selectedObservable /\
      model.nonplanarDiagram diagram /\
        model.nonplanarSuppressedByTwoRankPowers
          diagram model.selectedObservable

/--
The realized additional-boundary correction together with its suppression
output.
-/
def WitnessedAdditionalBoundarySuppressionAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  exists rank diagram,
    model.contributesTo
        diagram (model.rankIndexedTheory rank) model.selectedObservable /\
      model.hasAdditionalQuarkBoundary diagram /\
        model.additionalQuarkBoundarySuppressedByOneRankPower
          diagram model.selectedObservable

theorem selection_rules_suppress_nonplanar_witness
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    (rules : model.SelectionRules)
    (witness : model.NonplanarContributionWitness) :
    model.WitnessedNonplanarSuppressionAt := by
  obtain ⟨rank, diagram, contributes, nonplanar⟩ := witness
  exact ⟨rank, diagram, contributes, nonplanar, rules.1 diagram nonplanar⟩

theorem selection_rules_suppress_additional_boundary_witness
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    (rules : model.SelectionRules)
    (witness : model.AdditionalBoundaryContributionWitness) :
    model.WitnessedAdditionalBoundarySuppressionAt := by
  obtain ⟨rank, diagram, contributes, additional⟩ := witness
  exact ⟨rank, diagram, contributes, additional, rules.2 diagram additional⟩

/-- The paper-local color-index calculation, stated by its exact output. -/
def SelectionCalculation
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.DoubleLineSetup -> model.SelectionRules

def PlanarMinimalBoundarySetup
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.LargeRankTrajectory /\
    model.planarDiagram model.diagram /\
      model.hasMinimumQuarkBoundariesFor
        model.diagram model.selectedObservable

/--
The paper-local rank-power comparison that promotes the selected planar,
minimum-boundary diagram to leading order.
-/
def LeadingCalculation
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.DoubleLineSetup ->
    model.SelectionRules ->
      model.PlanarMinimalBoundarySetup ->
        model.leadingAtLargeRank model.diagram model.selectedObservable

def TechnicalRouteApplicable
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.DoubleLineSetup /\
    model.SelectionCalculation /\
      model.NonplanarContributionWitness /\
        model.AdditionalBoundaryContributionWitness /\
          model.PlanarMinimalBoundarySetup /\
            model.LeadingCalculation

/--
The complete realized diagram-selection result at one proof-free model.

This direct proposition removes only exact context equality and the two
implication-valued calculation wrappers. It retains the actual double-line
setup, both diagram-wide selection rules, actual suppressed nonplanar and
additional-boundary contributions, the fixed-coupling trajectory, the planar
minimum-boundary leading setup, and the selected leading conclusion.
-/
def NonvacuousPlanarDiagramSelectionAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.DoubleLineSetup /\
    model.SelectionRules /\
      model.WitnessedNonplanarSuppressionAt /\
        model.WitnessedAdditionalBoundarySuppressionAt /\
          model.LargeRankTrajectory /\
            model.planarDiagram model.diagram /\
              model.hasMinimumQuarkBoundariesFor
                model.diagram model.selectedObservable /\
                model.leadingAtLargeRank
                  model.diagram model.selectedObservable

/-- The selected proof-free planar large-rank comparison. -/
def selectedPlanarSelectionConstraint
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    PlanarSelectionConstraint
      Description Coupling Regime Observable Diagram where
  rankIndexedTheory := model.rankIndexedTheory
  rescaledCouplingAt := model.rescaledCouplingAt
  fixedRescaledCoupling := model.fixedRescaledCoupling
  selectedRegime := model.selectedRegime
  selectedObservable := model.selectedObservable
  selectedDiagram := model.diagram

/-- The selected scoped suppression-and-leading phenomenon. -/
def selectedScopedPlanarSelectionPhenomenon
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    ScopedPlanarSelectionPhenomenon Regime Observable Diagram where
  regime := model.selectedRegime
  observable := model.selectedObservable
  diagram := model.diagram

/--
The direct planar-selection phenomenon keeps the calculated rules, two
witnessed suppressed correction classes, and the selected leading conclusion,
but omits the selected setup and implication-valued route.
-/
def ScopedPlanarSelectionPhenomenonAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.SelectionRules /\
    model.WitnessedNonplanarSuppressionAt /\
      model.WitnessedAdditionalBoundarySuppressionAt /\
        model.leadingAtLargeRank model.diagram model.selectedObservable

/-- The selected planar comparison plus one typed paper derivation. -/
def selectedPlanarSelectionExplanationSourceConstraint
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    PlanarSelectionExplanationSourceConstraint
      Description Coupling Regime Observable Diagram Derivation where
  selectionConstraint := model.selectedPlanarSelectionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected observable sector used by the neutral large-rank adapter. -/
def selectedObservableSector
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    Observable -> Prop :=
  fun observable => observable = model.selectedObservable

/--
Project the genus/nonplanar part of the diagram expansion to the mature
large-rank paradigm. The separately retained additional-quark-boundary
suppression is not identified with leading topology here.
-/
def toLargeRankContext
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    LargeRankContext
      Nat Description Coupling Regime Observable Diagram where
  family := model.rankIndexedTheory
  rescaledCoupling := model.rescaledCouplingAt
  observableIn := model.observableIn
  contributesTo := model.contributesTo
  leadingTopology := model.planarDiagram
  suppressedAtRank := fun _rank diagram observable =>
    model.nonplanarSuppressedByTwoRankPowers diagram observable

/-- The rank-indexed theory family is physically nonconstant. -/
def RankIndexedFamilyVaries
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.toLargeRankContext.toLargeParameterContext.FamilyVaries

/-- The paper's nonplanar predicate is exactly failure of planarity. -/
def TopologicalPlanarityClassification
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  forall diagram,
    model.nonplanarDiagram diagram <->
      Not (model.planarDiagram diagram)

/--
A complete planar-selection result realizes fixed-coupling large-rank
organization when the paper additionally supplies a genuinely varying rank
family and identifies its nonplanar correction class with failure of planar
topology. The technical result itself supplies the observable witness,
nonplanar contribution witness, fixed coupling, and suppression rule.
-/
theorem
    nonvacuous_planar_selection_with_family_and_classification_realizes_large_rank_organization
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    (selection : model.NonvacuousPlanarDiagramSelectionAt)
    (varies : model.RankIndexedFamilyVaries)
    (classification : model.TopologicalPlanarityClassification) :
    model.toLargeRankContext.FixedCouplingAsymptoticallyOrganizedAt
      model.fixedRescaledCoupling model.selectedRegime
        model.selectedObservableSector := by
  rcases selection with
    ⟨doubleLine, rules, nonplanarWitness, _boundaryWitness, fixed,
      _planar, _minimumBoundary, _leading⟩
  have setup :
      model.toLargeRankContext.toLargeParameterContext
        |>.LargeParameterSetupAt
          model.selectedRegime model.selectedObservableSector :=
    ⟨varies,
      ⟨model.selectedObservable, rfl, doubleLine.2.2.2.2.1⟩⟩
  have witness :
      model.toLargeRankContext.toAsymptoticContributionContext
        |>.HasRelevantNonleadingContributionAt
          model.selectedRegime model.selectedObservableSector := by
    rcases nonplanarWitness with
      ⟨rank, diagram, contributes, nonplanar, _suppressed⟩
    exact
      ⟨diagram, model.selectedObservable, rfl, doubleLine.2.2.2.2.1,
        ⟨rank, contributes⟩, (classification diagram).1 nonplanar⟩
  have dominance :
      model.toLargeRankContext.TopologicalDominanceInSector
        model.selectedRegime model.selectedObservableSector := by
    intro rank diagram observable selected observableIn contributes
      notLeading
    subst observable
    exact rules.1 diagram ((classification diagram).2 notLeading)
  exact
    fixed_coupling_setup_witness_and_topological_dominance_establish_asymptotic_organization
      model.toLargeRankContext model.fixedRescaledCoupling
        model.selectedRegime model.selectedObservableSector fixed setup
          witness dominance

end PlanarDiagramCalculationModel

namespace PlanarDiagramExpansionContext

variable
  {Description : Type uDescription}
  {Coupling : Type uCoupling}
  {Regime : Type uRegime}
  {Observable : Type uObservable}
  {Diagram : Type uDiagram}
  (context :
    PlanarDiagramExpansionContext
      Description Coupling Regime Observable Diagram)

def selectedSector : Observable -> Prop :=
  fun observable => observable = context.selectedObservable

/-- The unique proof-free calculation model selected by this context. -/
def selectedModel :
    PlanarDiagramCalculationModel
      Description Coupling Regime Observable Diagram :=
  {
    diagram := context.selectedDiagram
    rankIndexedTheory := context.rankIndexedTheory
    rescaledCouplingAt := context.rescaledCouplingAt
    fixedRescaledCoupling := context.fixedRescaledCoupling
    selectedRegime := context.selectedRegime
    selectedObservable := context.selectedObservable
    observableIn := context.observableIn
    contributesTo := context.contributesTo
    connectedDiagram := context.connectedDiagram
    doubleLineRepresentation := context.doubleLineRepresentation
    eachClosedColorLoopContributesRank :=
      context.eachClosedColorLoopContributesRank
    verticesNormalizedAtFixedRescaledCoupling :=
      context.verticesNormalizedAtFixedRescaledCoupling
    planarDiagram := context.planarDiagram
    nonplanarDiagram := context.nonplanarDiagram
    hasAdditionalQuarkBoundary := context.hasAdditionalQuarkBoundary
    hasMinimumQuarkBoundariesFor :=
      context.hasMinimumQuarkBoundariesFor
    nonplanarSuppressedByTwoRankPowers :=
      context.nonplanarSuppressedByTwoRankPowers
    additionalQuarkBoundarySuppressedByOneRankPower :=
      context.additionalQuarkBoundarySuppressedByOneRankPower
    leadingAtLargeRank := context.leadingAtLargeRank
  }

/--
Exact selected semantics: every physical index, function, predicate family,
and calculated count in the model is the one supplied by this context.
-/
def SelectedPlanarDiagramSemanticsAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model = context.selectedModel

def LargeRankTrajectoryAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.LargeRankTrajectory

def DoubleLineSetupAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.DoubleLineSetup

def SelectionRulesAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.SelectionRules

def SelectionCalculationAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.SelectionCalculation

def NonplanarContributionWitnessAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.NonplanarContributionWitness

def AdditionalBoundaryContributionWitnessAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.AdditionalBoundaryContributionWitness

def WitnessedNonplanarSuppressionAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.WitnessedNonplanarSuppressionAt

def WitnessedAdditionalBoundarySuppressionAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.WitnessedAdditionalBoundarySuppressionAt

def PlanarMinimalBoundarySetupAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.PlanarMinimalBoundarySetup

/--
The exact pre-output boundary for one selected large-rank diagram comparison.
It retains the double-line counting setup, actual contributing nonplanar and
additional-boundary corrections, and the selected planar minimum-boundary
candidate. Suppression rules and the leading-order conclusion remain outputs.
-/
def SelectedPlanarDiagramSetupAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  context.SelectedPlanarDiagramSemanticsAt model /\
    context.DoubleLineSetupAt model /\
      context.NonplanarContributionWitnessAt model /\
        context.AdditionalBoundaryContributionWitnessAt model /\
          context.PlanarMinimalBoundarySetupAt model

def LeadingCalculationAt
    (_context :
      PlanarDiagramExpansionContext
        Description Coupling Regime Observable Diagram)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  model.LeadingCalculation

def PlanarSelectionRouteApplicableAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  context.SelectedPlanarDiagramSemanticsAt model /\
    model.TechnicalRouteApplicable

def EstablishedPlanarLargeRankSelectionAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  context.SelectedPlanarDiagramSetupAt model /\
    model.SelectionRules /\
      model.WitnessedNonplanarSuppressionAt /\
        model.WitnessedAdditionalBoundarySuppressionAt /\
          model.leadingAtLargeRank model.diagram model.selectedObservable

/--
Ordinary structural semantics for one selected planar large-rank route.
Satisfaction requires the raw double-line, correction-witness, and leading
calculations; the explained phenomenon retains only the calculated selection
rules, witnessed suppressions, and leading conclusion.
-/
def toStructuralExplanationContext
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    StructuralExplanationContext
      (PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
      (PlanarSelectionConstraint
        Description Coupling Regime Observable Diagram)
      (ScopedPlanarSelectionPhenomenon Regime Observable Diagram)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = model.selectedPlanarSelectionConstraint /\
        regime = model.selectedRegime /\
          context.PlanarSelectionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = model.selectedScopedPlanarSelectionPhenomenon /\
        regime = model.selectedRegime /\
          candidate.ScopedPlanarSelectionPhenomenonAt

/-- Ordinary structural explanation of one selected planar-leading result. -/
def DirectStructuralPlanarSelectionExplanationAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedScopedPlanarSelectionPhenomenon model.selectedRegime

/--
Source-sensitive structural semantics for one selected planar route. The
source constraint adds one typed paper derivation without storing an
established selection or any suppression output.
-/
def toSourceStructuralExplanationContext
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
      (PlanarSelectionExplanationSourceConstraint
        Description Coupling Regime Observable Diagram Derivation)
      (ScopedPlanarSelectionPhenomenon Regime Observable Diagram)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedPlanarSelectionExplanationSourceConstraint
            sourceDerivation derivationObtains /\
        regime = model.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.PlanarSelectionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = model.selectedScopedPlanarSelectionPhenomenon /\
        regime = model.selectedRegime /\
          candidate.ScopedPlanarSelectionPhenomenonAt

/-- Source-sensitive structural explanation of one planar-leading result. -/
def DirectSourceStructuralPlanarSelectionExplanationAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedScopedPlanarSelectionPhenomenon model.selectedRegime

theorem established_selection_iff_selected_setup_and_outputs
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram} :
    context.EstablishedPlanarLargeRankSelectionAt model <->
      context.SelectedPlanarDiagramSetupAt model /\
        model.SelectionRules /\
          model.WitnessedNonplanarSuppressionAt /\
            model.WitnessedAdditionalBoundarySuppressionAt /\
              model.leadingAtLargeRank
                model.diagram model.selectedObservable := by
  rfl

def PlanarDiagramClaimHoldsAt
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    PlanarDiagramClaim -> Prop
  | .selectedPlanarDiagramSemantics =>
      context.SelectedPlanarDiagramSemanticsAt model
  | .doubleLineSetup => context.DoubleLineSetupAt model
  | .selectionCalculation => context.SelectionCalculationAt model
  | .selectionRules => context.SelectionRulesAt model
  | .nonplanarContributionWitness =>
      context.NonplanarContributionWitnessAt model
  | .additionalBoundaryContributionWitness =>
      context.AdditionalBoundaryContributionWitnessAt model
  | .witnessedNonplanarSuppression =>
      context.WitnessedNonplanarSuppressionAt model
  | .witnessedAdditionalBoundarySuppression =>
      context.WitnessedAdditionalBoundarySuppressionAt model
  | .largeRankTrajectory => context.LargeRankTrajectoryAt model
  | .planarMinimalBoundarySetup =>
      context.PlanarMinimalBoundarySetupAt model
  | .leadingCalculation => context.LeadingCalculationAt model
  | .routeApplicable => context.PlanarSelectionRouteApplicableAt model
  | .leadingDiagram =>
      model.leadingAtLargeRank model.diagram model.selectedObservable
  | .establishedSelection =>
      context.EstablishedPlanarLargeRankSelectionAt model

def planarDiagramTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    PlanarDiagramTheory
      Theory Description Coupling Regime Observable Diagram :=
  ⟨theory, model⟩

def planarDiagramWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) :
    PlanarDiagramWorld
      World Description Coupling Regime Observable Diagram :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram) :
    TheoryModelContext
      (PlanarDiagramWorld
        World Description Coupling Regime Observable Diagram)
      (PlanarDiagramTheory
        Theory Description Coupling Regime Observable Diagram)
      (PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
      PlanarDiagramClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model /\
      context.SelectedPlanarDiagramSetupAt model /\
        interpretation.theoryUsesPlanarDiagramModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model /\
      context.SelectedPlanarDiagramSetupAt model /\
        interpretation.planarDiagramModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedPlanarDiagramSemanticsAt model /\
      context.PlanarDiagramClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesPlanarDiagramModel
        theoryUse.theory theoryUse.model /\
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.planarDiagramModelRepresentsWorld
        representedWorld.model representedWorld.world /\
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram)
    (theory : Theory) (world : World)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        model (planarDiagramTheoryAt theory model) ()) /\
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (planarDiagramWorldAt world model) ())

def TheoryModelGroundedPlanarLargeRankSelectionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram)
    (theory : Theory) (world : World)
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram) : Prop :=
  context.EstablishedPlanarLargeRankSelectionAt model /\
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_and_calculations_make_planar_selection_route_applicable
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (selected : context.SelectedPlanarDiagramSemanticsAt model)
    (setup : context.DoubleLineSetupAt model)
    (selectionCalculation : context.SelectionCalculationAt model)
    (nonplanarWitness : context.NonplanarContributionWitnessAt model)
    (additionalBoundaryWitness :
      context.AdditionalBoundaryContributionWitnessAt model)
    (planarSetup : context.PlanarMinimalBoundarySetupAt model)
    (leadingCalculation : context.LeadingCalculationAt model) :
    context.PlanarSelectionRouteApplicableAt model :=
  ⟨selected, setup, selectionCalculation, nonplanarWitness,
    additionalBoundaryWitness, planarSetup, leadingCalculation⟩

theorem applicable_route_establishes_planar_large_rank_selection
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (route : context.PlanarSelectionRouteApplicableAt model) :
    context.EstablishedPlanarLargeRankSelectionAt model := by
  rcases route with
    ⟨selected, setup, selectionCalculation, nonplanarWitness,
      additionalBoundaryWitness, planarSetup,
      leadingCalculation⟩
  have rules := selectionCalculation setup
  have nonplanarSuppression :=
    PlanarDiagramCalculationModel.selection_rules_suppress_nonplanar_witness
      model rules nonplanarWitness
  have additionalBoundarySuppression :=
    PlanarDiagramCalculationModel.selection_rules_suppress_additional_boundary_witness
      model rules additionalBoundaryWitness
  exact
    ⟨⟨selected, setup, nonplanarWitness,
        additionalBoundaryWitness, planarSetup⟩,
      rules, nonplanarSuppression, additionalBoundarySuppression,
      leadingCalculation setup rules planarSetup⟩

/--
The complete raw route exhibits the scoped suppression-and-leading phenomenon
without first packaging an established endpoint.
-/
theorem applicable_route_exhibits_scoped_planar_selection_phenomenon
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (route : context.PlanarSelectionRouteApplicableAt model) :
    model.ScopedPlanarSelectionPhenomenonAt := by
  rcases route with
    ⟨_selected, setup, selectionCalculation, nonplanarWitness,
      additionalBoundaryWitness, planarSetup, leadingCalculation⟩
  have rules := selectionCalculation setup
  have nonplanarSuppression :=
    PlanarDiagramCalculationModel.selection_rules_suppress_nonplanar_witness
      model rules nonplanarWitness
  have additionalBoundarySuppression :=
    PlanarDiagramCalculationModel.selection_rules_suppress_additional_boundary_witness
      model rules additionalBoundaryWitness
  exact
    ⟨rules, nonplanarSuppression, additionalBoundarySuppression,
      leadingCalculation setup rules planarSetup⟩

/--
The raw double-line setup, correction witnesses, and rank-counting
calculations structurally explain the selected suppression-and-leading
phenomenon without consuming an established endpoint.
-/
theorem applicable_route_realizes_structural_planar_selection_explanation
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (route : context.PlanarSelectionRouteApplicableAt model) :
    context.DirectStructuralPlanarSelectionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
    model.selectedPlanarSelectionConstraint
    model.selectedScopedPlanarSelectionPhenomenon model.selectedRegime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_scoped_planar_selection_phenomenon
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw route source-sensitively
explain the selected suppression-and-leading phenomenon without consuming an
established endpoint or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_planar_selection_explanation
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.PlanarSelectionRouteApplicableAt model) :
    context.DirectSourceStructuralPlanarSelectionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedPlanarSelectionExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedScopedPlanarSelectionPhenomenon model.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _sourceRealized,
        candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_scoped_planar_selection_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem source_structural_planar_selection_explanation_exposes_derivation
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralPlanarSelectionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary explanation. -/
theorem
    source_structural_planar_selection_explanation_entails_ordinary_explanation
    (model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralPlanarSelectionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralPlanarSelectionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_planar_selection_explanation
        satisfies.2.2.2.2

/-- Structural explanation exposes the scoped planar-selection phenomenon. -/
theorem structural_planar_selection_explanation_exposes_phenomenon
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (explanation :
      context.DirectStructuralPlanarSelectionExplanationAt model) :
    model.ScopedPlanarSelectionPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedScopedPlanarSelectionPhenomenon model.selectedRegime
          explanation
  exact obtains.2.2.2

theorem established_selection_reconstructs_complete_route
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.PlanarSelectionRouteApplicableAt model :=
  ⟨established.1.1,
    established.1.2.1,
    (fun _setup => established.2.1),
    established.1.2.2.1,
    established.1.2.2.2.1,
    established.1.2.2.2.2,
    (fun _setup _rules _planarSetup => established.2.2.2.2)⟩

theorem established_planar_selection_exposes_selected_semantics
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.SelectedPlanarDiagramSemanticsAt model :=
  established.1.1

theorem established_planar_selection_exposes_double_line_setup
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.DoubleLineSetupAt model :=
  established.1.2.1

theorem established_planar_selection_exposes_selection_calculation
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.SelectionCalculationAt model :=
  fun _setup => established.2.1

theorem established_planar_selection_exposes_nonplanar_contribution_witness
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.NonplanarContributionWitnessAt model :=
  established.1.2.2.1

theorem
    established_planar_selection_exposes_additional_boundary_contribution_witness
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.AdditionalBoundaryContributionWitnessAt model :=
  established.1.2.2.2.1

theorem established_planar_selection_exposes_planar_minimal_boundary_setup
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.PlanarMinimalBoundarySetupAt model :=
  established.1.2.2.2.2

theorem established_planar_selection_exposes_leading_calculation
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.LeadingCalculationAt model :=
  fun _setup _rules _planarSetup => established.2.2.2.2

theorem established_planar_selection_exposes_complete_route
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.PlanarSelectionRouteApplicableAt model :=
  context.established_selection_reconstructs_complete_route established

theorem established_planar_selection_exposes_selection_rules
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.SelectionRulesAt model :=
  established.2.1

theorem established_planar_selection_exposes_witnessed_nonplanar_suppression
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.WitnessedNonplanarSuppressionAt model :=
  established.2.2.1

theorem
    established_planar_selection_exposes_witnessed_additional_boundary_suppression
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    context.WitnessedAdditionalBoundarySuppressionAt model :=
  established.2.2.2.1

theorem established_planar_selection_exposes_leading_diagram
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    model.leadingAtLargeRank model.diagram model.selectedObservable :=
  established.2.2.2.2

/--
An established route projects to the direct model-native result. The
projection retains the two actual suppressed corrections rather than merely
retaining implication-valued rules about the selected leading diagram.
-/
theorem
    established_planar_selection_exhibits_nonvacuous_planar_diagram_selection
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    model.NonvacuousPlanarDiagramSelectionAt :=
  ⟨established.1.2.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.1.2.2.2.2.1,
    established.1.2.2.2.2.2.1,
    established.1.2.2.2.2.2.2,
    established.2.2.2.2⟩

/--
The context-selected established route reaches the shared large-rank paradigm
through the same explicit family-variation and planarity-classification
premises as the model-native theorem.
-/
theorem
    established_planar_selection_with_family_and_classification_realizes_large_rank_organization
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model)
    (varies : model.RankIndexedFamilyVaries)
    (classification : model.TopologicalPlanarityClassification) :
    model.toLargeRankContext.FixedCouplingAsymptoticallyOrganizedAt
      model.fixedRescaledCoupling model.selectedRegime
        model.selectedObservableSector :=
  model
    |>.nonvacuous_planar_selection_with_family_and_classification_realizes_large_rank_organization
      (context
        |>.established_planar_selection_exhibits_nonvacuous_planar_diagram_selection
          established)
      varies classification

theorem established_planar_selection_realizes_large_rank_paradigm
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    (forall rank,
      context.rescaledCouplingAt rank = context.fixedRescaledCoupling) /\
      context.leadingAtLargeRank
        context.selectedDiagram context.selectedObservable := by
  have selected := established.1.1
  have trajectory := established.1.2.2.2.2.1
  have leading := established.2.2.2.2
  rw [selected] at trajectory leading
  exact
    ⟨by
      simpa [PlanarDiagramCalculationModel.LargeRankTrajectory,
        selectedModel] using trajectory,
      leading⟩

theorem established_planar_selection_realizes_every_shared_claim
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model) :
    forall claim, context.PlanarDiagramClaimHoldsAt model claim := by
  intro claim
  rcases established with
    ⟨⟨selected, setup, nonplanarWitness,
        additionalBoundaryWitness, planarSetup⟩,
      rules, nonplanarSuppression, additionalBoundarySuppression, leading⟩
  have selectionCalculation : context.SelectionCalculationAt model :=
    fun _setup => rules
  have leadingCalculation : context.LeadingCalculationAt model :=
    fun _setup _rules _planarSetup => leading
  cases claim with
  | selectedPlanarDiagramSemantics => exact selected
  | doubleLineSetup => exact setup
  | selectionCalculation => exact selectionCalculation
  | selectionRules => exact rules
  | nonplanarContributionWitness => exact nonplanarWitness
  | additionalBoundaryContributionWitness => exact additionalBoundaryWitness
  | witnessedNonplanarSuppression => exact nonplanarSuppression
  | witnessedAdditionalBoundarySuppression =>
      exact additionalBoundarySuppression
  | largeRankTrajectory => exact planarSetup.1
  | planarMinimalBoundarySetup => exact planarSetup
  | leadingCalculation => exact leadingCalculation
  | routeApplicable =>
      exact
        ⟨selected, setup, selectionCalculation, nonplanarWitness,
          additionalBoundaryWitness, planarSetup,
          leadingCalculation⟩
  | leadingDiagram => exact leading
  | establishedSelection =>
      exact
        ⟨⟨selected, setup, nonplanarWitness,
            additionalBoundaryWitness, planarSetup⟩,
          rules, nonplanarSuppression, additionalBoundarySuppression,
          leading⟩

/--
Ground one exact selected planar comparison through explicit theory and world
bridges. The selected pre-output setup includes the double-line data, actual
correction witnesses, and planar minimum-boundary candidate. Suppression
rules, suppression outputs, calculations, and leading order are not assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram)
    {theory : Theory} {world : World}
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (setup : context.SelectedPlanarDiagramSetupAt model)
    (theoryUse :
      interpretation.theoryUsesPlanarDiagramModel theory model)
    (worldRepresentation :
      interpretation.planarDiagramModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.PlanarDiagramClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      forall claim,
        context.PlanarDiagramClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (planarDiagramTheoryAt theory model) () /\
      semantics.ModelConclusionsAreWorldSound
        model (planarDiagramWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact
        ⟨worldRepresentation,
          physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_planar_setup
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram)
    {theory : Theory} {world : World}
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedPlanarDiagramSetupAt model :=
  grounding.1.1.2.1

theorem established_selection_and_grounding_establish_grounded_selection
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram}
    {theory : Theory} {world : World}
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (established : context.EstablishedPlanarLargeRankSelectionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedPlanarLargeRankSelectionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_planar_selection_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram}
    {theory : Theory} {world : World}
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (grounded :
      context.TheoryModelGroundedPlanarLargeRankSelectionAt
        interpretation theory world model) :
    context.PlanarSelectionRouteApplicableAt model :=
  context.established_selection_reconstructs_complete_route grounded.1

theorem grounded_planar_selection_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram}
    {theory : Theory} {world : World}
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (grounded :
      context.TheoryModelGroundedPlanarLargeRankSelectionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_planar_selection_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      PlanarDiagramInterpretation
        Theory World Description Coupling Regime Observable Diagram)
    {theory : Theory} {world : World}
    {model :
      PlanarDiagramCalculationModel
        Description Coupling Regime Observable Diagram}
    (grounded :
      context.TheoryModelGroundedPlanarLargeRankSelectionAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (planarDiagramTheoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (planarDiagramWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1.1,
      context.established_planar_selection_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

namespace Countermodels

theorem fixed_rescaled_coupling_does_not_supply_selection_rules :
    Not (forall (fixed selectionRules : Prop), fixed -> selectionRules) := by
  intro implication
  exact implication True False trivial

theorem planar_label_does_not_supply_minimum_boundary_or_leading_order :
    Not (forall (planar minimumBoundary leading : Prop),
      planar -> minimumBoundary /\ leading) := by
  intro implication
  exact (implication True False False trivial).1

theorem implication_valued_calculations_without_setup_are_not_applicable :
    Not (forall (setup selectionCalculation leadingCalculation route : Prop),
      (setup -> selectionCalculation) ->
        (setup -> selectionCalculation -> leadingCalculation) ->
          route) := by
  intro implication
  have selection : False -> True := fun falseProof => False.elim falseProof
  have leading : False -> True -> True := fun _ _ => trivial
  exact implication False True True False selection leading

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedSelection :
    PlanarDiagramExpansionContext
      Unit Unit Unit Unit Bool where
  rankIndexedTheory := fun _ => ()
  rescaledCouplingAt := fun _ => ()
  fixedRescaledCoupling := ()
  selectedRegime := ()
  selectedObservable := ()
  selectedDiagram := false
  observableIn := fun _ _ => True
  contributesTo := fun _ _ _ => True
  connectedDiagram := fun _ => True
  doubleLineRepresentation := fun _ => True
  eachClosedColorLoopContributesRank := fun _ => True
  verticesNormalizedAtFixedRescaledCoupling := fun _ => True
  planarDiagram := fun diagram => diagram = false
  nonplanarDiagram := fun diagram => diagram = true
  hasAdditionalQuarkBoundary := fun diagram => diagram = true
  hasMinimumQuarkBoundariesFor := fun _ _ => True
  nonplanarSuppressedByTwoRankPowers := fun _ _ => True
  additionalQuarkBoundarySuppressedByOneRankPower := fun _ _ => True
  leadingAtLargeRank := fun _ _ => True

def completedSelectionModel :
    PlanarDiagramCalculationModel Unit Unit Unit Unit Bool :=
  completedSelection.selectedModel

theorem completed_selection_result :
    completedSelection.EstablishedPlanarLargeRankSelectionAt
      completedSelectionModel := by
  apply
    completedSelection
      |>.applicable_route_establishes_planar_large_rank_selection
  simp [PlanarSelectionRouteApplicableAt,
    SelectedPlanarDiagramSemanticsAt,
    PlanarDiagramCalculationModel.TechnicalRouteApplicable,
    PlanarDiagramCalculationModel.DoubleLineSetup,
    PlanarDiagramCalculationModel.SelectionCalculation,
    PlanarDiagramCalculationModel.SelectionRules,
    PlanarDiagramCalculationModel.NonplanarContributionWitness,
    PlanarDiagramCalculationModel.AdditionalBoundaryContributionWitness,
    PlanarDiagramCalculationModel.PlanarMinimalBoundarySetup,
    PlanarDiagramCalculationModel.LeadingCalculation,
    PlanarDiagramCalculationModel.LargeRankTrajectory,
    completedSelectionModel, selectedModel, completedSelection]

theorem completed_selection_exhibits_nonvacuous_planar_diagram_selection :
    completedSelectionModel.NonvacuousPlanarDiagramSelectionAt :=
  completedSelection
    |>.established_planar_selection_exhibits_nonvacuous_planar_diagram_selection
      completed_selection_result

theorem
    completed_selection_does_not_supply_varying_rank_family_or_large_rank_organization :
    completedSelection.EstablishedPlanarLargeRankSelectionAt
        completedSelectionModel /\
      Not completedSelectionModel.RankIndexedFamilyVaries /\
        Not
          (completedSelectionModel.toLargeRankContext
            |>.FixedCouplingAsymptoticallyOrganizedAt
              completedSelectionModel.fixedRescaledCoupling
                completedSelectionModel.selectedRegime
                  completedSelectionModel.selectedObservableSector) := by
  have notVaries : Not completedSelectionModel.RankIndexedFamilyVaries := by
    rintro ⟨first, second, different⟩
    exact different rfl
  refine ⟨completed_selection_result, notVaries, ?_⟩
  intro organized
  exact notVaries organized.2.1.1

/--
A varying-rank technical route whose `planar` and `nonplanar` predicates
overlap. It completes the diagram-selection logic, but the nonplanar witness
is not a nonleading-topology witness.
-/
def overlappingPlanaritySelection :
    PlanarDiagramExpansionContext Bool Unit Unit Unit Bool where
  rankIndexedTheory
    | 0 => false
    | _ => true
  rescaledCouplingAt := fun _ => ()
  fixedRescaledCoupling := ()
  selectedRegime := ()
  selectedObservable := ()
  selectedDiagram := false
  observableIn := fun _ _ => True
  contributesTo := fun _ _ _ => True
  connectedDiagram := fun _ => True
  doubleLineRepresentation := fun _ => True
  eachClosedColorLoopContributesRank := fun _ => True
  verticesNormalizedAtFixedRescaledCoupling := fun _ => True
  planarDiagram := fun _ => True
  nonplanarDiagram := fun diagram => diagram = true
  hasAdditionalQuarkBoundary := fun diagram => diagram = true
  hasMinimumQuarkBoundariesFor := fun _ _ => True
  nonplanarSuppressedByTwoRankPowers := fun _ _ => True
  additionalQuarkBoundarySuppressedByOneRankPower := fun _ _ => True
  leadingAtLargeRank := fun _ _ => True

def overlappingPlanaritySelectionModel :
    PlanarDiagramCalculationModel Bool Unit Unit Unit Bool :=
  overlappingPlanaritySelection.selectedModel

theorem overlapping_planarity_selection_completes_technical_route :
    overlappingPlanaritySelection.EstablishedPlanarLargeRankSelectionAt
      overlappingPlanaritySelectionModel := by
  apply
    overlappingPlanaritySelection
      |>.applicable_route_establishes_planar_large_rank_selection
  simp [PlanarSelectionRouteApplicableAt,
    SelectedPlanarDiagramSemanticsAt,
    PlanarDiagramCalculationModel.TechnicalRouteApplicable,
    PlanarDiagramCalculationModel.DoubleLineSetup,
    PlanarDiagramCalculationModel.SelectionCalculation,
    PlanarDiagramCalculationModel.SelectionRules,
    PlanarDiagramCalculationModel.NonplanarContributionWitness,
    PlanarDiagramCalculationModel.AdditionalBoundaryContributionWitness,
    PlanarDiagramCalculationModel.PlanarMinimalBoundarySetup,
    PlanarDiagramCalculationModel.LeadingCalculation,
    PlanarDiagramCalculationModel.LargeRankTrajectory,
    overlappingPlanaritySelectionModel, selectedModel,
    overlappingPlanaritySelection]

theorem overlapping_planarity_rank_family_varies :
    overlappingPlanaritySelectionModel.RankIndexedFamilyVaries := by
  exact ⟨0, 1, Bool.false_ne_true⟩

theorem overlapping_planarity_has_no_topological_classification :
    Not
      overlappingPlanaritySelectionModel.TopologicalPlanarityClassification := by
  intro classification
  exact (classification true).1 rfl trivial

theorem
    varying_completed_selection_without_planarity_classification_is_not_large_rank_organized :
    overlappingPlanaritySelection.EstablishedPlanarLargeRankSelectionAt
        overlappingPlanaritySelectionModel /\
      overlappingPlanaritySelectionModel.RankIndexedFamilyVaries /\
        Not
          overlappingPlanaritySelectionModel.TopologicalPlanarityClassification /\
          Not
            (overlappingPlanaritySelectionModel.toLargeRankContext
              |>.FixedCouplingAsymptoticallyOrganizedAt
                overlappingPlanaritySelectionModel.fixedRescaledCoupling
                  overlappingPlanaritySelectionModel.selectedRegime
                    overlappingPlanaritySelectionModel.selectedObservableSector) := by
  refine
    ⟨overlapping_planarity_selection_completes_technical_route,
      overlapping_planarity_rank_family_varies,
      overlapping_planarity_has_no_topological_classification, ?_⟩
  intro organized
  rcases organized.2.2.1 with
    ⟨diagram, observable, selected, observableIn, relevant, notLeading⟩
  exact notLeading trivial

/--
The old selected-diagram-only shape could declare both conditional rules and
the leading output while exhibiting no suppressed correction at all. The
direct proposition rejects that vacuous case.
-/
def witnessFreeSelection :
    PlanarDiagramExpansionContext
      Unit Unit Unit Unit Unit where
  rankIndexedTheory := fun _ => ()
  rescaledCouplingAt := fun _ => ()
  fixedRescaledCoupling := ()
  selectedRegime := ()
  selectedObservable := ()
  selectedDiagram := ()
  observableIn := fun _ _ => True
  contributesTo := fun _ _ _ => True
  connectedDiagram := fun _ => True
  doubleLineRepresentation := fun _ => True
  eachClosedColorLoopContributesRank := fun _ => True
  verticesNormalizedAtFixedRescaledCoupling := fun _ => True
  planarDiagram := fun _ => True
  nonplanarDiagram := fun _ => False
  hasAdditionalQuarkBoundary := fun _ => False
  hasMinimumQuarkBoundariesFor := fun _ _ => True
  nonplanarSuppressedByTwoRankPowers := fun _ _ => True
  additionalQuarkBoundarySuppressedByOneRankPower := fun _ _ => True
  leadingAtLargeRank := fun _ _ => True

def witnessFreeSelectionModel :
    PlanarDiagramCalculationModel Unit Unit Unit Unit Unit :=
  witnessFreeSelection.selectedModel

theorem
    selection_rules_and_leading_output_without_corrections_do_not_exhibit_nonvacuous_selection :
    witnessFreeSelectionModel.DoubleLineSetup /\
      witnessFreeSelectionModel.SelectionRules /\
        witnessFreeSelectionModel.PlanarMinimalBoundarySetup /\
          witnessFreeSelectionModel.leadingAtLargeRank
              witnessFreeSelectionModel.diagram
                witnessFreeSelectionModel.selectedObservable /\
            ¬witnessFreeSelectionModel.NonvacuousPlanarDiagramSelectionAt := by
  simp [
    PlanarDiagramCalculationModel.DoubleLineSetup,
    PlanarDiagramCalculationModel.SelectionRules,
    PlanarDiagramCalculationModel.PlanarMinimalBoundarySetup,
    PlanarDiagramCalculationModel.LargeRankTrajectory,
    PlanarDiagramCalculationModel.NonvacuousPlanarDiagramSelectionAt,
    PlanarDiagramCalculationModel.WitnessedNonplanarSuppressionAt,
    PlanarDiagramCalculationModel.WitnessedAdditionalBoundarySuppressionAt,
    witnessFreeSelectionModel, witnessFreeSelection, selectedModel]

def theoryRejectsCompletedSelection :
    PlanarDiagramInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Bool where
  theoryUsesPlanarDiagramModel := fun _ _ => True
  planarDiagramModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim => Not (claim = .establishedSelection)
  physicalClaim := fun _ _ _ => True

theorem completed_selection_does_not_supply_theory_model_grounding :
    completedSelection.EstablishedPlanarLargeRankSelectionAt
        completedSelectionModel /\
      Not (completedSelection.TheoryModelGroundingAt
        theoryRejectsCompletedSelection .selected .selected
          completedSelectionModel) := by
  refine ⟨completed_selection_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2 PlanarDiagramClaim.establishedSelection
      ⟨completed_selection_result.1.1,
        completedSelection
          |>.established_planar_selection_realizes_every_shared_claim
            completed_selection_result .establishedSelection⟩
  exact transferred.2 rfl

def noTechnicalSelection :
    PlanarDiagramExpansionContext
      Unit Unit Unit Unit Unit where
  rankIndexedTheory := fun _ => ()
  rescaledCouplingAt := fun _ => ()
  fixedRescaledCoupling := ()
  selectedRegime := ()
  selectedObservable := ()
  selectedDiagram := ()
  observableIn := fun _ _ => True
  contributesTo := fun _ _ _ => True
  connectedDiagram := fun _ => True
  doubleLineRepresentation := fun _ => True
  eachClosedColorLoopContributesRank := fun _ => True
  verticesNormalizedAtFixedRescaledCoupling := fun _ => True
  planarDiagram := fun _ => True
  nonplanarDiagram := fun _ => True
  hasAdditionalQuarkBoundary := fun _ => True
  hasMinimumQuarkBoundariesFor := fun _ _ => True
  nonplanarSuppressedByTwoRankPowers := fun _ _ => False
  additionalQuarkBoundarySuppressedByOneRankPower := fun _ _ => False
  leadingAtLargeRank := fun _ _ => False

def allSelectionClaimsDeclaredTrue :
    PlanarDiagramInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit where
  theoryUsesPlanarDiagramModel := fun _ _ => True
  planarDiagramModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def noTechnicalSelectionModel :
    PlanarDiagramCalculationModel Unit Unit Unit Unit Unit :=
  noTechnicalSelection.selectedModel

def declaredSelectionGroundingWithoutTechnicalRoute :
    noTechnicalSelection.TheoryModelGroundingAt
      allSelectionClaimsDeclaredTrue .selected .selected
        noTechnicalSelectionModel := by
  apply
    noTechnicalSelection.theory_model_inputs_establish_grounding
      allSelectionClaimsDeclaredTrue
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · exact ⟨trivial, trivial, trivial, trivial, trivial, fun _rank => trivial⟩
    · exact ⟨0, (), trivial, trivial⟩
    · exact ⟨0, (), trivial, trivial⟩
    · exact ⟨fun _rank => rfl, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    noTechnicalSelection.TheoryModelGroundingAt
        allSelectionClaimsDeclaredTrue .selected .selected
          noTechnicalSelectionModel /\
      Not (noTechnicalSelection.PlanarSelectionRouteApplicableAt
        noTechnicalSelectionModel) := by
  refine ⟨declaredSelectionGroundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1 () trivial

theorem theory_and_world_claims_do_not_reconstruct_technical_route :
    let semantics :=
      noTechnicalSelection.toTheoryModelContext
        allSelectionClaimsDeclaredTrue
    (forall claim,
      semantics.theoryEntails
        (planarDiagramTheoryAt .selected noTechnicalSelectionModel)
          claim ()) /\
      (forall claim,
        semantics.trueIn
          (planarDiagramWorldAt .selected noTechnicalSelectionModel)
            claim ()) /\
        Not (noTechnicalSelection.PlanarSelectionRouteApplicableAt
          noTechnicalSelectionModel) := by
  dsimp
  constructor
  · intro claim
    trivial
  · constructor
    · intro claim
      trivial
    · intro route
      exact (route.2.2.1 route.2.1).1 () trivial

def outputsWithoutSelectedSetup :
    PlanarDiagramExpansionContext Unit Unit Unit Unit Unit where
  rankIndexedTheory := fun _ => ()
  rescaledCouplingAt := fun _ => ()
  fixedRescaledCoupling := ()
  selectedRegime := ()
  selectedObservable := ()
  selectedDiagram := ()
  observableIn := fun _ _ => True
  contributesTo := fun _ _ _ => True
  connectedDiagram := fun _ => False
  doubleLineRepresentation := fun _ => True
  eachClosedColorLoopContributesRank := fun _ => True
  verticesNormalizedAtFixedRescaledCoupling := fun _ => True
  planarDiagram := fun _ => True
  nonplanarDiagram := fun _ => True
  hasAdditionalQuarkBoundary := fun _ => True
  hasMinimumQuarkBoundariesFor := fun _ _ => True
  nonplanarSuppressedByTwoRankPowers := fun _ _ => True
  additionalQuarkBoundarySuppressedByOneRankPower := fun _ _ => True
  leadingAtLargeRank := fun _ _ => True

def outputsWithoutSelectedSetupModel :
    PlanarDiagramCalculationModel Unit Unit Unit Unit Unit :=
  outputsWithoutSelectedSetup.selectedModel

theorem planar_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSelectedSetupModel.SelectionRules /\
      outputsWithoutSelectedSetupModel.WitnessedNonplanarSuppressionAt /\
        outputsWithoutSelectedSetupModel.WitnessedAdditionalBoundarySuppressionAt /\
          outputsWithoutSelectedSetupModel.leadingAtLargeRank
              outputsWithoutSelectedSetupModel.diagram
                outputsWithoutSelectedSetupModel.selectedObservable /\
            Not (outputsWithoutSelectedSetup.TheoryModelGroundingAt
              allSelectionClaimsDeclaredTrue .selected .selected
                outputsWithoutSelectedSetupModel) := by
  refine ⟨?_, ?_, ?_, trivial, ?_⟩
  · simp [PlanarDiagramCalculationModel.SelectionRules,
      outputsWithoutSelectedSetupModel, outputsWithoutSelectedSetup,
      selectedModel]
  · exact ⟨0, (), trivial, trivial, trivial⟩
  · exact ⟨0, (), trivial, trivial, trivial⟩
  · intro grounding
    exact
      (outputsWithoutSelectedSetup
        |>.theory_model_grounding_exposes_selected_planar_setup
          allSelectionClaimsDeclaredTrue grounding).2.1.1

theorem completed_selection_realizes_structural_planar_selection_explanation :
    completedSelection.DirectStructuralPlanarSelectionExplanationAt
      completedSelectionModel := by
  apply
    completedSelection
      |>.applicable_route_realizes_structural_planar_selection_explanation
  exact
    completedSelection
      |>.established_selection_reconstructs_complete_route
        completed_selection_result

/--
The completed output-led selection and ordinary explanation do not manufacture
paper provenance when the selected source relation is false.
-/
theorem
    completed_selection_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedSelection.DirectStructuralPlanarSelectionExplanationAt
        completedSelectionModel /\
      Not
        (completedSelection.DirectSourceStructuralPlanarSelectionExplanationAt
          completedSelectionModel () (fun _derivation : Unit => False)) := by
  refine
    ⟨completed_selection_realizes_structural_planar_selection_explanation,
      ?_⟩
  intro sourceExplanation
  exact
    completedSelection
      |>.source_structural_planar_selection_explanation_exposes_derivation
        completedSelectionModel sourceExplanation

/--
Suppression and leading outputs without the selected double-line setup are a
real scoped phenomenon, but they do not explain themselves.
-/
theorem planar_selection_phenomenon_without_setup_has_no_structural_explanation :
    outputsWithoutSelectedSetupModel.ScopedPlanarSelectionPhenomenonAt /\
      Not
        (outputsWithoutSelectedSetup.DirectStructuralPlanarSelectionExplanationAt
          outputsWithoutSelectedSetupModel) := by
  have outputs := planar_outputs_without_selected_setup_cannot_ground
  refine
    ⟨⟨outputs.1, outputs.2.1, outputs.2.2.1, outputs.2.2.2.1⟩,
      ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2
  simpa [PlanarDiagramCalculationModel.DoubleLineSetup,
    outputsWithoutSelectedSetupModel, outputsWithoutSelectedSetup,
    selectedModel] using route.2.1.1

def selectedSemanticsContext :
    PlanarDiagramExpansionContext
      Bool Bool Bool Bool Bool where
  rankIndexedTheory := fun _ => false
  rescaledCouplingAt := fun _ => false
  fixedRescaledCoupling := false
  selectedRegime := false
  selectedObservable := false
  selectedDiagram := false
  observableIn := fun _ _ => False
  contributesTo := fun _ _ _ => False
  connectedDiagram := fun _ => False
  doubleLineRepresentation := fun _ => False
  eachClosedColorLoopContributesRank := fun _ => False
  verticesNormalizedAtFixedRescaledCoupling := fun _ => False
  planarDiagram := fun _ => False
  nonplanarDiagram := fun _ => False
  hasAdditionalQuarkBoundary := fun _ => False
  hasMinimumQuarkBoundariesFor := fun _ _ => False
  nonplanarSuppressedByTwoRankPowers := fun _ _ => False
  additionalQuarkBoundarySuppressedByOneRankPower := fun _ _ => False
  leadingAtLargeRank := fun _ _ => False

def selectedSemanticsModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDiagramModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with diagram := true }

def changedRankIndexedTheoryModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with rankIndexedTheory := fun _ => true }

def changedRescaledCouplingModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with rescaledCouplingAt := fun _ => true }

def changedFixedRescaledCouplingModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with fixedRescaledCoupling := true }

def changedSelectedRegimeModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedRegime := true }

def changedSelectedObservableModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedObservable := true }

def changedObservableInModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with observableIn := fun _ _ => True }

def changedContributesToModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with contributesTo := fun _ _ _ => True }

def changedConnectedDiagramModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with connectedDiagram := fun _ => True }

def changedDoubleLineRepresentationModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with doubleLineRepresentation := fun _ => True }

def changedColorLoopRankModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      eachClosedColorLoopContributesRank := fun _ => True }

def changedVertexNormalizationModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      verticesNormalizedAtFixedRescaledCoupling := fun _ => True }

def changedPlanarDiagramModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with planarDiagram := fun _ => True }

def changedNonplanarDiagramModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with nonplanarDiagram := fun _ => True }

def changedAdditionalBoundaryModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      hasAdditionalQuarkBoundary := fun _ => True }

def changedMinimumBoundaryModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      hasMinimumQuarkBoundariesFor := fun _ _ => True }

def changedNonplanarSuppressionModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      nonplanarSuppressedByTwoRankPowers := fun _ _ => True }

def changedBoundarySuppressionModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      additionalQuarkBoundarySuppressedByOneRankPower :=
        fun _ _ => True }

def changedLeadingAtLargeRankModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with leadingAtLargeRank := fun _ _ => True }

theorem selected_planar_diagram_data_are_not_semantically_inert :
    selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        selectedSemanticsModel /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedRankIndexedTheoryModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedRescaledCouplingModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedFixedRescaledCouplingModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedSelectedRegimeModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedSelectedObservableModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.diagram) selected
    simp [changedDiagramModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrArg (fun model => model.rankIndexedTheory) selected) 0
    simp [changedRankIndexedTheoryModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrArg (fun model => model.rescaledCouplingAt) selected) 0
    simp [changedRescaledCouplingModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.fixedRescaledCoupling) selected
    simp [changedFixedRescaledCouplingModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.selectedRegime) selected
    simp [changedSelectedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedObservable) selected
    simp [changedSelectedObservableModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed

theorem selected_planar_diagram_relations_are_not_semantically_inert :
    Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedObservableInModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedContributesToModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedConnectedDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedDoubleLineRepresentationModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedColorLoopRankModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedVertexNormalizationModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedPlanarDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedNonplanarDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedAdditionalBoundaryModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedMinimumBoundaryModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedNonplanarSuppressionModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedBoundarySuppressionModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedLeadingAtLargeRankModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrFun
        (congrFun (congrArg (fun model => model.observableIn) selected)
          false)
        false
    simp [changedObservableInModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrFun (congrArg (fun model => model.contributesTo) selected)
            false)
          false)
        false
    simp [changedContributesToModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun (congrArg (fun model => model.connectedDiagram) selected)
        false
    simp [changedConnectedDiagramModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrArg (fun model => model.doubleLineRepresentation) selected)
        false
    simp [changedDoubleLineRepresentationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrArg
          (fun model => model.eachClosedColorLoopContributesRank) selected)
        false
    simp [changedColorLoopRankModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrArg
          (fun model => model.verticesNormalizedAtFixedRescaledCoupling)
            selected)
        false
    simp [changedVertexNormalizationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun (congrArg (fun model => model.planarDiagram) selected)
        false
    simp [changedPlanarDiagramModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun (congrArg (fun model => model.nonplanarDiagram) selected)
        false
    simp [changedNonplanarDiagramModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrArg (fun model => model.hasAdditionalQuarkBoundary) selected)
        false
    simp [changedAdditionalBoundaryModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrArg (fun model => model.hasMinimumQuarkBoundariesFor)
            selected)
          false)
        false
    simp [changedMinimumBoundaryModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrArg (fun model => model.nonplanarSuppressedByTwoRankPowers)
            selected)
          false)
        false
    simp [changedNonplanarSuppressionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrArg
            (fun model =>
              model.additionalQuarkBoundarySuppressedByOneRankPower)
            selected)
          false)
        false
    simp [changedBoundarySuppressionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed
  · intro selected
    have changed :=
      congrFun
        (congrFun
          (congrArg (fun model => model.leadingAtLargeRank) selected)
          false)
        false
    simp [changedLeadingAtLargeRankModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel] at changed

theorem selected_planar_diagram_data_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        selectedSemanticsModel /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedRankIndexedTheoryModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedRescaledCouplingModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedFixedRescaledCouplingModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedSelectedRegimeModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedSelectedObservableModel)) /\
    (Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedObservableInModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedContributesToModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedConnectedDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedDoubleLineRepresentationModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedColorLoopRankModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedVertexNormalizationModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedPlanarDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedNonplanarDiagramModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedAdditionalBoundaryModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedMinimumBoundaryModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedNonplanarSuppressionModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedBoundarySuppressionModel) /\
      Not (selectedSemanticsContext.SelectedPlanarDiagramSemanticsAt
        changedLeadingAtLargeRankModel)) :=
  ⟨selected_planar_diagram_data_are_not_semantically_inert,
    selected_planar_diagram_relations_are_not_semantically_inert⟩

namespace ModelSensitivity

/--
A finite model with one selected leading diagram and an actual correction
diagram that is both nonplanar and has an additional quark boundary. The two
physical corrections need not coincide in paper adapters; sharing one finite
witness here keeps the direct sensitivity audit small.
-/
def directContext :
    PlanarDiagramExpansionContext
      Bool Bool Bool Bool Bool where
  rankIndexedTheory := fun _ => false
  rescaledCouplingAt := fun _ => false
  fixedRescaledCoupling := false
  selectedRegime := false
  selectedObservable := false
  selectedDiagram := false
  observableIn := fun observable regime =>
    observable = false ∧ regime = false
  contributesTo := fun _ theory observable =>
    theory = false ∧ observable = false
  connectedDiagram := fun diagram => diagram = false
  doubleLineRepresentation := fun diagram => diagram = false
  eachClosedColorLoopContributesRank := fun diagram => diagram = false
  verticesNormalizedAtFixedRescaledCoupling :=
    fun diagram => diagram = false
  planarDiagram := fun diagram => diagram = false
  nonplanarDiagram := fun diagram => diagram = true
  hasAdditionalQuarkBoundary := fun diagram => diagram = true
  hasMinimumQuarkBoundariesFor := fun diagram observable =>
    diagram = false ∧ observable = false
  nonplanarSuppressedByTwoRankPowers := fun diagram observable =>
    diagram = true ∧ observable = false
  additionalQuarkBoundarySuppressedByOneRankPower :=
    fun diagram observable => diagram = true ∧ observable = false
  leadingAtLargeRank := fun diagram observable =>
    diagram = false ∧ observable = false

def directModel :
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool :=
  directContext.selectedModel

inductive IndexMutation where
  | diagram
  | rankIndexedTheory
  | rescaledCouplingAt
  | fixedRescaledCoupling
  | selectedRegime
  | selectedObservable
deriving DecidableEq, Repr

def mutateIndex : IndexMutation ->
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool
  | .diagram => { directModel with diagram := true }
  | .rankIndexedTheory =>
      { directModel with rankIndexedTheory := fun _ => true }
  | .rescaledCouplingAt =>
      { directModel with rescaledCouplingAt := fun _ => true }
  | .fixedRescaledCoupling =>
      { directModel with fixedRescaledCoupling := true }
  | .selectedRegime => { directModel with selectedRegime := true }
  | .selectedObservable => { directModel with selectedObservable := true }

inductive RelationMutation where
  | observableIn
  | contributesTo
  | connectedDiagram
  | doubleLineRepresentation
  | eachClosedColorLoopContributesRank
  | verticesNormalizedAtFixedRescaledCoupling
  | planarDiagram
  | nonplanarDiagram
  | hasAdditionalQuarkBoundary
  | hasMinimumQuarkBoundariesFor
  | nonplanarSuppressedByTwoRankPowers
  | additionalQuarkBoundarySuppressedByOneRankPower
  | leadingAtLargeRank
deriving DecidableEq, Repr

def mutateRelation : RelationMutation ->
    PlanarDiagramCalculationModel Bool Bool Bool Bool Bool
  | .observableIn =>
      { directModel with observableIn := fun _ _ => False }
  | .contributesTo =>
      { directModel with contributesTo := fun _ _ _ => False }
  | .connectedDiagram =>
      { directModel with connectedDiagram := fun _ => False }
  | .doubleLineRepresentation =>
      { directModel with doubleLineRepresentation := fun _ => False }
  | .eachClosedColorLoopContributesRank =>
      { directModel with
          eachClosedColorLoopContributesRank := fun _ => False }
  | .verticesNormalizedAtFixedRescaledCoupling =>
      { directModel with
          verticesNormalizedAtFixedRescaledCoupling := fun _ => False }
  | .planarDiagram =>
      { directModel with planarDiagram := fun _ => False }
  | .nonplanarDiagram =>
      { directModel with nonplanarDiagram := fun _ => False }
  | .hasAdditionalQuarkBoundary =>
      { directModel with hasAdditionalQuarkBoundary := fun _ => False }
  | .hasMinimumQuarkBoundariesFor =>
      { directModel with
          hasMinimumQuarkBoundariesFor := fun _ _ => False }
  | .nonplanarSuppressedByTwoRankPowers =>
      { directModel with
          nonplanarSuppressedByTwoRankPowers := fun _ _ => False }
  | .additionalQuarkBoundarySuppressedByOneRankPower =>
      { directModel with
          additionalQuarkBoundarySuppressedByOneRankPower :=
            fun _ _ => False }
  | .leadingAtLargeRank =>
      { directModel with leadingAtLargeRank := fun _ _ => False }

theorem direct_model_exhibits_nonvacuous_planar_diagram_selection :
    directModel.NonvacuousPlanarDiagramSelectionAt := by
  simp [
    PlanarDiagramCalculationModel.NonvacuousPlanarDiagramSelectionAt,
    PlanarDiagramCalculationModel.DoubleLineSetup,
    PlanarDiagramCalculationModel.SelectionRules,
    PlanarDiagramCalculationModel.WitnessedNonplanarSuppressionAt,
    PlanarDiagramCalculationModel.WitnessedAdditionalBoundarySuppressionAt,
    PlanarDiagramCalculationModel.LargeRankTrajectory,
    directModel, directContext, selectedModel]

theorem
    every_selected_index_directly_changes_nonvacuous_planar_diagram_selection :
    ∀ mutation,
      ¬(mutateIndex mutation).NonvacuousPlanarDiagramSelectionAt := by
  intro mutation
  cases mutation <;>
    simp [
      PlanarDiagramCalculationModel.NonvacuousPlanarDiagramSelectionAt,
      PlanarDiagramCalculationModel.DoubleLineSetup,
      PlanarDiagramCalculationModel.SelectionRules,
      PlanarDiagramCalculationModel.WitnessedNonplanarSuppressionAt,
      PlanarDiagramCalculationModel.WitnessedAdditionalBoundarySuppressionAt,
      PlanarDiagramCalculationModel.LargeRankTrajectory,
      mutateIndex, directModel, directContext, selectedModel]

theorem
    every_route_relation_directly_changes_nonvacuous_planar_diagram_selection :
    ∀ mutation,
      ¬(mutateRelation mutation).NonvacuousPlanarDiagramSelectionAt := by
  intro mutation
  cases mutation <;>
    simp [
      PlanarDiagramCalculationModel.NonvacuousPlanarDiagramSelectionAt,
      PlanarDiagramCalculationModel.DoubleLineSetup,
      PlanarDiagramCalculationModel.SelectionRules,
      PlanarDiagramCalculationModel.WitnessedNonplanarSuppressionAt,
      PlanarDiagramCalculationModel.WitnessedAdditionalBoundarySuppressionAt,
      PlanarDiagramCalculationModel.LargeRankTrajectory,
      mutateRelation, directModel, directContext, selectedModel]

end ModelSensitivity

inductive PhysicalLargeRankDiagramSource where
  | tHooft1974PureGluonic
  | tHooft1974QuarkBoundary
  | wittenBaryons1979
deriving DecidableEq, Repr

structure PhysicalLargeRankDiagramReadout where
  source : PhysicalLargeRankDiagramSource
  gaugeRank : Nat
  bareCouplingSquaredNumerator : Nat
  bareCouplingSquaredDenominator : Nat
  fixedTHooftCouplingNumerator : Nat
  fixedTHooftCouplingDenominator : Nat
  handleCount : Nat
  quarkBoundaryCount : Nat
  topologicalRankExponent : Int
  baryonQuarkCount : Nat
  baryonQuarkPairCount : Nat
  constituentQuarkMass : Nat
  leadingBaryonMass : Nat
  fixedCouplingTrajectorySelected : Bool
  planarSeriesConvergenceEstablished : Bool
  confinementDerivedFromTopologyAlone : Bool
  exactFiniteRankBaryonSpectrumEstablished : Bool

def physicalTHooft1974PurePlanarDiagram :
    PhysicalLargeRankDiagramReadout where
  source := .tHooft1974PureGluonic
  gaugeRank := 4
  bareCouplingSquaredNumerator := 1
  bareCouplingSquaredDenominator := 4
  fixedTHooftCouplingNumerator := 1
  fixedTHooftCouplingDenominator := 1
  handleCount := 0
  quarkBoundaryCount := 0
  topologicalRankExponent := 2
  baryonQuarkCount := 0
  baryonQuarkPairCount := 0
  constituentQuarkMass := 0
  leadingBaryonMass := 0
  fixedCouplingTrajectorySelected := true
  planarSeriesConvergenceEstablished := false
  confinementDerivedFromTopologyAlone := false
  exactFiniteRankBaryonSpectrumEstablished := false

def physicalTHooft1974OneQuarkBoundaryDiagram :
    PhysicalLargeRankDiagramReadout where
  source := .tHooft1974QuarkBoundary
  gaugeRank := 4
  bareCouplingSquaredNumerator := 1
  bareCouplingSquaredDenominator := 4
  fixedTHooftCouplingNumerator := 1
  fixedTHooftCouplingDenominator := 1
  handleCount := 0
  quarkBoundaryCount := 1
  topologicalRankExponent := 1
  baryonQuarkCount := 0
  baryonQuarkPairCount := 0
  constituentQuarkMass := 0
  leadingBaryonMass := 0
  fixedCouplingTrajectorySelected := true
  planarSeriesConvergenceEstablished := false
  confinementDerivedFromTopologyAlone := false
  exactFiniteRankBaryonSpectrumEstablished := false

def physicalWitten1979LargeRankBaryon :
    PhysicalLargeRankDiagramReadout where
  source := .wittenBaryons1979
  gaugeRank := 4
  bareCouplingSquaredNumerator := 1
  bareCouplingSquaredDenominator := 4
  fixedTHooftCouplingNumerator := 1
  fixedTHooftCouplingDenominator := 1
  handleCount := 0
  quarkBoundaryCount := 1
  topologicalRankExponent := 1
  baryonQuarkCount := 4
  baryonQuarkPairCount := 6
  constituentQuarkMass := 1
  leadingBaryonMass := 4
  fixedCouplingTrajectorySelected := true
  planarSeriesConvergenceEstablished := false
  confinementDerivedFromTopologyAlone := false
  exactFiniteRankBaryonSpectrumEstablished := false

def PhysicalLargeRankTopologicalWeightAt
    (readout : PhysicalLargeRankDiagramReadout) : Prop :=
  readout.gaugeRank > 0 ∧
    readout.bareCouplingSquaredDenominator > 0 ∧
      readout.fixedTHooftCouplingDenominator > 0 ∧
        readout.bareCouplingSquaredNumerator * readout.gaugeRank *
            readout.fixedTHooftCouplingDenominator =
          readout.fixedTHooftCouplingNumerator *
            readout.bareCouplingSquaredDenominator ∧
          readout.topologicalRankExponent =
              2 - 2 * (readout.handleCount : Int) -
                (readout.quarkBoundaryCount : Int) ∧
            readout.fixedCouplingTrajectorySelected = true ∧
              readout.planarSeriesConvergenceEstablished = false ∧
                readout.confinementDerivedFromTopologyAlone = false

def PhysicalTHooftPurePlanarDiagramAt
    (readout : PhysicalLargeRankDiagramReadout) : Prop :=
  readout.source = .tHooft1974PureGluonic ∧
    PhysicalLargeRankTopologicalWeightAt readout ∧
      readout.handleCount = 0 ∧
        readout.quarkBoundaryCount = 0 ∧
          readout.topologicalRankExponent = 2

def PhysicalTHooftQuarkBoundaryDiagramAt
    (readout : PhysicalLargeRankDiagramReadout) : Prop :=
  readout.source = .tHooft1974QuarkBoundary ∧
    PhysicalLargeRankTopologicalWeightAt readout ∧
      readout.handleCount = 0 ∧
        readout.quarkBoundaryCount = 1 ∧
          readout.topologicalRankExponent = 1

def PhysicalWittenLargeRankBaryonAt
    (readout : PhysicalLargeRankDiagramReadout) : Prop :=
  readout.source = .wittenBaryons1979 ∧
    PhysicalLargeRankTopologicalWeightAt readout ∧
      readout.baryonQuarkCount = readout.gaugeRank ∧
        2 * readout.baryonQuarkPairCount =
            readout.gaugeRank * (readout.gaugeRank - 1) ∧
          readout.leadingBaryonMass =
              readout.gaugeRank * readout.constituentQuarkMass ∧
            readout.exactFiniteRankBaryonSpectrumEstablished = false

theorem physical_thooft_pure_planar_diagram_is_nonvacuous :
    PhysicalTHooftPurePlanarDiagramAt
      physicalTHooft1974PurePlanarDiagram := by
  simp [PhysicalTHooftPurePlanarDiagramAt,
    PhysicalLargeRankTopologicalWeightAt,
    physicalTHooft1974PurePlanarDiagram]

theorem physical_thooft_quark_boundary_diagram_is_nonvacuous :
    PhysicalTHooftQuarkBoundaryDiagramAt
      physicalTHooft1974OneQuarkBoundaryDiagram := by
  simp [PhysicalTHooftQuarkBoundaryDiagramAt,
    PhysicalLargeRankTopologicalWeightAt,
    physicalTHooft1974OneQuarkBoundaryDiagram]

theorem physical_witten_large_rank_baryon_is_nonvacuous :
    PhysicalWittenLargeRankBaryonAt physicalWitten1979LargeRankBaryon := by
  simp [PhysicalWittenLargeRankBaryonAt,
    PhysicalLargeRankTopologicalWeightAt,
    physicalWitten1979LargeRankBaryon]

def physicalTHooftNonplanarHandleSuppression :
    PhysicalLargeRankDiagramReadout :=
  { physicalTHooft1974PurePlanarDiagram with
    handleCount := 1
    topologicalRankExponent := 0 }

def physicalTHooftAdditionalQuarkBoundarySuppression :
    PhysicalLargeRankDiagramReadout :=
  { physicalTHooft1974OneQuarkBoundaryDiagram with
    quarkBoundaryCount := 2
    topologicalRankExponent := 0 }

def physicalTHooftWrongEulerRankExponent :
    PhysicalLargeRankDiagramReadout :=
  { physicalTHooft1974PurePlanarDiagram with topologicalRankExponent := 1 }

def physicalWittenWrongBaryonPairCount :
    PhysicalLargeRankDiagramReadout :=
  { physicalWitten1979LargeRankBaryon with baryonQuarkPairCount := 4 }

def physicalWittenPlanarConfinementOverclaim :
    PhysicalLargeRankDiagramReadout :=
  { physicalWitten1979LargeRankBaryon with
    confinementDerivedFromTopologyAlone := true }

theorem physical_handles_and_extra_boundaries_have_distinct_rank_suppression :
    PhysicalLargeRankTopologicalWeightAt
        physicalTHooftNonplanarHandleSuppression ∧
      PhysicalLargeRankTopologicalWeightAt
        physicalTHooftAdditionalQuarkBoundarySuppression ∧
        physicalTHooft1974PurePlanarDiagram.topologicalRankExponent -
              physicalTHooftNonplanarHandleSuppression.topologicalRankExponent =
            2 ∧
          physicalTHooft1974OneQuarkBoundaryDiagram.topologicalRankExponent -
                physicalTHooftAdditionalQuarkBoundarySuppression.topologicalRankExponent =
              1 := by
  simp [PhysicalLargeRankTopologicalWeightAt,
    physicalTHooftNonplanarHandleSuppression,
    physicalTHooftAdditionalQuarkBoundarySuppression,
    physicalTHooft1974PurePlanarDiagram,
    physicalTHooft1974OneQuarkBoundaryDiagram]

theorem physical_large_rank_diagrams_reject_wrong_euler_baryon_and_confinement_data :
    ¬PhysicalTHooftPurePlanarDiagramAt
        physicalTHooftWrongEulerRankExponent ∧
      ¬PhysicalWittenLargeRankBaryonAt physicalWittenWrongBaryonPairCount ∧
        ¬PhysicalWittenLargeRankBaryonAt
          physicalWittenPlanarConfinementOverclaim := by
  simp [PhysicalTHooftPurePlanarDiagramAt,
    PhysicalWittenLargeRankBaryonAt,
    PhysicalLargeRankTopologicalWeightAt,
    physicalTHooftWrongEulerRankExponent,
    physicalWittenWrongBaryonPairCount,
    physicalWittenPlanarConfinementOverclaim,
    physicalTHooft1974PurePlanarDiagram,
    physicalWitten1979LargeRankBaryon]

theorem
    planar_diagrams_distinguish_euler_handles_quark_boundaries_and_large_rank_baryons :
    PhysicalTHooftPurePlanarDiagramAt
        physicalTHooft1974PurePlanarDiagram ∧
      PhysicalTHooftQuarkBoundaryDiagramAt
        physicalTHooft1974OneQuarkBoundaryDiagram ∧
        PhysicalWittenLargeRankBaryonAt
          physicalWitten1979LargeRankBaryon ∧
          PhysicalLargeRankTopologicalWeightAt
            physicalTHooftNonplanarHandleSuppression ∧
            PhysicalLargeRankTopologicalWeightAt
              physicalTHooftAdditionalQuarkBoundarySuppression ∧
              physicalTHooft1974PurePlanarDiagram.topologicalRankExponent =
                  2 ∧
                physicalTHooft1974OneQuarkBoundaryDiagram.topologicalRankExponent =
                    1 ∧
                  physicalWitten1979LargeRankBaryon.baryonQuarkPairCount =
                      6 ∧
                    ¬PhysicalWittenLargeRankBaryonAt
                      physicalWittenPlanarConfinementOverclaim := by
  simp [PhysicalTHooftPurePlanarDiagramAt,
    PhysicalTHooftQuarkBoundaryDiagramAt,
    PhysicalWittenLargeRankBaryonAt,
    PhysicalLargeRankTopologicalWeightAt,
    physicalTHooftNonplanarHandleSuppression,
    physicalTHooftAdditionalQuarkBoundarySuppression,
    physicalWittenPlanarConfinementOverclaim,
    physicalTHooft1974PurePlanarDiagram,
    physicalTHooft1974OneQuarkBoundaryDiagram,
    physicalWitten1979LargeRankBaryon]

end Countermodels

end PlanarDiagramExpansionContext

end PhysicsLogic.Framework
