import PhysicsLogic.Framework.InflationaryPatch
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Explanation
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Expansion-Limited Bubble Transition Completion

Guth 1981 and Albrecht-Steinhardt 1982 independently use the same narrow
cosmological inference. A first-order transition proceeds through bubble
formation, accelerated expansion sufficient for the intended cosmological
role competes with bubble production and growth, and a paper-local
calculation establishes that a connected bubble network does not complete
the transition. A separate paper-local interpretation bridge records the
result as an incomplete-transition side effect of the selected mechanism.

The proof-free model retains all selected indices and exactly the five
proposition-valued relation families used by this inference. Its
theory/model/world grounding is independent of route completion.

This module does not define scalar fields, effective potentials, tunneling,
nucleation rates, percolation thresholds, bubble-wall thermalization,
entropy production, graceful exit, or model viability. Those meanings and
all calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uModel uInitial uMechanism uConsequence uPhase uRegime
  uTarget uRegion uTheory uWorld uDerivation

/--
The selected bubble-transition calculation is proof-free data. Besides its
physical indices, it retains exactly the proposition-valued relations used by
the shared route. It contains no proof that the route applies or that the
calculation represents a physical cosmology.
-/
structure BubbleTransitionCalculationModel
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
    (Mechanism : Type uMechanism)
    (Consequence : Type uConsequence) where
  model : Model
  initial : InitialCondition
  regime : Regime
  phase : Phase
  mechanism : Mechanism
  consequence : Consequence
  sideEffect : Mechanism → Model → InitialCondition → Consequence → Prop
  bubbleMediatedFirstOrderTransition : Phase → Prop
  sufficientAcceleratedExpansion :
    InitialCondition → Regime → Phase → Prop
  expansionOutpacesBubbleFormationAndGrowth :
    InitialCondition → Regime → Phase → Prop
  connectedBubbleCompletion :
    InitialCondition → Regime → Phase → Prop

/--
Proof-free physical indices selected by one bubble-completion route. The
constraint stores no setup, competition calculation, interpretation bridge,
or obstruction output.
-/
structure BubbleCompletionRouteConstraint
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
    (Mechanism : Type uMechanism)
    (Consequence : Type uConsequence) where
  model : Model
  initial : InitialCondition
  regime : Regime
  phase : Phase
  mechanism : Mechanism
  consequence : Consequence

/--
The ordinary bubble-completion constraint paired with one typed paper-local
derivation. The proposition-valued derivation relation keeps Guth's
percolation/thermalization route distinct from Albrecht-Steinhardt's
standard-bubble failure calculation even when both reach the same output.
-/
structure BubbleCompletionDerivationConstraint
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
    (Mechanism : Type uMechanism)
    (Consequence : Type uConsequence)
    (Derivation : Type uDerivation) where
  routeConstraint :
    BubbleCompletionRouteConstraint
      Model InitialCondition Regime Phase Mechanism Consequence
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated incomplete-transition phenomenon selected by the shared route.
It retains the six physical indices but no proof of expansion dominance,
failed connected completion, or the interpreted side effect.
-/
structure IncompleteBubbleTransitionPhenomenon
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
    (Mechanism : Type uMechanism)
    (Consequence : Type uConsequence) where
  model : Model
  initial : InitialCondition
  regime : Regime
  phase : Phase
  mechanism : Mechanism
  consequence : Consequence

namespace BubbleTransitionCalculationModel

variable
  {Model : Type uModel}
  {InitialCondition : Type uInitial}
  {Regime : Type uRegime}
  {Phase : Type uPhase}
  {Mechanism : Type uMechanism}
  {Consequence : Type uConsequence}
  (calculation :
    BubbleTransitionCalculationModel
      Model InitialCondition Regime Phase Mechanism Consequence)

/--
Direct setup for one model-native bubble-transition calculation. The selected
phase must really be bubble mediated and the selected initial/regime/phase
triple must really supply the accelerated expansion used by the route.
-/
def BubbleExpansionSetup : Prop :=
  calculation.bubbleMediatedFirstOrderTransition calculation.phase ∧
    calculation.sufficientAcceleratedExpansion
      calculation.initial calculation.regime calculation.phase

/--
The model-native paper-local competition calculation. It remains an explicit
implication, but the direct endpoint below also requires its antecedent and
outputs, so it cannot certify a bubble obstruction vacuously.
-/
def BubbleCompetitionCalculation : Prop :=
  calculation.BubbleExpansionSetup →
    calculation.expansionOutpacesBubbleFormationAndGrowth
        calculation.initial calculation.regime calculation.phase ∧
      ¬calculation.connectedBubbleCompletion
        calculation.initial calculation.regime calculation.phase

/--
The model-native interpretation bridge from the calculated obstruction to the
selected incomplete-transition side effect.
-/
def IncompleteTransitionBridge : Prop :=
  calculation.BubbleExpansionSetup →
    calculation.expansionOutpacesBubbleFormationAndGrowth
        calculation.initial calculation.regime calculation.phase →
      ¬calculation.connectedBubbleCompletion
          calculation.initial calculation.regime calculation.phase →
        calculation.sideEffect
          calculation.mechanism calculation.model calculation.initial
            calculation.consequence

/-- Direct obstruction and interpretation outputs after the route is used. -/
def BubbleCompletionOutputsAt : Prop :=
  calculation.expansionOutpacesBubbleFormationAndGrowth
      calculation.initial calculation.regime calculation.phase ∧
    ¬calculation.connectedBubbleCompletion
        calculation.initial calculation.regime calculation.phase ∧
      calculation.sideEffect
        calculation.mechanism calculation.model calculation.initial
          calculation.consequence

/--
Direct physical content of one completed bubble-transition obstruction.
Unlike the context-selected established proposition, this endpoint drops exact
record equality while retaining an actual setup, the calculated expansion
dominance and failed connected completion, and the interpreted
incomplete-transition side effect on one model. It stores neither
implication-valued paper-local contract.
-/
def NonvacuousBubbleCompletionObstructionAt : Prop :=
  calculation.BubbleExpansionSetup ∧
    calculation.BubbleCompletionOutputsAt

/-- The proof-free route constraint selected by one calculation. -/
def selectedBubbleCompletionRouteConstraint :
    BubbleCompletionRouteConstraint
      Model InitialCondition Regime Phase Mechanism Consequence where
  model := calculation.model
  initial := calculation.initial
  regime := calculation.regime
  phase := calculation.phase
  mechanism := calculation.mechanism
  consequence := calculation.consequence

/-- The selected route constraint with one paper-local derivation. -/
def selectedBubbleCompletionDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BubbleCompletionDerivationConstraint
      Model InitialCondition Regime Phase Mechanism Consequence Derivation where
  routeConstraint := calculation.selectedBubbleCompletionRouteConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free incomplete-transition phenomenon selected by one model. -/
def selectedIncompleteBubbleTransitionPhenomenon :
    IncompleteBubbleTransitionPhenomenon
      Model InitialCondition Regime Phase Mechanism Consequence where
  model := calculation.model
  initial := calculation.initial
  regime := calculation.regime
  phase := calculation.phase
  mechanism := calculation.mechanism
  consequence := calculation.consequence

end BubbleTransitionCalculationModel

/-- The containing cosmological theory remains distinct from the calculation. -/
structure BubbleTransitionTheory
    (Theory : Type uTheory)
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
    (Mechanism : Type uMechanism)
    (Consequence : Type uConsequence) where
  theory : Theory
  calculation :
    BubbleTransitionCalculationModel
      Model InitialCondition Regime Phase Mechanism Consequence

/-- The represented cosmological world remains distinct from model and theory. -/
structure BubbleTransitionWorld
    (World : Type uWorld)
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
    (Mechanism : Type uMechanism)
    (Consequence : Type uConsequence) where
  world : World
  calculation :
    BubbleTransitionCalculationModel
      Model InitialCondition Regime Phase Mechanism Consequence

/-- The exact shared claims established by the Guth and Albrecht-Steinhardt routes. -/
inductive BubbleTransitionClaim where
  | selectedBubbleTransitionData
  | selectedBubbleExpansionSetup
  | competitionCalculation
  | incompleteTransitionBridge
  | expansionOutpacesBubbleFormationAndGrowth
  | connectedBubbleCompletionFails
  | incompleteTransitionSideEffect
  | establishedBubbleCompletionObstruction
  | nonvacuousBubbleCompletionObstruction

/--
Paper-local interpretation of a selected bubble-transition calculation.
Theory use and representation of a physical cosmology are independent
bridges.
-/
structure BubbleTransitionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
  (Mechanism : Type uMechanism)
  (Consequence : Type uConsequence) where
  theoryUsesBubbleTransitionModel :
    Theory →
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence →
      Prop
  bubbleTransitionModelRepresentsWorld :
    BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence →
      World → Prop
  theoryClaim :
    Theory →
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence →
      BubbleTransitionClaim → Prop
  physicalClaim :
    World →
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence →
      BubbleTransitionClaim → Prop

def bubbleTransitionTheoryAt
    {Theory : Type uTheory}
    {Model : Type uModel}
    {InitialCondition : Type uInitial}
    {Regime : Type uRegime}
    {Phase : Type uPhase}
    {Mechanism : Type uMechanism}
    {Consequence : Type uConsequence}
    (theory : Theory)
    (calculation :
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence) :
    BubbleTransitionTheory
      Theory Model InitialCondition Regime Phase Mechanism Consequence :=
  ⟨theory, calculation⟩

def bubbleTransitionWorldAt
    {World : Type uWorld}
    {Model : Type uModel}
    {InitialCondition : Type uInitial}
    {Regime : Type uRegime}
    {Phase : Type uPhase}
    {Mechanism : Type uMechanism}
    {Consequence : Type uConsequence}
    (world : World)
    (calculation :
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence) :
    BubbleTransitionWorld
      World Model InitialCondition Regime Phase Mechanism Consequence :=
  ⟨world, calculation⟩

/--
Technical data for a bubble-mediated first-order transition in which
accelerated expansion competes with connected phase completion.

The side-effect semantics are inherited from the mature explanation
foundation. Bubble physics and the selected expansion regime remain
paper-local predicates.
-/
structure BubbleTransitionCompletionContext
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Mechanism : Type uMechanism)
    (Consequence : Type uConsequence)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  viability :
    Explanation.MechanismViabilityContext
      Model InitialCondition Mechanism Consequence
  selectedModel : Model
  selectedInitial : InitialCondition
  selectedRegime : Regime
  selectedPhase : Phase
  selectedMechanism : Mechanism
  incompleteTransitionConsequence : Consequence
  bubbleMediatedFirstOrderTransition : Phase → Prop
  sufficientAcceleratedExpansion :
    InitialCondition → Regime → Phase → Prop
  expansionOutpacesBubbleFormationAndGrowth :
    InitialCondition → Regime → Phase → Prop
  connectedBubbleCompletion :
    InitialCondition → Regime → Phase → Prop

/--
Construct the exact proof-free calculation selected by a shared context at
one initial condition, regime, and phase.
-/
def bubbleTransitionCalculationModelAt
    {Model : Type uModel}
    {InitialCondition : Type uInitial}
    {Mechanism : Type uMechanism}
    {Consequence : Type uConsequence}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    (context :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime)
    (initial : InitialCondition)
    (regime : Regime)
    (phase : Phase) :
    BubbleTransitionCalculationModel
      Model InitialCondition Regime Phase Mechanism Consequence where
  model := context.selectedModel
  initial := initial
  regime := regime
  phase := phase
  mechanism := context.selectedMechanism
  consequence := context.incompleteTransitionConsequence
  sideEffect := context.viability.sideEffect
  bubbleMediatedFirstOrderTransition :=
    context.bubbleMediatedFirstOrderTransition
  sufficientAcceleratedExpansion := context.sufficientAcceleratedExpansion
  expansionOutpacesBubbleFormationAndGrowth :=
    context.expansionOutpacesBubbleFormationAndGrowth
  connectedBubbleCompletion := context.connectedBubbleCompletion

namespace BubbleTransitionCompletionContext

variable
  {Model : Type uModel}
  {InitialCondition : Type uInitial}
  {Mechanism : Type uMechanism}
  {Consequence : Type uConsequence}
  {Phase : Type uPhase}
  {Regime : Type uRegime}
  (context :
    BubbleTransitionCompletionContext
      Model InitialCondition Mechanism Consequence Phase Regime)

/-- The unique six-index bubble-transition calculation selected by context. -/
def selectedCalculation :
    BubbleTransitionCalculationModel
      Model InitialCondition Regime Phase Mechanism Consequence :=
  bubbleTransitionCalculationModelAt context
    context.selectedInitial context.selectedRegime context.selectedPhase

/--
The calculation is exactly the context-selected physical data at its declared
initial condition, regime, and phase. This equality retains all six indices
and all five proposition-valued relation families.
-/
def SelectedBubbleTransitionDataAt
    (calculation :
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence) : Prop :=
  calculation = context.selectedCalculation

/--
The paper has selected a bubble-mediated first-order transition and an
expansion regime sufficient for the intended cosmological role.
-/
def BubbleExpansionSetupAt
    (initial : InitialCondition) (regime : Regime) (phase : Phase) : Prop :=
  (bubbleTransitionCalculationModelAt context initial regime phase)
    |>.BubbleExpansionSetup

/-- Exact context selection plus an inhabited bubble-expansion setup. -/
def SelectedBubbleTransitionSetupAt
    (calculation :
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence) : Prop :=
  context.SelectedBubbleTransitionDataAt calculation ∧
    calculation.BubbleExpansionSetup

/--
The paper-local competition calculation. The setup alone does not determine
whether expansion outpaces bubble formation or whether a connected completion
network forms.
-/
def BubbleCompetitionCalculationAt
    (initial : InitialCondition) (regime : Regime) (phase : Phase) : Prop :=
  (bubbleTransitionCalculationModelAt context initial regime phase)
    |>.BubbleCompetitionCalculation

/--
The physical interpretation bridge from failed connected bubble completion
to the selected incomplete-transition side effect.
-/
def IncompleteTransitionBridgeAt
    (initial : InitialCondition) (regime : Regime) (phase : Phase) : Prop :=
  (bubbleTransitionCalculationModelAt context initial regime phase)
    |>.IncompleteTransitionBridge

def BubbleCompletionRouteApplicableAt
    (initial : InitialCondition) (regime : Regime) (phase : Phase) : Prop :=
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  context.SelectedBubbleTransitionSetupAt calculation ∧
    context.BubbleCompetitionCalculationAt initial regime phase ∧
      context.IncompleteTransitionBridgeAt initial regime phase

/--
The established shared result stores exact selected semantics and direct
physical obstruction outputs, not the implication-valued route.
-/
def EstablishedBubbleCompletionObstructionAt
    (initial : InitialCondition) (regime : Regime) (phase : Phase) : Prop :=
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  context.SelectedBubbleTransitionDataAt calculation ∧
    calculation.NonvacuousBubbleCompletionObstructionAt

/-!
The structural projection is deliberately route-bounded. A candidate
satisfies the ordinary constraint only through exact selected calculation
semantics and the complete setup/competition/interpretation route. The
source-sensitive projection additionally requires one realized typed
paper-local derivation; common incomplete-transition output alone therefore
cannot erase source provenance.
-/
def toStructuralExplanationContext
    (initial : InitialCondition) (regime : Regime) (phase : Phase) :
    StructuralExplanationContext
      (BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence)
      (BubbleCompletionRouteConstraint
        Model InitialCondition Regime Phase Mechanism Consequence)
      (IncompleteBubbleTransitionPhenomenon
        Model InitialCondition Regime Phase Mechanism Consequence)
      Unit where
  satisfies := fun calculation constraint scope =>
    calculation =
        bubbleTransitionCalculationModelAt context initial regime phase ∧
      constraint = calculation.selectedBubbleCompletionRouteConstraint ∧
        scope = () ∧
          context.BubbleCompletionRouteApplicableAt initial regime phase
  phenomenonObtains := fun calculation phenomenon scope =>
    calculation =
        bubbleTransitionCalculationModelAt context initial regime phase ∧
      phenomenon =
          calculation.selectedIncompleteBubbleTransitionPhenomenon ∧
        scope = () ∧
          calculation.BubbleCompletionOutputsAt

/-- Ordinary structural explanation of one selected completion obstruction. -/
def DirectStructuralBubbleCompletionObstructionExplanationAt
    (initial : InitialCondition) (regime : Regime) (phase : Phase) : Prop :=
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  (context.toStructuralExplanationContext initial regime phase)
    |>.StructurallyExplains calculation
      calculation.selectedIncompleteBubbleTransitionPhenomenon ()

def toSourceStructuralExplanationContext
    (initial : InitialCondition) (regime : Regime) (phase : Phase)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence)
      (BubbleCompletionDerivationConstraint
        Model InitialCondition Regime Phase Mechanism Consequence Derivation)
      (IncompleteBubbleTransitionPhenomenon
        Model InitialCondition Regime Phase Mechanism Consequence)
      Unit where
  satisfies := fun calculation constraint scope =>
    calculation =
        bubbleTransitionCalculationModelAt context initial regime phase ∧
      constraint =
          calculation.selectedBubbleCompletionDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            ((context.toStructuralExplanationContext initial regime phase)
              |>.satisfies calculation
                calculation.selectedBubbleCompletionRouteConstraint scope)
  phenomenonObtains :=
    (context.toStructuralExplanationContext initial regime phase)
      |>.phenomenonObtains

/-- Source-sensitive structural explanation of one selected obstruction. -/
def DirectSourceStructuralBubbleCompletionObstructionExplanationAt
    (initial : InitialCondition) (regime : Regime) (phase : Phase)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  (context.toSourceStructuralExplanationContext
      initial regime phase sourceDerivation derivationObtains)
    |>.StructurallyExplains calculation
      calculation.selectedIncompleteBubbleTransitionPhenomenon ()

/--
Paper-independent semantics of every claim retained by the shared
bubble-completion obstruction.
-/
def BubbleTransitionClaimHoldsAt
    (calculation :
      BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence)
    (claim : BubbleTransitionClaim) : Prop :=
  match claim with
  | .selectedBubbleTransitionData =>
      context.SelectedBubbleTransitionDataAt calculation
  | .selectedBubbleExpansionSetup =>
      context.BubbleExpansionSetupAt
        calculation.initial calculation.regime calculation.phase
  | .competitionCalculation =>
      context.BubbleCompetitionCalculationAt
        calculation.initial calculation.regime calculation.phase
  | .incompleteTransitionBridge =>
      context.IncompleteTransitionBridgeAt
        calculation.initial calculation.regime calculation.phase
  | .expansionOutpacesBubbleFormationAndGrowth =>
      context.expansionOutpacesBubbleFormationAndGrowth
        calculation.initial calculation.regime calculation.phase
  | .connectedBubbleCompletionFails =>
      ¬context.connectedBubbleCompletion
        calculation.initial calculation.regime calculation.phase
  | .incompleteTransitionSideEffect =>
      context.viability.sideEffect
        context.selectedMechanism context.selectedModel calculation.initial
          context.incompleteTransitionConsequence
  | .establishedBubbleCompletionObstruction =>
      context.EstablishedBubbleCompletionObstructionAt
        calculation.initial calculation.regime calculation.phase
  | .nonvacuousBubbleCompletionObstruction =>
      calculation.NonvacuousBubbleCompletionObstructionAt

/--
Interpret a selected competition calculation without identifying it with its
containing cosmological theory or represented physical universe.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence) :
    TheoryModelContext
      (BubbleTransitionWorld
        World Model InitialCondition Regime Phase Mechanism Consequence)
      (BubbleTransitionTheory
        Theory Model InitialCondition Regime Phase Mechanism Consequence)
      (BubbleTransitionCalculationModel
        Model InitialCondition Regime Phase Mechanism Consequence)
      BubbleTransitionClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.SelectedBubbleTransitionSetupAt calculation ∧
        interpretation.theoryUsesBubbleTransitionModel
          theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.SelectedBubbleTransitionSetupAt calculation ∧
        interpretation.bubbleTransitionModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedBubbleTransitionDataAt calculation ∧
      context.BubbleTransitionClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesBubbleTransitionModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.bubbleTransitionModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence)
    (theory : Theory)
    (world : World)
    (initial : InitialCondition)
    (regime : Regime)
    (phase : Phase) : Prop :=
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory
        calculation
        (bubbleTransitionTheoryAt theory calculation)
        ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        calculation
        (bubbleTransitionWorldAt world calculation)
        ())

def TheoryModelGroundedBubbleCompletionObstructionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence)
    (theory : Theory)
    (world : World)
    (initial : InitialCondition)
    (regime : Regime)
    (phase : Phase) : Prop :=
  context.EstablishedBubbleCompletionObstructionAt initial regime phase ∧
    context.TheoryModelGroundingAt
      interpretation theory world initial regime phase

theorem setup_calculation_and_bridge_make_route_applicable
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (selectedSetup :
      context.SelectedBubbleTransitionSetupAt
        (bubbleTransitionCalculationModelAt context initial regime phase))
    (calculation :
      context.BubbleCompetitionCalculationAt initial regime phase)
    (bridge : context.IncompleteTransitionBridgeAt initial regime phase) :
    context.BubbleCompletionRouteApplicableAt initial regime phase :=
  ⟨selectedSetup, calculation, bridge⟩

theorem applicable_route_establishes_bubble_completion_obstruction
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (applicable :
      context.BubbleCompletionRouteApplicableAt initial regime phase) :
    context.EstablishedBubbleCompletionObstructionAt
      initial regime phase := by
  rcases applicable with ⟨⟨selected, setup⟩, calculation, bridge⟩
  have competition := calculation setup
  exact
    ⟨selected, setup, competition.1, competition.2,
      bridge setup competition.1 competition.2⟩

/--
The raw complete bubble route structurally explains its selected
incomplete-transition phenomenon without consuming an established endpoint.
-/
theorem
    applicable_route_realizes_structural_bubble_completion_obstruction_explanation
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (applicable :
      context.BubbleCompletionRouteApplicableAt initial regime phase) :
    context.DirectStructuralBubbleCompletionObstructionExplanationAt
      initial regime phase := by
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext initial regime phase)
    calculation calculation.selectedBubbleCompletionRouteConstraint
      calculation.selectedIncompleteBubbleTransitionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _scope, candidateRoute⟩
    rcases candidateRoute with
      ⟨⟨_selected, setup⟩, competitionCalculation, bridge⟩
    have competition := competitionCalculation setup
    have outputs :
        calculation.BubbleCompletionOutputsAt :=
      ⟨competition.1, competition.2,
        bridge setup competition.1 competition.2⟩
    exact ⟨rfl, rfl, rfl, outputs⟩

/--
A realized paper derivation and raw complete bubble route explain the
selected obstruction without consuming the established or ordinary endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_bubble_completion_obstruction_explanation
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.BubbleCompletionRouteApplicableAt initial regime phase) :
    context.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
      initial regime phase sourceDerivation derivationObtains := by
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      initial regime phase sourceDerivation derivationObtains)
    calculation
      (calculation.selectedBubbleCompletionDerivationConstraint
        sourceDerivation derivationObtains)
      calculation.selectedIncompleteBubbleTransitionPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope,
          candidateRoute⟩
    rcases candidateRoute with
      ⟨⟨_selected, setup⟩, competitionCalculation, bridge⟩
    have competition := competitionCalculation setup
    exact
      ⟨rfl, rfl, rfl, competition.1, competition.2,
        bridge setup competition.1 competition.2⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_bubble_completion_obstruction_explanation_exposes_derivation
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
        initial regime phase sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary bubble explanation. -/
theorem
    source_structural_bubble_completion_obstruction_explanation_entails_ordinary_explanation
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
        initial regime phase sourceDerivation derivationObtains) :
    context.DirectStructuralBubbleCompletionObstructionExplanationAt
      initial regime phase := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_bubble_completion_obstruction_explanation
        ordinarySatisfies.2.2.2

/--
Structural explanation entails the direct nonvacuous bubble obstruction, not
merely the proposition that an implication-valued route exists.
-/
theorem
    structural_bubble_completion_obstruction_explanation_entails_nonvacuous_obstruction
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (explanation :
      context.DirectStructuralBubbleCompletionObstructionExplanationAt
        initial regime phase) :
    (bubbleTransitionCalculationModelAt context initial regime phase)
      |>.NonvacuousBubbleCompletionObstructionAt := by
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext initial regime phase)
      calculation calculation.selectedIncompleteBubbleTransitionPhenomenon
        () explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2
  exact ⟨route.1.2, obtains.2.2.2⟩

/-- Established obstruction is exact selection plus direct physical content. -/
theorem established_obstruction_iff_selected_and_nonvacuous
    {initial : InitialCondition} {regime : Regime} {phase : Phase} :
    context.EstablishedBubbleCompletionObstructionAt initial regime phase ↔
      (context.SelectedBubbleTransitionDataAt
          (bubbleTransitionCalculationModelAt context initial regime phase) ∧
        BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt
          (bubbleTransitionCalculationModelAt context initial regime phase)) :=
  Iff.rfl

/--
After the implication-valued calculation and bridge have been consumed, an
established obstruction exposes the complete direct model-native route.
-/
theorem
    established_obstruction_exhibits_nonvacuous_bubble_completion_obstruction
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    (bubbleTransitionCalculationModelAt context initial regime phase)
      |>.NonvacuousBubbleCompletionObstructionAt :=
  established.2

/-- Direct outputs reconstruct both implication-valued paper-local stages. -/
theorem established_obstruction_exposes_complete_route
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    context.BubbleCompletionRouteApplicableAt initial regime phase := by
  rcases established with
    ⟨selected, setup, outpaces, noCompletion, sideEffect⟩
  exact
    ⟨⟨selected, setup⟩,
      (fun _setup => ⟨outpaces, noCompletion⟩),
      (fun _setup _outpaces _noCompletion => sideEffect)⟩

/--
The technical obstruction becomes a pointwise failure of viability only after
the selected initial condition is in scope, the mechanism applies there, and
the paper classifies the incomplete-transition consequence as unacceptable.
-/
theorem established_obstruction_and_unacceptability_establish_scoped_viability_failure
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase)
    (admissible :
      context.viability.admissible context.selectedModel initial)
    (applies :
      context.viability.mechanismApplies
        context.selectedMechanism context.selectedModel initial)
    (unacceptable :
      context.viability.unacceptable context.selectedModel
        context.incompleteTransitionConsequence) :
    context.viability.FailsViabilityAt
      context.selectedMechanism context.selectedModel initial :=
  Explanation.unacceptable_side_effect_establishes_scoped_viability_failure
    context.viability context.selectedMechanism context.selectedModel
      initial context.incompleteTransitionConsequence admissible applies
        established.2.2.2.2 unacceptable

theorem established_obstruction_realizes_every_shared_claim
    {initial : InitialCondition}
    {regime : Regime}
    {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    ∀ claim,
      context.BubbleTransitionClaimHoldsAt
        (bubbleTransitionCalculationModelAt context initial regime phase)
        claim := by
  intro claim
  have route := context.established_obstruction_exposes_complete_route established
  cases claim with
  | selectedBubbleTransitionData => exact established.1
  | selectedBubbleExpansionSetup => exact established.2.1
  | competitionCalculation => exact route.2.1
  | incompleteTransitionBridge => exact route.2.2
  | expansionOutpacesBubbleFormationAndGrowth => exact established.2.2.1
  | connectedBubbleCompletionFails => exact established.2.2.2.1
  | incompleteTransitionSideEffect => exact established.2.2.2.2
  | establishedBubbleCompletionObstruction => exact established
  | nonvacuousBubbleCompletionObstruction =>
      exact
        context
          |>.established_obstruction_exhibits_nonvacuous_bubble_completion_obstruction
            established

/--
Ground one exactly selected bubble-transition model through an inhabited
bubble-expansion setup, paper-local theory use, world representation, and
conditional claim transfer. No competition calculation, failed-completion
result, or side-effect premise is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence)
    {theory : Theory}
    {world : World}
    {initial : InitialCondition}
    {regime : Regime}
    {phase : Phase}
    (setup :
      context.SelectedBubbleTransitionSetupAt
        (bubbleTransitionCalculationModelAt context initial regime phase))
    (theoryUse :
      interpretation.theoryUsesBubbleTransitionModel theory
        (bubbleTransitionCalculationModelAt context initial regime phase))
    (worldRepresentation :
      interpretation.bubbleTransitionModelRepresentsWorld
        (bubbleTransitionCalculationModelAt context initial regime phase)
        world)
    (theoryTransfer :
      ∀ claim,
        context.BubbleTransitionClaimHoldsAt
            (bubbleTransitionCalculationModelAt context initial regime phase)
            claim →
          interpretation.theoryClaim theory
            (bubbleTransitionCalculationModelAt context initial regime phase)
            claim)
    (worldTransfer :
      ∀ claim,
        context.BubbleTransitionClaimHoldsAt
            (bubbleTransitionCalculationModelAt context initial regime phase)
            claim →
          interpretation.physicalClaim world
            (bubbleTransitionCalculationModelAt context initial regime phase)
            claim) :
    context.TheoryModelGroundingAt
      interpretation theory world initial regime phase := by
  let calculation :=
    bubbleTransitionCalculationModelAt context initial regime phase
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        calculation (bubbleTransitionTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation (bubbleTransitionWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

/-- Grounding exposes exact selection and the inhabited expansion setup. -/
theorem theory_model_grounding_exposes_selected_bubble_transition_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism Consequence}
    {theory : Theory}
    {world : World}
    {initial : InitialCondition}
    {regime : Regime}
    {phase : Phase}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world initial regime phase) :
    context.SelectedBubbleTransitionSetupAt
      (bubbleTransitionCalculationModelAt context initial regime phase) :=
  grounding.1.1.2.1

theorem established_obstruction_and_grounding_establish_grounded_obstruction
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence)
    {theory : Theory}
    {world : World}
    {initial : InitialCondition}
    {regime : Regime}
    {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world initial regime phase) :
    context.TheoryModelGroundedBubbleCompletionObstructionAt
      interpretation theory world initial regime phase :=
  ⟨established, grounding⟩

theorem grounded_obstruction_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence}
    {theory : Theory}
    {world : World}
    {initial : InitialCondition}
    {regime : Regime}
    {phase : Phase}
    (grounded :
      context.TheoryModelGroundedBubbleCompletionObstructionAt
        interpretation theory world initial regime phase) :
    context.BubbleCompletionRouteApplicableAt initial regime phase :=
  context.established_obstruction_exposes_complete_route grounded.1

theorem grounded_obstruction_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence}
    {theory : Theory}
    {world : World}
    {initial : InitialCondition}
    {regime : Regime}
    {phase : Phase}
    (grounded :
      context.TheoryModelGroundedBubbleCompletionObstructionAt
        interpretation theory world initial regime phase) :
    context.TheoryModelGroundingAt
      interpretation theory world initial regime phase :=
  grounded.2

theorem grounded_obstruction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      BubbleTransitionInterpretation
        Theory World Model InitialCondition Regime Phase Mechanism
          Consequence}
    {theory : Theory}
    {world : World}
    {initial : InitialCondition}
    {regime : Regime}
    {phase : Phase}
    (grounded :
      context.TheoryModelGroundedBubbleCompletionObstructionAt
        interpretation theory world initial regime phase) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
          |>.theoryEntails
            (bubbleTransitionTheoryAt
              theory
              (bubbleTransitionCalculationModelAt
                context initial regime phase))
            claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (bubbleTransitionWorldAt
              world
              (bubbleTransitionCalculationModelAt
                context initial regime phase))
            claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails
          (bubbleTransitionCalculationModelAt
            context initial regime phase)
          claim () :=
    ⟨grounded.1.1,
      context.established_obstruction_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        (bubbleTransitionCalculationModelAt
          context initial regime phase)
        (bubbleTransitionTheoryAt
          theory
          (bubbleTransitionCalculationModelAt context initial regime phase))
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        (bubbleTransitionCalculationModelAt
          context initial regime phase)
        (bubbleTransitionWorldAt
          world
          (bubbleTransitionCalculationModelAt context initial regime phase))
        claim () modelConclusion grounded.2.2⟩

theorem established_route_exposes_expansion_competition
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    context.sufficientAcceleratedExpansion initial regime phase ∧
      context.expansionOutpacesBubbleFormationAndGrowth
          initial regime phase ∧
        ¬context.connectedBubbleCompletion initial regime phase :=
  ⟨established.2.1.2, established.2.2.1, established.2.2.2.1⟩

theorem established_route_exposes_complete_setup
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    context.BubbleExpansionSetupAt initial regime phase :=
  established.2.1

theorem established_route_exposes_competition_calculation
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    context.BubbleCompetitionCalculationAt initial regime phase :=
  (context.established_obstruction_exposes_complete_route established).2.1

theorem established_route_exposes_incomplete_transition_bridge
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    context.IncompleteTransitionBridgeAt initial regime phase :=
  (context.established_obstruction_exposes_complete_route established).2.2

theorem established_route_records_incomplete_transition_assessment
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    context.viability.sideEffect
      context.selectedMechanism context.selectedModel initial
        context.incompleteTransitionConsequence :=
  established.2.2.2.2

theorem established_route_exposes_complete_route
    {initial : InitialCondition} {regime : Regime} {phase : Phase}
    (established :
      context.EstablishedBubbleCompletionObstructionAt
        initial regime phase) :
    context.BubbleCompletionRouteApplicableAt initial regime phase :=
  context.established_obstruction_exposes_complete_route established

namespace Countermodels

def bubbleTransitionWithoutSufficientExpansion :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      sideEffect := fun _ _ _ _ => False
      unacceptable := fun _ _ => False }
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => False
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => False
  connectedBubbleCompletion := fun _ _ _ => True

theorem bubble_transition_does_not_supply_sufficient_expansion :
    bubbleTransitionWithoutSufficientExpansion.bubbleMediatedFirstOrderTransition () ∧
      ¬bubbleTransitionWithoutSufficientExpansion.sufficientAcceleratedExpansion () () () :=
  ⟨trivial, id⟩

def expansionWithoutCompetitionCalculation :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability := bubbleTransitionWithoutSufficientExpansion.viability
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => True
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => False
  connectedBubbleCompletion := fun _ _ _ => True

theorem sufficient_expansion_does_not_supply_competition_calculation :
    expansionWithoutCompetitionCalculation.BubbleExpansionSetupAt () () () ∧
      ¬expansionWithoutCompetitionCalculation.BubbleCompetitionCalculationAt () () () := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro calculation
  exact calculation ⟨trivial, trivial⟩ |>.1

def outpacedExpansionWithConnectedCompletion :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability := bubbleTransitionWithoutSufficientExpansion.viability
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => True
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => True
  connectedBubbleCompletion := fun _ _ _ => True

theorem expansion_outpacing_bubbles_does_not_imply_failed_completion :
    outpacedExpansionWithConnectedCompletion.BubbleExpansionSetupAt
        () () () ∧
      outpacedExpansionWithConnectedCompletion.expansionOutpacesBubbleFormationAndGrowth
        () () () ∧
      outpacedExpansionWithConnectedCompletion.connectedBubbleCompletion
        () () () ∧
      ¬outpacedExpansionWithConnectedCompletion.BubbleCompetitionCalculationAt
        () () () := by
  refine ⟨⟨trivial, trivial⟩, trivial, trivial, ?_⟩
  intro calculation
  exact calculation ⟨trivial, trivial⟩ |>.2 trivial

def failedCompletionWithoutOutpacing :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability := bubbleTransitionWithoutSufficientExpansion.viability
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => True
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => False
  connectedBubbleCompletion := fun _ _ _ => False

theorem failed_completion_does_not_identify_expansion_competition :
    failedCompletionWithoutOutpacing.BubbleExpansionSetupAt () () () ∧
      ¬failedCompletionWithoutOutpacing.connectedBubbleCompletion () () () ∧
      ¬failedCompletionWithoutOutpacing.BubbleCompetitionCalculationAt
        () () () := by
  refine ⟨⟨trivial, trivial⟩, id, ?_⟩
  intro calculation
  exact calculation ⟨trivial, trivial⟩ |>.1

def obstructionWithoutIncompleteTransitionBridge :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability := bubbleTransitionWithoutSufficientExpansion.viability
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => True
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => True
  connectedBubbleCompletion := fun _ _ _ => False

theorem failed_connected_completion_does_not_supply_side_effect_bridge :
    obstructionWithoutIncompleteTransitionBridge.BubbleExpansionSetupAt
        () () () ∧
      obstructionWithoutIncompleteTransitionBridge.expansionOutpacesBubbleFormationAndGrowth
        () () () ∧
      ¬obstructionWithoutIncompleteTransitionBridge.connectedBubbleCompletion () () () ∧
      ¬obstructionWithoutIncompleteTransitionBridge.IncompleteTransitionBridgeAt () () () := by
  refine ⟨⟨trivial, trivial⟩, trivial, id, ?_⟩
  intro bridge
  exact bridge ⟨trivial, trivial⟩ trivial id

def sideEffectWithoutBubbleTransition :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability :=
    { bubbleTransitionWithoutSufficientExpansion.viability with
      sideEffect := fun _ _ _ _ => True }
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => False
  sufficientAcceleratedExpansion := fun _ _ _ => False
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => False
  connectedBubbleCompletion := fun _ _ _ => False

theorem incomplete_transition_side_effect_does_not_reconstruct_bubble_route :
    sideEffectWithoutBubbleTransition.viability.sideEffect () () () () ∧
      ¬sideEffectWithoutBubbleTransition.BubbleExpansionSetupAt () () () :=
  ⟨trivial, fun setup => setup.1⟩

def vacuousCalculationAndBridgeWithoutSetup :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability := bubbleTransitionWithoutSufficientExpansion.viability
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => False
  sufficientAcceleratedExpansion := fun _ _ _ => False
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => False
  connectedBubbleCompletion := fun _ _ _ => True

def vacuousCalculationAndBridgeWithoutSetupModel :
    BubbleTransitionCalculationModel Unit Unit Unit Unit Unit Unit :=
  vacuousCalculationAndBridgeWithoutSetup.selectedCalculation

theorem implication_valued_calculation_and_bridge_without_setup_are_not_applicable :
    vacuousCalculationAndBridgeWithoutSetup.BubbleCompetitionCalculationAt
        () () () ∧
      vacuousCalculationAndBridgeWithoutSetup.IncompleteTransitionBridgeAt
        () () () ∧
      ¬vacuousCalculationAndBridgeWithoutSetup.BubbleExpansionSetupAt
        () () () ∧
      ¬vacuousCalculationAndBridgeWithoutSetup.BubbleCompletionRouteApplicableAt
        () () () ∧
      ¬(vacuousCalculationAndBridgeWithoutSetup
        |>.EstablishedBubbleCompletionObstructionAt () () ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact setup.1
  · intro applicable
    exact applicable.1.2.1
  · intro established
    exact established.2.1.1

theorem
    implication_valued_calculation_and_bridge_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationAndBridgeWithoutSetup.BubbleCompetitionCalculationAt
        () () () ∧
      vacuousCalculationAndBridgeWithoutSetup.IncompleteTransitionBridgeAt
        () () () ∧
      ¬(vacuousCalculationAndBridgeWithoutSetupModel
        |>.NonvacuousBubbleCompletionObstructionAt) := by
  refine
    ⟨implication_valued_calculation_and_bridge_without_setup_are_not_applicable.1,
      implication_valued_calculation_and_bridge_without_setup_are_not_applicable.2.1,
      ?_⟩
  intro direct
  simpa [
    BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt,
    BubbleTransitionCalculationModel.BubbleExpansionSetup,
    vacuousCalculationAndBridgeWithoutSetupModel,
    BubbleTransitionCompletionContext.selectedCalculation,
    bubbleTransitionCalculationModelAt,
    vacuousCalculationAndBridgeWithoutSetup] using direct.1.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedTechnicalContext :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      sideEffect := fun _ _ _ _ => True
      unacceptable := fun _ _ => False }
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => True
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => True
  connectedBubbleCompletion := fun _ _ _ => False

def completedTechnicalResult :
    completedTechnicalContext.EstablishedBubbleCompletionObstructionAt
      () () () :=
  completedTechnicalContext
    |>.applicable_route_establishes_bubble_completion_obstruction
      ⟨⟨rfl, trivial, trivial⟩,
        fun _ => ⟨trivial, id⟩,
        fun _ _ _ => trivial⟩

theorem
    completed_bubble_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedTechnicalContext.EstablishedBubbleCompletionObstructionAt
        () () () ∧
      (completedTechnicalContext
        |>.DirectStructuralBubbleCompletionObstructionExplanationAt
          () () ()) ∧
        ¬(completedTechnicalContext
          |>.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
            () () () () (fun _ : Unit => False)) := by
  have route :=
    completedTechnicalContext
      |>.established_obstruction_exposes_complete_route
        completedTechnicalResult
  have ordinary :=
    completedTechnicalContext
      |>.applicable_route_realizes_structural_bubble_completion_obstruction_explanation
        route
  refine ⟨completedTechnicalResult, ordinary, ?_⟩
  intro source
  exact
    completedTechnicalContext
      |>.source_structural_bubble_completion_obstruction_explanation_exposes_derivation
        source

theorem completed_obstruction_without_unacceptability_does_not_establish_viability_failure :
    completedTechnicalContext.EstablishedBubbleCompletionObstructionAt
        () () () ∧
      ¬completedTechnicalContext.viability.FailsViabilityAt
        () () () := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro failure
  obtain ⟨consequence, sideEffect, unacceptable⟩ := failure.2.2
  exact unacceptable

def theoryRejectsEstablishedObstruction :
    BubbleTransitionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesBubbleTransitionModel := fun _ _ => True
  bubbleTransitionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedBubbleCompletionObstruction
  physicalClaim := fun _ _ _ => True

theorem completed_bubble_obstruction_does_not_supply_theory_model_grounding :
    completedTechnicalContext.EstablishedBubbleCompletionObstructionAt
        () () () ∧
      ¬completedTechnicalContext.TheoryModelGroundingAt
        theoryRejectsEstablishedObstruction .selected .selected () () () := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      BubbleTransitionClaim.establishedBubbleCompletionObstruction
      ⟨rfl, completedTechnicalResult⟩
  exact transferred.2 rfl

def allBubbleTransitionClaimsDeclaredTrue :
    BubbleTransitionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit where
  theoryUsesBubbleTransitionModel := fun _ _ => True
  bubbleTransitionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedBubbleTransitionGroundingWithoutRoute :
    expansionWithoutCompetitionCalculation.TheoryModelGroundingAt
      allBubbleTransitionClaimsDeclaredTrue
      .selected .selected () () () := by
  apply
    expansionWithoutCompetitionCalculation
      |>.theory_model_inputs_establish_grounding
        allBubbleTransitionClaimsDeclaredTrue
  · exact ⟨rfl, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_bubble_completion_route :
    expansionWithoutCompetitionCalculation.TheoryModelGroundingAt
      allBubbleTransitionClaimsDeclaredTrue
        .selected .selected () () () ∧
      ¬(expansionWithoutCompetitionCalculation
        |>.BubbleCompletionRouteApplicableAt () () ()) := by
  refine ⟨selectedBubbleTransitionGroundingWithoutRoute, ?_⟩
  intro applicable
  exact sufficient_expansion_does_not_supply_competition_calculation.2
    applicable.2.1

theorem theory_and_world_obstruction_claims_do_not_reconstruct_bubble_route :
    let calculation :=
      bubbleTransitionCalculationModelAt
        expansionWithoutCompetitionCalculation () () ()
    let semantic :=
      expansionWithoutCompetitionCalculation.toTheoryModelContext
        allBubbleTransitionClaimsDeclaredTrue
    let theory :=
      bubbleTransitionTheoryAt TestTheory.selected calculation
    let world :=
      bubbleTransitionWorldAt TestWorld.selected calculation
    semantic.theoryEntails
        theory .establishedBubbleCompletionObstruction () ∧
      semantic.trueIn
          world .establishedBubbleCompletionObstruction () ∧
        ¬(expansionWithoutCompetitionCalculation
          |>.EstablishedBubbleCompletionObstructionAt () () ()) := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro established
  exact sufficient_expansion_does_not_supply_competition_calculation.2
    (expansionWithoutCompetitionCalculation
      |>.established_obstruction_exposes_complete_route established).2.1

def outputsWithoutSelectedBubbleSetup :
    BubbleTransitionCompletionContext
      Unit Unit Unit Unit Unit Unit where
  viability :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      sideEffect := fun _ _ _ _ => True
      unacceptable := fun _ _ => True }
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := ()
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => False
  sufficientAcceleratedExpansion := fun _ _ _ => False
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => True
  connectedBubbleCompletion := fun _ _ _ => False

def outputsWithoutSelectedBubbleSetupModel :
    BubbleTransitionCalculationModel Unit Unit Unit Unit Unit Unit :=
  outputsWithoutSelectedBubbleSetup.selectedCalculation

/-- Direct obstruction outputs cannot replace the selected physical setup. -/
theorem bubble_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSelectedBubbleSetupModel.BubbleCompletionOutputsAt ∧
      ¬outputsWithoutSelectedBubbleSetup.SelectedBubbleTransitionSetupAt
        outputsWithoutSelectedBubbleSetupModel ∧
      ¬outputsWithoutSelectedBubbleSetup.TheoryModelGroundingAt
        allBubbleTransitionClaimsDeclaredTrue
          .selected .selected () () () := by
  have outputs :
      outputsWithoutSelectedBubbleSetupModel.BubbleCompletionOutputsAt := by
    simp [BubbleTransitionCalculationModel.BubbleCompletionOutputsAt,
      outputsWithoutSelectedBubbleSetupModel,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      outputsWithoutSelectedBubbleSetup]
  have noSetup :
      ¬outputsWithoutSelectedBubbleSetup.SelectedBubbleTransitionSetupAt
        outputsWithoutSelectedBubbleSetupModel := by
    intro setup
    exact setup.2.1
  refine ⟨outputs, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (outputsWithoutSelectedBubbleSetup
      |>.theory_model_grounding_exposes_selected_bubble_transition_setup
        grounding)

/--
Finite audit interpretation of the complete source-shaped obstruction route.
The selected truth values follow the roles on Guth preprint pp. 20-22 and
Albrecht-Steinhardt journal p. 1221. The Bool carrier and unacceptability
classification are audit data, not claims attributed to either paper.
-/
def selectedBubbleTransitionDataContext :
    BubbleTransitionCompletionContext
      Bool Bool Bool Bool Bool Bool where
  viability :=
    { admissible := fun model initial =>
        model = true ∧ initial = true
      mechanismApplies := fun mechanism model initial =>
        mechanism = true ∧ model = true ∧ initial = true
      sideEffect := fun mechanism model initial consequence =>
        mechanism = true ∧ model = true ∧ initial = true ∧
          consequence = true
      unacceptable := fun model consequence =>
        model = true ∧ consequence = true }
  selectedModel := true
  selectedInitial := true
  selectedRegime := true
  selectedPhase := true
  selectedMechanism := true
  incompleteTransitionConsequence := true
  bubbleMediatedFirstOrderTransition := fun phase => phase = true
  sufficientAcceleratedExpansion :=
    fun initial regime phase =>
      initial = true ∧ regime = true ∧ phase = true
  expansionOutpacesBubbleFormationAndGrowth :=
    fun initial regime phase =>
      initial = true ∧ regime = true ∧ phase = true
  connectedBubbleCompletion := fun initial regime phase =>
    initial = false ∨ regime = false ∨ phase = false

def selectedBubbleTransitionDataCalculation :=
  selectedBubbleTransitionDataContext.selectedCalculation

def changedSelectedBubbleModelCalculation :=
  { selectedBubbleTransitionDataCalculation with model := false }

def changedSelectedBubbleInitialCalculation :=
  { selectedBubbleTransitionDataCalculation with initial := false }

def changedSelectedBubbleRegimeCalculation :=
  { selectedBubbleTransitionDataCalculation with regime := false }

def changedSelectedBubblePhaseCalculation :=
  { selectedBubbleTransitionDataCalculation with phase := false }

def changedSelectedBubbleMechanismCalculation :=
  { selectedBubbleTransitionDataCalculation with mechanism := false }

def changedSelectedBubbleConsequenceCalculation :=
  { selectedBubbleTransitionDataCalculation with consequence := false }

def changedBubbleSideEffectCalculation :=
  { selectedBubbleTransitionDataCalculation with
      sideEffect := fun _ _ _ _ => False }

def changedBubbleMediationCalculation :=
  { selectedBubbleTransitionDataCalculation with
      bubbleMediatedFirstOrderTransition := fun _ => False }

def changedSufficientExpansionCalculation :=
  { selectedBubbleTransitionDataCalculation with
      sufficientAcceleratedExpansion := fun _ _ _ => False }

def changedExpansionCompetitionCalculation :=
  { selectedBubbleTransitionDataCalculation with
      expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => False }

def changedConnectedCompletionCalculation :=
  { selectedBubbleTransitionDataCalculation with
      connectedBubbleCompletion := fun _ _ _ => True }

theorem selected_semantics_model_has_nonvacuous_bubble_completion_obstruction :
    (selectedBubbleTransitionDataContext
      |>.EstablishedBubbleCompletionObstructionAt true true true) ∧
      selectedBubbleTransitionDataContext.viability.FailsViabilityAt
        true true true := by
  have established :
      selectedBubbleTransitionDataContext
        |>.EstablishedBubbleCompletionObstructionAt true true true := by
    apply applicable_route_establishes_bubble_completion_obstruction
    apply setup_calculation_and_bridge_make_route_applicable
    · simp [SelectedBubbleTransitionSetupAt,
        SelectedBubbleTransitionDataAt,
        BubbleTransitionCalculationModel.BubbleExpansionSetup,
        BubbleTransitionCompletionContext.selectedCalculation,
        bubbleTransitionCalculationModelAt,
        selectedBubbleTransitionDataContext]
    · intro _setup
      simp [bubbleTransitionCalculationModelAt,
        selectedBubbleTransitionDataContext]
    · intro _setup _outpaces _notCompleted
      simp [bubbleTransitionCalculationModelAt,
        selectedBubbleTransitionDataContext]
  refine ⟨established, ?_⟩
  apply
    established_obstruction_and_unacceptability_establish_scoped_viability_failure
      selectedBubbleTransitionDataContext established
  · simp [selectedBubbleTransitionDataContext]
  · simp [selectedBubbleTransitionDataContext]
  · simp [selectedBubbleTransitionDataContext]

theorem
    selected_semantics_model_realizes_nonvacuous_bubble_completion_obstruction :
    selectedBubbleTransitionDataCalculation
      |>.NonvacuousBubbleCompletionObstructionAt :=
  selectedBubbleTransitionDataContext
    |>.established_obstruction_exhibits_nonvacuous_bubble_completion_obstruction
      selected_semantics_model_has_nonvacuous_bubble_completion_obstruction.1

theorem
    all_six_selected_bubble_transition_indices_directly_change_nonvacuous_obstruction :
    (selectedBubbleTransitionDataCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedSelectedBubbleModelCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedSelectedBubbleInitialCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedSelectedBubbleRegimeCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedSelectedBubblePhaseCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedSelectedBubbleMechanismCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedSelectedBubbleConsequenceCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) := by
  simp [
    BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt,
    BubbleTransitionCalculationModel.BubbleExpansionSetup,
    BubbleTransitionCalculationModel.BubbleCompletionOutputsAt,
    selectedBubbleTransitionDataCalculation,
    changedSelectedBubbleModelCalculation,
    changedSelectedBubbleInitialCalculation,
    changedSelectedBubbleRegimeCalculation,
    changedSelectedBubblePhaseCalculation,
    changedSelectedBubbleMechanismCalculation,
    changedSelectedBubbleConsequenceCalculation,
    BubbleTransitionCompletionContext.selectedCalculation,
    bubbleTransitionCalculationModelAt,
    selectedBubbleTransitionDataContext]

theorem
    all_five_bubble_transition_relation_families_directly_change_nonvacuous_obstruction :
    (selectedBubbleTransitionDataCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedBubbleSideEffectCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedBubbleMediationCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedSufficientExpansionCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedExpansionCompetitionCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) ∧
      ¬(changedConnectedCompletionCalculation
        |>.NonvacuousBubbleCompletionObstructionAt) := by
  simp [
    BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt,
    BubbleTransitionCalculationModel.BubbleExpansionSetup,
    BubbleTransitionCalculationModel.BubbleCompletionOutputsAt,
    selectedBubbleTransitionDataCalculation,
    changedBubbleSideEffectCalculation,
    changedBubbleMediationCalculation,
    changedSufficientExpansionCalculation,
    changedExpansionCompetitionCalculation,
    changedConnectedCompletionCalculation,
    BubbleTransitionCompletionContext.selectedCalculation,
    bubbleTransitionCalculationModelAt,
    selectedBubbleTransitionDataContext]

theorem all_six_selected_bubble_transition_indices_are_semantically_active :
    let selected := selectedBubbleTransitionDataCalculation
    selected.sideEffect
        selected.mechanism selected.model selected.initial
          selected.consequence ∧
      ¬(changedSelectedBubbleModelCalculation.sideEffect
        changedSelectedBubbleModelCalculation.mechanism
          changedSelectedBubbleModelCalculation.model
            changedSelectedBubbleModelCalculation.initial
              changedSelectedBubbleModelCalculation.consequence) ∧
      selected.sufficientAcceleratedExpansion
        selected.initial selected.regime selected.phase ∧
      ¬(changedSelectedBubbleInitialCalculation.sufficientAcceleratedExpansion
        changedSelectedBubbleInitialCalculation.initial
          changedSelectedBubbleInitialCalculation.regime
            changedSelectedBubbleInitialCalculation.phase) ∧
      selected.sufficientAcceleratedExpansion
        selected.initial selected.regime selected.phase ∧
      ¬(changedSelectedBubbleRegimeCalculation.sufficientAcceleratedExpansion
        changedSelectedBubbleRegimeCalculation.initial
          changedSelectedBubbleRegimeCalculation.regime
            changedSelectedBubbleRegimeCalculation.phase) ∧
      selected.bubbleMediatedFirstOrderTransition selected.phase ∧
      ¬(changedSelectedBubblePhaseCalculation.bubbleMediatedFirstOrderTransition
          changedSelectedBubblePhaseCalculation.phase) ∧
      selected.sideEffect
        selected.mechanism selected.model selected.initial
          selected.consequence ∧
      ¬(changedSelectedBubbleMechanismCalculation.sideEffect
        changedSelectedBubbleMechanismCalculation.mechanism
          changedSelectedBubbleMechanismCalculation.model
            changedSelectedBubbleMechanismCalculation.initial
              changedSelectedBubbleMechanismCalculation.consequence) ∧
      selected.sideEffect
        selected.mechanism selected.model selected.initial
          selected.consequence ∧
      ¬(changedSelectedBubbleConsequenceCalculation.sideEffect
        changedSelectedBubbleConsequenceCalculation.mechanism
          changedSelectedBubbleConsequenceCalculation.model
            changedSelectedBubbleConsequenceCalculation.initial
              changedSelectedBubbleConsequenceCalculation.consequence) := by
  dsimp
  simp [selectedBubbleTransitionDataCalculation,
    changedSelectedBubbleModelCalculation,
    changedSelectedBubbleInitialCalculation,
    changedSelectedBubbleRegimeCalculation,
    changedSelectedBubblePhaseCalculation,
    changedSelectedBubbleMechanismCalculation,
    changedSelectedBubbleConsequenceCalculation,
    BubbleTransitionCompletionContext.selectedCalculation,
    bubbleTransitionCalculationModelAt,
    selectedBubbleTransitionDataContext]

theorem all_five_bubble_transition_relation_families_change_selected_route_semantics :
    let selected := selectedBubbleTransitionDataCalculation
    selected.sideEffect true true true true ∧
      ¬(changedBubbleSideEffectCalculation.sideEffect true true true true) ∧
      selected.bubbleMediatedFirstOrderTransition true ∧
      ¬(changedBubbleMediationCalculation.bubbleMediatedFirstOrderTransition
        true) ∧
      selected.sufficientAcceleratedExpansion true true true ∧
      ¬(changedSufficientExpansionCalculation.sufficientAcceleratedExpansion
        true true true) ∧
      selected.expansionOutpacesBubbleFormationAndGrowth true true true ∧
      ¬(changedExpansionCompetitionCalculation
        |>.expansionOutpacesBubbleFormationAndGrowth true true true) ∧
      ¬(selected.connectedBubbleCompletion true true true) ∧
      changedConnectedCompletionCalculation.connectedBubbleCompletion
        true true true := by
  dsimp
  simp [selectedBubbleTransitionDataCalculation,
    changedBubbleSideEffectCalculation, changedBubbleMediationCalculation,
    changedSufficientExpansionCalculation,
    changedExpansionCompetitionCalculation,
    changedConnectedCompletionCalculation,
    BubbleTransitionCompletionContext.selectedCalculation,
    bubbleTransitionCalculationModelAt,
    selectedBubbleTransitionDataContext]

theorem selected_bubble_transition_data_are_not_semantically_inert :
    selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        selectedBubbleTransitionDataCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedSelectedBubbleModelCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedSelectedBubbleInitialCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedSelectedBubbleRegimeCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedSelectedBubblePhaseCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedSelectedBubbleMechanismCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedSelectedBubbleConsequenceCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedBubbleSideEffectCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedBubbleMediationCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedSufficientExpansionCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedExpansionCompetitionCalculation ∧
      ¬selectedBubbleTransitionDataContext.SelectedBubbleTransitionDataAt
        changedConnectedCompletionCalculation := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have modelEq :=
      congrArg BubbleTransitionCalculationModel.model selected
    simp [changedSelectedBubbleModelCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at modelEq
  · intro selected
    have initialEq :=
      congrArg BubbleTransitionCalculationModel.initial selected
    simp [changedSelectedBubbleInitialCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at initialEq
  · intro selected
    have regimeEq :=
      congrArg BubbleTransitionCalculationModel.regime selected
    simp [changedSelectedBubbleRegimeCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at regimeEq
  · intro selected
    have phaseEq :=
      congrArg BubbleTransitionCalculationModel.phase selected
    simp [changedSelectedBubblePhaseCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at phaseEq
  · intro selected
    have mechanismEq :=
      congrArg BubbleTransitionCalculationModel.mechanism selected
    simp [changedSelectedBubbleMechanismCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at mechanismEq
  · intro selected
    have consequenceEq :=
      congrArg BubbleTransitionCalculationModel.consequence selected
    simp [changedSelectedBubbleConsequenceCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at consequenceEq
  · intro selected
    have relationEq :=
      congrArg BubbleTransitionCalculationModel.sideEffect selected
    have atFalse :=
      congrFun (congrFun (congrFun (congrFun relationEq true) true) true)
        true
    simp [changedBubbleSideEffectCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at atFalse
  · intro selected
    have relationEq :=
      congrArg
        BubbleTransitionCalculationModel.bubbleMediatedFirstOrderTransition
        selected
    have atFalse := congrFun relationEq true
    simp [changedBubbleMediationCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at atFalse
  · intro selected
    have relationEq :=
      congrArg
        BubbleTransitionCalculationModel.sufficientAcceleratedExpansion
        selected
    have atFalse :=
      congrFun (congrFun (congrFun relationEq true) true) true
    simp [changedSufficientExpansionCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at atFalse
  · intro selected
    have relationEq :=
      congrArg
        BubbleTransitionCalculationModel.expansionOutpacesBubbleFormationAndGrowth
        selected
    have atFalse :=
      congrFun (congrFun (congrFun relationEq true) true) true
    simp [changedExpansionCompetitionCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at atFalse
  · intro selected
    have relationEq :=
      congrArg BubbleTransitionCalculationModel.connectedBubbleCompletion
        selected
    have atFalse :=
      congrFun (congrFun (congrFun relationEq true) true) true
    simp [changedConnectedCompletionCalculation,
      selectedBubbleTransitionDataCalculation,
      BubbleTransitionCompletionContext.selectedCalculation,
      bubbleTransitionCalculationModelAt,
      selectedBubbleTransitionDataContext] at atFalse

open InflationaryPatchContext.Countermodels

inductive PhysicalInflationBubbleRegime where
  | subcriticalSlowFalseVacuumNucleation
  | counterfactualNearCWStandardBubbleNucleation
  | rapidConnectedNucleation
deriving DecidableEq, Repr

inductive PhysicalInflationBubbleConsequence where
  | disconnectedFiniteBubbleClusters
  | collisionThermalizationWithoutConnectedPercolation
deriving DecidableEq, Repr

def physicalOldFalseVacuumBubbleContext :
    BubbleTransitionCompletionContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationMechanism
        PhysicalInflationBubbleConsequence PhysicalInflationPhase
          PhysicalInflationBubbleRegime where
  viability :=
    { admissible := fun model initial =>
        match model, initial with
        | .supercooledFirstOrderFalseVacuumCosmology,
            .stronglySupercooledMetastableFalseVacuum => True
        | .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation => True
        | _, _ => False
      mechanismApplies := fun mechanism model initial =>
        match mechanism, model, initial with
        | .slowFirstOrderFalseVacuumBubbleExpansion,
            .supercooledFirstOrderFalseVacuumCosmology,
            .stronglySupercooledMetastableFalseVacuum => True
        | .slowFirstOrderFalseVacuumBubbleExpansion,
            .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation => True
        | .nearFlatThermalFluctuationRegionExpansion,
            .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation => True
        | _, _, _ => False
      sideEffect := fun mechanism model initial consequence =>
        match mechanism, model, initial, consequence with
        | .slowFirstOrderFalseVacuumBubbleExpansion,
            .supercooledFirstOrderFalseVacuumCosmology,
            .stronglySupercooledMetastableFalseVacuum,
            .disconnectedFiniteBubbleClusters => True
        | .slowFirstOrderFalseVacuumBubbleExpansion,
            .radiativelyInducedThermalFluctuationCosmology,
            .nearColemanWeinbergThermalFluctuation,
            .disconnectedFiniteBubbleClusters => True
        | _, _, _, _ => False
      unacceptable := fun _ consequence =>
        consequence = .disconnectedFiniteBubbleClusters }
  selectedModel := .supercooledFirstOrderFalseVacuumCosmology
  selectedInitial := .stronglySupercooledMetastableFalseVacuum
  selectedRegime := .subcriticalSlowFalseVacuumNucleation
  selectedPhase := .metastableSymmetricFalseVacuum
  selectedMechanism := .slowFirstOrderFalseVacuumBubbleExpansion
  incompleteTransitionConsequence := .disconnectedFiniteBubbleClusters
  bubbleMediatedFirstOrderTransition := fun phase =>
    phase = .metastableSymmetricFalseVacuum
  sufficientAcceleratedExpansion := fun initial regime phase =>
    match initial, regime, phase with
    | .stronglySupercooledMetastableFalseVacuum,
        .subcriticalSlowFalseVacuumNucleation,
        .metastableSymmetricFalseVacuum => True
    | .nearColemanWeinbergThermalFluctuation,
        .counterfactualNearCWStandardBubbleNucleation,
        .metastableSymmetricFalseVacuum => True
    | _, _, _ => False
  expansionOutpacesBubbleFormationAndGrowth := fun initial regime phase =>
    match initial, regime, phase with
    | .stronglySupercooledMetastableFalseVacuum,
        .subcriticalSlowFalseVacuumNucleation,
        .metastableSymmetricFalseVacuum => True
    | .nearColemanWeinbergThermalFluctuation,
        .counterfactualNearCWStandardBubbleNucleation,
        .metastableSymmetricFalseVacuum => True
    | _, _, _ => False
  connectedBubbleCompletion := fun initial regime phase =>
    match initial, regime, phase with
    | .stronglySupercooledMetastableFalseVacuum,
        .rapidConnectedNucleation,
        .metastableSymmetricFalseVacuum => True
    | _, _, _ => False

def physicalOldFalseVacuumBubbleModel :=
  physicalOldFalseVacuumBubbleContext.selectedCalculation

def physicalOldBubbleWithoutExpansionCompetitionContext :
    BubbleTransitionCompletionContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationMechanism
        PhysicalInflationBubbleConsequence PhysicalInflationPhase
          PhysicalInflationBubbleRegime :=
  { physicalOldFalseVacuumBubbleContext with
    expansionOutpacesBubbleFormationAndGrowth :=
      fun initial regime phase =>
        match initial, regime, phase with
        | .nearColemanWeinbergThermalFluctuation,
            .counterfactualNearCWStandardBubbleNucleation,
            .metastableSymmetricFalseVacuum => True
        | _, _, _ => False }

def physicalOldBubbleWithoutExpansionCompetitionModel :=
  physicalOldBubbleWithoutExpansionCompetitionContext.selectedCalculation

def physicalOldBubbleWithConnectedPercolationContext :
    BubbleTransitionCompletionContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationMechanism
        PhysicalInflationBubbleConsequence PhysicalInflationPhase
          PhysicalInflationBubbleRegime :=
  { physicalOldFalseVacuumBubbleContext with
    connectedBubbleCompletion := fun initial regime phase =>
      match initial, regime, phase with
      | .stronglySupercooledMetastableFalseVacuum,
          .subcriticalSlowFalseVacuumNucleation,
          .metastableSymmetricFalseVacuum => True
      | _, _, _ => False }

def physicalOldBubbleWithConnectedPercolationModel :=
  physicalOldBubbleWithConnectedPercolationContext.selectedCalculation

def physicalOldBubbleWithoutIncompleteTransitionSideEffectContext :
    BubbleTransitionCompletionContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationMechanism
        PhysicalInflationBubbleConsequence PhysicalInflationPhase
          PhysicalInflationBubbleRegime :=
  { physicalOldFalseVacuumBubbleContext with
    viability :=
      { physicalOldFalseVacuumBubbleContext.viability with
        sideEffect := fun mechanism model initial consequence =>
          match mechanism, model, initial, consequence with
          | .slowFirstOrderFalseVacuumBubbleExpansion,
              .radiativelyInducedThermalFluctuationCosmology,
              .nearColemanWeinbergThermalFluctuation,
              .disconnectedFiniteBubbleClusters => True
          | _, _, _, _ => False } }

def physicalOldBubbleWithoutIncompleteTransitionSideEffectModel :=
  physicalOldBubbleWithoutIncompleteTransitionSideEffectContext.selectedCalculation

def physicalOldBubbleAtRapidNucleationContext :
    BubbleTransitionCompletionContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationMechanism
        PhysicalInflationBubbleConsequence PhysicalInflationPhase
          PhysicalInflationBubbleRegime :=
  { physicalOldFalseVacuumBubbleContext with
    selectedRegime := .rapidConnectedNucleation }

def physicalOldBubbleAtRapidNucleationModel :=
  physicalOldBubbleAtRapidNucleationContext.selectedCalculation

def physicalRadiativeModelStandardBubbleComparisonContext :
    BubbleTransitionCompletionContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationMechanism
        PhysicalInflationBubbleConsequence PhysicalInflationPhase
          PhysicalInflationBubbleRegime :=
  { physicalOldFalseVacuumBubbleContext with
    selectedModel := .radiativelyInducedThermalFluctuationCosmology
    selectedInitial := .nearColemanWeinbergThermalFluctuation
    selectedRegime := .counterfactualNearCWStandardBubbleNucleation }

def physicalRadiativeModelStandardBubbleComparisonModel :=
  physicalRadiativeModelStandardBubbleComparisonContext.selectedCalculation

def physicalFluctuationMechanismMislabeledAsBubbleContext :
    BubbleTransitionCompletionContext
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationMechanism
        PhysicalInflationBubbleConsequence PhysicalInflationPhase
          PhysicalInflationBubbleRegime :=
  { physicalRadiativeModelStandardBubbleComparisonContext with
    selectedMechanism := .nearFlatThermalFluctuationRegionExpansion }

def physicalFluctuationMechanismMislabeledAsBubbleModel :=
  physicalFluctuationMechanismMislabeledAsBubbleContext.selectedCalculation

theorem
    bubble_completion_distinguishes_slow_nucleation_percolation_counterfactual_and_replacement_mechanisms :
    physicalOldFalseVacuumBubbleModel.model ≠
        physicalRadiativeModelStandardBubbleComparisonModel.model ∧
      physicalOldFalseVacuumBubbleModel.initial ≠
          physicalRadiativeModelStandardBubbleComparisonModel.initial ∧
        physicalOldFalseVacuumBubbleModel.regime ≠
            physicalRadiativeModelStandardBubbleComparisonModel.regime ∧
          physicalOldFalseVacuumBubbleModel.mechanism =
              physicalRadiativeModelStandardBubbleComparisonModel.mechanism ∧
            physicalOldFalseVacuumBubbleModel.expansionOutpacesBubbleFormationAndGrowth
                .stronglySupercooledMetastableFalseVacuum
                  .subcriticalSlowFalseVacuumNucleation
                    .metastableSymmetricFalseVacuum ∧
              ¬physicalOldFalseVacuumBubbleModel.connectedBubbleCompletion
                  .stronglySupercooledMetastableFalseVacuum
                    .subcriticalSlowFalseVacuumNucleation
                      .metastableSymmetricFalseVacuum ∧
                physicalOldBubbleAtRapidNucleationModel.connectedBubbleCompletion
                    .stronglySupercooledMetastableFalseVacuum
                      .rapidConnectedNucleation
                        .metastableSymmetricFalseVacuum ∧
                  ¬physicalOldBubbleAtRapidNucleationModel.NonvacuousBubbleCompletionObstructionAt ∧
                    ¬physicalOldBubbleWithoutExpansionCompetitionModel.NonvacuousBubbleCompletionObstructionAt ∧
                      ¬physicalOldBubbleWithConnectedPercolationModel.NonvacuousBubbleCompletionObstructionAt ∧
                        ¬physicalOldBubbleWithoutIncompleteTransitionSideEffectModel.NonvacuousBubbleCompletionObstructionAt ∧
                          ¬physicalFluctuationMechanismMislabeledAsBubbleModel.NonvacuousBubbleCompletionObstructionAt ∧
                            physicalInflationTransitionOutcomeAt
                                .supercooledFirstOrderFalseVacuumCosmology
                                  .slowFirstOrderFalseVacuumBubbleExpansion
                                    .disconnectedFirstOrderBubbleClusters ∧
                              physicalInflationTransitionOutcomeAt
                                  .radiativelyInducedThermalFluctuationCosmology
                                    .slowFirstOrderFalseVacuumBubbleExpansion
                                      .disconnectedFirstOrderBubbleClusters ∧
                                physicalInflationTransitionOutcomeAt
                                    .radiativelyInducedThermalFluctuationCosmology
                                      .nearFlatThermalFluctuationRegionExpansion
                                        .approximatelyHomogeneousFluctuationRegionReplacement ∧
                                  physicalOldFalseVacuumBubbleContext.EstablishedBubbleCompletionObstructionAt
                                      .stronglySupercooledMetastableFalseVacuum
                                        .subcriticalSlowFalseVacuumNucleation
                                          .metastableSymmetricFalseVacuum ∧
                                    physicalRadiativeModelStandardBubbleComparisonContext.EstablishedBubbleCompletionObstructionAt
                                        .nearColemanWeinbergThermalFluctuation
                                          .counterfactualNearCWStandardBubbleNucleation
                                            .metastableSymmetricFalseVacuum := by
  simp [physicalOldFalseVacuumBubbleModel,
    physicalOldFalseVacuumBubbleContext,
    physicalRadiativeModelStandardBubbleComparisonModel,
    physicalRadiativeModelStandardBubbleComparisonContext,
    physicalOldBubbleAtRapidNucleationModel,
    physicalOldBubbleAtRapidNucleationContext,
    physicalOldBubbleWithoutExpansionCompetitionModel,
    physicalOldBubbleWithoutExpansionCompetitionContext,
    physicalOldBubbleWithConnectedPercolationModel,
    physicalOldBubbleWithConnectedPercolationContext,
    physicalOldBubbleWithoutIncompleteTransitionSideEffectModel,
    physicalOldBubbleWithoutIncompleteTransitionSideEffectContext,
    physicalFluctuationMechanismMislabeledAsBubbleModel,
    physicalFluctuationMechanismMislabeledAsBubbleContext,
    physicalInflationTransitionOutcomeAt,
    BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt,
    BubbleTransitionCalculationModel.BubbleExpansionSetup,
    BubbleTransitionCalculationModel.BubbleCompletionOutputsAt,
    EstablishedBubbleCompletionObstructionAt,
    SelectedBubbleTransitionDataAt, selectedCalculation,
    bubbleTransitionCalculationModelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalBubbleCompletionSource where
  | guth1981
  | albrechtSteinhardt1982
deriving DecidableEq, Repr

inductive PhysicalBubbleCompletionDerivation where
  | supercooledFalseVacuumExpansionAndSlowNucleation
  | independentlySuppliedPercolationThreshold
  | disconnectedBubbleWallThermalization
  | counterfactualRapidNucleationWithoutInflation
  | radiativelyInducedFiniteTemperaturePotential
  | failedStandardBubbleSaddleComparison
  | nearFlatThermalFluctuationReplacement
deriving DecidableEq, Repr

inductive PhysicalBubbleCompletionBranch where
  | falseVacuumExpansionAndNucleationRatio
  | subcriticalDisconnectedPercolation
  | largeNewPhaseFractionWithoutConnectivity
  | inadequateBubbleWallCollisions
  | rapidPercolationWithoutRequiredExpansion
  | radiativeThermalPotentialAndVacuumFriedmannRate
  | conventionalBubbleAnalysisOnRadiativeModel
  | homogeneousFluctuationReplacesBubbleExit
  | proposedModificationWithoutDemonstratedImplementation
deriving DecidableEq, Repr

inductive PhysicalBubbleCompletionScopeClaim where
  | slowNucleationUsesAnIndependentlySuppliedPercolationThreshold
  | largeNewPhaseFractionDoesNotImplyConnectedPercolation
  | wallThermalizationRequiresEnoughLargeBubbleCollisions
  | rapidBubbleCompletionCanSacrificeSufficientInflation
  | radiativePotentialRetainsLogarithmAndThermalContribution
  | thermalFluctuationRegionIsNotTheFailedStandardBubble
  | lateSharperNucleationIsOnlyAProposedModification
  | slowNucleationAloneCalculatesTheCriticalPercolationThreshold
  | oldInflationAlreadyProvidesAHomogeneousGracefulExit
  | anyNewPhaseVolumeFractionImpliesConnectedPercolation
  | fluctuationReplacementProvesACompletePerturbationSpectrum
  | radiativeModelProvesAUniqueExactCosmologicalPotential
deriving DecidableEq, Repr

structure PhysicalBubbleCompletionReadout where
  source : PhysicalBubbleCompletionSource
  derivation : PhysicalBubbleCompletionDerivation
  branch : PhysicalBubbleCompletionBranch
  model :
    BubbleTransitionCalculationModel
      PhysicalInflationModel PhysicalInflationInitial
      PhysicalInflationBubbleRegime PhysicalInflationPhase
      PhysicalInflationMechanism PhysicalInflationBubbleConsequence
  falseVacuumHubbleValue : Real
  expansionDurationValue : Real
  initialScaleFactorValue : Real
  expandedScaleFactorValue : Real
  bubbleNucleationRateValue : Real
  dimensionlessNucleationRatioValue : Real
  importedCriticalPercolationRatioValue : Real
  newPhaseVolumeFractionValue : Real
  smallestBubbleRadiusValue : Real
  largestBubbleRadiusValue : Real
  largeBubbleCollisionCountValue : Nat
  requiredThermalizationCollisionCountValue : Nat
  bubbleWallLatentHeatValue : Real
  thermalizedWallHeatValue : Real
  rapidNucleationRateValue : Real
  symmetryBreakingScaleValue : Real
  radiativeCoefficientAValue : Real
  radiativeCoefficientBValue : Real
  temperatureValue : Real
  fieldMagnitudeValue : Real
  thermalIntegralValue : Real
  radiativePotentialValue : Real
  planckMassValue : Real
  falseVacuumEnergyDensityValue : Real
  vacuumExpansionTimescaleValue : Real
  nearFlatPotentialSlopeValue : Real
  fieldVelocityValue : Real
  independentFluctuationPathCountValue : Nat
  selectedPatchInitialRadiusValue : Real
  selectedPatchExpandedRadiusValue : Real
  observedRegionRadiusValue : Real
  actualExpansionMechanism : PhysicalInflationMechanism
  comparisonBubbleMechanism : PhysicalInflationMechanism
  percolationThresholdIndependentlySupplied : Bool
  connectedBubbleNetworkForms : Bool
  sufficientCosmologicalExpansionRetained : Bool
  homogeneousWallThermalizationEstablished : Bool
  smoothGracefulExitEstablished : Bool
  conventionalBubbleComparisonIsCounterfactual : Bool
  dominantSingleBubbleSaddleValid : Bool
  homogeneousFluctuationRegionSelected : Bool
  completePrimordialPerturbationSpectrumCalculated : Bool
  lateSharpNucleationModificationProposed : Bool
  modificationDemonstratedAtRequiredSupercooling : Bool

def PhysicalGuthFalseVacuumExpansionAndSlowNucleationAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .supercooledFalseVacuumExpansionAndSlowNucleation ∧
      readout.branch = .falseVacuumExpansionAndNucleationRatio ∧
        readout.model = physicalOldFalseVacuumBubbleModel ∧
          0 < readout.falseVacuumHubbleValue ∧
            0 < readout.expansionDurationValue ∧
              readout.expandedScaleFactorValue =
                  readout.initialScaleFactorValue *
                    Real.exp (readout.falseVacuumHubbleValue *
                      readout.expansionDurationValue) ∧
                0 < readout.bubbleNucleationRateValue ∧
                  readout.dimensionlessNucleationRatioValue =
                      readout.bubbleNucleationRateValue /
                        readout.falseVacuumHubbleValue ^ 4 ∧
                    readout.dimensionlessNucleationRatioValue <
                      readout.importedCriticalPercolationRatioValue

def PhysicalGuthSubcriticalDisconnectedPercolationAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .independentlySuppliedPercolationThreshold ∧
      readout.branch = .subcriticalDisconnectedPercolation ∧
        readout.model = physicalOldFalseVacuumBubbleModel ∧
          readout.percolationThresholdIndependentlySupplied = true ∧
            readout.dimensionlessNucleationRatioValue <
                readout.importedCriticalPercolationRatioValue ∧
              readout.connectedBubbleNetworkForms = false ∧
                readout.smoothGracefulExitEstablished = false

def PhysicalGuthLargeConvertedFractionWithoutConnectivityAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .independentlySuppliedPercolationThreshold ∧
      readout.branch = .largeNewPhaseFractionWithoutConnectivity ∧
        readout.model = physicalOldFalseVacuumBubbleModel ∧
          (1 / 2 : Real) < readout.newPhaseVolumeFractionValue ∧
            readout.newPhaseVolumeFractionValue < 1 ∧
              readout.connectedBubbleNetworkForms = false

def PhysicalGuthInsufficientBubbleWallThermalizationAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .disconnectedBubbleWallThermalization ∧
      readout.branch = .inadequateBubbleWallCollisions ∧
        readout.model = physicalOldFalseVacuumBubbleModel ∧
          0 < readout.smallestBubbleRadiusValue ∧
            readout.smallestBubbleRadiusValue <
                readout.largestBubbleRadiusValue ∧
              readout.largeBubbleCollisionCountValue <
                  readout.requiredThermalizationCollisionCountValue ∧
                0 < readout.bubbleWallLatentHeatValue ∧
                  readout.thermalizedWallHeatValue <
                      readout.bubbleWallLatentHeatValue ∧
                    readout.homogeneousWallThermalizationEstablished = false

def PhysicalGuthRapidPercolationWithoutInflationAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .counterfactualRapidNucleationWithoutInflation ∧
      readout.branch = .rapidPercolationWithoutRequiredExpansion ∧
        readout.model = physicalOldBubbleAtRapidNucleationModel ∧
          readout.importedCriticalPercolationRatioValue <
              readout.rapidNucleationRateValue /
                readout.falseVacuumHubbleValue ^ 4 ∧
            readout.connectedBubbleNetworkForms = true ∧
              readout.sufficientCosmologicalExpansionRetained = false

def PhysicalAlbrechtSteinhardtRadiativePotentialAndExpansionAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .albrechtSteinhardt1982 ∧
    readout.derivation = .radiativelyInducedFiniteTemperaturePotential ∧
      readout.branch = .radiativeThermalPotentialAndVacuumFriedmannRate ∧
        readout.model = physicalRadiativeModelStandardBubbleComparisonModel ∧
          0 < readout.symmetryBreakingScaleValue ∧
            0 < readout.temperatureValue ∧
              readout.radiativePotentialValue =
                  (2 * readout.radiativeCoefficientAValue -
                      readout.radiativeCoefficientBValue) *
                    readout.symmetryBreakingScaleValue ^ 2 *
                      readout.fieldMagnitudeValue ^ 2 -
                    readout.radiativeCoefficientAValue *
                      readout.fieldMagnitudeValue ^ 4 +
                    readout.radiativeCoefficientBValue *
                      readout.fieldMagnitudeValue ^ 4 *
                        Real.log
                          (readout.fieldMagnitudeValue ^ 2 /
                            readout.symmetryBreakingScaleValue ^ 2) +
                    18 * (readout.temperatureValue ^ 4 / Real.pi ^ 2) *
                      readout.thermalIntegralValue ∧
                0 < readout.planckMassValue ∧
                  0 < readout.falseVacuumEnergyDensityValue ∧
                    readout.falseVacuumHubbleValue ^ 2 =
                      8 * Real.pi /
                        (3 * readout.planckMassValue ^ 2) *
                          readout.falseVacuumEnergyDensityValue

def PhysicalAlbrechtSteinhardtFailedConventionalBubbleAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .albrechtSteinhardt1982 ∧
    readout.derivation = .failedStandardBubbleSaddleComparison ∧
      readout.branch = .conventionalBubbleAnalysisOnRadiativeModel ∧
        readout.model = physicalRadiativeModelStandardBubbleComparisonModel ∧
          readout.conventionalBubbleComparisonIsCounterfactual = true ∧
            readout.actualExpansionMechanism ≠
                readout.comparisonBubbleMechanism ∧
              readout.connectedBubbleNetworkForms = false ∧
                readout.dominantSingleBubbleSaddleValid = false

def PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .albrechtSteinhardt1982 ∧
    readout.derivation = .nearFlatThermalFluctuationReplacement ∧
      readout.branch = .homogeneousFluctuationReplacesBubbleExit ∧
        readout.model = physicalRadiativeModelStandardBubbleComparisonModel ∧
          readout.actualExpansionMechanism =
              .nearFlatThermalFluctuationRegionExpansion ∧
            readout.comparisonBubbleMechanism =
                .slowFirstOrderFalseVacuumBubbleExpansion ∧
              1 < readout.independentFluctuationPathCountValue ∧
                0 < readout.nearFlatPotentialSlopeValue ∧
                  3 * readout.falseVacuumHubbleValue *
                      readout.fieldVelocityValue +
                    readout.nearFlatPotentialSlopeValue = 0 ∧
                    readout.selectedPatchInitialRadiusValue <
                        readout.observedRegionRadiusValue ∧
                      readout.observedRegionRadiusValue <
                          readout.selectedPatchExpandedRadiusValue ∧
                        readout.homogeneousFluctuationRegionSelected = true ∧
                          readout.completePrimordialPerturbationSpectrumCalculated = false

def PhysicalGuthUnimplementedSharpNucleationModificationAt
    (readout : PhysicalBubbleCompletionReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .counterfactualRapidNucleationWithoutInflation ∧
      readout.branch = .proposedModificationWithoutDemonstratedImplementation ∧
        readout.model = physicalOldFalseVacuumBubbleModel ∧
          readout.lateSharpNucleationModificationProposed = true ∧
            readout.modificationDemonstratedAtRequiredSupercooling = false

def physicalGuthSlowFalseVacuumBubbleReadout :
    PhysicalBubbleCompletionReadout where
  source := .guth1981
  derivation := .supercooledFalseVacuumExpansionAndSlowNucleation
  branch := .falseVacuumExpansionAndNucleationRatio
  model := physicalOldFalseVacuumBubbleModel
  falseVacuumHubbleValue := 1
  expansionDurationValue := 1
  initialScaleFactorValue := 1
  expandedScaleFactorValue := Real.exp 1
  bubbleNucleationRateValue := 1 / 100
  dimensionlessNucleationRatioValue := 1 / 100
  importedCriticalPercolationRatioValue := 1 / 10
  newPhaseVolumeFractionValue := 9 / 10
  smallestBubbleRadiusValue := 1
  largestBubbleRadiusValue := 100
  largeBubbleCollisionCountValue := 1
  requiredThermalizationCollisionCountValue := 3
  bubbleWallLatentHeatValue := 4
  thermalizedWallHeatValue := 1
  rapidNucleationRateValue := 1
  symmetryBreakingScaleValue := 1
  radiativeCoefficientAValue := 2
  radiativeCoefficientBValue := 1
  temperatureValue := 1
  fieldMagnitudeValue := 2
  thermalIntegralValue := Real.pi ^ 2 / 18
  radiativePotentialValue := -19 + 16 * Real.log 4
  planckMassValue := 1
  falseVacuumEnergyDensityValue := 3 / (8 * Real.pi)
  vacuumExpansionTimescaleValue := 1
  nearFlatPotentialSlopeValue := 3 / 100
  fieldVelocityValue := -1 / 100
  independentFluctuationPathCountValue := 3
  selectedPatchInitialRadiusValue := 1
  selectedPatchExpandedRadiusValue := 4
  observedRegionRadiusValue := 2
  actualExpansionMechanism := .slowFirstOrderFalseVacuumBubbleExpansion
  comparisonBubbleMechanism := .slowFirstOrderFalseVacuumBubbleExpansion
  percolationThresholdIndependentlySupplied := true
  connectedBubbleNetworkForms := false
  sufficientCosmologicalExpansionRetained := true
  homogeneousWallThermalizationEstablished := false
  smoothGracefulExitEstablished := false
  conventionalBubbleComparisonIsCounterfactual := false
  dominantSingleBubbleSaddleValid := false
  homogeneousFluctuationRegionSelected := false
  completePrimordialPerturbationSpectrumCalculated := false
  lateSharpNucleationModificationProposed := true
  modificationDemonstratedAtRequiredSupercooling := false

def physicalGuthSubcriticalPercolationReadout :=
  { physicalGuthSlowFalseVacuumBubbleReadout with
    derivation := .independentlySuppliedPercolationThreshold
    branch := .subcriticalDisconnectedPercolation }

def physicalGuthLargeConvertedFractionReadout :=
  { physicalGuthSubcriticalPercolationReadout with
    branch := .largeNewPhaseFractionWithoutConnectivity }

def physicalGuthFailedWallThermalizationReadout :=
  { physicalGuthSlowFalseVacuumBubbleReadout with
    derivation := .disconnectedBubbleWallThermalization
    branch := .inadequateBubbleWallCollisions }

def physicalGuthRapidPercolationReadout :=
  { physicalGuthSlowFalseVacuumBubbleReadout with
    derivation := .counterfactualRapidNucleationWithoutInflation
    branch := .rapidPercolationWithoutRequiredExpansion
    model := physicalOldBubbleAtRapidNucleationModel
    connectedBubbleNetworkForms := true
    sufficientCosmologicalExpansionRetained := false }

def physicalGuthUnimplementedModificationReadout :=
  { physicalGuthSlowFalseVacuumBubbleReadout with
    derivation := .counterfactualRapidNucleationWithoutInflation
    branch := .proposedModificationWithoutDemonstratedImplementation }

def physicalAlbrechtSteinhardtRadiativePotentialReadout :=
  { physicalGuthSlowFalseVacuumBubbleReadout with
    source := .albrechtSteinhardt1982
    derivation := .radiativelyInducedFiniteTemperaturePotential
    branch := .radiativeThermalPotentialAndVacuumFriedmannRate
    model := physicalRadiativeModelStandardBubbleComparisonModel
    actualExpansionMechanism := .nearFlatThermalFluctuationRegionExpansion
    conventionalBubbleComparisonIsCounterfactual := true
    homogeneousFluctuationRegionSelected := true }

def physicalAlbrechtSteinhardtFailedStandardBubbleReadout :=
  { physicalAlbrechtSteinhardtRadiativePotentialReadout with
    derivation := .failedStandardBubbleSaddleComparison
    branch := .conventionalBubbleAnalysisOnRadiativeModel }

def physicalAlbrechtSteinhardtFluctuationReplacementReadout :=
  { physicalAlbrechtSteinhardtRadiativePotentialReadout with
    derivation := .nearFlatThermalFluctuationReplacement
    branch := .homogeneousFluctuationReplacesBubbleExit }

def physicalGuthMissingPercolationThresholdControl :=
  { physicalGuthSubcriticalPercolationReadout with
    percolationThresholdIndependentlySupplied := false }

def physicalGuthVolumeFractionDeclaredPercolatingControl :=
  { physicalGuthLargeConvertedFractionReadout with
    connectedBubbleNetworkForms := true }

def physicalGuthSufficientWallCollisionsControl :=
  { physicalGuthFailedWallThermalizationReadout with
    largeBubbleCollisionCountValue := 3 }

def physicalGuthRapidExitDeclaredInflationaryControl :=
  { physicalGuthRapidPercolationReadout with
    sufficientCosmologicalExpansionRetained := true }

def physicalGuthUnimplementedModificationDeclaredDemonstratedControl :=
  { physicalGuthUnimplementedModificationReadout with
    modificationDemonstratedAtRequiredSupercooling := true }

def physicalAlbrechtSteinhardtErasedLogarithmControl :=
  { physicalAlbrechtSteinhardtRadiativePotentialReadout with
    radiativePotentialValue := -19 }

def physicalAlbrechtSteinhardtWrongVacuumExpansionRateControl :=
  { physicalAlbrechtSteinhardtRadiativePotentialReadout with
    falseVacuumEnergyDensityValue := 0 }

def physicalAlbrechtSteinhardtReplacementMislabeledBubbleControl :=
  { physicalAlbrechtSteinhardtFluctuationReplacementReadout with
    actualExpansionMechanism := .slowFirstOrderFalseVacuumBubbleExpansion }

def physicalAlbrechtSteinhardtPerturbationSpectrumOverclaimControl :=
  { physicalAlbrechtSteinhardtFluctuationReplacementReadout with
    completePrimordialPerturbationSpectrumCalculated := true }

def physicalBubbleCompletionPossibility :
    PossibilityStatusContext
      PhysicalBubbleCompletionScopeClaim PhysicalBubbleCompletionSource where
  consideredPossibleAt
    | .lateSharperNucleationIsOnlyAProposedModification, .guth1981 => True
    | _, _ => False

def physicalBubbleCompletionEstablishment :
    EstablishmentStatusContext
      PhysicalBubbleCompletionScopeClaim PhysicalBubbleCompletionSource where
  establishedAt
    | .slowNucleationUsesAnIndependentlySuppliedPercolationThreshold,
        .guth1981 => True
    | .largeNewPhaseFractionDoesNotImplyConnectedPercolation,
        .guth1981 => True
    | .wallThermalizationRequiresEnoughLargeBubbleCollisions,
        .guth1981 => True
    | .rapidBubbleCompletionCanSacrificeSufficientInflation,
        .guth1981 => True
    | .radiativePotentialRetainsLogarithmAndThermalContribution,
        .albrechtSteinhardt1982 => True
    | .thermalFluctuationRegionIsNotTheFailedStandardBubble,
        .albrechtSteinhardt1982 => True
    | _, _ => False

theorem physical_guth_slow_bubble_ratio_competes_with_exponential_expansion :
    PhysicalGuthFalseVacuumExpansionAndSlowNucleationAt
        physicalGuthSlowFalseVacuumBubbleReadout ∧
      physicalGuthSlowFalseVacuumBubbleReadout.dimensionlessNucleationRatioValue =
        1 / 100 := by
  norm_num [PhysicalGuthFalseVacuumExpansionAndSlowNucleationAt,
    physicalGuthSlowFalseVacuumBubbleReadout]

theorem physical_guth_percolation_failure_requires_an_independent_threshold :
    PhysicalGuthSubcriticalDisconnectedPercolationAt
        physicalGuthSubcriticalPercolationReadout ∧
      ¬PhysicalGuthSubcriticalDisconnectedPercolationAt
        physicalGuthMissingPercolationThresholdControl := by
  norm_num [PhysicalGuthSubcriticalDisconnectedPercolationAt,
    physicalGuthSubcriticalPercolationReadout,
    physicalGuthMissingPercolationThresholdControl,
    physicalGuthSlowFalseVacuumBubbleReadout]

theorem physical_guth_large_new_phase_fraction_need_not_form_a_connected_cluster :
    PhysicalGuthLargeConvertedFractionWithoutConnectivityAt
        physicalGuthLargeConvertedFractionReadout ∧
      physicalGuthLargeConvertedFractionReadout.newPhaseVolumeFractionValue = 9 / 10 := by
  norm_num [PhysicalGuthLargeConvertedFractionWithoutConnectivityAt,
    physicalGuthLargeConvertedFractionReadout,
    physicalGuthSubcriticalPercolationReadout,
    physicalGuthSlowFalseVacuumBubbleReadout]

theorem physical_guth_wall_thermalization_requires_more_than_one_large_collision :
    PhysicalGuthInsufficientBubbleWallThermalizationAt
        physicalGuthFailedWallThermalizationReadout ∧
      physicalGuthFailedWallThermalizationReadout.largeBubbleCollisionCountValue <
        physicalGuthFailedWallThermalizationReadout.requiredThermalizationCollisionCountValue := by
  norm_num [PhysicalGuthInsufficientBubbleWallThermalizationAt,
    physicalGuthFailedWallThermalizationReadout,
    physicalGuthSlowFalseVacuumBubbleReadout]

theorem physical_guth_rapid_percolation_does_not_preserve_sufficient_inflation :
    PhysicalGuthRapidPercolationWithoutInflationAt
        physicalGuthRapidPercolationReadout ∧
      PhysicalGuthUnimplementedSharpNucleationModificationAt
        physicalGuthUnimplementedModificationReadout := by
  norm_num [PhysicalGuthRapidPercolationWithoutInflationAt,
    PhysicalGuthUnimplementedSharpNucleationModificationAt,
    physicalGuthRapidPercolationReadout,
    physicalGuthUnimplementedModificationReadout,
    physicalGuthSlowFalseVacuumBubbleReadout]

theorem physical_albrecht_steinhardt_potential_retains_log_thermal_and_friedmann_terms :
    PhysicalAlbrechtSteinhardtRadiativePotentialAndExpansionAt
        physicalAlbrechtSteinhardtRadiativePotentialReadout ∧
      physicalAlbrechtSteinhardtRadiativePotentialReadout.radiativePotentialValue =
        -19 + 16 * Real.log 4 := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  constructor
  · refine ⟨rfl, rfl, rfl, rfl,
      by change (0 : Real) < 1; norm_num,
      by change (0 : Real) < 1; norm_num, ?_,
      by change (0 : Real) < 1; norm_num, ?_, ?_⟩
    · change -19 + 16 * Real.log 4 =
        (2 * 2 - 1) * 1 ^ 2 * 2 ^ 2 - 2 * 2 ^ 4 +
          1 * 2 ^ 4 * Real.log (2 ^ 2 / 1 ^ 2) +
            18 * (1 ^ 4 / Real.pi ^ 2) * (Real.pi ^ 2 / 18)
      have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
      field_simp
      ring
    · change (0 : Real) < 3 / (8 * Real.pi)
      positivity
    · change (1 : Real) ^ 2 =
        8 * Real.pi / (3 * 1 ^ 2) * (3 / (8 * Real.pi))
      field_simp
  · rfl

theorem physical_albrecht_steinhardt_standard_bubble_failure_is_a_counterfactual :
    PhysicalAlbrechtSteinhardtFailedConventionalBubbleAt
        physicalAlbrechtSteinhardtFailedStandardBubbleReadout ∧
      physicalAlbrechtSteinhardtFailedStandardBubbleReadout.actualExpansionMechanism ≠
        physicalAlbrechtSteinhardtFailedStandardBubbleReadout.comparisonBubbleMechanism := by
  simp [PhysicalAlbrechtSteinhardtFailedConventionalBubbleAt,
    physicalAlbrechtSteinhardtFailedStandardBubbleReadout,
    physicalAlbrechtSteinhardtRadiativePotentialReadout,
    physicalGuthSlowFalseVacuumBubbleReadout]

theorem physical_albrecht_steinhardt_homogeneous_fluctuation_replaces_standard_bubbles :
    PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt
        physicalAlbrechtSteinhardtFluctuationReplacementReadout ∧
      physicalAlbrechtSteinhardtFluctuationReplacementReadout.independentFluctuationPathCountValue =
        3 := by
  norm_num [PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt,
    physicalAlbrechtSteinhardtFluctuationReplacementReadout,
    physicalAlbrechtSteinhardtRadiativePotentialReadout,
    physicalGuthSlowFalseVacuumBubbleReadout]

theorem bubble_completion_source_mutations_are_independently_falsifiable :
    ¬PhysicalGuthLargeConvertedFractionWithoutConnectivityAt
        physicalGuthVolumeFractionDeclaredPercolatingControl ∧
      ¬PhysicalGuthInsufficientBubbleWallThermalizationAt
          physicalGuthSufficientWallCollisionsControl ∧
        ¬PhysicalGuthRapidPercolationWithoutInflationAt
            physicalGuthRapidExitDeclaredInflationaryControl ∧
          ¬PhysicalGuthUnimplementedSharpNucleationModificationAt
              physicalGuthUnimplementedModificationDeclaredDemonstratedControl ∧
            ¬PhysicalAlbrechtSteinhardtRadiativePotentialAndExpansionAt
                physicalAlbrechtSteinhardtErasedLogarithmControl ∧
              ¬PhysicalAlbrechtSteinhardtRadiativePotentialAndExpansionAt
                  physicalAlbrechtSteinhardtWrongVacuumExpansionRateControl ∧
                ¬PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt
                    physicalAlbrechtSteinhardtReplacementMislabeledBubbleControl ∧
                  ¬PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt
                    physicalAlbrechtSteinhardtPerturbationSpectrumOverclaimControl := by
  have logPositive : 0 < Real.log (4 : Real) := Real.log_pos (by norm_num)
  constructor
  · simp [PhysicalGuthLargeConvertedFractionWithoutConnectivityAt,
      physicalGuthVolumeFractionDeclaredPercolatingControl,
      physicalGuthLargeConvertedFractionReadout,
      physicalGuthSubcriticalPercolationReadout,
      physicalGuthSlowFalseVacuumBubbleReadout]
  constructor
  · norm_num [PhysicalGuthInsufficientBubbleWallThermalizationAt,
      physicalGuthSufficientWallCollisionsControl,
      physicalGuthFailedWallThermalizationReadout,
      physicalGuthSlowFalseVacuumBubbleReadout]
  constructor
  · simp [PhysicalGuthRapidPercolationWithoutInflationAt,
      physicalGuthRapidExitDeclaredInflationaryControl,
      physicalGuthRapidPercolationReadout,
      physicalGuthSlowFalseVacuumBubbleReadout]
  constructor
  · simp [PhysicalGuthUnimplementedSharpNucleationModificationAt,
      physicalGuthUnimplementedModificationDeclaredDemonstratedControl,
      physicalGuthUnimplementedModificationReadout,
      physicalGuthSlowFalseVacuumBubbleReadout]
  constructor
  · intro accepted
    have equality := accepted.2.2.2.2.2.2.1
    change (-19 : Real) =
      (2 * 2 - 1) * 1 ^ 2 * 2 ^ 2 - 2 * 2 ^ 4 +
        1 * 2 ^ 4 * Real.log (2 ^ 2 / 1 ^ 2) +
          18 * (1 ^ 4 / Real.pi ^ 2) * (Real.pi ^ 2 / 18) at equality
    have piPositive : 0 < Real.pi := Real.pi_pos
    have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
    field_simp [piNonzero] at equality
    norm_num at equality
    nlinarith
  constructor
  · norm_num [PhysicalAlbrechtSteinhardtRadiativePotentialAndExpansionAt,
      physicalAlbrechtSteinhardtWrongVacuumExpansionRateControl,
      physicalAlbrechtSteinhardtRadiativePotentialReadout,
      physicalGuthSlowFalseVacuumBubbleReadout]
  constructor
  · simp [PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt,
      physicalAlbrechtSteinhardtReplacementMislabeledBubbleControl,
      physicalAlbrechtSteinhardtFluctuationReplacementReadout,
      physicalAlbrechtSteinhardtRadiativePotentialReadout,
      physicalGuthSlowFalseVacuumBubbleReadout]
  · simp [PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt,
      physicalAlbrechtSteinhardtPerturbationSpectrumOverclaimControl,
      physicalAlbrechtSteinhardtFluctuationReplacementReadout,
      physicalAlbrechtSteinhardtRadiativePotentialReadout,
      physicalGuthSlowFalseVacuumBubbleReadout]

theorem bubble_completion_source_overclaims_remain_epistemically_unestablished :
    physicalBubbleCompletionPossibility.consideredPossibleAt
        .lateSharperNucleationIsOnlyAProposedModification .guth1981 ∧
      ¬physicalBubbleCompletionEstablishment.establishedAt
          .lateSharperNucleationIsOnlyAProposedModification .guth1981 ∧
        ¬physicalBubbleCompletionEstablishment.establishedAt
            .slowNucleationAloneCalculatesTheCriticalPercolationThreshold
              .guth1981 ∧
          ¬physicalBubbleCompletionEstablishment.establishedAt
              .oldInflationAlreadyProvidesAHomogeneousGracefulExit
                .guth1981 ∧
            ¬physicalBubbleCompletionEstablishment.establishedAt
                .anyNewPhaseVolumeFractionImpliesConnectedPercolation
                  .guth1981 ∧
              ¬physicalBubbleCompletionEstablishment.establishedAt
                  .fluctuationReplacementProvesACompletePerturbationSpectrum
                    .albrechtSteinhardt1982 ∧
                ¬physicalBubbleCompletionEstablishment.establishedAt
                  .radiativeModelProvesAUniqueExactCosmologicalPotential
                    .albrechtSteinhardt1982 := by
  simp [physicalBubbleCompletionPossibility, physicalBubbleCompletionEstablishment]

theorem
    bubble_completion_sources_distinguish_subcritical_clusters_wall_heat_and_fluctuation_replacement :
    PhysicalGuthFalseVacuumExpansionAndSlowNucleationAt
        physicalGuthSlowFalseVacuumBubbleReadout ∧
      PhysicalGuthSubcriticalDisconnectedPercolationAt
          physicalGuthSubcriticalPercolationReadout ∧
        PhysicalGuthLargeConvertedFractionWithoutConnectivityAt
            physicalGuthLargeConvertedFractionReadout ∧
          PhysicalGuthInsufficientBubbleWallThermalizationAt
              physicalGuthFailedWallThermalizationReadout ∧
            PhysicalGuthRapidPercolationWithoutInflationAt
                physicalGuthRapidPercolationReadout ∧
              PhysicalGuthUnimplementedSharpNucleationModificationAt
                  physicalGuthUnimplementedModificationReadout ∧
                PhysicalAlbrechtSteinhardtRadiativePotentialAndExpansionAt
                    physicalAlbrechtSteinhardtRadiativePotentialReadout ∧
                  PhysicalAlbrechtSteinhardtFailedConventionalBubbleAt
                      physicalAlbrechtSteinhardtFailedStandardBubbleReadout ∧
                    PhysicalAlbrechtSteinhardtHomogeneousFluctuationReplacementAt
                      physicalAlbrechtSteinhardtFluctuationReplacementReadout :=
  ⟨physical_guth_slow_bubble_ratio_competes_with_exponential_expansion.1,
    physical_guth_percolation_failure_requires_an_independent_threshold.1,
    physical_guth_large_new_phase_fraction_need_not_form_a_connected_cluster.1,
    physical_guth_wall_thermalization_requires_more_than_one_large_collision.1,
    physical_guth_rapid_percolation_does_not_preserve_sufficient_inflation.1,
    physical_guth_rapid_percolation_does_not_preserve_sufficient_inflation.2,
    physical_albrecht_steinhardt_potential_retains_log_thermal_and_friedmann_terms.1,
    physical_albrecht_steinhardt_standard_bubble_failure_is_a_counterfactual.1,
    physical_albrecht_steinhardt_homogeneous_fluctuation_replaces_standard_bubbles.1⟩

end

end Countermodels

end BubbleTransitionCompletionContext

/-- Whether patch expansion uses the obstructed mechanism or replaces it. -/
inductive InflationaryBubbleMechanismRelation where
  | sameMechanism
  | replacementMechanism
deriving DecidableEq

/--
Proof-free comparison of an actually expanded cosmological patch with an
independently calculated bubble-completion obstruction. The source-specific
expansion/transition relation is retained independently of both endpoints.
-/
structure InflationaryPatchBubbleObstructionHandoff
    (Model : Type uModel)
    (InitialCondition : Type uInitial)
    (Target : Type uTarget)
    (Mechanism : Type uMechanism)
    (Region : Type uRegion)
    (Regime : Type uRegime)
    (Phase : Type uPhase)
    (Consequence : Type uConsequence) where
  patchCalculation :
    InflationaryPatchCalculationModel
      Model InitialCondition Target Mechanism Region
  bubbleCalculation :
    BubbleTransitionCalculationModel
      Model InitialCondition Regime Phase Mechanism Consequence
  mechanismRelation : InflationaryBubbleMechanismRelation
  paperLocalExpansionObstructionCalculationAt :
    InflationaryPatchCalculationModel
        Model InitialCondition Target Mechanism Region ->
      BubbleTransitionCalculationModel
          Model InitialCondition Regime Phase Mechanism Consequence ->
        InflationaryBubbleMechanismRelation -> Prop

namespace InflationaryPatchBubbleObstructionHandoff

variable
  {Model : Type uModel}
  {InitialCondition : Type uInitial}
  {Target : Type uTarget}
  {Mechanism : Type uMechanism}
  {Region : Type uRegion}
  {Regime : Type uRegime}
  {Phase : Type uPhase}
  {Consequence : Type uConsequence}

/-- Model and initial condition agree, while mechanism identity is explicit. -/
def SelectedPatchBubbleAlignmentAt
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence) : Prop :=
  handoff.patchCalculation.model = handoff.bubbleCalculation.model /\
    handoff.patchCalculation.initial = handoff.bubbleCalculation.initial /\
      match handoff.mechanismRelation with
      | .sameMechanism =>
          handoff.patchCalculation.mechanism =
            handoff.bubbleCalculation.mechanism
      | .replacementMechanism =>
          handoff.patchCalculation.mechanism ≠
            handoff.bubbleCalculation.mechanism

/-- Shared selected data still require the paper-local comparison argument. -/
def SelectedPatchBubbleObstructionHandoffAt
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence) : Prop :=
  handoff.SelectedPatchBubbleAlignmentAt /\
    handoff.paperLocalExpansionObstructionCalculationAt
      handoff.patchCalculation handoff.bubbleCalculation
        handoff.mechanismRelation

/-- Both the expanded patch and the first-order obstruction really obtain. -/
def NonvacuousInflationaryPatchBubbleObstructionAt
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence) : Prop :=
  handoff.patchCalculation.NonvacuousInflationaryPatchAt /\
    handoff.SelectedPatchBubbleObstructionHandoffAt /\
      handoff.bubbleCalculation.NonvacuousBubbleCompletionObstructionAt

/--
The exact cosmological handoff retains independently selected patch and bubble
contexts, both paper-local source explanations, and a third realized
derivation for their actual same-mechanism or replacement comparison.
-/
def SourceSensitiveInflationaryPatchBubbleHandoffAt
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime)
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    (patchSourceDerivation : PatchDerivation)
    (patchDerivationObtains : PatchDerivation -> Prop)
    (bubbleSourceDerivation : BubbleDerivation)
    (bubbleDerivationObtains : BubbleDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  patchContext.SelectedInflationaryPatchDataAt handoff.patchCalculation ∧
    bubbleContext.SelectedBubbleTransitionDataAt handoff.bubbleCalculation ∧
      handoff.SelectedPatchBubbleObstructionHandoffAt ∧
        (patchContext
          |>.DirectSourceStructuralInflationaryPatchExplanationAt
            handoff.patchCalculation patchSourceDerivation
              patchDerivationObtains) ∧
          (bubbleContext
            |>.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
              handoff.bubbleCalculation.initial
                handoff.bubbleCalculation.regime
                  handoff.bubbleCalculation.phase
                    bubbleSourceDerivation bubbleDerivationObtains) ∧
            handoffDerivationObtains handoffSourceDerivation

/--
An actually expanded patch and actual bubble obstruction, retaining their
distinct paper-local derivations and the independently sourced comparison.
-/
def SourceSensitiveInflationaryPatchBubbleObstructionAt
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime)
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    (patchSourceDerivation : PatchDerivation)
    (patchDerivationObtains : PatchDerivation -> Prop)
    (bubbleSourceDerivation : BubbleDerivation)
    (bubbleDerivationObtains : BubbleDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousInflationaryPatchBubbleObstructionAt ∧
    handoff.SourceSensitiveInflationaryPatchBubbleHandoffAt
      patchContext bubbleContext
        patchSourceDerivation patchDerivationObtains
          bubbleSourceDerivation bubbleDerivationObtains
            handoffSourceDerivation handoffDerivationObtains

theorem inflationary_patch_handoff_and_bubble_obstruction_realize_composition
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (patch : handoff.patchCalculation.NonvacuousInflationaryPatchAt)
    (calculation : handoff.SelectedPatchBubbleObstructionHandoffAt)
    (obstruction :
      handoff.bubbleCalculation.NonvacuousBubbleCompletionObstructionAt) :
    handoff.NonvacuousInflationaryPatchBubbleObstructionAt :=
  ⟨patch, calculation, obstruction⟩

/-- Child source explanations cannot replace the exact selected comparison. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_patch_bubble_handoff
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime)
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    (patchSourceDerivation : PatchDerivation)
    (patchDerivationObtains : PatchDerivation -> Prop)
    (bubbleSourceDerivation : BubbleDerivation)
    (bubbleDerivationObtains : BubbleDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (patchSelected :
      patchContext.SelectedInflationaryPatchDataAt handoff.patchCalculation)
    (bubbleSelected :
      bubbleContext.SelectedBubbleTransitionDataAt handoff.bubbleCalculation)
    (calculation : handoff.SelectedPatchBubbleObstructionHandoffAt)
    (patchExplanation :
      patchContext.DirectSourceStructuralInflationaryPatchExplanationAt
        handoff.patchCalculation patchSourceDerivation
          patchDerivationObtains)
    (bubbleExplanation :
      bubbleContext.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
        handoff.bubbleCalculation.initial handoff.bubbleCalculation.regime
          handoff.bubbleCalculation.phase bubbleSourceDerivation
            bubbleDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveInflationaryPatchBubbleHandoffAt
      patchContext bubbleContext
        patchSourceDerivation patchDerivationObtains
          bubbleSourceDerivation bubbleDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨patchSelected, bubbleSelected, calculation, patchExplanation,
    bubbleExplanation, handoffSourceRealized⟩

/-- Source-sensitive composition conservatively strengthens actual physics. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_patch_bubble_composition
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region)
    (bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime)
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    (patchSourceDerivation : PatchDerivation)
    (patchDerivationObtains : PatchDerivation -> Prop)
    (bubbleSourceDerivation : BubbleDerivation)
    (bubbleDerivationObtains : BubbleDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (composed : handoff.NonvacuousInflationaryPatchBubbleObstructionAt)
    (patchSelected :
      patchContext.SelectedInflationaryPatchDataAt handoff.patchCalculation)
    (bubbleSelected :
      bubbleContext.SelectedBubbleTransitionDataAt handoff.bubbleCalculation)
    (patchExplanation :
      patchContext.DirectSourceStructuralInflationaryPatchExplanationAt
        handoff.patchCalculation patchSourceDerivation
          patchDerivationObtains)
    (bubbleExplanation :
      bubbleContext.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
        handoff.bubbleCalculation.initial handoff.bubbleCalculation.regime
          handoff.bubbleCalculation.phase bubbleSourceDerivation
            bubbleDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveInflationaryPatchBubbleObstructionAt
      patchContext bubbleContext
        patchSourceDerivation patchDerivationObtains
          bubbleSourceDerivation bubbleDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨composed,
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_patch_bubble_handoff
        patchContext bubbleContext
          patchSourceDerivation patchDerivationObtains
            bubbleSourceDerivation bubbleDerivationObtains
              handoffSourceDerivation handoffDerivationObtains
                patchSelected bubbleSelected composed.2.1 patchExplanation
                  bubbleExplanation handoffSourceRealized⟩

/-- Forgetting the three source derivations retains ordinary composition. -/
theorem source_sensitive_patch_bubble_composition_entails_ordinary_composition
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    {patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region}
    {bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime}
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    {patchSourceDerivation : PatchDerivation}
    {patchDerivationObtains : PatchDerivation -> Prop}
    {bubbleSourceDerivation : BubbleDerivation}
    {bubbleDerivationObtains : BubbleDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveInflationaryPatchBubbleObstructionAt
        patchContext bubbleContext
          patchSourceDerivation patchDerivationObtains
            bubbleSourceDerivation bubbleDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.NonvacuousInflationaryPatchBubbleObstructionAt :=
  sourceSensitive.1

/-- The sourced comparison exposes its independent patch derivation. -/
theorem source_sensitive_patch_bubble_handoff_exposes_patch_derivation
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    {patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region}
    {bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime}
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    {patchSourceDerivation : PatchDerivation}
    {patchDerivationObtains : PatchDerivation -> Prop}
    {bubbleSourceDerivation : BubbleDerivation}
    {bubbleDerivationObtains : BubbleDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveInflationaryPatchBubbleHandoffAt
        patchContext bubbleContext
          patchSourceDerivation patchDerivationObtains
            bubbleSourceDerivation bubbleDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    patchDerivationObtains patchSourceDerivation :=
  patchContext
    |>.source_structural_inflationary_patch_explanation_exposes_derivation
      sourceSensitive.2.2.2.1

/-- The sourced comparison exposes its independent bubble derivation. -/
theorem source_sensitive_patch_bubble_handoff_exposes_bubble_derivation
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    {patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region}
    {bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime}
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    {patchSourceDerivation : PatchDerivation}
    {patchDerivationObtains : PatchDerivation -> Prop}
    {bubbleSourceDerivation : BubbleDerivation}
    {bubbleDerivationObtains : BubbleDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveInflationaryPatchBubbleHandoffAt
        patchContext bubbleContext
          patchSourceDerivation patchDerivationObtains
            bubbleSourceDerivation bubbleDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    bubbleDerivationObtains bubbleSourceDerivation :=
  bubbleContext
    |>.source_structural_bubble_completion_obstruction_explanation_exposes_derivation
      sourceSensitive.2.2.2.2.1

/-- Neither child explanation can manufacture the comparison derivation. -/
theorem source_sensitive_patch_bubble_handoff_exposes_handoff_derivation
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    {patchContext :
      InflationaryPatchContext
        Model InitialCondition Target Mechanism Region}
    {bubbleContext :
      BubbleTransitionCompletionContext
        Model InitialCondition Mechanism Consequence Phase Regime}
    {PatchDerivation BubbleDerivation HandoffDerivation : Type uDerivation}
    {patchSourceDerivation : PatchDerivation}
    {patchDerivationObtains : PatchDerivation -> Prop}
    {bubbleSourceDerivation : BubbleDerivation}
    {bubbleDerivationObtains : BubbleDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveInflationaryPatchBubbleHandoffAt
        patchContext bubbleContext
          patchSourceDerivation patchDerivationObtains
            bubbleSourceDerivation bubbleDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2.2.2

theorem composed_bubble_obstruction_retains_nonvacuous_inflationary_patch
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (composed : handoff.NonvacuousInflationaryPatchBubbleObstructionAt) :
    handoff.patchCalculation.NonvacuousInflationaryPatchAt :=
  composed.1

theorem composed_inflationary_patch_retains_nonvacuous_bubble_obstruction
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (composed : handoff.NonvacuousInflationaryPatchBubbleObstructionAt) :
    handoff.bubbleCalculation.NonvacuousBubbleCompletionObstructionAt :=
  composed.2.2

theorem same_mechanism_composition_retains_actual_mechanism_identity
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (same : handoff.mechanismRelation = .sameMechanism)
    (composed : handoff.NonvacuousInflationaryPatchBubbleObstructionAt) :
    handoff.patchCalculation.mechanism =
      handoff.bubbleCalculation.mechanism := by
  simpa [SelectedPatchBubbleAlignmentAt, same]
    using composed.2.1.1.2.2

theorem replacement_mechanism_composition_retains_actual_mechanism_difference
    (handoff :
      InflationaryPatchBubbleObstructionHandoff
        Model InitialCondition Target Mechanism Region Regime Phase
          Consequence)
    (replacement : handoff.mechanismRelation = .replacementMechanism)
    (composed : handoff.NonvacuousInflationaryPatchBubbleObstructionAt) :
    handoff.patchCalculation.mechanism ≠
      handoff.bubbleCalculation.mechanism := by
  simpa [SelectedPatchBubbleAlignmentAt, replacement]
    using composed.2.1.1.2.2

namespace Countermodels

def successfulPatch (mechanism : Bool) :
    InflationaryPatchCalculationModel Unit Unit Bool Bool Unit where
  model := ()
  initial := ()
  region := ()
  mechanism := mechanism
  homogeneityTarget := true
  flatnessTarget := false
  admissible := fun _ _ => True
  mechanismApplies := fun _ _ _ => True
  mechanismProduces := fun _ _ _ _ => True
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => True
  patchCoversObservedRegion := fun _ _ => True

def obstructedStandardBubble :
    BubbleTransitionCalculationModel Unit Unit Unit Unit Bool Unit where
  model := ()
  initial := ()
  regime := ()
  phase := ()
  mechanism := false
  consequence := ()
  sideEffect := fun mechanism _ _ _ => mechanism = false
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => True
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => True
  connectedBubbleCompletion := fun _ _ _ => False

def sameMechanismPatchAndObstruction :
    InflationaryPatchBubbleObstructionHandoff
      Unit Unit Bool Bool Unit Unit Unit Unit where
  patchCalculation := successfulPatch false
  bubbleCalculation := obstructedStandardBubble
  mechanismRelation := .sameMechanism
  paperLocalExpansionObstructionCalculationAt := fun patch bubble relation =>
    relation = .sameMechanism /\
      patch.acceleratedExpansion patch.region patch.initial /\
        bubble.sufficientAcceleratedExpansion
          bubble.initial bubble.regime bubble.phase

theorem successful_patch_and_same_mechanism_bubble_failure_really_coexist :
    sameMechanismPatchAndObstruction
      |>.NonvacuousInflationaryPatchBubbleObstructionAt := by
  simp [NonvacuousInflationaryPatchBubbleObstructionAt,
    InflationaryPatchCalculationModel.NonvacuousInflationaryPatchAt,
    SelectedPatchBubbleObstructionHandoffAt,
    SelectedPatchBubbleAlignmentAt,
    BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt,
    BubbleTransitionCalculationModel.BubbleExpansionSetup,
    BubbleTransitionCalculationModel.BubbleCompletionOutputsAt,
    sameMechanismPatchAndObstruction, successfulPatch,
    obstructedStandardBubble]

/-- The actual selected finite patch used by the same-mechanism comparison. -/
def successfulSameMechanismPatchContext :
    InflationaryPatchContext Unit Unit Bool Bool Unit where
  solution :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      mechanismProduces := fun _ _ _ _ => True }
  selectedModel := ()
  selectedInitial := ()
  selectedRegion := ()
  selectedMechanism := false
  homogeneityTarget := true
  flatnessTarget := false
  patchInitiallyHomogeneous := fun _ _ => True
  acceleratedExpansion := fun _ _ => True
  patchCoversObservedRegion := fun _ _ => True

/-- The independently selected finite obstructed standard-bubble context. -/
def obstructedStandardBubbleContext :
    BubbleTransitionCompletionContext Unit Unit Bool Unit Unit Unit where
  viability :=
    { admissible := fun _ _ => True
      mechanismApplies := fun _ _ _ => True
      sideEffect := fun mechanism _ _ _ => mechanism = false
      unacceptable := fun _ _ => False }
  selectedModel := ()
  selectedInitial := ()
  selectedRegime := ()
  selectedPhase := ()
  selectedMechanism := false
  incompleteTransitionConsequence := ()
  bubbleMediatedFirstOrderTransition := fun _ => True
  sufficientAcceleratedExpansion := fun _ _ _ => True
  expansionOutpacesBubbleFormationAndGrowth := fun _ _ _ => True
  connectedBubbleCompletion := fun _ _ _ => False

def availableInflationBubbleChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingInflationBubbleHandoffDerivation where
  | absent

def missingInflationBubbleHandoffDerivationObtains :
    MissingInflationBubbleHandoffDerivation -> Prop :=
  fun _ => False

/--
Both sourced cosmological arguments and their ordinary composed endpoint can
obtain while the paper-local patch-to-bubble comparison derivation is absent.
-/
theorem
    completed_patch_bubble_composition_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (sameMechanismPatchAndObstruction
      |>.NonvacuousInflationaryPatchBubbleObstructionAt) ∧
      (successfulSameMechanismPatchContext
        |>.DirectSourceStructuralInflationaryPatchExplanationAt
          (successfulPatch false) ()
            availableInflationBubbleChildDerivationObtains) ∧
        (obstructedStandardBubbleContext
          |>.DirectSourceStructuralBubbleCompletionObstructionExplanationAt
            () () () () availableInflationBubbleChildDerivationObtains) ∧
          ¬(sameMechanismPatchAndObstruction
            |>.SourceSensitiveInflationaryPatchBubbleObstructionAt
              successfulSameMechanismPatchContext
                obstructedStandardBubbleContext
                  () availableInflationBubbleChildDerivationObtains
                    () availableInflationBubbleChildDerivationObtains
                      .absent
                        missingInflationBubbleHandoffDerivationObtains) := by
  have composed :=
    successful_patch_and_same_mechanism_bubble_failure_really_coexist
  have patchRoute :
      successfulSameMechanismPatchContext
        |>.PatchExpansionRouteApplicableAt (successfulPatch false) := by
    refine ⟨⟨rfl, trivial, trivial, trivial, trivial, trivial⟩, ?_, ?_⟩
    · intro _ _ _ _ _
      exact trivial
    · intro _ _ _
      exact trivial
  have patchExplanation :=
    successfulSameMechanismPatchContext
      |>.source_derivation_route_and_distinct_targets_realize_source_structural_inflationary_patch_explanation
        () availableInflationBubbleChildDerivationObtains trivial patchRoute
          (by decide)
  have bubbleRoute :
      obstructedStandardBubbleContext
        |>.BubbleCompletionRouteApplicableAt () () () := by
    refine ⟨⟨rfl, trivial, trivial⟩, ?_, ?_⟩
    · intro _
      exact ⟨trivial, id⟩
    · intro _ _ _
      exact rfl
  have bubbleExplanation :=
    obstructedStandardBubbleContext
      |>.source_derivation_and_applicable_route_realize_source_structural_bubble_completion_obstruction_explanation
        () availableInflationBubbleChildDerivationObtains trivial bubbleRoute
  refine ⟨composed, patchExplanation, bubbleExplanation, ?_⟩
  intro sourceSensitive
  exact
    sameMechanismPatchAndObstruction
      |>.source_sensitive_patch_bubble_handoff_exposes_handoff_derivation
        sourceSensitive.2

def replacementPatchAndOldBubbleObstruction :
    InflationaryPatchBubbleObstructionHandoff
      Unit Unit Bool Bool Unit Unit Unit Unit where
  patchCalculation := successfulPatch true
  bubbleCalculation := obstructedStandardBubble
  mechanismRelation := .replacementMechanism
  paperLocalExpansionObstructionCalculationAt := fun patch bubble relation =>
    relation = .replacementMechanism /\
      patch.acceleratedExpansion patch.region patch.initial /\
        bubble.sufficientAcceleratedExpansion
          bubble.initial bubble.regime bubble.phase

theorem replacement_patch_and_old_bubble_failure_keep_mechanisms_distinct :
    NonvacuousInflationaryPatchBubbleObstructionAt
        replacementPatchAndOldBubbleObstruction /\
      replacementPatchAndOldBubbleObstruction.patchCalculation.mechanism ≠
        replacementPatchAndOldBubbleObstruction.bubbleCalculation.mechanism /\
        Not (BubbleTransitionCalculationModel.sideEffect
          replacementPatchAndOldBubbleObstruction.bubbleCalculation
          replacementPatchAndOldBubbleObstruction.patchCalculation.mechanism
          replacementPatchAndOldBubbleObstruction.bubbleCalculation.model
          replacementPatchAndOldBubbleObstruction.bubbleCalculation.initial
          replacementPatchAndOldBubbleObstruction.bubbleCalculation.consequence) := by
  simp [NonvacuousInflationaryPatchBubbleObstructionAt,
    InflationaryPatchCalculationModel.NonvacuousInflationaryPatchAt,
    SelectedPatchBubbleObstructionHandoffAt,
    SelectedPatchBubbleAlignmentAt,
    BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt,
    BubbleTransitionCalculationModel.BubbleExpansionSetup,
    BubbleTransitionCalculationModel.BubbleCompletionOutputsAt,
    replacementPatchAndOldBubbleObstruction, successfulPatch,
    obstructedStandardBubble]

def completedPatchAndObstructionWithoutHandoff :
    InflationaryPatchBubbleObstructionHandoff
      Unit Unit Bool Bool Unit Unit Unit Unit :=
  { sameMechanismPatchAndObstruction with
    paperLocalExpansionObstructionCalculationAt := fun _ _ _ => False }

theorem completed_patch_and_bubble_failure_do_not_supply_source_handoff :
    InflationaryPatchCalculationModel.NonvacuousInflationaryPatchAt
        completedPatchAndObstructionWithoutHandoff.patchCalculation /\
      BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt
          completedPatchAndObstructionWithoutHandoff.bubbleCalculation /\
        Not (SelectedPatchBubbleObstructionHandoffAt
          completedPatchAndObstructionWithoutHandoff) := by
  have complete :=
    successful_patch_and_same_mechanism_bubble_failure_really_coexist
  exact ⟨complete.1, complete.2.2, fun handoff => handoff.2⟩

theorem same_mechanism_patch_cannot_be_reclassified_as_replacement :
    let changed :=
      { sameMechanismPatchAndObstruction with
        mechanismRelation := .replacementMechanism }
    Not changed.SelectedPatchBubbleAlignmentAt := by
  intro changed aligned
  exact aligned.2.2 rfl

open InflationaryPatchContext.Countermodels
open BubbleTransitionCompletionContext.Countermodels

def physicalInflationPatchBubbleComparisonAt
    (patch :
      InflationaryPatchCalculationModel
        PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
          PhysicalInflationMechanism PhysicalInflationRegion)
    (bubble :
      BubbleTransitionCalculationModel
        PhysicalInflationModel PhysicalInflationInitial
          PhysicalInflationBubbleRegime PhysicalInflationPhase
            PhysicalInflationMechanism PhysicalInflationBubbleConsequence)
    (relation : InflationaryBubbleMechanismRelation) : Prop :=
  match patch.model, patch.initial, patch.region, patch.mechanism,
      bubble.model, bubble.initial, bubble.regime, bubble.phase,
      bubble.mechanism, relation with
  | .supercooledFirstOrderFalseVacuumCosmology,
      .stronglySupercooledMetastableFalseVacuum,
      .initiallyHomogeneousFalseVacuumPatch,
      .slowFirstOrderFalseVacuumBubbleExpansion,
      .supercooledFirstOrderFalseVacuumCosmology,
      .stronglySupercooledMetastableFalseVacuum,
      .subcriticalSlowFalseVacuumNucleation,
      .metastableSymmetricFalseVacuum,
      .slowFirstOrderFalseVacuumBubbleExpansion,
      .sameMechanism => True
  | .radiativelyInducedThermalFluctuationCosmology,
      .nearColemanWeinbergThermalFluctuation,
      .approximatelyConstantThermalFluctuationRegion,
      .nearFlatThermalFluctuationRegionExpansion,
      .radiativelyInducedThermalFluctuationCosmology,
      .nearColemanWeinbergThermalFluctuation,
      .counterfactualNearCWStandardBubbleNucleation,
      .metastableSymmetricFalseVacuum,
      .slowFirstOrderFalseVacuumBubbleExpansion,
      .replacementMechanism => True
  | _, _, _, _, _, _, _, _, _, _ => False

def physicalGuthSameMechanismInflationBubbleHandoff :
    InflationaryPatchBubbleObstructionHandoff
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion
          PhysicalInflationBubbleRegime PhysicalInflationPhase
            PhysicalInflationBubbleConsequence where
  patchCalculation := physicalGuthFalseVacuumPatchModel
  bubbleCalculation := physicalOldFalseVacuumBubbleModel
  mechanismRelation := .sameMechanism
  paperLocalExpansionObstructionCalculationAt :=
    physicalInflationPatchBubbleComparisonAt

def physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff :
    InflationaryPatchBubbleObstructionHandoff
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion
          PhysicalInflationBubbleRegime PhysicalInflationPhase
            PhysicalInflationBubbleConsequence where
  patchCalculation := physicalAlbrechtSteinhardtFluctuationPatchModel
  bubbleCalculation := physicalRadiativeModelStandardBubbleComparisonModel
  mechanismRelation := .replacementMechanism
  paperLocalExpansionObstructionCalculationAt :=
    physicalInflationPatchBubbleComparisonAt

def physicalGuthPatchAndBubbleWithoutSourceHandoff :
    InflationaryPatchBubbleObstructionHandoff
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion
          PhysicalInflationBubbleRegime PhysicalInflationPhase
            PhysicalInflationBubbleConsequence :=
  { physicalGuthSameMechanismInflationBubbleHandoff with
    paperLocalExpansionObstructionCalculationAt := fun _ _ _ => False }

def physicalReplacementMisclassifiedAsSameMechanism :
    InflationaryPatchBubbleObstructionHandoff
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion
          PhysicalInflationBubbleRegime PhysicalInflationPhase
            PhysicalInflationBubbleConsequence :=
  { physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff with
    mechanismRelation := .sameMechanism }

def physicalFluctuationPatchWithOldCosmologyBubble :
    InflationaryPatchBubbleObstructionHandoff
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion
          PhysicalInflationBubbleRegime PhysicalInflationPhase
            PhysicalInflationBubbleConsequence :=
  { physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff with
    bubbleCalculation := physicalOldFalseVacuumBubbleModel }

def physicalGuthPatchWithPercolatingBubbleControl :
    InflationaryPatchBubbleObstructionHandoff
      PhysicalInflationModel PhysicalInflationInitial PhysicalInflationTarget
        PhysicalInflationMechanism PhysicalInflationRegion
          PhysicalInflationBubbleRegime PhysicalInflationPhase
            PhysicalInflationBubbleConsequence :=
  { physicalGuthSameMechanismInflationBubbleHandoff with
    bubbleCalculation := physicalOldBubbleWithConnectedPercolationModel }

theorem
    inflationary_bubble_handoffs_distinguish_failed_false_vacuum_exit_and_fluctuation_replacement :
    physicalGuthSameMechanismInflationBubbleHandoff.patchCalculation.model ≠
        physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.patchCalculation.model ∧
      physicalGuthSameMechanismInflationBubbleHandoff.patchCalculation.initial ≠
          physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.patchCalculation.initial ∧
        physicalGuthSameMechanismInflationBubbleHandoff.patchCalculation.region ≠
            physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.patchCalculation.region ∧
          physicalGuthSameMechanismInflationBubbleHandoff.patchCalculation.mechanism ≠
              physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.patchCalculation.mechanism ∧
            physicalGuthSameMechanismInflationBubbleHandoff.bubbleCalculation.regime ≠
                physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.bubbleCalculation.regime ∧
              physicalGuthSameMechanismInflationBubbleHandoff.patchCalculation.mechanism =
                  physicalGuthSameMechanismInflationBubbleHandoff.bubbleCalculation.mechanism ∧
                physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.patchCalculation.mechanism ≠
                    physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.bubbleCalculation.mechanism ∧
                  physicalGuthSameMechanismInflationBubbleHandoff.SelectedPatchBubbleObstructionHandoffAt ∧
                    physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.SelectedPatchBubbleObstructionHandoffAt ∧
                      physicalGuthPatchAndBubbleWithoutSourceHandoff.patchCalculation.NonvacuousInflationaryPatchAt ∧
                        physicalGuthPatchAndBubbleWithoutSourceHandoff.bubbleCalculation.NonvacuousBubbleCompletionObstructionAt ∧
                          ¬physicalGuthPatchAndBubbleWithoutSourceHandoff.SelectedPatchBubbleObstructionHandoffAt ∧
                            ¬physicalGuthPatchAndBubbleWithoutSourceHandoff.NonvacuousInflationaryPatchBubbleObstructionAt ∧
                              ¬physicalReplacementMisclassifiedAsSameMechanism.SelectedPatchBubbleAlignmentAt ∧
                                ¬physicalFluctuationPatchWithOldCosmologyBubble.SelectedPatchBubbleAlignmentAt ∧
                                  ¬physicalGuthPatchWithPercolatingBubbleControl.NonvacuousInflationaryPatchBubbleObstructionAt ∧
                                    physicalGuthSameMechanismInflationBubbleHandoff.NonvacuousInflationaryPatchBubbleObstructionAt ∧
                                      physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff.NonvacuousInflationaryPatchBubbleObstructionAt := by
  simp [physicalGuthSameMechanismInflationBubbleHandoff,
    physicalAlbrechtSteinhardtReplacementInflationBubbleHandoff,
    physicalGuthPatchAndBubbleWithoutSourceHandoff,
    physicalReplacementMisclassifiedAsSameMechanism,
    physicalFluctuationPatchWithOldCosmologyBubble,
    physicalGuthPatchWithPercolatingBubbleControl,
    physicalInflationPatchBubbleComparisonAt,
    physicalGuthFalseVacuumPatchModel,
    physicalGuthFalseVacuumPatchContext,
    physicalAlbrechtSteinhardtFluctuationPatchModel,
    physicalAlbrechtSteinhardtFluctuationPatchContext,
    physicalOldFalseVacuumBubbleModel,
    physicalOldFalseVacuumBubbleContext,
    physicalRadiativeModelStandardBubbleComparisonModel,
    physicalRadiativeModelStandardBubbleComparisonContext,
    physicalOldBubbleWithConnectedPercolationModel,
    physicalOldBubbleWithConnectedPercolationContext,
    SelectedPatchBubbleObstructionHandoffAt,
    SelectedPatchBubbleAlignmentAt,
    NonvacuousInflationaryPatchBubbleObstructionAt,
    InflationaryPatchCalculationModel.NonvacuousInflationaryPatchAt,
    BubbleTransitionCalculationModel.NonvacuousBubbleCompletionObstructionAt,
    BubbleTransitionCalculationModel.BubbleExpansionSetup,
    BubbleTransitionCalculationModel.BubbleCompletionOutputsAt,
    InflationaryPatchContext.selectedCalculation,
    InflationaryPatchContext.calculationModelAt,
    BubbleTransitionCompletionContext.selectedCalculation,
    bubbleTransitionCalculationModelAt,
    physicalInflationRegionCoversObservationAt,
    physicalInflationObservedRegionRadiusThreshold,
    physicalInflationExpandedRegionRadiusUnitsAt]

end Countermodels

end InflationaryPatchBubbleObstructionHandoff

end PhysicsLogic.Framework
