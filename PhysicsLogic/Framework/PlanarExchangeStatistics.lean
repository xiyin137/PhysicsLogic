import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic.NormNum

/-!
# Planar Exchange Statistics

Wilczek 1982 and Arovas-Schrieffer-Wilczek 1984 independently use the same
narrow inference. A pair of identical excitations is restricted to a planar
configuration. A full winding of one excitation around the other is related
to two exchanges. Paper-local calculations assign phases to the full winding
and the exchange, establish their composition relation, and separately
interpret the exchange phase as fractional statistics.

The proof-free shared model retains all seven selected physical objects and
all nine relation families used by this inference. Exact retention of those
semantics is required before route applicability or theory/world grounding.
Source-sensitive physical countermodels separately retain Wilczek's
charge-flux composite and singular-gauge exchange mechanism, and the
Arovas-Schrieffer-Wilczek density/Berry-phase Hall-quasihole mechanism.
Their shifted angular momenta, harmonic-well spectra, fractional charges,
statistical vector potentials, third-particle path dependence, and unresolved
many-body limitations are not interchangeable. Full paper-local mathematical
calculations and richer physical representations remain in their paper clients.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uSystem uPair uPath uPhase uRegime uTheory uWorld uDerivation

/--
Typed data selected by one planar winding-to-exchange constraint. It retains
both paths and phases rather than replacing the route with a generic braid or
topology label.
-/
structure PlanarWindingExchangeConstraint
    (System : Type uSystem)
    (Pair : Type uPair)
    (Path : Type uPath)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  system : System
  pair : Pair
  fullWindingPath : Path
  exchangePath : Path
  fullWindingPhase : Phase
  exchangePhase : Phase
  regime : Regime

/-- The selected pair's fractional exchange-phase classification. -/
structure FractionalPlanarExchangeStatisticsPhenomenon
    (Pair : Type uPair)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  pair : Pair
  exchangePhase : Phase
  regime : Regime

/--
The proof-free selected exchange calculation retains its physical indices and
every relation family used by the shared route. It contains no proof that the
pair is identical, planar, assigned a phase, or fractionally classified.
-/
structure PlanarExchangeStatisticsModel
    (System : Type uSystem)
    (Pair : Type uPair)
    (Path : Type uPath)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  system : System
  pair : Pair
  fullWindingPath : Path
  exchangePath : Path
  fullWindingPhase : Phase
  exchangePhase : Phase
  regime : Regime
  pairConsistsOfIdenticalExcitations : System -> Pair -> Regime -> Prop
  pairRestrictedToPlanarConfiguration : System -> Pair -> Regime -> Prop
  fullWindingPathForPair : Pair -> Path -> Prop
  exchangePathForPair : Pair -> Path -> Prop
  twoExchangesTraceFullWinding : Path -> Path -> Prop
  fullWindingPhaseObtained :
    System -> Pair -> Path -> Phase -> Regime -> Prop
  exchangePhaseObtained :
    System -> Pair -> Path -> Phase -> Regime -> Prop
  fullWindingPhaseComposedOfTwoExchangePhases : Phase -> Phase -> Prop
  exchangePhaseClassifiedAsFractional : Pair -> Phase -> Regime -> Prop

/--
Proof-free source constraint for one paper-local planar-exchange derivation.
It retains the exact shared model, a typed derivation token, and the
paper-owned realization relation, but no proof that the derivation obtains
and no phase or statistics result.
-/
structure PlanarExchangeStatisticsSourceConstraint
    (System : Type uSystem)
    (Pair : Type uPair)
    (Path : Type uPath)
    (Phase : Type uPhase)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model : PlanarExchangeStatisticsModel System Pair Path Phase Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace PlanarExchangeStatisticsModel

/--
The realized stopping point of the shared exchange route, stated directly on
one model. It keeps the planar identical-pair setup, both path selections,
both calculated phases, their composition, and the fractional-statistics
interpretation together without implication-valued calculation contracts.
-/
def NonvacuousPlanarExchangeStatisticsAt
    {System : Type uSystem}
    {Pair : Type uPair}
    {Path : Type uPath}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    Prop :=
  model.pairConsistsOfIdenticalExcitations
      model.system model.pair model.regime ∧
    model.pairRestrictedToPlanarConfiguration
        model.system model.pair model.regime ∧
      model.fullWindingPathForPair model.pair model.fullWindingPath ∧
        model.exchangePathForPair model.pair model.exchangePath ∧
          model.twoExchangesTraceFullWinding
              model.exchangePath model.fullWindingPath ∧
            model.fullWindingPhaseObtained
                model.system model.pair model.fullWindingPath
                  model.fullWindingPhase model.regime ∧
              model.exchangePhaseObtained
                  model.system model.pair model.exchangePath
                    model.exchangePhase model.regime ∧
                model.fullWindingPhaseComposedOfTwoExchangePhases
                  model.fullWindingPhase model.exchangePhase ∧
                  model.exchangePhaseClassifiedAsFractional
                    model.pair model.exchangePhase model.regime

def selectedPlanarWindingExchangeConstraint
    {System : Type uSystem}
    {Pair : Type uPair}
    {Path : Type uPath}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    PlanarWindingExchangeConstraint System Pair Path Phase Regime where
  system := model.system
  pair := model.pair
  fullWindingPath := model.fullWindingPath
  exchangePath := model.exchangePath
  fullWindingPhase := model.fullWindingPhase
  exchangePhase := model.exchangePhase
  regime := model.regime

/-- The exact selected model paired with one paper-local derivation. -/
def selectedPlanarExchangeStatisticsSourceConstraint
    {System : Type uSystem}
    {Pair : Type uPair}
    {Path : Type uPath}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    PlanarExchangeStatisticsSourceConstraint
      System Pair Path Phase Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedFractionalExchangeStatisticsPhenomenon
    {System : Type uSystem}
    {Pair : Type uPair}
    {Path : Type uPath}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    FractionalPlanarExchangeStatisticsPhenomenon Pair Phase Regime where
  pair := model.pair
  exchangePhase := model.exchangePhase
  regime := model.regime

end PlanarExchangeStatisticsModel

/-- The containing theory remains distinct from the exchange model. -/
structure PlanarExchangeStatisticsTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Pair : Type uPair)
    (Path : Type uPath)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  theory : Theory
  model : PlanarExchangeStatisticsModel System Pair Path Phase Regime

/-- The represented physical system remains distinct from model and theory. -/
structure PlanarExchangeStatisticsWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Pair : Type uPair)
    (Path : Type uPath)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  world : World
  model : PlanarExchangeStatisticsModel System Pair Path Phase Regime

/-- Exactly the claims established by the repeated planar-exchange route. -/
inductive PlanarExchangeStatisticsClaim where
  | selectedPlanarExchangeStatisticsSemantics
  | selectedSetup
  | phaseCalculation
  | classificationBridge
  | routeApplicable
  | fullWindingPhase
  | exchangePhase
  | twoExchangeComposition
  | fractionalStatistics
  | nonvacuousPlanarExchangeStatistics
  | establishedExchangeStatistics
deriving DecidableEq, Repr

/--
Paper-local theory and world meanings. These relations transfer an already
established exchange result; they do not supply the phase calculation.
-/
structure PlanarExchangeStatisticsInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Pair : Type uPair)
    (Path : Type uPath)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  theoryUsesExchangeModel :
    Theory -> PlanarExchangeStatisticsModel System Pair Path Phase Regime -> Prop
  exchangeModelRepresentsWorld :
    PlanarExchangeStatisticsModel System Pair Path Phase Regime -> World -> Prop
  theoryClaim :
    Theory -> PlanarExchangeStatisticsModel System Pair Path Phase Regime ->
      PlanarExchangeStatisticsClaim -> Prop
  physicalClaim :
    World -> PlanarExchangeStatisticsModel System Pair Path Phase Regime ->
      PlanarExchangeStatisticsClaim -> Prop

/--
Shared semantics for the minimal planar winding-to-exchange-statistics route.
All physical calculations and interpretations remain explicit predicates.
-/
structure PlanarExchangeStatisticsContext
    (System : Type uSystem)
    (Pair : Type uPair)
    (Path : Type uPath)
    (Phase : Type uPhase)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedPair : Pair
  selectedFullWindingPath : Path
  selectedExchangePath : Path
  selectedFullWindingPhase : Phase
  selectedExchangePhase : Phase
  selectedRegime : Regime

  pairConsistsOfIdenticalExcitations : System -> Pair -> Regime -> Prop
  pairRestrictedToPlanarConfiguration : System -> Pair -> Regime -> Prop
  fullWindingPathForPair : Pair -> Path -> Prop
  exchangePathForPair : Pair -> Path -> Prop
  twoExchangesTraceFullWinding : Path -> Path -> Prop
  fullWindingPhaseObtained :
    System -> Pair -> Path -> Phase -> Regime -> Prop
  exchangePhaseObtained :
    System -> Pair -> Path -> Phase -> Regime -> Prop
  fullWindingPhaseComposedOfTwoExchangePhases : Phase -> Phase -> Prop
  exchangePhaseClassifiedAsFractional : Pair -> Phase -> Regime -> Prop

def planarExchangeStatisticsTheoryAt
    {Theory : Type uTheory}
    {System : Type uSystem}
    {Pair : Type uPair}
    {Path : Type uPath}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    (theory : Theory)
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    PlanarExchangeStatisticsTheory
      Theory System Pair Path Phase Regime :=
  ⟨theory, model⟩

def planarExchangeStatisticsWorldAt
    {World : Type uWorld}
    {System : Type uSystem}
    {Pair : Type uPair}
    {Path : Type uPath}
    {Phase : Type uPhase}
    {Regime : Type uRegime}
    (world : World)
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    PlanarExchangeStatisticsWorld
      World System Pair Path Phase Regime :=
  ⟨world, model⟩

namespace PlanarExchangeStatisticsContext

variable
  {System : Type uSystem}
  {Pair : Type uPair}
  {Path : Type uPath}
  {Phase : Type uPhase}
  {Regime : Type uRegime}
  (context : PlanarExchangeStatisticsContext System Pair Path Phase Regime)

def calculationModelAt
    (system : System)
    (pair : Pair)
    (fullWindingPath exchangePath : Path)
    (fullWindingPhase exchangePhase : Phase)
    (regime : Regime) :
    PlanarExchangeStatisticsModel System Pair Path Phase Regime where
  system := system
  pair := pair
  fullWindingPath := fullWindingPath
  exchangePath := exchangePath
  fullWindingPhase := fullWindingPhase
  exchangePhase := exchangePhase
  regime := regime
  pairConsistsOfIdenticalExcitations :=
    context.pairConsistsOfIdenticalExcitations
  pairRestrictedToPlanarConfiguration :=
    context.pairRestrictedToPlanarConfiguration
  fullWindingPathForPair := context.fullWindingPathForPair
  exchangePathForPair := context.exchangePathForPair
  twoExchangesTraceFullWinding := context.twoExchangesTraceFullWinding
  fullWindingPhaseObtained := context.fullWindingPhaseObtained
  exchangePhaseObtained := context.exchangePhaseObtained
  fullWindingPhaseComposedOfTwoExchangePhases :=
    context.fullWindingPhaseComposedOfTwoExchangePhases
  exchangePhaseClassifiedAsFractional :=
    context.exchangePhaseClassifiedAsFractional

def modelAt
    (system : System)
    (pair : Pair)
    (fullWindingPath exchangePath : Path)
    (fullWindingPhase exchangePhase : Phase)
    (regime : Regime) :
    PlanarExchangeStatisticsModel System Pair Path Phase Regime :=
  context.calculationModelAt system pair fullWindingPath exchangePath
    fullWindingPhase exchangePhase regime

def SelectedPlanarExchangeStatisticsSemanticsAt
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  model = context.calculationModelAt
    context.selectedSystem context.selectedPair context.selectedFullWindingPath
      context.selectedExchangePath context.selectedFullWindingPhase
        context.selectedExchangePhase context.selectedRegime

/-- Context-facing form retained for concise paper-local setup adapters. -/
def SelectedSetup : Prop :=
  context.pairConsistsOfIdenticalExcitations
      context.selectedSystem context.selectedPair context.selectedRegime ∧
    context.pairRestrictedToPlanarConfiguration
      context.selectedSystem context.selectedPair context.selectedRegime ∧
      context.fullWindingPathForPair
        context.selectedPair context.selectedFullWindingPath ∧
        context.exchangePathForPair
          context.selectedPair context.selectedExchangePath ∧
          context.twoExchangesTraceFullWinding
            context.selectedExchangePath context.selectedFullWindingPath

def SetupDataAt
    (_context : PlanarExchangeStatisticsContext System Pair Path Phase Regime)
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  model.pairConsistsOfIdenticalExcitations
      model.system model.pair model.regime ∧
    model.pairRestrictedToPlanarConfiguration
      model.system model.pair model.regime ∧
      model.fullWindingPathForPair model.pair model.fullWindingPath ∧
        model.exchangePathForPair model.pair model.exchangePath ∧
          model.twoExchangesTraceFullWinding
            model.exchangePath model.fullWindingPath

def SelectedSetupAt
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  context.SelectedPlanarExchangeStatisticsSemanticsAt model ∧
    context.SetupDataAt model

theorem selected_semantics_and_context_setup_establish_model_setup
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (selected : context.SelectedPlanarExchangeStatisticsSemanticsAt model)
    (setup : context.SelectedSetup) :
    context.SelectedSetupAt model := by
  refine ⟨selected, ?_⟩
  rw [selected]
  simpa [SetupDataAt, SelectedSetup, calculationModelAt] using setup

theorem selected_model_setup_exposes_context_setup
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (setup : context.SelectedSetupAt model) :
    context.SelectedSetup := by
  rcases setup with ⟨selected, data⟩
  rw [selected] at data
  simpa [SetupDataAt, SelectedSetup, calculationModelAt] using data

/-- Exact output required from the paper-local winding and exchange calculation. -/
def PhaseCalculationAt
    (_context : PlanarExchangeStatisticsContext System Pair Path Phase Regime)
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  _context.SetupDataAt model ->
    model.fullWindingPhaseObtained
        model.system model.pair model.fullWindingPath
          model.fullWindingPhase model.regime ∧
      model.exchangePhaseObtained
        model.system model.pair model.exchangePath model.exchangePhase
          model.regime ∧
        model.fullWindingPhaseComposedOfTwoExchangePhases
          model.fullWindingPhase model.exchangePhase

/-- The classification of the calculated exchange phase remains a separate bridge. -/
def FractionalStatisticsBridgeAt
    (_context : PlanarExchangeStatisticsContext System Pair Path Phase Regime)
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  (_context.SetupDataAt model ∧
    model.fullWindingPhaseObtained
        model.system model.pair model.fullWindingPath
          model.fullWindingPhase model.regime ∧
      model.exchangePhaseObtained
        model.system model.pair model.exchangePath model.exchangePhase
          model.regime ∧
        model.fullWindingPhaseComposedOfTwoExchangePhases
          model.fullWindingPhase model.exchangePhase) ->
    model.exchangePhaseClassifiedAsFractional
      model.pair model.exchangePhase model.regime

def RouteApplicableAt
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  context.SelectedSetupAt model ∧
    context.PhaseCalculationAt model ∧
      context.FractionalStatisticsBridgeAt model

/--
The established result is output-led: exact selected semantics and the direct
nonvacuous planar-exchange result, without implication-valued calculations.
-/
def EstablishedPlanarExchangeStatisticsAt
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  context.SelectedPlanarExchangeStatisticsSemanticsAt model ∧
    model.NonvacuousPlanarExchangeStatisticsAt

/-!
The structural projection is route-bounded. A fractional-classification
predicate may be declared without a calculated exchange phase, but it
explains the selected statistics here only through the exact planar setup,
winding/exchange phase calculation, composition relation, and classification
bridge.
-/
def toStructuralExplanationContext
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    StructuralExplanationContext
      (PlanarExchangeStatisticsModel System Pair Path Phase Regime)
      (PlanarWindingExchangeConstraint System Pair Path Phase Regime)
      (FractionalPlanarExchangeStatisticsPhenomenon Pair Phase Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedPlanarWindingExchangeConstraint ∧
        regime = model.regime ∧
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedFractionalExchangeStatisticsPhenomenon ∧
        regime = model.regime ∧
          candidate.exchangePhaseClassifiedAsFractional
            phenomenon.pair phenomenon.exchangePhase regime

/--
Source-sensitive structural semantics. The exact ordinary planar exchange
route must be applicable, and one selected paper-local derivation must
independently obtain. The explained fractional classification remains the
same shared phenomenon.
-/
def toSourceStructuralExplanationContext
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (PlanarExchangeStatisticsModel System Pair Path Phase Regime)
      (PlanarExchangeStatisticsSourceConstraint
        System Pair Path Phase Regime Derivation)
      (FractionalPlanarExchangeStatisticsPhenomenon Pair Phase Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedPlanarExchangeStatisticsSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedPlanarWindingExchangeConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected winding/exchange route structurally explains only the
selected fractional exchange-phase classification.
-/
def DirectStructuralPlanarExchangeStatisticsExplanationAt
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedFractionalExchangeStatisticsPhenomenon model.regime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralPlanarExchangeStatisticsExplanationAt
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedFractionalExchangeStatisticsPhenomenon model.regime

theorem established_exchange_statistics_iff_selected_nonvacuous
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    context.EstablishedPlanarExchangeStatisticsAt model ↔
      context.SelectedPlanarExchangeStatisticsSemanticsAt model ∧
        model.NonvacuousPlanarExchangeStatisticsAt :=
  Iff.rfl

def ClaimHoldsAt
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) :
    PlanarExchangeStatisticsClaim -> Prop
  | .selectedPlanarExchangeStatisticsSemantics =>
      context.SelectedPlanarExchangeStatisticsSemanticsAt model
  | .selectedSetup => context.SelectedSetupAt model
  | .phaseCalculation => context.PhaseCalculationAt model
  | .classificationBridge => context.FractionalStatisticsBridgeAt model
  | .routeApplicable => context.RouteApplicableAt model
  | .fullWindingPhase =>
      model.fullWindingPhaseObtained
        model.system model.pair model.fullWindingPath
          model.fullWindingPhase model.regime
  | .exchangePhase =>
      model.exchangePhaseObtained
        model.system model.pair model.exchangePath model.exchangePhase
          model.regime
  | .twoExchangeComposition =>
      model.fullWindingPhaseComposedOfTwoExchangePhases
        model.fullWindingPhase model.exchangePhase
  | .fractionalStatistics =>
      model.exchangePhaseClassifiedAsFractional
        model.pair model.exchangePhase model.regime
  | .nonvacuousPlanarExchangeStatistics =>
      model.NonvacuousPlanarExchangeStatisticsAt
  | .establishedExchangeStatistics =>
      context.EstablishedPlanarExchangeStatisticsAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime) :
    TheoryModelContext
      (PlanarExchangeStatisticsWorld World System Pair Path Phase Regime)
      (PlanarExchangeStatisticsTheory Theory System Pair Path Phase Regime)
      (PlanarExchangeStatisticsModel System Pair Path Phase Regime)
      PlanarExchangeStatisticsClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedSetupAt model ∧
        interpretation.theoryUsesExchangeModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedSetupAt model ∧
        interpretation.exchangeModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedPlanarExchangeStatisticsSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesExchangeModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.exchangeModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime)
    (theory : Theory)
    (world : World)
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (planarExchangeStatisticsTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (planarExchangeStatisticsWorldAt world model) ()

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime)
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (selectedSetup : context.SelectedSetupAt model)
    (theoryUse : interpretation.theoryUsesExchangeModel theory model)
    (worldRepresentation :
      interpretation.exchangeModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim, context.ClaimHoldsAt model claim ->
        interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim, context.ClaimHoldsAt model claim ->
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (planarExchangeStatisticsTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (planarExchangeStatisticsWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime}
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedPlanarExchangeStatisticsAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime)
    (theory : Theory)
    (world : World)
    (model : PlanarExchangeStatisticsModel System Pair Path Phase Regime) : Prop :=
  context.EstablishedPlanarExchangeStatisticsAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_route_applicable
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (setup : context.SelectedSetupAt model)
    (calculation : context.PhaseCalculationAt model)
    (classification : context.FractionalStatisticsBridgeAt model) :
    context.RouteApplicableAt model :=
  ⟨setup, calculation, classification⟩

theorem applicable_route_establishes_planar_exchange_statistics
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedPlanarExchangeStatisticsAt model := by
  have phases := applicable.2.1 applicable.1.2
  have classification :=
    applicable.2.2
      ⟨applicable.1.2, phases.1, phases.2.1, phases.2.2⟩
  exact
    ⟨applicable.1.1, applicable.1.2.1, applicable.1.2.2.1,
      applicable.1.2.2.2.1, applicable.1.2.2.2.2.1,
      applicable.1.2.2.2.2.2, phases.1, phases.2.1, phases.2.2,
      classification⟩

/--
The complete planar winding, phase-composition, and interpretation route is a
satisfied structural constraint necessitating the selected classification.
-/
theorem applicable_route_realizes_structural_planar_exchange_statistics
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (applicable : context.RouteApplicableAt model) :
    context.DirectStructuralPlanarExchangeStatisticsExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedPlanarWindingExchangeConstraint
        model.selectedFractionalExchangeStatisticsPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    rcases candidateRoute with ⟨setup, phaseCalculation, classification⟩
    rcases phaseCalculation setup.2 with
      ⟨fullWindingPhase, exchangePhase, composition⟩
    have fractional :=
      classification
        ⟨setup.2, fullWindingPhase, exchangePhase, composition⟩
    exact ⟨rfl, rfl, rfl, fractional⟩

/--
A realized paper derivation and the raw applicable planar-exchange route
explain fractional statistics without consuming an established or
nonvacuous endpoint or an ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_planar_exchange_statistics
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.RouteApplicableAt model) :
    context.SourceStructuralPlanarExchangeStatisticsExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedPlanarExchangeStatisticsSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedFractionalExchangeStatisticsPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute⟩
    rcases candidateRoute with ⟨setup, phaseCalculation, classification⟩
    rcases phaseCalculation setup.2 with
      ⟨fullWindingPhase, exchangePhase, composition⟩
    have fractional :=
      classification
        ⟨setup.2, fullWindingPhase, exchangePhase, composition⟩
    exact ⟨rfl, rfl, rfl, fractional⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_planar_exchange_statistics_explanation_exposes_derivation
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralPlanarExchangeStatisticsExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary planar
exchange-statistics explanation.
-/
theorem
    source_structural_planar_exchange_statistics_explanation_entails_ordinary_explanation
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralPlanarExchangeStatisticsExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralPlanarExchangeStatisticsExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_planar_exchange_statistics
      ordinarySatisfies.2.2.2

/--
A source-sensitive explanation entails the direct nonvacuous planar exchange
route; source provenance cannot replace setup, phase calculation,
composition, or fractional classification.
-/
theorem
    source_structural_planar_exchange_statistics_entails_nonvacuous_exchange_statistics
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralPlanarExchangeStatisticsExplanationAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousPlanarExchangeStatisticsAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, route⟩
  rcases route with ⟨setup, phaseCalculation, classification⟩
  rcases phaseCalculation setup.2 with
    ⟨fullWindingPhase, exchangePhase, composition⟩
  have fractional :=
    classification
      ⟨setup.2, fullWindingPhase, exchangePhase, composition⟩
  exact
    ⟨setup.2.1, setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2, fullWindingPhase, exchangePhase, composition,
      fractional⟩

theorem setup_and_calculations_establish_planar_exchange_statistics
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (setup : context.SelectedSetupAt model)
    (calculation : context.PhaseCalculationAt model)
    (classification : context.FractionalStatisticsBridgeAt model) :
    context.EstablishedPlanarExchangeStatisticsAt model :=
  context.applicable_route_establishes_planar_exchange_statistics
    (context.setup_and_calculations_make_route_applicable
      setup calculation classification)

theorem established_exchange_statistics_exposes_complete_route
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    context.RouteApplicableAt model :=
  by
    rcases established with
      ⟨selected, identical, planar, fullPath, exchangePath, twice,
        fullPhase, exchangePhase, composition, fractional⟩
    have setup : context.SelectedSetupAt model :=
      ⟨selected, identical, planar, fullPath, exchangePath, twice⟩
    exact
      ⟨setup,
        (fun _setup => ⟨fullPhase, exchangePhase, composition⟩),
        (fun _setupAndPhases => fractional)⟩

/-- The output-led endpoint reconstructs the same structural explanation. -/
theorem established_exchange_statistics_realizes_structural_explanation
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    context.DirectStructuralPlanarExchangeStatisticsExplanationAt model :=
  context.applicable_route_realizes_structural_planar_exchange_statistics
    (context.established_exchange_statistics_exposes_complete_route
      established)

theorem established_exchange_statistics_exposes_selected_semantics
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    context.SelectedPlanarExchangeStatisticsSemanticsAt model :=
  established.1

theorem established_exchange_statistics_exposes_complete_setup
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    context.SelectedSetupAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1⟩

theorem established_exchange_statistics_exposes_phase_calculation
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    context.PhaseCalculationAt model :=
  fun _setup =>
    ⟨established.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2.1,
      established.2.2.2.2.2.2.2.2.1⟩

theorem established_exchange_statistics_exposes_classification_bridge
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    context.FractionalStatisticsBridgeAt model :=
  fun _setupAndPhases => established.2.2.2.2.2.2.2.2.2

theorem established_exchange_statistics_exposes_full_winding_phase
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    model.fullWindingPhaseObtained
      model.system model.pair model.fullWindingPath
        model.fullWindingPhase model.regime :=
  established.2.2.2.2.2.2.1

theorem established_exchange_statistics_exposes_exchange_phase
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    model.exchangePhaseObtained
      model.system model.pair model.exchangePath model.exchangePhase
        model.regime :=
  established.2.2.2.2.2.2.2.1

theorem established_exchange_statistics_exposes_phase_composition
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    model.fullWindingPhaseComposedOfTwoExchangePhases
      model.fullWindingPhase model.exchangePhase :=
  established.2.2.2.2.2.2.2.2.1

theorem established_exchange_statistics_exposes_fractional_classification
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    model.exchangePhaseClassifiedAsFractional
      model.pair model.exchangePhase model.regime :=
  established.2.2.2.2.2.2.2.2.2

theorem established_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    model.NonvacuousPlanarExchangeStatisticsAt :=
  established.2

theorem established_exchange_statistics_realizes_every_shared_claim
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have route :=
    context.established_exchange_statistics_exposes_complete_route established
  intro claim
  cases claim with
  | selectedPlanarExchangeStatisticsSemantics => exact established.1
  | selectedSetup => exact route.1
  | phaseCalculation => exact route.2.1
  | classificationBridge => exact route.2.2
  | routeApplicable => exact route
  | fullWindingPhase => exact established.2.2.2.2.2.2.1
  | exchangePhase => exact established.2.2.2.2.2.2.2.1
  | twoExchangeComposition => exact established.2.2.2.2.2.2.2.2.1
  | fractionalStatistics => exact established.2.2.2.2.2.2.2.2.2
  | nonvacuousPlanarExchangeStatistics =>
      exact context
        |>.established_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics
          established
  | establishedExchangeStatistics => exact established

theorem established_exchange_statistics_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime)
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (established : context.EstablishedPlanarExchangeStatisticsAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedPlanarExchangeStatisticsAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_exchange_statistics_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime}
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (grounded :
      context.TheoryModelGroundedPlanarExchangeStatisticsAt
        interpretation theory world model) :
    context.RouteApplicableAt model :=
  context.established_exchange_statistics_exposes_complete_route grounded.1

theorem grounded_exchange_statistics_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime}
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (grounded :
      context.TheoryModelGroundedPlanarExchangeStatisticsAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_exchange_statistics_transfers_claim_to_theory
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime}
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (grounded :
      context.TheoryModelGroundedPlanarExchangeStatisticsAt
        interpretation theory world model)
    (claim : PlanarExchangeStatisticsClaim) :
    interpretation.theoryClaim theory model claim := by
  have holds : context.ClaimHoldsAt model claim :=
    context.established_exchange_statistics_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, holds⟩
  have transferred :=
    model_conclusion_transfers_to_theory_through_soundness_bridge
      (context.toTheoryModelContext interpretation)
      model (planarExchangeStatisticsTheoryAt theory model)
      claim () modelConclusion grounded.2.1
  exact transferred.2

theorem grounded_exchange_statistics_transfers_claim_to_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime}
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (grounded :
      context.TheoryModelGroundedPlanarExchangeStatisticsAt
        interpretation theory world model)
    (claim : PlanarExchangeStatisticsClaim) :
    interpretation.physicalClaim world model claim := by
  have holds : context.ClaimHoldsAt model claim :=
    context.established_exchange_statistics_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, holds⟩
  have transferred :=
    model_conclusion_transfers_to_world_through_representation_bridge
      (context.toTheoryModelContext interpretation)
      model (planarExchangeStatisticsWorldAt world model)
      claim () modelConclusion grounded.2.2
  exact transferred.2

theorem grounded_exchange_statistics_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      PlanarExchangeStatisticsInterpretation
        Theory World System Pair Path Phase Regime}
    {theory : Theory}
    {world : World}
    {model : PlanarExchangeStatisticsModel System Pair Path Phase Regime}
    (grounded :
      context.TheoryModelGroundedPlanarExchangeStatisticsAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (planarExchangeStatisticsTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (planarExchangeStatisticsWorldAt world model) claim ()) := by
  intro claim
  have holds : context.ClaimHoldsAt model claim :=
    context.established_exchange_statistics_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, holds⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (planarExchangeStatisticsTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (planarExchangeStatisticsWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def setupWithoutExchangeCalculation :
    PlanarExchangeStatisticsContext Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedPair := ()
  selectedFullWindingPath := ()
  selectedExchangePath := ()
  selectedFullWindingPhase := ()
  selectedExchangePhase := ()
  selectedRegime := ()
  pairConsistsOfIdenticalExcitations := fun _ _ _ => True
  pairRestrictedToPlanarConfiguration := fun _ _ _ => True
  fullWindingPathForPair := fun _ _ => True
  exchangePathForPair := fun _ _ => True
  twoExchangesTraceFullWinding := fun _ _ => True
  fullWindingPhaseObtained := fun _ _ _ _ _ => True
  exchangePhaseObtained := fun _ _ _ _ _ => False
  fullWindingPhaseComposedOfTwoExchangePhases := fun _ _ => True
  exchangePhaseClassifiedAsFractional := fun _ _ _ => True

def setupWithoutExchangeCalculationModel :
    PlanarExchangeStatisticsModel Unit Unit Unit Unit Unit :=
  setupWithoutExchangeCalculation.modelAt () () () () () () ()

theorem setup_and_full_winding_do_not_supply_exchange_phase :
    setupWithoutExchangeCalculation.SelectedSetupAt
        setupWithoutExchangeCalculationModel ∧
      setupWithoutExchangeCalculationModel.fullWindingPhaseObtained
        () () () () () ∧
      ¬setupWithoutExchangeCalculation.EstablishedPlanarExchangeStatisticsAt
        setupWithoutExchangeCalculationModel := by
  refine ⟨?_, trivial, ?_⟩
  · refine ⟨rfl, ?_⟩
    simp [SetupDataAt, setupWithoutExchangeCalculationModel, modelAt,
      calculationModelAt, setupWithoutExchangeCalculation]
  · intro established
    exact
      setupWithoutExchangeCalculation
        |>.established_exchange_statistics_exposes_exchange_phase established

/--
The final fractional-classification predicate is true, but the selected
exchange phase was never obtained. The classification therefore occurs in
the projected vocabulary without a structural explanation.
-/
theorem
    fractional_classification_without_exchange_phase_does_not_structurally_explain_statistics :
    ((setupWithoutExchangeCalculation.toStructuralExplanationContext
        setupWithoutExchangeCalculationModel)
      |>.phenomenonObtains setupWithoutExchangeCalculationModel
        (setupWithoutExchangeCalculationModel
          |>.selectedFractionalExchangeStatisticsPhenomenon)
        setupWithoutExchangeCalculationModel.regime) ∧
      ¬(setupWithoutExchangeCalculation
        |>.DirectStructuralPlanarExchangeStatisticsExplanationAt
          setupWithoutExchangeCalculationModel) := by
  constructor
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have route := satisfies.2.2.2
    exact (route.2.1 route.1.2).2.1

def phasesWithoutFractionalInterpretation :
    PlanarExchangeStatisticsContext Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedPair := ()
  selectedFullWindingPath := ()
  selectedExchangePath := ()
  selectedFullWindingPhase := ()
  selectedExchangePhase := ()
  selectedRegime := ()
  pairConsistsOfIdenticalExcitations := fun _ _ _ => True
  pairRestrictedToPlanarConfiguration := fun _ _ _ => True
  fullWindingPathForPair := fun _ _ => True
  exchangePathForPair := fun _ _ => True
  twoExchangesTraceFullWinding := fun _ _ => True
  fullWindingPhaseObtained := fun _ _ _ _ _ => True
  exchangePhaseObtained := fun _ _ _ _ _ => True
  fullWindingPhaseComposedOfTwoExchangePhases := fun _ _ => True
  exchangePhaseClassifiedAsFractional := fun _ _ _ => False

def phasesWithoutFractionalInterpretationModel :
    PlanarExchangeStatisticsModel Unit Unit Unit Unit Unit :=
  phasesWithoutFractionalInterpretation.modelAt () () () () () () ()

theorem calculated_exchange_phase_does_not_classify_itself :
    phasesWithoutFractionalInterpretation.SelectedSetupAt
        phasesWithoutFractionalInterpretationModel ∧
      phasesWithoutFractionalInterpretation.PhaseCalculationAt
        phasesWithoutFractionalInterpretationModel ∧
      ¬phasesWithoutFractionalInterpretation.EstablishedPlanarExchangeStatisticsAt
        phasesWithoutFractionalInterpretationModel := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    simp [SetupDataAt, phasesWithoutFractionalInterpretationModel, modelAt,
      calculationModelAt, phasesWithoutFractionalInterpretation]
  · intro _data
    exact ⟨trivial, trivial, trivial⟩
  · intro established
    exact
      phasesWithoutFractionalInterpretation
        |>.established_exchange_statistics_exposes_fractional_classification
          established

def vacuousCalculationsWithoutSetup :
    PlanarExchangeStatisticsContext Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedPair := ()
  selectedFullWindingPath := ()
  selectedExchangePath := ()
  selectedFullWindingPhase := ()
  selectedExchangePhase := ()
  selectedRegime := ()
  pairConsistsOfIdenticalExcitations := fun _ _ _ => False
  pairRestrictedToPlanarConfiguration := fun _ _ _ => True
  fullWindingPathForPair := fun _ _ => True
  exchangePathForPair := fun _ _ => True
  twoExchangesTraceFullWinding := fun _ _ => True
  fullWindingPhaseObtained := fun _ _ _ _ _ => False
  exchangePhaseObtained := fun _ _ _ _ _ => False
  fullWindingPhaseComposedOfTwoExchangePhases := fun _ _ => False
  exchangePhaseClassifiedAsFractional := fun _ _ _ => False

def vacuousCalculationsWithoutSetupModel :
    PlanarExchangeStatisticsModel Unit Unit Unit Unit Unit :=
  vacuousCalculationsWithoutSetup.modelAt () () () () () () ()

theorem implication_valued_bridges_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetup.PhaseCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.FractionalStatisticsBridgeAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.RouteApplicableAt
        vacuousCalculationsWithoutSetupModel := by
  constructor
  · intro data
    exact False.elim data.1
  constructor
  · intro dataAndPhases
    exact False.elim dataAndPhases.1.1
  · intro applicable
    exact applicable.1.2.1

theorem implication_valued_bridges_without_setup_do_not_exhibit_nonvacuous_exchange_statistics :
    ¬(vacuousCalculationsWithoutSetupModel
      |>.NonvacuousPlanarExchangeStatisticsAt) := by
  intro nonvacuous
  exact nonvacuous.1

def completedExchangeStatistics :
    PlanarExchangeStatisticsContext Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedPair := ()
  selectedFullWindingPath := ()
  selectedExchangePath := ()
  selectedFullWindingPhase := ()
  selectedExchangePhase := ()
  selectedRegime := ()
  pairConsistsOfIdenticalExcitations := fun _ _ _ => True
  pairRestrictedToPlanarConfiguration := fun _ _ _ => True
  fullWindingPathForPair := fun _ _ => True
  exchangePathForPair := fun _ _ => True
  twoExchangesTraceFullWinding := fun _ _ => True
  fullWindingPhaseObtained := fun _ _ _ _ _ => True
  exchangePhaseObtained := fun _ _ _ _ _ => True
  fullWindingPhaseComposedOfTwoExchangePhases := fun _ _ => True
  exchangePhaseClassifiedAsFractional := fun _ _ _ => True

def completedExchangeStatisticsModel :
    PlanarExchangeStatisticsModel Unit Unit Unit Unit Unit :=
  completedExchangeStatistics.modelAt () () () () () () ()

theorem completed_exchange_statistics_is_established :
    completedExchangeStatistics.EstablishedPlanarExchangeStatisticsAt
      completedExchangeStatisticsModel := by
  apply completedExchangeStatistics
    |>.applicable_route_establishes_planar_exchange_statistics
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · simp [SetupDataAt, completedExchangeStatisticsModel, modelAt,
      calculationModelAt, completedExchangeStatistics]
  · intro _data
    exact ⟨trivial, trivial, trivial⟩
  · intro _dataAndPhases
    trivial

theorem completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics :
    completedExchangeStatisticsModel.NonvacuousPlanarExchangeStatisticsAt :=
  completedExchangeStatistics
    |>.established_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics
      completed_exchange_statistics_is_established

theorem completed_exchange_statistics_realizes_structural_explanation :
    completedExchangeStatistics
      |>.DirectStructuralPlanarExchangeStatisticsExplanationAt
        completedExchangeStatisticsModel :=
  completedExchangeStatistics
    |>.established_exchange_statistics_realizes_structural_explanation
      completed_exchange_statistics_is_established

/--
Complete planar exchange statistics, the ordinary structural explanation,
and the fractional-classification phenomenon do not reconstruct which
paper-local derivation produced the route.
-/
theorem
    complete_exchange_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedExchangeStatistics.EstablishedPlanarExchangeStatisticsAt
        completedExchangeStatisticsModel ∧
      completedExchangeStatistics.RouteApplicableAt
          completedExchangeStatisticsModel ∧
        (completedExchangeStatistics
          |>.DirectStructuralPlanarExchangeStatisticsExplanationAt
            completedExchangeStatisticsModel) ∧
          ((completedExchangeStatistics
            |>.toSourceStructuralExplanationContext
              completedExchangeStatisticsModel () (fun _ : Unit => False))
            |>.phenomenonObtains completedExchangeStatisticsModel
              (completedExchangeStatisticsModel
                |>.selectedFractionalExchangeStatisticsPhenomenon)
              completedExchangeStatisticsModel.regime) ∧
            ¬(completedExchangeStatistics
              |>.SourceStructuralPlanarExchangeStatisticsExplanationAt
                completedExchangeStatisticsModel ()
                  (fun _ : Unit => False)) := by
  have established := completed_exchange_statistics_is_established
  have route :=
    completedExchangeStatistics
      |>.established_exchange_statistics_exposes_complete_route established
  have ordinary :=
    completedExchangeStatistics
      |>.applicable_route_realizes_structural_planar_exchange_statistics route
  have phenomenon :=
    structural_explanation_entails_explained_phenomenon
      (completedExchangeStatistics.toStructuralExplanationContext
        completedExchangeStatisticsModel)
      completedExchangeStatisticsModel
      (completedExchangeStatisticsModel
        |>.selectedFractionalExchangeStatisticsPhenomenon)
      completedExchangeStatisticsModel.regime ordinary
  refine ⟨established, route, ordinary, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

def rejectedTheoryInterpretation :
    PlanarExchangeStatisticsInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesExchangeModel := fun _ _ => False
  exchangeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/-- A completed exchange calculation does not identify theory or world. -/
theorem completed_exchange_statistics_does_not_supply_theory_model_grounding :
    completedExchangeStatistics.EstablishedPlanarExchangeStatisticsAt
        completedExchangeStatisticsModel ∧
      ¬completedExchangeStatistics.TheoryModelGroundingAt
        rejectedTheoryInterpretation () () completedExchangeStatisticsModel := by
  refine ⟨completed_exchange_statistics_is_established, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def declaredClaimsInterpretation :
    PlanarExchangeStatisticsInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesExchangeModel := fun _ _ => True
  exchangeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem exact_selection_without_planar_exchange_setup_cannot_ground :
    vacuousCalculationsWithoutSetup.SelectedPlanarExchangeStatisticsSemanticsAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.SelectedSetupAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
        declaredClaimsInterpretation () ()
          vacuousCalculationsWithoutSetupModel := by
  have absentSetup :
      ¬vacuousCalculationsWithoutSetup.SelectedSetupAt
        vacuousCalculationsWithoutSetupModel := by
    intro setup
    exact setup.2.1
  refine ⟨rfl, absentSetup, ?_⟩
  intro grounding
  exact absentSetup
    (vacuousCalculationsWithoutSetup
      |>.theory_model_grounding_exposes_selected_setup grounding)

def selectedSetupWithoutPhaseOutputs :=
  { vacuousCalculationsWithoutSetup with
      pairConsistsOfIdenticalExcitations := fun _ _ _ => True }

def selectedSetupWithoutPhaseOutputsModel :
    PlanarExchangeStatisticsModel Unit Unit Unit Unit Unit :=
  selectedSetupWithoutPhaseOutputs.modelAt () () () () () () ()

def selectedSetupGroundingWithoutPhaseOutputs :
    selectedSetupWithoutPhaseOutputs.TheoryModelGroundingAt
      declaredClaimsInterpretation () ()
        selectedSetupWithoutPhaseOutputsModel := by
  apply selectedSetupWithoutPhaseOutputs.theory_model_inputs_establish_grounding
    declaredClaimsInterpretation
  · refine ⟨rfl, ?_⟩
    simp [SetupDataAt, selectedSetupWithoutPhaseOutputsModel, modelAt,
      calculationModelAt, selectedSetupWithoutPhaseOutputs,
      vacuousCalculationsWithoutSetup]
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem selected_planar_exchange_setup_can_ground_without_phase_outputs :
    selectedSetupWithoutPhaseOutputs.TheoryModelGroundingAt
        declaredClaimsInterpretation () ()
          selectedSetupWithoutPhaseOutputsModel ∧
      ¬selectedSetupWithoutPhaseOutputsModel.fullWindingPhaseObtained
        () () () () () ∧
      ¬selectedSetupWithoutPhaseOutputsModel.exchangePhaseObtained
        () () () () () ∧
      ¬(selectedSetupWithoutPhaseOutputsModel
        |>.fullWindingPhaseComposedOfTwoExchangePhases () ()) ∧
      ¬(selectedSetupWithoutPhaseOutputsModel
        |>.exchangePhaseClassifiedAsFractional () () ()) ∧
      ¬selectedSetupWithoutPhaseOutputs.EstablishedPlanarExchangeStatisticsAt
        selectedSetupWithoutPhaseOutputsModel := by
  refine ⟨selectedSetupGroundingWithoutPhaseOutputs, ?_, ?_, ?_, ?_, ?_⟩
  · simp [selectedSetupWithoutPhaseOutputsModel, modelAt, calculationModelAt,
      selectedSetupWithoutPhaseOutputs, vacuousCalculationsWithoutSetup]
  · simp [selectedSetupWithoutPhaseOutputsModel, modelAt, calculationModelAt,
      selectedSetupWithoutPhaseOutputs, vacuousCalculationsWithoutSetup]
  · simp [selectedSetupWithoutPhaseOutputsModel, modelAt, calculationModelAt,
      selectedSetupWithoutPhaseOutputs, vacuousCalculationsWithoutSetup]
  · simp [selectedSetupWithoutPhaseOutputsModel, modelAt, calculationModelAt,
      selectedSetupWithoutPhaseOutputs, vacuousCalculationsWithoutSetup]
  · intro established
    have fullPhase :=
      selectedSetupWithoutPhaseOutputs
        |>.established_exchange_statistics_exposes_full_winding_phase
          established
    simp [selectedSetupWithoutPhaseOutputsModel, modelAt, calculationModelAt,
      selectedSetupWithoutPhaseOutputs, vacuousCalculationsWithoutSetup] at fullPhase

def selectedModelGroundingWithoutExchangeRoute :
    setupWithoutExchangeCalculation.TheoryModelGroundingAt
      declaredClaimsInterpretation () () setupWithoutExchangeCalculationModel := by
  apply setupWithoutExchangeCalculation.theory_model_inputs_establish_grounding
    declaredClaimsInterpretation
  · refine ⟨rfl, ?_⟩
    simp [SetupDataAt, setupWithoutExchangeCalculationModel, modelAt,
      calculationModelAt, setupWithoutExchangeCalculation]
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_exchange_route :
    setupWithoutExchangeCalculation.TheoryModelGroundingAt
        declaredClaimsInterpretation () () setupWithoutExchangeCalculationModel ∧
      ¬setupWithoutExchangeCalculation.RouteApplicableAt
        setupWithoutExchangeCalculationModel := by
  refine ⟨selectedModelGroundingWithoutExchangeRoute, ?_⟩
  intro route
  exact (route.2.1 route.1.2).2.1

/-- Declared theory/world claims do not reconstruct a missing calculation. -/
theorem theory_and_world_statistics_claims_do_not_reconstruct_exchange_route :
    (∀ claim,
      (setupWithoutExchangeCalculation.toTheoryModelContext
        declaredClaimsInterpretation).theoryEntails
          (planarExchangeStatisticsTheoryAt
            () setupWithoutExchangeCalculationModel) claim () ∧
        (setupWithoutExchangeCalculation.toTheoryModelContext
          declaredClaimsInterpretation).trueIn
            (planarExchangeStatisticsWorldAt
              () setupWithoutExchangeCalculationModel) claim ()) ∧
      ¬setupWithoutExchangeCalculation.EstablishedPlanarExchangeStatisticsAt
        setupWithoutExchangeCalculationModel := by
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro established
    exact
      setupWithoutExchangeCalculation
        |>.established_exchange_statistics_exposes_exchange_phase established

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalPlanarExchangeSource where
  | wilczek1982FractionalSpinParticles
  | arovasSchriefferWilczek1984HallQuasiholes
deriving DecidableEq, Repr

inductive PhysicalPlanarExchangeApplication where
  | wilczekBosonicChargeFluxComposite
  | wilczekFermionicChargeFluxComposite
  | wilczekSeparatedHarmonicWell
  | wilczekUnresolvedManyAnyonConfiguration
  | arovasFractionalHallQuasihole
  | arovasIntegerHallFermionicReference
  | arovasStatisticalVectorPotential
  | arovasPhysicalFluxResponse
  | arovasThreeQuasiholePathDependence
deriving DecidableEq, Repr

inductive PhysicalPlanarExchangeMechanism where
  | singularGaugeChargeFluxBoundaryCondition
  | adiabaticHallDensityAndBerryPhase
deriving DecidableEq, Repr

inductive PhysicalPlanarExchangeInterpretiveClaim where
  | selectedPlanarFractionalExchangeIsEstablished
  | singularGaugeMayRemainSingleValued
  | underlyingFermionStatisticsAddsNoExchangeSign
  | twoAnyonSpectrumIsTheIndependentOneAnyonSum
  | theOriginalPaperSolvesManyAnyonStatisticalMechanics
  | oneQuasiholeBackgroundPhaseIsAlreadyMutualStatistics
  | quasiholesAndQuasiparticlesHaveTheSameChargeSign
  | statisticalVectorPotentialIsAnIndependentPhysicalGaugeField
  | integerHallQuasiholesRemainFractional
  | pairPermutationDataSufficeWithAThirdQuasihole
  | arbitraryVariationalCorrectionsWereProvedHarmless
  | fractionalExchangeWasExperimentallyMeasuredInEitherPaper
deriving DecidableEq, Repr

structure PhysicalPlanarExchangeReadout where
  source : PhysicalPlanarExchangeSource
  application : PhysicalPlanarExchangeApplication
  mechanism : PhysicalPlanarExchangeMechanism
  planarDimension : Nat
  identicalExcitationCount : Nat
  fillingDenominator : Nat
  oneAnyonMode : Int
  relativeMode : Int
  compositeCharge : ℚ
  attachedFluxInTwoPiUnits : ℚ
  anomalousAngularMomentum : ℚ
  oneAnyonAngularMomentum : ℚ
  relativeAngularMomentum : ℚ
  intrinsicSpin : ℚ
  compositeSpin : ℚ
  underlyingExchangePiShift : ℚ
  gaugeWindingPhaseInPiUnits : ℚ
  fullWindingPhaseInPiUnits : ℚ
  exchangePhaseInPiUnits : ℚ
  oscillatorSpacing : ℚ
  oneAnyonLowestEnergy : ℚ
  centerOfMassGroundEnergy : ℚ
  relativeLowerGroundEnergy : ℚ
  relativeUpperGroundEnergy : ℚ
  twoAnyonLowestEnergy : ℚ
  independentOneAnyonPairEnergy : ℚ
  filling : ℚ
  electronChargeMagnitude : ℚ
  quasiholeCharge : ℚ
  quasiparticleCharge : ℚ
  loopFluxInFluxQuanta : ℚ
  backgroundLoopPhaseInPiUnits : ℚ
  secondHoleOutsidePhaseInPiUnits : ℚ
  secondHoleInsidePhaseInPiUnits : ℚ
  statisticalEncirclingPhaseInPiUnits : ℚ
  finiteLoopScreeningCorrection : ℚ
  asymptoticScreeningCorrection : ℚ
  magneticLength : ℚ
  quasiholeSeparation : ℚ
  hbarValue : ℚ
  speedOfLightValue : ℚ
  fluxQuantumInPiUnits : ℚ
  bosonicStatisticalFluxInPiUnits : ℚ
  fermionicStatisticalFluxInPiUnits : ℚ
  probeDisplacementX : ℚ
  probeDisplacementY : ℚ
  probeSquaredSeparation : ℚ
  statisticalPotentialX : ℚ
  statisticalPotentialY : ℚ
  statisticalCirculationInPiUnits : ℚ
  physicalFluxInFluxQuanta : ℚ
  accumulatedPhysicalFluxCharge : ℚ
  pairRestrictedToPlane : Bool
  twoExchangesTraceFullWinding : Bool
  chargeFluxCompositeSelected : Bool
  hallFluidSelected : Bool
  exteriorMagneticFieldVanishes : Bool
  regularGaugeWavefunctionSingleValued : Bool
  singularGaugeEliminatesExteriorPotential : Bool
  singularGaugeTransformationMultivalued : Bool
  electrostaticForcesPerturbative : Bool
  chargeFluxProductHeldFixed : Bool
  underlyingCompositeFieldsBosonic : Bool
  underlyingCompositeFieldsFermionic : Bool
  fractionalStatisticsClassified : Bool
  integerHallFermionicReference : Bool
  harmonicPotentialSeparatesMotion : Bool
  universalCoverRequiredForManyAnyons : Bool
  completeManyAnyonSolutionEstablished : Bool
  manyAnyonStatisticalMechanicsRemainsOpen : Bool
  lowestLandauLevelSelected : Bool
  oddFillingDenominatorSelected : Bool
  normalizedQuasiholeStateSelected : Bool
  adiabaticTransportEstablished : Bool
  geometricPhaseSeparatedFromDynamicalPhase : Bool
  densitySplitsIntoUniformAndLocalizedParts : Bool
  loopLargeComparedWithMagneticLength : Bool
  quasiholesWellSeparated : Bool
  outsideHoleLeavesBackgroundPhaseUnchanged : Bool
  insideHoleChangesEnclosedElectronNumber : Bool
  quasiholeCarriesPhysicalAttachedFlux : Bool
  statisticalVectorPotentialIntroduced : Bool
  statisticalVectorPotentialHasIndependentDynamics : Bool
  conventionalStatisticsWithPotentialEquivalent : Bool
  physicalFluxTubeSelected : Bool
  physicalFluxRatioRequiredToBeInteger : Bool
  physicalFluxRatioRequiredToBeRational : Bool
  thirdQuasiholeNearby : Bool
  exchangePhaseDependsOnPathWithThirdQuasihole : Bool
  pairPermutationClassificationSufficient : Bool
  quasiholeWavefunctionExactForPhysicalHamiltonian : Bool
  arbitraryManyBodyCorrectionsProvenHarmless : Bool
  fractionalStatisticsExperimentallyObserved : Bool

def physicalWilczek1982BosonicCompositeReadout :
    PhysicalPlanarExchangeReadout where
  source := .wilczek1982FractionalSpinParticles
  application := .wilczekBosonicChargeFluxComposite
  mechanism := .singularGaugeChargeFluxBoundaryCondition
  planarDimension := 2
  identicalExcitationCount := 2
  fillingDenominator := 0
  oneAnyonMode := 1
  relativeMode := 0
  compositeCharge := 1
  attachedFluxInTwoPiUnits := 1 / 4
  anomalousAngularMomentum := 1 / 4
  oneAnyonAngularMomentum := 5 / 4
  relativeAngularMomentum := 1 / 2
  intrinsicSpin := 0
  compositeSpin := 1 / 4
  underlyingExchangePiShift := 0
  gaugeWindingPhaseInPiUnits := 1
  fullWindingPhaseInPiUnits := 1
  exchangePhaseInPiUnits := 1 / 2
  oscillatorSpacing := 1
  oneAnyonLowestEnergy := 1
  centerOfMassGroundEnergy := 1
  relativeLowerGroundEnergy := 3 / 2
  relativeUpperGroundEnergy := 5 / 2
  twoAnyonLowestEnergy := 5 / 2
  independentOneAnyonPairEnergy := 2
  filling := 0
  electronChargeMagnitude := 0
  quasiholeCharge := 0
  quasiparticleCharge := 0
  loopFluxInFluxQuanta := 0
  backgroundLoopPhaseInPiUnits := 0
  secondHoleOutsidePhaseInPiUnits := 0
  secondHoleInsidePhaseInPiUnits := 0
  statisticalEncirclingPhaseInPiUnits := 0
  finiteLoopScreeningCorrection := 0
  asymptoticScreeningCorrection := 0
  magneticLength := 0
  quasiholeSeparation := 0
  hbarValue := 1
  speedOfLightValue := 1
  fluxQuantumInPiUnits := 2
  bosonicStatisticalFluxInPiUnits := 0
  fermionicStatisticalFluxInPiUnits := 0
  probeDisplacementX := 0
  probeDisplacementY := 0
  probeSquaredSeparation := 0
  statisticalPotentialX := 0
  statisticalPotentialY := 0
  statisticalCirculationInPiUnits := 0
  physicalFluxInFluxQuanta := 0
  accumulatedPhysicalFluxCharge := 0
  pairRestrictedToPlane := true
  twoExchangesTraceFullWinding := true
  chargeFluxCompositeSelected := true
  hallFluidSelected := false
  exteriorMagneticFieldVanishes := true
  regularGaugeWavefunctionSingleValued := true
  singularGaugeEliminatesExteriorPotential := true
  singularGaugeTransformationMultivalued := true
  electrostaticForcesPerturbative := true
  chargeFluxProductHeldFixed := true
  underlyingCompositeFieldsBosonic := true
  underlyingCompositeFieldsFermionic := false
  fractionalStatisticsClassified := true
  integerHallFermionicReference := false
  harmonicPotentialSeparatesMotion := false
  universalCoverRequiredForManyAnyons := false
  completeManyAnyonSolutionEstablished := false
  manyAnyonStatisticalMechanicsRemainsOpen := true
  lowestLandauLevelSelected := false
  oddFillingDenominatorSelected := false
  normalizedQuasiholeStateSelected := false
  adiabaticTransportEstablished := false
  geometricPhaseSeparatedFromDynamicalPhase := false
  densitySplitsIntoUniformAndLocalizedParts := false
  loopLargeComparedWithMagneticLength := false
  quasiholesWellSeparated := false
  outsideHoleLeavesBackgroundPhaseUnchanged := false
  insideHoleChangesEnclosedElectronNumber := false
  quasiholeCarriesPhysicalAttachedFlux := false
  statisticalVectorPotentialIntroduced := false
  statisticalVectorPotentialHasIndependentDynamics := false
  conventionalStatisticsWithPotentialEquivalent := false
  physicalFluxTubeSelected := false
  physicalFluxRatioRequiredToBeInteger := false
  physicalFluxRatioRequiredToBeRational := false
  thirdQuasiholeNearby := false
  exchangePhaseDependsOnPathWithThirdQuasihole := false
  pairPermutationClassificationSufficient := true
  quasiholeWavefunctionExactForPhysicalHamiltonian := false
  arbitraryManyBodyCorrectionsProvenHarmless := false
  fractionalStatisticsExperimentallyObserved := false

def physicalWilczek1982FermionicCompositeReadout :=
  { physicalWilczek1982BosonicCompositeReadout with
    application := .wilczekFermionicChargeFluxComposite
    intrinsicSpin := 1 / 2
    compositeSpin := 3 / 4
    underlyingExchangePiShift := 1
    fullWindingPhaseInPiUnits := 3
    exchangePhaseInPiUnits := 3 / 2
    underlyingCompositeFieldsBosonic := false
    underlyingCompositeFieldsFermionic := true }

def physicalWilczek1982HarmonicWellReadout :=
  { physicalWilczek1982BosonicCompositeReadout with
    application := .wilczekSeparatedHarmonicWell
    harmonicPotentialSeparatesMotion := true }

def physicalWilczek1982ManyAnyonReadout :=
  { physicalWilczek1982BosonicCompositeReadout with
    application := .wilczekUnresolvedManyAnyonConfiguration
    universalCoverRequiredForManyAnyons := true
    pairPermutationClassificationSufficient := false }

def physicalArovas1984FractionalHallReadout :
    PhysicalPlanarExchangeReadout where
  source := .arovasSchriefferWilczek1984HallQuasiholes
  application := .arovasFractionalHallQuasihole
  mechanism := .adiabaticHallDensityAndBerryPhase
  planarDimension := 2
  identicalExcitationCount := 2
  fillingDenominator := 3
  oneAnyonMode := 0
  relativeMode := 0
  compositeCharge := 0
  attachedFluxInTwoPiUnits := 0
  anomalousAngularMomentum := 0
  oneAnyonAngularMomentum := 0
  relativeAngularMomentum := 0
  intrinsicSpin := 0
  compositeSpin := 0
  underlyingExchangePiShift := 0
  gaugeWindingPhaseInPiUnits := 0
  fullWindingPhaseInPiUnits := 2 / 3
  exchangePhaseInPiUnits := 1 / 3
  oscillatorSpacing := 0
  oneAnyonLowestEnergy := 0
  centerOfMassGroundEnergy := 0
  relativeLowerGroundEnergy := 0
  relativeUpperGroundEnergy := 0
  twoAnyonLowestEnergy := 0
  independentOneAnyonPairEnergy := 0
  filling := 1 / 3
  electronChargeMagnitude := 1
  quasiholeCharge := 1 / 3
  quasiparticleCharge := -(1 / 3)
  loopFluxInFluxQuanta := 6
  backgroundLoopPhaseInPiUnits := -4
  secondHoleOutsidePhaseInPiUnits := -4
  secondHoleInsidePhaseInPiUnits := -(10 / 3)
  statisticalEncirclingPhaseInPiUnits := 2 / 3
  finiteLoopScreeningCorrection := 1 / 9
  asymptoticScreeningCorrection := 0
  magneticLength := 1
  quasiholeSeparation := 10
  hbarValue := 1
  speedOfLightValue := 1
  fluxQuantumInPiUnits := 2
  bosonicStatisticalFluxInPiUnits := 2
  fermionicStatisticalFluxInPiUnits := -4
  probeDisplacementX := 3
  probeDisplacementY := 4
  probeSquaredSeparation := 25
  statisticalPotentialX := -(4 / 25)
  statisticalPotentialY := 3 / 25
  statisticalCirculationInPiUnits := 2
  physicalFluxInFluxQuanta := 0
  accumulatedPhysicalFluxCharge := 0
  pairRestrictedToPlane := true
  twoExchangesTraceFullWinding := true
  chargeFluxCompositeSelected := false
  hallFluidSelected := true
  exteriorMagneticFieldVanishes := false
  regularGaugeWavefunctionSingleValued := false
  singularGaugeEliminatesExteriorPotential := false
  singularGaugeTransformationMultivalued := false
  electrostaticForcesPerturbative := false
  chargeFluxProductHeldFixed := false
  underlyingCompositeFieldsBosonic := false
  underlyingCompositeFieldsFermionic := false
  fractionalStatisticsClassified := true
  integerHallFermionicReference := false
  harmonicPotentialSeparatesMotion := false
  universalCoverRequiredForManyAnyons := false
  completeManyAnyonSolutionEstablished := false
  manyAnyonStatisticalMechanicsRemainsOpen := true
  lowestLandauLevelSelected := true
  oddFillingDenominatorSelected := true
  normalizedQuasiholeStateSelected := true
  adiabaticTransportEstablished := true
  geometricPhaseSeparatedFromDynamicalPhase := true
  densitySplitsIntoUniformAndLocalizedParts := true
  loopLargeComparedWithMagneticLength := true
  quasiholesWellSeparated := true
  outsideHoleLeavesBackgroundPhaseUnchanged := true
  insideHoleChangesEnclosedElectronNumber := true
  quasiholeCarriesPhysicalAttachedFlux := false
  statisticalVectorPotentialIntroduced := false
  statisticalVectorPotentialHasIndependentDynamics := false
  conventionalStatisticsWithPotentialEquivalent := false
  physicalFluxTubeSelected := false
  physicalFluxRatioRequiredToBeInteger := false
  physicalFluxRatioRequiredToBeRational := false
  thirdQuasiholeNearby := false
  exchangePhaseDependsOnPathWithThirdQuasihole := false
  pairPermutationClassificationSufficient := true
  quasiholeWavefunctionExactForPhysicalHamiltonian := false
  arbitraryManyBodyCorrectionsProvenHarmless := false
  fractionalStatisticsExperimentallyObserved := false

def physicalArovas1984IntegerHallReadout :=
  { physicalArovas1984FractionalHallReadout with
    application := .arovasIntegerHallFermionicReference
    fillingDenominator := 1
    filling := 1
    quasiholeCharge := 1
    quasiparticleCharge := -1
    backgroundLoopPhaseInPiUnits := -12
    secondHoleOutsidePhaseInPiUnits := -12
    secondHoleInsidePhaseInPiUnits := -10
    statisticalEncirclingPhaseInPiUnits := 2
    fullWindingPhaseInPiUnits := 2
    exchangePhaseInPiUnits := 1
    fractionalStatisticsClassified := false
    integerHallFermionicReference := true }

def physicalArovas1984StatisticalPotentialReadout :=
  { physicalArovas1984FractionalHallReadout with
    application := .arovasStatisticalVectorPotential
    statisticalVectorPotentialIntroduced := true
    conventionalStatisticsWithPotentialEquivalent := true }

def physicalArovas1984PhysicalFluxReadout :=
  { physicalArovas1984FractionalHallReadout with
    application := .arovasPhysicalFluxResponse
    physicalFluxTubeSelected := true
    physicalFluxInFluxQuanta := 3 / 2
    accumulatedPhysicalFluxCharge := 1 / 2 }

def physicalArovas1984ThirdQuasiholeReadout :=
  { physicalArovas1984FractionalHallReadout with
    application := .arovasThreeQuasiholePathDependence
    thirdQuasiholeNearby := true
    exchangePhaseDependsOnPathWithThirdQuasihole := true
    pairPermutationClassificationSufficient := false }

def PhysicalPlanarExchangeRouteAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  completedExchangeStatisticsModel.NonvacuousPlanarExchangeStatisticsAt ∧
    readout.planarDimension = 2 ∧
      readout.identicalExcitationCount = 2 ∧
        readout.pairRestrictedToPlane = true ∧
          readout.twoExchangesTraceFullWinding = true ∧
            readout.fullWindingPhaseInPiUnits =
              2 * readout.exchangePhaseInPiUnits

def PhysicalWilczekSingularGaugeCompositeAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalPlanarExchangeRouteAt readout ∧
    readout.source = .wilczek1982FractionalSpinParticles ∧
      readout.mechanism = .singularGaugeChargeFluxBoundaryCondition ∧
        readout.chargeFluxCompositeSelected = true ∧
          readout.hallFluidSelected = false ∧
            readout.exteriorMagneticFieldVanishes = true ∧
              readout.regularGaugeWavefunctionSingleValued = true ∧
                readout.singularGaugeEliminatesExteriorPotential = true ∧
                  readout.singularGaugeTransformationMultivalued = true ∧
                    readout.electrostaticForcesPerturbative = true ∧
                      readout.chargeFluxProductHeldFixed = true ∧
                        readout.anomalousAngularMomentum =
                            readout.compositeCharge *
                              readout.attachedFluxInTwoPiUnits ∧
                          readout.oneAnyonAngularMomentum =
                              (readout.oneAnyonMode : ℚ) +
                                readout.anomalousAngularMomentum ∧
                            readout.relativeAngularMomentum =
                                2 * (readout.relativeMode : ℚ) +
                                  2 * readout.anomalousAngularMomentum ∧
                              readout.gaugeWindingPhaseInPiUnits =
                                  4 * readout.anomalousAngularMomentum ∧
                                readout.compositeSpin =
                                    readout.intrinsicSpin +
                                      readout.anomalousAngularMomentum ∧
                                  readout.exchangePhaseInPiUnits =
                                      2 * readout.compositeSpin ∧
                                    readout.exchangePhaseInPiUnits =
                                        2 * readout.anomalousAngularMomentum +
                                          readout.underlyingExchangePiShift ∧
                                      readout.fractionalStatisticsClassified =
                                          true

def PhysicalWilczekBosonicCompositeAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalWilczekSingularGaugeCompositeAt readout ∧
    readout.application = .wilczekBosonicChargeFluxComposite ∧
      readout.underlyingCompositeFieldsBosonic = true ∧
        readout.underlyingCompositeFieldsFermionic = false ∧
          readout.underlyingExchangePiShift = 0

def PhysicalWilczekFermionicCompositeAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalWilczekSingularGaugeCompositeAt readout ∧
    readout.application = .wilczekFermionicChargeFluxComposite ∧
      readout.underlyingCompositeFieldsBosonic = false ∧
        readout.underlyingCompositeFieldsFermionic = true ∧
          readout.underlyingExchangePiShift = 1

def PhysicalWilczekSeparatedHarmonicWellAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalWilczekSingularGaugeCompositeAt readout ∧
    readout.application = .wilczekSeparatedHarmonicWell ∧
      readout.harmonicPotentialSeparatesMotion = true ∧
        0 < readout.oscillatorSpacing ∧
          readout.centerOfMassGroundEnergy =
              readout.oscillatorSpacing ∧
            readout.relativeLowerGroundEnergy =
                (1 + 2 * readout.anomalousAngularMomentum) *
                  readout.oscillatorSpacing ∧
              readout.relativeUpperGroundEnergy =
                  (3 - 2 * readout.anomalousAngularMomentum) *
                    readout.oscillatorSpacing ∧
                readout.twoAnyonLowestEnergy =
                    readout.centerOfMassGroundEnergy +
                      readout.relativeLowerGroundEnergy ∧
                  readout.independentOneAnyonPairEnergy =
                      2 * readout.oneAnyonLowestEnergy ∧
                    readout.twoAnyonLowestEnergy ≠
                        readout.independentOneAnyonPairEnergy

def PhysicalWilczekUnresolvedManyAnyonScopeAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalWilczekSingularGaugeCompositeAt readout ∧
    readout.application = .wilczekUnresolvedManyAnyonConfiguration ∧
      readout.universalCoverRequiredForManyAnyons = true ∧
        readout.completeManyAnyonSolutionEstablished = false ∧
          readout.manyAnyonStatisticalMechanicsRemainsOpen = true ∧
            readout.pairPermutationClassificationSufficient = false

def PhysicalArovasHallQuasiholeAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalPlanarExchangeRouteAt readout ∧
    readout.source = .arovasSchriefferWilczek1984HallQuasiholes ∧
      readout.mechanism = .adiabaticHallDensityAndBerryPhase ∧
        readout.hallFluidSelected = true ∧
          readout.chargeFluxCompositeSelected = false ∧
            readout.lowestLandauLevelSelected = true ∧
              readout.oddFillingDenominatorSelected = true ∧
                0 < readout.fillingDenominator ∧
                  readout.filling =
                      1 / (readout.fillingDenominator : ℚ) ∧
                    readout.normalizedQuasiholeStateSelected = true ∧
                      readout.adiabaticTransportEstablished = true ∧
                        readout.geometricPhaseSeparatedFromDynamicalPhase =
                            true ∧
                          readout.densitySplitsIntoUniformAndLocalizedParts =
                              true ∧
                            readout.loopLargeComparedWithMagneticLength =
                                true ∧
                              readout.quasiholesWellSeparated = true ∧
                                readout.asymptoticScreeningCorrection = 0 ∧
                                  readout.quasiholeCharge =
                                      readout.filling *
                                        readout.electronChargeMagnitude ∧
                                    readout.quasiparticleCharge =
                                        -(readout.filling *
                                          readout.electronChargeMagnitude) ∧
                                      readout.backgroundLoopPhaseInPiUnits =
                                          -(2 * readout.filling *
                                            readout.loopFluxInFluxQuanta) ∧
                                        readout.secondHoleOutsidePhaseInPiUnits =
                                            readout.backgroundLoopPhaseInPiUnits ∧
                                          readout.outsideHoleLeavesBackgroundPhaseUnchanged =
                                              true ∧
                                            readout.insideHoleChangesEnclosedElectronNumber =
                                                true ∧
                                              readout.secondHoleInsidePhaseInPiUnits =
                                                  readout.secondHoleOutsidePhaseInPiUnits +
                                                    2 * readout.filling ∧
                                                readout.statisticalEncirclingPhaseInPiUnits =
                                                    readout.secondHoleInsidePhaseInPiUnits -
                                                      readout.secondHoleOutsidePhaseInPiUnits ∧
                                                  readout.exchangePhaseInPiUnits =
                                                      readout.filling ∧
                                                    readout.quasiholeCarriesPhysicalAttachedFlux =
                                                      false

def PhysicalArovasFractionalHallExchangeAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalArovasHallQuasiholeAt readout ∧
    readout.application = .arovasFractionalHallQuasihole ∧
      1 < readout.fillingDenominator ∧
        readout.fractionalStatisticsClassified = true ∧
          readout.integerHallFermionicReference = false

def PhysicalArovasIntegerHallExchangeAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalArovasHallQuasiholeAt readout ∧
    readout.application = .arovasIntegerHallFermionicReference ∧
      readout.filling = 1 ∧
        readout.exchangePhaseInPiUnits = 1 ∧
          readout.fractionalStatisticsClassified = false ∧
            readout.integerHallFermionicReference = true

def PhysicalArovasStatisticalPotentialAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalArovasHallQuasiholeAt readout ∧
    readout.application = .arovasStatisticalVectorPotential ∧
      readout.statisticalVectorPotentialIntroduced = true ∧
        readout.statisticalVectorPotentialHasIndependentDynamics = false ∧
          readout.conventionalStatisticsWithPotentialEquivalent = true ∧
            readout.hbarValue ≠ 0 ∧
              readout.speedOfLightValue ≠ 0 ∧
                readout.quasiholeCharge /
                    (readout.hbarValue * readout.speedOfLightValue) *
                      readout.statisticalCirculationInPiUnits =
                        readout.statisticalEncirclingPhaseInPiUnits ∧
                  readout.probeSquaredSeparation =
                      readout.probeDisplacementX ^ 2 +
                        readout.probeDisplacementY ^ 2 ∧
                    readout.probeSquaredSeparation ≠ 0 ∧
                      readout.statisticalPotentialX =
                          -(readout.fluxQuantumInPiUnits *
                              readout.probeDisplacementY /
                                (2 * readout.probeSquaredSeparation)) ∧
                        readout.statisticalPotentialY =
                            readout.fluxQuantumInPiUnits *
                              readout.probeDisplacementX /
                                (2 * readout.probeSquaredSeparation) ∧
                          readout.bosonicStatisticalFluxInPiUnits =
                              readout.fluxQuantumInPiUnits ∧
                            readout.fermionicStatisticalFluxInPiUnits =
                                readout.fluxQuantumInPiUnits *
                                  (1 - 1 / readout.filling)

def PhysicalArovasPhysicalFluxResponseAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalArovasHallQuasiholeAt readout ∧
    readout.application = .arovasPhysicalFluxResponse ∧
      readout.physicalFluxTubeSelected = true ∧
        readout.physicalFluxInFluxQuanta ≠ 0 ∧
          readout.accumulatedPhysicalFluxCharge =
              readout.filling * readout.electronChargeMagnitude *
                readout.physicalFluxInFluxQuanta ∧
            readout.physicalFluxRatioRequiredToBeInteger = false ∧
              readout.physicalFluxRatioRequiredToBeRational = false

def PhysicalArovasThirdQuasiholePathDependenceAt
    (readout : PhysicalPlanarExchangeReadout) : Prop :=
  PhysicalArovasHallQuasiholeAt readout ∧
    readout.application = .arovasThreeQuasiholePathDependence ∧
      readout.thirdQuasiholeNearby = true ∧
        readout.exchangePhaseDependsOnPathWithThirdQuasihole = true ∧
          readout.pairPermutationClassificationSufficient = false ∧
            readout.quasiholeWavefunctionExactForPhysicalHamiltonian = false ∧
              readout.arbitraryManyBodyCorrectionsProvenHarmless = false

def physicalPlanarExchangeInterpretationPossibility :
    PossibilityStatusContext
      PhysicalPlanarExchangeInterpretiveClaim
      PhysicalPlanarExchangeSource where
  consideredPossibleAt := fun _ _ => True

def physicalPlanarExchangeInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalPlanarExchangeInterpretiveClaim
      PhysicalPlanarExchangeSource where
  establishedAt := fun claim _ =>
    claim = .selectedPlanarFractionalExchangeIsEstablished

def physicalPlanarExchangeMissingPlanarControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    pairRestrictedToPlane := false }

def physicalPlanarExchangeMissingIdenticalPairControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    identicalExcitationCount := 1 }

def physicalPlanarExchangeWrongWindingCompositionControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    fullWindingPhaseInPiUnits := 2 }

def physicalWilczekExteriorFieldClaimedNonzeroControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    exteriorMagneticFieldVanishes := false }

def physicalWilczekSingularGaugeClaimedSingleValuedControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    singularGaugeTransformationMultivalued := false }

def physicalWilczekChargeFluxCompositeErasedControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    chargeFluxCompositeSelected := false }

def physicalWilczekWrongAnomalousAngularMomentumControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    anomalousAngularMomentum := 1 / 2 }

def physicalWilczekRelativeAngularMomentumShiftErasedControl :=
  { physicalWilczek1982BosonicCompositeReadout with
    relativeAngularMomentum := 0 }

def physicalWilczekFermionicExchangeSignErasedControl :=
  { physicalWilczek1982FermionicCompositeReadout with
    underlyingExchangePiShift := 0 }

def physicalWilczekFermionicSpinShiftErasedControl :=
  { physicalWilczek1982FermionicCompositeReadout with
    compositeSpin := 1 / 4 }

def physicalWilczekNaiveIndependentHarmonicSpectrumControl :=
  { physicalWilczek1982HarmonicWellReadout with
    twoAnyonLowestEnergy := 2 }

def physicalWilczekManyAnyonSolutionClaimedControl :=
  { physicalWilczek1982ManyAnyonReadout with
    completeManyAnyonSolutionEstablished := true }

def physicalWilczekUniversalCoverErasedControl :=
  { physicalWilczek1982ManyAnyonReadout with
    universalCoverRequiredForManyAnyons := false }

def physicalArovasNormalizedQuasiholeErasedControl :=
  { physicalArovas1984FractionalHallReadout with
    normalizedQuasiholeStateSelected := false }

def physicalArovasDensityScreeningErasedControl :=
  { physicalArovas1984FractionalHallReadout with
    asymptoticScreeningCorrection := 1 / 9 }

def physicalArovasQuasiholeChargeClaimedIntegralControl :=
  { physicalArovas1984FractionalHallReadout with
    quasiholeCharge := 1 }

def physicalArovasQuasiparticleWrongChargeSignControl :=
  { physicalArovas1984FractionalHallReadout with
    quasiparticleCharge := 1 / 3 }

def physicalArovasOutsideHoleClaimedInsideControl :=
  { physicalArovas1984FractionalHallReadout with
    secondHoleOutsidePhaseInPiUnits := -(10 / 3) }

def physicalArovasBackgroundClaimedMutualStatisticsControl :=
  { physicalArovas1984FractionalHallReadout with
    statisticalEncirclingPhaseInPiUnits := -4 }

def physicalArovasExchangeClaimedFullWindingControl :=
  { physicalArovas1984FractionalHallReadout with
    exchangePhaseInPiUnits := 2 / 3 }

def physicalArovasIntegerHallClaimedFractionalControl :=
  { physicalArovas1984IntegerHallReadout with
    fractionalStatisticsClassified := true }

def physicalArovasPhysicalAttachedFluxRequiredControl :=
  { physicalArovas1984FractionalHallReadout with
    quasiholeCarriesPhysicalAttachedFlux := true }

def physicalArovasStatisticalGaugeDynamicsClaimedControl :=
  { physicalArovas1984StatisticalPotentialReadout with
    statisticalVectorPotentialHasIndependentDynamics := true }

def physicalArovasFermionicStatisticalFluxUnchangedControl :=
  { physicalArovas1984StatisticalPotentialReadout with
    fermionicStatisticalFluxInPiUnits := 2 }

def physicalArovasStatisticalPotentialClaimedRadialControl :=
  { physicalArovas1984StatisticalPotentialReadout with
    statisticalPotentialX := 3 / 25 }

def physicalArovasPhysicalFluxRequiredIntegralControl :=
  { physicalArovas1984PhysicalFluxReadout with
    physicalFluxRatioRequiredToBeInteger := true }

def physicalArovasWrongPhysicalFluxChargeControl :=
  { physicalArovas1984PhysicalFluxReadout with
    accumulatedPhysicalFluxCharge := 1 / 3 }

def physicalArovasThirdQuasiholePathIndependenceControl :=
  { physicalArovas1984ThirdQuasiholeReadout with
    exchangePhaseDependsOnPathWithThirdQuasihole := false }

def physicalArovasPairPermutationClaimedSufficientControl :=
  { physicalArovas1984ThirdQuasiholeReadout with
    pairPermutationClassificationSufficient := true }

def physicalArovasVariationalStateClaimedExactControl :=
  { physicalArovas1984ThirdQuasiholeReadout with
    quasiholeWavefunctionExactForPhysicalHamiltonian := true }

def physicalArovasArbitraryCorrectionsClaimedProvedControl :=
  { physicalArovas1984ThirdQuasiholeReadout with
    arbitraryManyBodyCorrectionsProvenHarmless := true }

theorem physical_wilczek_bosonic_charge_flux_exchange_is_nonvacuous :
    PhysicalWilczekBosonicCompositeAt
      physicalWilczek1982BosonicCompositeReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals norm_num [physicalWilczek1982BosonicCompositeReadout]

theorem physical_wilczek_fermionic_charge_flux_exchange_is_nonvacuous :
    PhysicalWilczekFermionicCompositeAt
      physicalWilczek1982FermionicCompositeReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalWilczek1982FermionicCompositeReadout,
      physicalWilczek1982BosonicCompositeReadout]

theorem physical_wilczek_separated_harmonic_well_is_nonvacuous :
    PhysicalWilczekSeparatedHarmonicWellAt
      physicalWilczek1982HarmonicWellReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalWilczek1982HarmonicWellReadout,
      physicalWilczek1982BosonicCompositeReadout]

theorem physical_wilczek_unresolved_many_anyon_scope_is_nonvacuous :
    PhysicalWilczekUnresolvedManyAnyonScopeAt
      physicalWilczek1982ManyAnyonReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalWilczek1982ManyAnyonReadout,
      physicalWilczek1982BosonicCompositeReadout]

theorem physical_arovas_fractional_hall_exchange_is_nonvacuous :
    PhysicalArovasFractionalHallExchangeAt
      physicalArovas1984FractionalHallReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals norm_num [physicalArovas1984FractionalHallReadout]

theorem physical_arovas_integer_hall_exchange_is_nonvacuous :
    PhysicalArovasIntegerHallExchangeAt
      physicalArovas1984IntegerHallReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalArovas1984IntegerHallReadout,
      physicalArovas1984FractionalHallReadout]

theorem physical_arovas_statistical_vector_potential_is_nonvacuous :
    PhysicalArovasStatisticalPotentialAt
      physicalArovas1984StatisticalPotentialReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalArovas1984StatisticalPotentialReadout,
      physicalArovas1984FractionalHallReadout]

theorem physical_arovas_nonintegral_physical_flux_response_is_nonvacuous :
    PhysicalArovasPhysicalFluxResponseAt
      physicalArovas1984PhysicalFluxReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalArovas1984PhysicalFluxReadout,
      physicalArovas1984FractionalHallReadout]

theorem physical_arovas_three_quasihole_path_dependence_is_nonvacuous :
    PhysicalArovasThirdQuasiholePathDependenceAt
      physicalArovas1984ThirdQuasiholeReadout := by
  refine ⟨⟨⟨completed_exchange_statistics_exhibits_nonvacuous_planar_exchange_statistics,
    ?_⟩, ?_⟩, ?_⟩
  all_goals
    norm_num [physicalArovas1984ThirdQuasiholeReadout,
      physicalArovas1984FractionalHallReadout]

theorem wilczek_singular_gauge_retains_zero_exterior_field_and_multivalued_boundary :
    PhysicalWilczekBosonicCompositeAt
        physicalWilczek1982BosonicCompositeReadout ∧
      physicalWilczek1982BosonicCompositeReadout.exteriorMagneticFieldVanishes =
          true ∧
        physicalWilczek1982BosonicCompositeReadout.singularGaugeTransformationMultivalued =
            true ∧
          ¬PhysicalWilczekSingularGaugeCompositeAt
              physicalWilczekExteriorFieldClaimedNonzeroControl ∧
            ¬PhysicalWilczekSingularGaugeCompositeAt
                physicalWilczekSingularGaugeClaimedSingleValuedControl ∧
              ¬PhysicalWilczekSingularGaugeCompositeAt
                  physicalWilczekChargeFluxCompositeErasedControl := by
  refine ⟨physical_wilczek_bosonic_charge_flux_exchange_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalWilczekSingularGaugeCompositeAt,
      PhysicalPlanarExchangeRouteAt,
      physicalWilczekExteriorFieldClaimedNonzeroControl,
      physicalWilczekSingularGaugeClaimedSingleValuedControl,
      physicalWilczekChargeFluxCompositeErasedControl,
      physicalWilczek1982BosonicCompositeReadout]

theorem wilczek_charge_flux_fraction_shifts_one_and_two_particle_angular_momentum :
    PhysicalWilczekBosonicCompositeAt
        physicalWilczek1982BosonicCompositeReadout ∧
      physicalWilczek1982BosonicCompositeReadout.anomalousAngularMomentum =
          1 / 4 ∧
        physicalWilczek1982BosonicCompositeReadout.oneAnyonAngularMomentum =
            5 / 4 ∧
          physicalWilczek1982BosonicCompositeReadout.relativeAngularMomentum =
              1 / 2 ∧
            ¬PhysicalWilczekSingularGaugeCompositeAt
                physicalWilczekWrongAnomalousAngularMomentumControl ∧
              ¬PhysicalWilczekSingularGaugeCompositeAt
                  physicalWilczekRelativeAngularMomentumShiftErasedControl := by
  refine ⟨physical_wilczek_bosonic_charge_flux_exchange_is_nonvacuous,
    by norm_num [physicalWilczek1982BosonicCompositeReadout],
    by norm_num [physicalWilczek1982BosonicCompositeReadout],
    by norm_num [physicalWilczek1982BosonicCompositeReadout],
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalWilczekSingularGaugeCompositeAt,
      PhysicalPlanarExchangeRouteAt,
      physicalWilczekWrongAnomalousAngularMomentumControl,
      physicalWilczekRelativeAngularMomentumShiftErasedControl,
      physicalWilczek1982BosonicCompositeReadout]

theorem wilczek_underlying_fermion_adds_a_distinct_exchange_sign_and_spin :
    PhysicalWilczekBosonicCompositeAt
        physicalWilczek1982BosonicCompositeReadout ∧
      PhysicalWilczekFermionicCompositeAt
          physicalWilczek1982FermionicCompositeReadout ∧
        physicalWilczek1982BosonicCompositeReadout.exchangePhaseInPiUnits =
            1 / 2 ∧
          physicalWilczek1982FermionicCompositeReadout.exchangePhaseInPiUnits =
              3 / 2 ∧
            physicalWilczek1982FermionicCompositeReadout.compositeSpin =
                3 / 4 ∧
              ¬PhysicalWilczekFermionicCompositeAt
                  physicalWilczekFermionicExchangeSignErasedControl ∧
                ¬PhysicalWilczekSingularGaugeCompositeAt
                    physicalWilczekFermionicSpinShiftErasedControl := by
  refine ⟨physical_wilczek_bosonic_charge_flux_exchange_is_nonvacuous,
    physical_wilczek_fermionic_charge_flux_exchange_is_nonvacuous,
    by norm_num [physicalWilczek1982BosonicCompositeReadout],
    by norm_num [physicalWilczek1982FermionicCompositeReadout],
    by norm_num [physicalWilczek1982FermionicCompositeReadout],
    ?_, ?_⟩
  all_goals
    norm_num [PhysicalWilczekFermionicCompositeAt,
      PhysicalWilczekSingularGaugeCompositeAt,
      PhysicalPlanarExchangeRouteAt,
      physicalWilczekFermionicExchangeSignErasedControl,
      physicalWilczekFermionicSpinShiftErasedControl,
      physicalWilczek1982FermionicCompositeReadout,
      physicalWilczek1982BosonicCompositeReadout]

theorem wilczek_two_anyon_harmonic_spectrum_is_not_an_independent_particle_sum :
    PhysicalWilczekSeparatedHarmonicWellAt
        physicalWilczek1982HarmonicWellReadout ∧
      physicalWilczek1982HarmonicWellReadout.relativeLowerGroundEnergy =
          3 / 2 ∧
        physicalWilczek1982HarmonicWellReadout.relativeUpperGroundEnergy =
            5 / 2 ∧
          physicalWilczek1982HarmonicWellReadout.twoAnyonLowestEnergy =
              5 / 2 ∧
            physicalWilczek1982HarmonicWellReadout.independentOneAnyonPairEnergy =
                2 ∧
              ¬PhysicalWilczekSeparatedHarmonicWellAt
                  physicalWilczekNaiveIndependentHarmonicSpectrumControl := by
  refine ⟨physical_wilczek_separated_harmonic_well_is_nonvacuous,
    by norm_num [physicalWilczek1982HarmonicWellReadout,
      physicalWilczek1982BosonicCompositeReadout],
    by norm_num [physicalWilczek1982HarmonicWellReadout,
      physicalWilczek1982BosonicCompositeReadout],
    by norm_num [physicalWilczek1982HarmonicWellReadout,
      physicalWilczek1982BosonicCompositeReadout],
    by norm_num [physicalWilczek1982HarmonicWellReadout,
      physicalWilczek1982BosonicCompositeReadout],
    ?_⟩
  norm_num [PhysicalWilczekSeparatedHarmonicWellAt,
    PhysicalWilczekSingularGaugeCompositeAt,
    PhysicalPlanarExchangeRouteAt,
    physicalWilczekNaiveIndependentHarmonicSpectrumControl,
    physicalWilczek1982HarmonicWellReadout,
    physicalWilczek1982BosonicCompositeReadout]

theorem wilczek_universal_cover_does_not_solve_many_anyon_statistical_mechanics :
    PhysicalWilczekUnresolvedManyAnyonScopeAt
        physicalWilczek1982ManyAnyonReadout ∧
      physicalWilczek1982ManyAnyonReadout.universalCoverRequiredForManyAnyons =
          true ∧
        physicalWilczek1982ManyAnyonReadout.completeManyAnyonSolutionEstablished =
            false ∧
          physicalWilczek1982ManyAnyonReadout.manyAnyonStatisticalMechanicsRemainsOpen =
              true ∧
            ¬PhysicalWilczekUnresolvedManyAnyonScopeAt
                physicalWilczekManyAnyonSolutionClaimedControl ∧
              ¬PhysicalWilczekUnresolvedManyAnyonScopeAt
                  physicalWilczekUniversalCoverErasedControl := by
  refine ⟨physical_wilczek_unresolved_many_anyon_scope_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalWilczekUnresolvedManyAnyonScopeAt,
      PhysicalWilczekSingularGaugeCompositeAt,
      PhysicalPlanarExchangeRouteAt,
      physicalWilczekManyAnyonSolutionClaimedControl,
      physicalWilczekUniversalCoverErasedControl,
      physicalWilczek1982ManyAnyonReadout,
      physicalWilczek1982BosonicCompositeReadout]

theorem arovas_screened_adiabatic_density_distinguishes_opposite_fractional_charges :
    PhysicalArovasFractionalHallExchangeAt
        physicalArovas1984FractionalHallReadout ∧
      physicalArovas1984FractionalHallReadout.filling = 1 / 3 ∧
        physicalArovas1984FractionalHallReadout.quasiholeCharge = 1 / 3 ∧
          physicalArovas1984FractionalHallReadout.quasiparticleCharge =
              -(1 / 3) ∧
            physicalArovas1984FractionalHallReadout.finiteLoopScreeningCorrection =
                1 / 9 ∧
              physicalArovas1984FractionalHallReadout.asymptoticScreeningCorrection =
                  0 ∧
                ¬PhysicalArovasHallQuasiholeAt
                    physicalArovasNormalizedQuasiholeErasedControl ∧
                  ¬PhysicalArovasHallQuasiholeAt
                      physicalArovasDensityScreeningErasedControl ∧
                    ¬PhysicalArovasHallQuasiholeAt
                        physicalArovasQuasiholeChargeClaimedIntegralControl ∧
                      ¬PhysicalArovasHallQuasiholeAt
                          physicalArovasQuasiparticleWrongChargeSignControl := by
  refine ⟨physical_arovas_fractional_hall_exchange_is_nonvacuous,
    by norm_num [physicalArovas1984FractionalHallReadout],
    by norm_num [physicalArovas1984FractionalHallReadout],
    by norm_num [physicalArovas1984FractionalHallReadout],
    by norm_num [physicalArovas1984FractionalHallReadout],
    rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalArovasHallQuasiholeAt, PhysicalPlanarExchangeRouteAt,
      physicalArovasNormalizedQuasiholeErasedControl,
      physicalArovasDensityScreeningErasedControl,
      physicalArovasQuasiholeChargeClaimedIntegralControl,
      physicalArovasQuasiparticleWrongChargeSignControl,
      physicalArovas1984FractionalHallReadout]

theorem arovas_inside_outside_comparison_separates_background_and_mutual_statistics :
    PhysicalArovasFractionalHallExchangeAt
        physicalArovas1984FractionalHallReadout ∧
      physicalArovas1984FractionalHallReadout.backgroundLoopPhaseInPiUnits =
          -4 ∧
        physicalArovas1984FractionalHallReadout.secondHoleOutsidePhaseInPiUnits =
            -4 ∧
          physicalArovas1984FractionalHallReadout.secondHoleInsidePhaseInPiUnits =
              -(10 / 3) ∧
            physicalArovas1984FractionalHallReadout.statisticalEncirclingPhaseInPiUnits =
                2 / 3 ∧
              physicalArovas1984FractionalHallReadout.exchangePhaseInPiUnits =
                  1 / 3 ∧
                ¬PhysicalArovasHallQuasiholeAt
                    physicalArovasOutsideHoleClaimedInsideControl ∧
                  ¬PhysicalArovasHallQuasiholeAt
                      physicalArovasBackgroundClaimedMutualStatisticsControl ∧
                    ¬PhysicalArovasHallQuasiholeAt
                        physicalArovasExchangeClaimedFullWindingControl := by
  refine ⟨physical_arovas_fractional_hall_exchange_is_nonvacuous,
    rfl, rfl,
    by norm_num [physicalArovas1984FractionalHallReadout],
    by norm_num [physicalArovas1984FractionalHallReadout],
    by norm_num [physicalArovas1984FractionalHallReadout],
    ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalArovasHallQuasiholeAt, PhysicalPlanarExchangeRouteAt,
      physicalArovasOutsideHoleClaimedInsideControl,
      physicalArovasBackgroundClaimedMutualStatisticsControl,
      physicalArovasExchangeClaimedFullWindingControl,
      physicalArovas1984FractionalHallReadout]

theorem arovas_integer_filling_recovers_fermionic_not_fractional_exchange :
    PhysicalArovasFractionalHallExchangeAt
        physicalArovas1984FractionalHallReadout ∧
      PhysicalArovasIntegerHallExchangeAt
          physicalArovas1984IntegerHallReadout ∧
        physicalArovas1984FractionalHallReadout.exchangePhaseInPiUnits =
            1 / 3 ∧
          physicalArovas1984IntegerHallReadout.exchangePhaseInPiUnits =
              1 ∧
            physicalArovas1984IntegerHallReadout.fractionalStatisticsClassified =
                false ∧
              ¬PhysicalArovasIntegerHallExchangeAt
                  physicalArovasIntegerHallClaimedFractionalControl := by
  refine ⟨physical_arovas_fractional_hall_exchange_is_nonvacuous,
    physical_arovas_integer_hall_exchange_is_nonvacuous,
    by norm_num [physicalArovas1984FractionalHallReadout],
    rfl, rfl, ?_⟩
  norm_num [PhysicalArovasIntegerHallExchangeAt,
    PhysicalArovasHallQuasiholeAt, PhysicalPlanarExchangeRouteAt,
    physicalArovasIntegerHallClaimedFractionalControl,
    physicalArovas1984IntegerHallReadout,
    physicalArovas1984FractionalHallReadout]

theorem arovas_statistical_vector_potential_is_transverse_fictitious_and_convention_dependent :
    PhysicalArovasStatisticalPotentialAt
        physicalArovas1984StatisticalPotentialReadout ∧
      physicalArovas1984StatisticalPotentialReadout.statisticalPotentialX =
          -(4 / 25) ∧
        physicalArovas1984StatisticalPotentialReadout.statisticalPotentialY =
            3 / 25 ∧
          physicalArovas1984StatisticalPotentialReadout.bosonicStatisticalFluxInPiUnits =
              2 ∧
            physicalArovas1984StatisticalPotentialReadout.fermionicStatisticalFluxInPiUnits =
                -4 ∧
              physicalArovas1984StatisticalPotentialReadout.statisticalVectorPotentialHasIndependentDynamics =
                  false ∧
                ¬PhysicalArovasStatisticalPotentialAt
                    physicalArovasStatisticalGaugeDynamicsClaimedControl ∧
                  ¬PhysicalArovasStatisticalPotentialAt
                      physicalArovasFermionicStatisticalFluxUnchangedControl ∧
                    ¬PhysicalArovasStatisticalPotentialAt
                        physicalArovasStatisticalPotentialClaimedRadialControl := by
  refine ⟨physical_arovas_statistical_vector_potential_is_nonvacuous,
    by norm_num [physicalArovas1984StatisticalPotentialReadout,
      physicalArovas1984FractionalHallReadout],
    by norm_num [physicalArovas1984StatisticalPotentialReadout,
      physicalArovas1984FractionalHallReadout],
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalArovasStatisticalPotentialAt,
      PhysicalArovasHallQuasiholeAt, PhysicalPlanarExchangeRouteAt,
      physicalArovasStatisticalGaugeDynamicsClaimedControl,
      physicalArovasFermionicStatisticalFluxUnchangedControl,
      physicalArovasStatisticalPotentialClaimedRadialControl,
      physicalArovas1984StatisticalPotentialReadout,
      physicalArovas1984FractionalHallReadout]

theorem arovas_physical_flux_response_is_separate_and_not_integrally_quantized :
    PhysicalArovasPhysicalFluxResponseAt
        physicalArovas1984PhysicalFluxReadout ∧
      physicalArovas1984PhysicalFluxReadout.physicalFluxInFluxQuanta =
          3 / 2 ∧
        physicalArovas1984PhysicalFluxReadout.accumulatedPhysicalFluxCharge =
            1 / 2 ∧
          physicalArovas1984PhysicalFluxReadout.physicalFluxRatioRequiredToBeInteger =
              false ∧
            physicalArovas1984PhysicalFluxReadout.physicalFluxRatioRequiredToBeRational =
                false ∧
              ¬PhysicalArovasPhysicalFluxResponseAt
                  physicalArovasPhysicalFluxRequiredIntegralControl ∧
                ¬PhysicalArovasPhysicalFluxResponseAt
                    physicalArovasWrongPhysicalFluxChargeControl := by
  refine ⟨physical_arovas_nonintegral_physical_flux_response_is_nonvacuous,
    by norm_num [physicalArovas1984PhysicalFluxReadout],
    by norm_num [physicalArovas1984PhysicalFluxReadout],
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalArovasPhysicalFluxResponseAt,
      PhysicalArovasHallQuasiholeAt, PhysicalPlanarExchangeRouteAt,
      physicalArovasPhysicalFluxRequiredIntegralControl,
      physicalArovasWrongPhysicalFluxChargeControl,
      physicalArovas1984PhysicalFluxReadout,
      physicalArovas1984FractionalHallReadout]

theorem arovas_third_quasihole_invalidates_pair_permutation_only_classification :
    PhysicalArovasThirdQuasiholePathDependenceAt
        physicalArovas1984ThirdQuasiholeReadout ∧
      physicalArovas1984ThirdQuasiholeReadout.exchangePhaseDependsOnPathWithThirdQuasihole =
          true ∧
        physicalArovas1984ThirdQuasiholeReadout.pairPermutationClassificationSufficient =
            false ∧
          physicalArovas1984ThirdQuasiholeReadout.quasiholeWavefunctionExactForPhysicalHamiltonian =
              false ∧
            physicalArovas1984ThirdQuasiholeReadout.arbitraryManyBodyCorrectionsProvenHarmless =
                false ∧
              ¬PhysicalArovasThirdQuasiholePathDependenceAt
                  physicalArovasThirdQuasiholePathIndependenceControl ∧
                ¬PhysicalArovasThirdQuasiholePathDependenceAt
                    physicalArovasPairPermutationClaimedSufficientControl ∧
                  ¬PhysicalArovasThirdQuasiholePathDependenceAt
                      physicalArovasVariationalStateClaimedExactControl ∧
                    ¬PhysicalArovasThirdQuasiholePathDependenceAt
                        physicalArovasArbitraryCorrectionsClaimedProvedControl := by
  refine ⟨physical_arovas_three_quasihole_path_dependence_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalArovasThirdQuasiholePathDependenceAt,
      PhysicalArovasHallQuasiholeAt, PhysicalPlanarExchangeRouteAt,
      physicalArovasThirdQuasiholePathIndependenceControl,
      physicalArovasPairPermutationClaimedSufficientControl,
      physicalArovasVariationalStateClaimedExactControl,
      physicalArovasArbitraryCorrectionsClaimedProvedControl,
      physicalArovas1984ThirdQuasiholeReadout,
      physicalArovas1984FractionalHallReadout]

theorem charge_flux_and_hall_berry_exchange_are_distinct_source_mechanisms :
    PhysicalWilczekBosonicCompositeAt
        physicalWilczek1982BosonicCompositeReadout ∧
      PhysicalArovasFractionalHallExchangeAt
          physicalArovas1984FractionalHallReadout ∧
        physicalWilczek1982BosonicCompositeReadout.mechanism ≠
            physicalArovas1984FractionalHallReadout.mechanism ∧
          physicalWilczek1982BosonicCompositeReadout.chargeFluxCompositeSelected =
              true ∧
            physicalArovas1984FractionalHallReadout.chargeFluxCompositeSelected =
                false ∧
              physicalArovas1984FractionalHallReadout.quasiholeCarriesPhysicalAttachedFlux =
                  false ∧
                ¬PhysicalArovasHallQuasiholeAt
                    physicalArovasPhysicalAttachedFluxRequiredControl ∧
                  ¬PhysicalPlanarExchangeRouteAt
                      physicalPlanarExchangeMissingPlanarControl ∧
                    ¬PhysicalPlanarExchangeRouteAt
                        physicalPlanarExchangeMissingIdenticalPairControl ∧
                      ¬PhysicalPlanarExchangeRouteAt
                          physicalPlanarExchangeWrongWindingCompositionControl := by
  refine ⟨physical_wilczek_bosonic_charge_flux_exchange_is_nonvacuous,
    physical_arovas_fractional_hall_exchange_is_nonvacuous,
    by decide, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalArovasHallQuasiholeAt, PhysicalPlanarExchangeRouteAt,
      physicalArovasPhysicalAttachedFluxRequiredControl,
      physicalPlanarExchangeMissingPlanarControl,
      physicalPlanarExchangeMissingIdenticalPairControl,
      physicalPlanarExchangeWrongWindingCompositionControl,
      physicalArovas1984FractionalHallReadout,
      physicalWilczek1982BosonicCompositeReadout]

theorem planar_exchange_source_overclaims_remain_epistemically_open :
    physicalPlanarExchangeInterpretationPossibility.TentativeAt
        physicalPlanarExchangeInterpretationEstablishment
          .singularGaugeMayRemainSingleValued
            .wilczek1982FractionalSpinParticles ∧
      physicalPlanarExchangeInterpretationPossibility.TentativeAt
          physicalPlanarExchangeInterpretationEstablishment
            .underlyingFermionStatisticsAddsNoExchangeSign
              .wilczek1982FractionalSpinParticles ∧
        physicalPlanarExchangeInterpretationPossibility.TentativeAt
            physicalPlanarExchangeInterpretationEstablishment
              .twoAnyonSpectrumIsTheIndependentOneAnyonSum
                .wilczek1982FractionalSpinParticles ∧
          physicalPlanarExchangeInterpretationPossibility.TentativeAt
              physicalPlanarExchangeInterpretationEstablishment
                .theOriginalPaperSolvesManyAnyonStatisticalMechanics
                  .wilczek1982FractionalSpinParticles ∧
            physicalPlanarExchangeInterpretationPossibility.TentativeAt
                physicalPlanarExchangeInterpretationEstablishment
                  .oneQuasiholeBackgroundPhaseIsAlreadyMutualStatistics
                    .arovasSchriefferWilczek1984HallQuasiholes ∧
              physicalPlanarExchangeInterpretationPossibility.TentativeAt
                  physicalPlanarExchangeInterpretationEstablishment
                    .quasiholesAndQuasiparticlesHaveTheSameChargeSign
                      .arovasSchriefferWilczek1984HallQuasiholes ∧
                physicalPlanarExchangeInterpretationPossibility.TentativeAt
                    physicalPlanarExchangeInterpretationEstablishment
                      .statisticalVectorPotentialIsAnIndependentPhysicalGaugeField
                        .arovasSchriefferWilczek1984HallQuasiholes ∧
                  physicalPlanarExchangeInterpretationPossibility.TentativeAt
                      physicalPlanarExchangeInterpretationEstablishment
                        .integerHallQuasiholesRemainFractional
                          .arovasSchriefferWilczek1984HallQuasiholes ∧
                    physicalPlanarExchangeInterpretationPossibility.TentativeAt
                        physicalPlanarExchangeInterpretationEstablishment
                          .pairPermutationDataSufficeWithAThirdQuasihole
                            .arovasSchriefferWilczek1984HallQuasiholes ∧
                      physicalPlanarExchangeInterpretationPossibility.TentativeAt
                          physicalPlanarExchangeInterpretationEstablishment
                            .arbitraryVariationalCorrectionsWereProvedHarmless
                              .arovasSchriefferWilczek1984HallQuasiholes ∧
                        physicalPlanarExchangeInterpretationPossibility.TentativeAt
                            physicalPlanarExchangeInterpretationEstablishment
                              .fractionalExchangeWasExperimentallyMeasuredInEitherPaper
                                .arovasSchriefferWilczek1984HallQuasiholes := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalPlanarExchangeInterpretationPossibility,
    physicalPlanarExchangeInterpretationEstablishment]

theorem
    planar_exchange_distinguishes_charge_flux_singular_gauges_hall_berry_quasiholes_and_source_scope :
    PhysicalWilczekBosonicCompositeAt
        physicalWilczek1982BosonicCompositeReadout ∧
      PhysicalWilczekFermionicCompositeAt
          physicalWilczek1982FermionicCompositeReadout ∧
        PhysicalWilczekSeparatedHarmonicWellAt
            physicalWilczek1982HarmonicWellReadout ∧
          PhysicalWilczekUnresolvedManyAnyonScopeAt
              physicalWilczek1982ManyAnyonReadout ∧
            PhysicalArovasFractionalHallExchangeAt
                physicalArovas1984FractionalHallReadout ∧
              PhysicalArovasIntegerHallExchangeAt
                  physicalArovas1984IntegerHallReadout ∧
                PhysicalArovasStatisticalPotentialAt
                    physicalArovas1984StatisticalPotentialReadout ∧
                  PhysicalArovasPhysicalFluxResponseAt
                      physicalArovas1984PhysicalFluxReadout ∧
                    PhysicalArovasThirdQuasiholePathDependenceAt
                        physicalArovas1984ThirdQuasiholeReadout ∧
                      physicalWilczek1982BosonicCompositeReadout.exchangePhaseInPiUnits =
                          1 / 2 ∧
                        physicalArovas1984FractionalHallReadout.exchangePhaseInPiUnits =
                          1 / 3 := by
  exact
    ⟨physical_wilczek_bosonic_charge_flux_exchange_is_nonvacuous,
      physical_wilczek_fermionic_charge_flux_exchange_is_nonvacuous,
      physical_wilczek_separated_harmonic_well_is_nonvacuous,
      physical_wilczek_unresolved_many_anyon_scope_is_nonvacuous,
      physical_arovas_fractional_hall_exchange_is_nonvacuous,
      physical_arovas_integer_hall_exchange_is_nonvacuous,
      physical_arovas_statistical_vector_potential_is_nonvacuous,
      physical_arovas_nonintegral_physical_flux_response_is_nonvacuous,
      physical_arovas_three_quasihole_path_dependence_is_nonvacuous,
      by norm_num [physicalWilczek1982BosonicCompositeReadout],
      by norm_num [physicalArovas1984FractionalHallReadout]⟩

end Countermodels

namespace ModelSensitivity

def retainedContext :
    PlanarExchangeStatisticsContext Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedPair := false
  selectedFullWindingPath := false
  selectedExchangePath := false
  selectedFullWindingPhase := false
  selectedExchangePhase := false
  selectedRegime := false
  pairConsistsOfIdenticalExcitations :=
    fun system pair regime =>
      system = false ∧ pair = false ∧ regime = false
  pairRestrictedToPlanarConfiguration :=
    fun system pair regime =>
      system = false ∧ pair = false ∧ regime = false
  fullWindingPathForPair :=
    fun pair path => pair = false ∧ path = false
  exchangePathForPair :=
    fun pair path => pair = false ∧ path = false
  twoExchangesTraceFullWinding :=
    fun exchangePath fullWindingPath =>
      exchangePath = false ∧ fullWindingPath = false
  fullWindingPhaseObtained :=
    fun system pair path phase regime =>
      system = false ∧ pair = false ∧ path = false ∧ phase = false ∧
        regime = false
  exchangePhaseObtained :=
    fun system pair path phase regime =>
      system = false ∧ pair = false ∧ path = false ∧ phase = false ∧
        regime = false
  fullWindingPhaseComposedOfTwoExchangePhases :=
    fun fullWindingPhase exchangePhase =>
      fullWindingPhase = false ∧ exchangePhase = false
  exchangePhaseClassifiedAsFractional :=
    fun pair phase regime =>
      pair = false ∧ phase = false ∧ regime = false

def retainedModel : PlanarExchangeStatisticsModel Bool Bool Bool Bool Bool :=
  retainedContext.modelAt false false false false false false false

def changedSystemModel := { retainedModel with system := true }
def changedPairModel := { retainedModel with pair := true }
def changedFullWindingPathModel := { retainedModel with fullWindingPath := true }
def changedExchangePathModel := { retainedModel with exchangePath := true }
def changedFullWindingPhaseModel := { retainedModel with fullWindingPhase := true }
def changedExchangePhaseModel := { retainedModel with exchangePhase := true }
def changedRegimeModel := { retainedModel with regime := true }
def changedIdenticalPairRelationModel :=
  { retainedModel with pairConsistsOfIdenticalExcitations :=
      fun _ _ _ => False }
def changedPlanarRelationModel :=
  { retainedModel with pairRestrictedToPlanarConfiguration :=
      fun _ _ _ => False }
def changedFullWindingPathRelationModel :=
  { retainedModel with fullWindingPathForPair := fun _ _ => False }
def changedExchangePathRelationModel :=
  { retainedModel with exchangePathForPair := fun _ _ => False }
def changedTwoExchangeCompositionPathModel :=
  { retainedModel with twoExchangesTraceFullWinding := fun _ _ => False }
def changedFullWindingPhaseRelationModel :=
  { retainedModel with fullWindingPhaseObtained := fun _ _ _ _ _ => False }
def changedExchangePhaseRelationModel :=
  { retainedModel with exchangePhaseObtained := fun _ _ _ _ _ => False }
def changedPhaseCompositionRelationModel :=
  { retainedModel with fullWindingPhaseComposedOfTwoExchangePhases :=
      fun _ _ => False }
def changedFractionalClassificationRelationModel :=
  { retainedModel with exchangePhaseClassifiedAsFractional :=
      fun _ _ _ => False }

theorem system_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedSystemModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg PlanarExchangeStatisticsModel.system selected)

theorem pair_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedPairModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg PlanarExchangeStatisticsModel.pair selected)

theorem full_winding_path_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedFullWindingPathModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg PlanarExchangeStatisticsModel.fullWindingPath selected)

theorem exchange_path_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedExchangePathModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg PlanarExchangeStatisticsModel.exchangePath selected)

theorem full_winding_phase_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedFullWindingPhaseModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg PlanarExchangeStatisticsModel.fullWindingPhase selected)

theorem exchange_phase_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedExchangePhaseModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg PlanarExchangeStatisticsModel.exchangePhase selected)

theorem regime_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedRegimeModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg PlanarExchangeStatisticsModel.regime selected)

/--
Every selected physical value changes a proposition consumed by the planar
exchange route, independently of exact whole-model equality.
-/
theorem all_seven_selected_physical_values_are_semantically_active :
    (retainedModel.pairConsistsOfIdenticalExcitations
        retainedModel.system retainedModel.pair retainedModel.regime ∧
      ¬changedSystemModel.pairConsistsOfIdenticalExcitations
        changedSystemModel.system changedSystemModel.pair
          changedSystemModel.regime) ∧
    (retainedModel.fullWindingPathForPair
        retainedModel.pair retainedModel.fullWindingPath ∧
      ¬changedPairModel.fullWindingPathForPair
        changedPairModel.pair changedPairModel.fullWindingPath) ∧
    (retainedModel.fullWindingPathForPair
        retainedModel.pair retainedModel.fullWindingPath ∧
      ¬changedFullWindingPathModel.fullWindingPathForPair
        changedFullWindingPathModel.pair
          changedFullWindingPathModel.fullWindingPath) ∧
    (retainedModel.exchangePathForPair
        retainedModel.pair retainedModel.exchangePath ∧
      ¬changedExchangePathModel.exchangePathForPair
        changedExchangePathModel.pair changedExchangePathModel.exchangePath) ∧
    (retainedModel.fullWindingPhaseObtained
        retainedModel.system retainedModel.pair retainedModel.fullWindingPath
          retainedModel.fullWindingPhase retainedModel.regime ∧
      ¬changedFullWindingPhaseModel.fullWindingPhaseObtained
        changedFullWindingPhaseModel.system changedFullWindingPhaseModel.pair
          changedFullWindingPhaseModel.fullWindingPath
            changedFullWindingPhaseModel.fullWindingPhase
              changedFullWindingPhaseModel.regime) ∧
    (retainedModel.exchangePhaseObtained
        retainedModel.system retainedModel.pair retainedModel.exchangePath
          retainedModel.exchangePhase retainedModel.regime ∧
      ¬changedExchangePhaseModel.exchangePhaseObtained
        changedExchangePhaseModel.system changedExchangePhaseModel.pair
          changedExchangePhaseModel.exchangePath
            changedExchangePhaseModel.exchangePhase
              changedExchangePhaseModel.regime) ∧
    (retainedModel.pairRestrictedToPlanarConfiguration
        retainedModel.system retainedModel.pair retainedModel.regime ∧
      ¬changedRegimeModel.pairRestrictedToPlanarConfiguration
        changedRegimeModel.system changedRegimeModel.pair
          changedRegimeModel.regime) := by
  simp [retainedModel, retainedContext, changedSystemModel,
    changedPairModel, changedFullWindingPathModel, changedExchangePathModel,
    changedFullWindingPhaseModel, changedExchangePhaseModel,
    changedRegimeModel, modelAt, calculationModelAt]

theorem identical_pair_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedIdenticalPairRelationModel := by
  intro selected
  have functionEquality :=
    congrArg PlanarExchangeStatisticsModel.pairConsistsOfIdenticalExcitations
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  simp [changedIdenticalPairRelationModel, retainedModel, retainedContext,
    modelAt, calculationModelAt] at pointEquality

theorem planar_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedPlanarRelationModel := by
  intro selected
  have functionEquality :=
    congrArg PlanarExchangeStatisticsModel.pairRestrictedToPlanarConfiguration
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  simp [changedPlanarRelationModel, retainedModel, retainedContext, modelAt,
    calculationModelAt] at pointEquality

theorem full_winding_path_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedFullWindingPathRelationModel := by
  intro selected
  have functionEquality :=
    congrArg PlanarExchangeStatisticsModel.fullWindingPathForPair selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedFullWindingPathRelationModel, retainedModel, retainedContext,
    modelAt, calculationModelAt] at pointEquality

theorem exchange_path_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedExchangePathRelationModel := by
  intro selected
  have functionEquality :=
    congrArg PlanarExchangeStatisticsModel.exchangePathForPair selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedExchangePathRelationModel, retainedModel, retainedContext,
    modelAt, calculationModelAt] at pointEquality

theorem two_exchange_path_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedTwoExchangeCompositionPathModel := by
  intro selected
  have functionEquality :=
    congrArg PlanarExchangeStatisticsModel.twoExchangesTraceFullWinding
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedTwoExchangeCompositionPathModel, retainedModel,
    retainedContext, modelAt, calculationModelAt] at pointEquality

theorem full_winding_phase_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedFullWindingPhaseRelationModel := by
  intro selected
  have functionEquality :=
    congrArg PlanarExchangeStatisticsModel.fullWindingPhaseObtained selected
  have pointEquality :=
    congrFun (congrFun (congrFun (congrFun (congrFun functionEquality false)
      false) false) false) false
  simp [changedFullWindingPhaseRelationModel, retainedModel, retainedContext,
    modelAt, calculationModelAt] at pointEquality

theorem exchange_phase_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedExchangePhaseRelationModel := by
  intro selected
  have functionEquality :=
    congrArg PlanarExchangeStatisticsModel.exchangePhaseObtained selected
  have pointEquality :=
    congrFun (congrFun (congrFun (congrFun (congrFun functionEquality false)
      false) false) false) false
  simp [changedExchangePhaseRelationModel, retainedModel, retainedContext,
    modelAt, calculationModelAt] at pointEquality

theorem phase_composition_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedPhaseCompositionRelationModel := by
  intro selected
  have functionEquality :=
    congrArg
      PlanarExchangeStatisticsModel.fullWindingPhaseComposedOfTwoExchangePhases
      selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  simp [changedPhaseCompositionRelationModel, retainedModel, retainedContext,
    modelAt, calculationModelAt] at pointEquality

theorem fractional_classification_relation_is_retained :
    ¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
      changedFractionalClassificationRelationModel := by
  intro selected
  have functionEquality :=
    congrArg
      PlanarExchangeStatisticsModel.exchangePhaseClassifiedAsFractional
      selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  simp [changedFractionalClassificationRelationModel, retainedModel,
    retainedContext, modelAt, calculationModelAt] at pointEquality

theorem all_sixteen_model_components_are_observable :
    (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedSystemModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedPairModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedFullWindingPathModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedExchangePathModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedFullWindingPhaseModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedExchangePhaseModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedRegimeModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedIdenticalPairRelationModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedPlanarRelationModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedFullWindingPathRelationModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedExchangePathRelationModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedTwoExchangeCompositionPathModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedFullWindingPhaseRelationModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedExchangePhaseRelationModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedPhaseCompositionRelationModel) ∧
      (¬retainedContext.SelectedPlanarExchangeStatisticsSemanticsAt
        changedFractionalClassificationRelationModel) := by
  exact
    ⟨system_is_retained, pair_is_retained, full_winding_path_is_retained,
      exchange_path_is_retained, full_winding_phase_is_retained,
      exchange_phase_is_retained, regime_is_retained,
      identical_pair_relation_is_retained, planar_relation_is_retained,
      full_winding_path_relation_is_retained,
      exchange_path_relation_is_retained,
      two_exchange_path_relation_is_retained,
      full_winding_phase_relation_is_retained,
      exchange_phase_relation_is_retained,
      phase_composition_relation_is_retained,
      fractional_classification_relation_is_retained⟩

theorem retained_model_exhibits_nonvacuous_planar_exchange_statistics :
    retainedModel.NonvacuousPlanarExchangeStatisticsAt := by
  simp [PlanarExchangeStatisticsModel.NonvacuousPlanarExchangeStatisticsAt,
    retainedModel, retainedContext, modelAt, calculationModelAt]

theorem retained_model_realizes_output_led_planar_exchange_statistics :
    retainedContext.EstablishedPlanarExchangeStatisticsAt retainedModel :=
  ⟨rfl, retained_model_exhibits_nonvacuous_planar_exchange_statistics⟩

/--
Every selected physical value is needed by the direct realized exchange
proposition, not merely by exact whole-model equality.
-/
theorem all_seven_selected_physical_values_directly_change_nonvacuous_exchange_statistics :
    retainedModel.NonvacuousPlanarExchangeStatisticsAt ∧
      (¬changedSystemModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedPairModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPathModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePathModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPhaseModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePhaseModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      ¬changedRegimeModel.NonvacuousPlanarExchangeStatisticsAt := by
  simp [PlanarExchangeStatisticsModel.NonvacuousPlanarExchangeStatisticsAt,
    retainedModel, retainedContext, changedSystemModel, changedPairModel,
    changedFullWindingPathModel, changedExchangePathModel,
    changedFullWindingPhaseModel, changedExchangePhaseModel,
    changedRegimeModel, modelAt, calculationModelAt]

/--
Every retained proposition family is needed by the direct realized exchange
proposition, not merely by exact whole-model equality.
-/
theorem all_nine_relation_families_directly_change_nonvacuous_exchange_statistics :
    retainedModel.NonvacuousPlanarExchangeStatisticsAt ∧
      (¬changedIdenticalPairRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedPlanarRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPathRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePathRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedTwoExchangeCompositionPathModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPhaseRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePhaseRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedPhaseCompositionRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      ¬changedFractionalClassificationRelationModel.NonvacuousPlanarExchangeStatisticsAt := by
  simp [PlanarExchangeStatisticsModel.NonvacuousPlanarExchangeStatisticsAt,
    retainedModel, retainedContext, changedIdenticalPairRelationModel,
    changedPlanarRelationModel, changedFullWindingPathRelationModel,
    changedExchangePathRelationModel, changedTwoExchangeCompositionPathModel,
    changedFullWindingPhaseRelationModel, changedExchangePhaseRelationModel,
    changedPhaseCompositionRelationModel,
    changedFractionalClassificationRelationModel, modelAt,
    calculationModelAt]

theorem all_sixteen_model_components_directly_change_nonvacuous_exchange_statistics :
    (retainedModel.NonvacuousPlanarExchangeStatisticsAt ∧
      (¬changedSystemModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedPairModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPathModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePathModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPhaseModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePhaseModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      ¬changedRegimeModel.NonvacuousPlanarExchangeStatisticsAt) ∧
    (retainedModel.NonvacuousPlanarExchangeStatisticsAt ∧
      (¬changedIdenticalPairRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedPlanarRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPathRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePathRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedTwoExchangeCompositionPathModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedFullWindingPhaseRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedExchangePhaseRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      (¬changedPhaseCompositionRelationModel.NonvacuousPlanarExchangeStatisticsAt) ∧
      ¬changedFractionalClassificationRelationModel.NonvacuousPlanarExchangeStatisticsAt) :=
  ⟨all_seven_selected_physical_values_directly_change_nonvacuous_exchange_statistics,
    all_nine_relation_families_directly_change_nonvacuous_exchange_statistics⟩

end ModelSensitivity

end PlanarExchangeStatisticsContext

end PhysicsLogic.Framework
