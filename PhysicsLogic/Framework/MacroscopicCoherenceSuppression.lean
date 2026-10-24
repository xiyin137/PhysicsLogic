import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.CoherenceAndDecoherence
import PhysicsLogic.Philosophy.TheoryModel
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Macroscopic Coherence Suppression

Zeh 1970 and Ghirardi-Rimini-Weber 1986 independently use the same narrow
technical inference: a physical mechanism acts on a selected pair of
macroscopically distinct branches, a paper-local calculation suppresses their
interbranch coherence, and a separate interpretation bridge makes
interference between those branches unavailable in the selected regime.

The papers disagree about what follows. Zeh retains both dynamically
autonomous branches in the universal state. GRW adds stochastic localization
and a reduction route. This module therefore does not define or infer a
statistical mixture, deletion of a branch, selection of one actual branch,
definite outcome, wave-function collapse, or a solution of the measurement
problem. Those stronger claims remain paper-local. A source-sensitive
mechanistic projection additionally requires a typed paper-local derivation,
so the common suppression endpoint cannot identify Zeh's environmental
correlation route with GRW's modified stochastic dynamics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.CoherenceAndDecoherence
open PhysicsLogic.Paradigm.ExplanationModes

universe uState uBranch uMechanism uRegime uTheory uWorld uDerivation

/--
The selected pair of macroscopic branches treated as one component in the
mechanistic-explanation projection. Keeping the pair typed prevents either
branch from being identified with the mechanism or suppression phenomenon.
-/
structure MacroscopicBranchPair (Branch : Type uBranch) where
  first : Branch
  second : Branch

/--
The selected interbranch-coherence suppression phenomenon. It retains the
state and both branches without asserting a mixture, collapse, branch
deletion, or actual-outcome selection.
-/
structure MacroscopicCoherenceSuppressionPhenomenon
    (State : Type uState) (Branch : Type uBranch) where
  state : State
  firstBranch : Branch
  secondBranch : Branch

/--
A reduced value readout for the boundary between suppressed interference, an
actually produced statistical mixture, and one actualized branch. The purity
of the selected full state is kept separate from the purity of a reduced
pointer description: environmental correlation can make the latter mixed
while the former remains pure.
-/
structure MacroscopicCoherenceBoundaryReadout (Branch : Type uBranch) where
  firstBranch : Branch
  secondBranch : Branch
  firstBranchWeight : Real
  secondBranchWeight : Real
  interbranchCoherenceMagnitude : Real
  operationalInterferenceThreshold : Real
  initialSelectedStatePurity : Real
  finalSelectedStatePurity : Real
  reducedPointerPurity : Real
  statisticalMixtureTransitionCount : Nat
  statisticalMixtureResidual : Real
  selectedBranchCount : Nat
  selectedBranch : Branch
  branchSelectionResidual : Real

namespace MacroscopicCoherenceBoundaryReadout

variable {Branch : Type uBranch}

def HasWeightedBranchPairAt
    (readout : MacroscopicCoherenceBoundaryReadout Branch) : Prop :=
  readout.firstBranch ≠ readout.secondBranch /\
    0 < readout.firstBranchWeight /\
      0 < readout.secondBranchWeight /\
        readout.firstBranchWeight + readout.secondBranchWeight = 1

def HasOperationallySuppressedCoherenceAt
    (readout : MacroscopicCoherenceBoundaryReadout Branch) : Prop :=
  readout.HasWeightedBranchPairAt /\
    0 ≤ readout.interbranchCoherenceMagnitude /\
      readout.interbranchCoherenceMagnitude <
        readout.operationalInterferenceThreshold

def HasDiagonalReducedPointerDescriptionAt
    (readout : MacroscopicCoherenceBoundaryReadout Branch) : Prop :=
  readout.HasWeightedBranchPairAt /\
    readout.interbranchCoherenceMagnitude = 0 /\
      readout.reducedPointerPurity =
          readout.firstBranchWeight ^ 2 +
            readout.secondBranchWeight ^ 2 /\
        readout.reducedPointerPurity < 1

def HasGloballyPureSelectedStateAt
    (readout : MacroscopicCoherenceBoundaryReadout Branch) : Prop :=
  readout.initialSelectedStatePurity = 1 /\
    readout.finalSelectedStatePurity = 1

def HasDynamicallyProducedStatisticalMixtureAt
    (readout : MacroscopicCoherenceBoundaryReadout Branch) : Prop :=
  readout.HasWeightedBranchPairAt /\
    0 < readout.statisticalMixtureTransitionCount /\
      readout.interbranchCoherenceMagnitude = 0 /\
        readout.initialSelectedStatePurity = 1 /\
          readout.finalSelectedStatePurity =
              readout.firstBranchWeight ^ 2 +
                readout.secondBranchWeight ^ 2 +
                  readout.statisticalMixtureResidual /\
            readout.statisticalMixtureResidual = 0 /\
              readout.finalSelectedStatePurity <
                readout.initialSelectedStatePurity

def HasOneActualizedBranchAt
    (readout : MacroscopicCoherenceBoundaryReadout Branch) : Prop :=
  readout.HasWeightedBranchPairAt /\
    readout.selectedBranchCount = 1 /\
      (readout.selectedBranch = readout.firstBranch ∨
        readout.selectedBranch = readout.secondBranch) /\
        readout.branchSelectionResidual = 0

end MacroscopicCoherenceBoundaryReadout

/-!
The source-sensitive activity retains the selected physical mechanism together
with one typed paper-local derivation and an independent proposition saying
whether that derivation obtains. It stores no proof of suppression, unavailable
interference, collapse, or outcome selection.
-/
structure MacroscopicCoherenceSuppressionDerivationSourceActivity
    (Mechanism : Type uMechanism)
    (Derivation : Type uDerivation) where
  mechanism : Mechanism
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The exact proof-free semantics selected by one coherence-suppression route.
It retains all five physical indices and all five relation families consumed
by the route, but no proof of setup, suppression, or unavailable interference.
-/
structure MacroscopicCoherenceSuppressionModel
    (State : Type uState)
    (Branch : Type uBranch)
    (Mechanism : Type uMechanism)
    (Regime : Type uRegime) where
  state : State
  firstBranch : Branch
  secondBranch : Branch
  mechanism : Mechanism
  regime : Regime
  containsBranch : State -> Branch -> Regime -> Prop
  macroscopicallyDistinct : Branch -> Branch -> Regime -> Prop
  mechanismActsOnPair :
    Mechanism -> State -> Branch -> Branch -> Regime -> Prop
  interbranchCoherenceSuppressed :
    State -> Branch -> Branch -> Regime -> Prop
  interferenceUnavailable : Branch -> Branch -> Regime -> Prop

namespace MacroscopicCoherenceSuppressionModel

variable
  {State : Type uState}
  {Branch : Type uBranch}
  {Mechanism : Type uMechanism}
  {Regime : Type uRegime}

/--
The reduced boundary readout describes the same selected branch pair as a
completed suppression model and contains a genuine operational suppression
witness. It does not identify the readout with a mixture or an outcome.
-/
def MatchesSuppressionModelAt
    (readout : MacroscopicCoherenceBoundaryReadout Branch)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  readout.firstBranch = model.firstBranch /\
    readout.secondBranch = model.secondBranch /\
      readout.HasOperationallySuppressedCoherenceAt

/--
The complete inhabited coherence-suppression route at one selected model.

This direct proposition is stronger than the implication-valued paper-local
calculation and interpretation contracts: an absent branch-pair setup cannot
make it true. It records only the shared stopping point. In particular,
suppressed coherence and unavailable interference do not identify a proper
mixture, delete either branch, or select one actual outcome.
-/
def NonvacuousMacroscopicCoherenceSuppressionAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  model.firstBranch ≠ model.secondBranch /\
    model.containsBranch model.state model.firstBranch model.regime /\
      model.containsBranch model.state model.secondBranch model.regime /\
        model.macroscopicallyDistinct
            model.firstBranch model.secondBranch model.regime /\
          model.mechanismActsOnPair
              model.mechanism model.state model.firstBranch model.secondBranch
                model.regime /\
            model.interbranchCoherenceSuppressed
                model.state model.firstBranch model.secondBranch
                  model.regime /\
              model.interferenceUnavailable
                model.firstBranch model.secondBranch model.regime

/-- The macroscopic branch pair selected by this model. -/
def selectedMacroscopicBranchPair
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) :
    MacroscopicBranchPair Branch where
  first := model.firstBranch
  second := model.secondBranch

/-- The coherence-suppression phenomenon selected by this model. -/
def selectedCoherenceSuppressionPhenomenon
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) :
    MacroscopicCoherenceSuppressionPhenomenon State Branch where
  state := model.state
  firstBranch := model.firstBranch
  secondBranch := model.secondBranch

/-- The selected mechanism together with one paper-local derivation source. -/
def selectedMacroscopicCoherenceSuppressionDerivationSourceActivity
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MacroscopicCoherenceSuppressionDerivationSourceActivity
      Mechanism Derivation where
  mechanism := model.mechanism
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/--
Mechanistic-explanation semantics for the shared suppression route. The
selected branch pair is the component, the paper-local environmental or
localization process is the activity, and the macroscopic state is the
organization. Mechanism action produces coherence suppression; the separate
paper-local interpretation predicts unavailable interference.
-/
def toMechanisticExplanationContext
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) :
    MechanisticExplanationContext
      (MacroscopicBranchPair Branch) Mechanism State
      (MacroscopicCoherenceSuppressionPhenomenon State Branch) Regime where
  componentIn := fun pair organization regime =>
    pair = model.selectedMacroscopicBranchPair ∧
      organization = model.state ∧
        regime = model.regime ∧
          pair.first ≠ pair.second ∧
            model.containsBranch organization pair.first regime ∧
              model.containsBranch organization pair.second regime ∧
                model.macroscopicallyDistinct
                  pair.first pair.second regime
  activityOf := fun mechanism pair regime =>
    mechanism = model.mechanism ∧
      pair = model.selectedMacroscopicBranchPair ∧
        regime = model.regime ∧
          model.mechanismActsOnPair
            mechanism model.state pair.first pair.second regime
  organizedAs := fun organization regime =>
    organization = model.state ∧
      regime = model.regime ∧
        model.containsBranch
            organization model.firstBranch regime ∧
          model.containsBranch
              organization model.secondBranch regime ∧
            model.macroscopicallyDistinct
              model.firstBranch model.secondBranch regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.state ∧
      phenomenon = model.selectedCoherenceSuppressionPhenomenon ∧
        regime = model.regime ∧
          model.interbranchCoherenceSuppressed
            phenomenon.state phenomenon.firstBranch
              phenomenon.secondBranch regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedCoherenceSuppressionPhenomenon ∧
      regime = model.regime ∧
        model.interferenceUnavailable
          phenomenon.firstBranch phenomenon.secondBranch regime

/--
The selected mechanism explains the selected macroscopic coherence-
suppression phenomenon in the regime of the completed technical route.
-/
def DirectMechanisticCoherenceSuppressionExplanationAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.selectedCoherenceSuppressionPhenomenon model.regime

/-!
Source-sensitive mechanistic semantics. Component, organization, production,
prediction, and selected physical mechanism agree with the ordinary
projection. Activity realization additionally requires an independently
realized paper-local derivation, so identical suppression outputs do not
identify environmental decoupling with objective stochastic localization.
-/
def toSourceSensitiveMechanisticExplanationContext
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MechanisticExplanationContext
      (MacroscopicBranchPair Branch)
      (MacroscopicCoherenceSuppressionDerivationSourceActivity
        Mechanism Derivation)
      State (MacroscopicCoherenceSuppressionPhenomenon State Branch)
      Regime where
  componentIn := fun pair organization regime =>
    pair = model.selectedMacroscopicBranchPair ∧
      organization = model.state ∧
        regime = model.regime ∧
          pair.first ≠ pair.second ∧
            model.containsBranch organization pair.first regime ∧
              model.containsBranch organization pair.second regime ∧
                model.macroscopicallyDistinct
                  pair.first pair.second regime
  activityOf := fun activity pair regime =>
    activity =
        model.selectedMacroscopicCoherenceSuppressionDerivationSourceActivity
          sourceDerivation derivationObtains ∧
      pair = model.selectedMacroscopicBranchPair ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            model.mechanismActsOnPair
              activity.mechanism model.state pair.first pair.second regime
  organizedAs := fun organization regime =>
    organization = model.state ∧
      regime = model.regime ∧
        model.containsBranch
            organization model.firstBranch regime ∧
          model.containsBranch
              organization model.secondBranch regime ∧
            model.macroscopicallyDistinct
              model.firstBranch model.secondBranch regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.state ∧
      phenomenon = model.selectedCoherenceSuppressionPhenomenon ∧
        regime = model.regime ∧
          model.interbranchCoherenceSuppressed
            phenomenon.state phenomenon.firstBranch
              phenomenon.secondBranch regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedCoherenceSuppressionPhenomenon ∧
      regime = model.regime ∧
        model.interferenceUnavailable
          phenomenon.firstBranch phenomenon.secondBranch regime

/-- A source-sensitive explanation of the selected suppression phenomenon. -/
def DirectSourceMechanisticCoherenceSuppressionExplanationAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      sourceDerivation derivationObtains).MechanisticallyExplains
    model.selectedCoherenceSuppressionPhenomenon model.regime

theorem nonvacuous_suppression_realizes_mechanistic_explanation
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    (result : model.NonvacuousMacroscopicCoherenceSuppressionAt) :
    model.DirectMechanisticCoherenceSuppressionExplanationAt := by
  rcases result with
    ⟨distinct, firstContained, secondContained, macroscopic, mechanismActs,
      suppressed, unavailable⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedMacroscopicBranchPair, model.mechanism, model.state,
        ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, distinct, firstContained, secondContained,
          macroscopic⟩
    · exact ⟨rfl, rfl, rfl, mechanismActs⟩
    · exact
        ⟨rfl, rfl, firstContained, secondContained, macroscopic⟩
    · exact ⟨rfl, rfl, rfl, suppressed⟩
  · exact ⟨rfl, rfl, unavailable⟩

/--
A realized paper-local derivation and inhabited shared suppression output
realize the source-sensitive mechanism without consuming an ordinary
mechanistic explanation.
-/
theorem
    source_derivation_and_nonvacuous_suppression_realize_source_mechanistic_explanation
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (result : model.NonvacuousMacroscopicCoherenceSuppressionAt) :
    model.DirectSourceMechanisticCoherenceSuppressionExplanationAt
      sourceDerivation derivationObtains := by
  rcases result with
    ⟨distinct, firstContained, secondContained, macroscopic, mechanismActs,
      suppressed, unavailable⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedMacroscopicBranchPair,
        model.selectedMacroscopicCoherenceSuppressionDerivationSourceActivity
          sourceDerivation derivationObtains,
        model.state, ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, distinct, firstContained, secondContained,
          macroscopic⟩
    · exact ⟨rfl, rfl, rfl, sourceRealized, mechanismActs⟩
    · exact
        ⟨rfl, rfl, firstContained, secondContained, macroscopic⟩
    · exact ⟨rfl, rfl, rfl, suppressed⟩
  · exact ⟨rfl, rfl, unavailable⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_mechanistic_coherence_suppression_explanation_exposes_derivation
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticCoherenceSuppressionExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with
    ⟨⟨_pair, _activity, _organization, _component, activity,
      _organized, _produces⟩, _prediction⟩
  exact activity.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary suppression
mechanism. The selected physical mechanism, branch pair, organization,
suppression production, and interference prediction are unchanged; only the
independently realized source derivation is discarded.
-/
theorem
    source_mechanistic_coherence_suppression_explanation_entails_ordinary_explanation
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticCoherenceSuppressionExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectMechanisticCoherenceSuppressionExplanationAt := by
  rcases explanation with
    ⟨⟨pair, _sourceActivity, organization, componentIn, activityOf,
      organizedAs, produces⟩, prediction⟩
  rcases activityOf with
    ⟨rfl, pairEq, regimeEq, _sourceRealized, mechanismActs⟩
  exact
    ⟨⟨pair, model.mechanism, organization, componentIn,
      ⟨rfl, pairEq, regimeEq, mechanismActs⟩, organizedAs, produces⟩,
      prediction⟩

end MacroscopicCoherenceSuppressionModel

/-- The theory using the selected suppression model is a separate role. -/
structure MacroscopicCoherenceSuppressionTheory
    (Theory : Type uTheory)
    (State : Type uState)
    (Branch : Type uBranch)
    (Mechanism : Type uMechanism)
    (Regime : Type uRegime) where
  theory : Theory
  model : MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime

/-- The represented physical situation is separate from model and theory. -/
structure MacroscopicCoherenceSuppressionWorld
    (World : Type uWorld)
    (State : Type uState)
    (Branch : Type uBranch)
    (Mechanism : Type uMechanism)
    (Regime : Type uRegime) where
  world : World
  model : MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime

/-- Exact shared propositions retained by the coherence-suppression route. -/
inductive MacroscopicCoherenceSuppressionClaim where
  | selectedMacroscopicCoherenceSuppressionSemantics
  | macroscopicBranchPairSetup
  | coherenceSuppressionCalculation
  | interferenceInterpretation
  | routeApplicable
  | interbranchCoherenceSuppressed
  | interferenceUnavailable
  | establishedCoherenceSuppression
deriving DecidableEq, Repr

/-- Paper-local grounding of the shared technical model. -/
structure MacroscopicCoherenceSuppressionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (State : Type uState)
    (Branch : Type uBranch)
    (Mechanism : Type uMechanism)
    (Regime : Type uRegime) where
  theoryUsesSuppressionModel :
    Theory ->
      MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime ->
        Prop
  suppressionModelRepresentsWorld :
    MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime ->
        MacroscopicCoherenceSuppressionClaim -> Prop
  physicalClaim :
    World ->
      MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime ->
        MacroscopicCoherenceSuppressionClaim -> Prop

/--
Relational semantics for the repeated suppression-of-macroscopic-coherence
inference. Paper adapters select the physical indices and interpret every
relation family without identifying Zeh's environmental interaction with
GRW's stochastic localization.
-/
structure MacroscopicCoherenceSuppressionContext
    (State : Type uState)
    (Branch : Type uBranch)
    (Mechanism : Type uMechanism)
    (Regime : Type uRegime) where
  selectedState : State
  selectedFirstBranch : Branch
  selectedSecondBranch : Branch
  selectedMechanism : Mechanism
  selectedRegime : Regime
  containsBranch : State -> Branch -> Regime -> Prop
  macroscopicallyDistinct : Branch -> Branch -> Regime -> Prop
  mechanismActsOnPair :
    Mechanism -> State -> Branch -> Branch -> Regime -> Prop
  interbranchCoherenceSuppressed :
    State -> Branch -> Branch -> Regime -> Prop
  interferenceUnavailable : Branch -> Branch -> Regime -> Prop

namespace MacroscopicCoherenceSuppressionContext

variable
  {State : Type uState}
  {Branch : Type uBranch}
  {Mechanism : Type uMechanism}
  {Regime : Type uRegime}
  (context :
    MacroscopicCoherenceSuppressionContext State Branch Mechanism Regime)

/-- A model at supplied indices, retaining every relation family exactly. -/
def calculationModelAt
    (state : State)
    (firstBranch secondBranch : Branch)
    (mechanism : Mechanism)
    (regime : Regime) :
    MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime where
  state := state
  firstBranch := firstBranch
  secondBranch := secondBranch
  mechanism := mechanism
  regime := regime
  containsBranch := context.containsBranch
  macroscopicallyDistinct := context.macroscopicallyDistinct
  mechanismActsOnPair := context.mechanismActsOnPair
  interbranchCoherenceSuppressed :=
    context.interbranchCoherenceSuppressed
  interferenceUnavailable := context.interferenceUnavailable

/-- Compatibility name for constructing a model at explicit indices. -/
def modelAt
    (state : State)
    (firstBranch secondBranch : Branch)
    (mechanism : Mechanism)
    (regime : Regime) :
    MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime :=
  context.calculationModelAt
    state firstBranch secondBranch mechanism regime

/-- The unique exact model selected by this paper-local context. -/
def calculationModel :
    MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime :=
  context.calculationModelAt
    context.selectedState context.selectedFirstBranch
      context.selectedSecondBranch context.selectedMechanism
        context.selectedRegime

/-- Exact equality with all selected indices and relation families. -/
def SelectedMacroscopicCoherenceSuppressionSemanticsAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  model = context.calculationModel

/-- Setup evaluated solely in the relations retained by the model. -/
def ModelMacroscopicBranchPairSetupAt
    (_context :
      MacroscopicCoherenceSuppressionContext
        State Branch Mechanism Regime)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  model.firstBranch ≠ model.secondBranch /\
    model.containsBranch model.state model.firstBranch model.regime /\
      model.containsBranch model.state model.secondBranch model.regime /\
        model.macroscopicallyDistinct
            model.firstBranch model.secondBranch model.regime /\
          model.mechanismActsOnPair
            model.mechanism model.state model.firstBranch model.secondBranch
              model.regime

/-- The selected setup combines exact semantics with the model-native setup. -/
def MacroscopicBranchPairSetupAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  context.SelectedMacroscopicCoherenceSuppressionSemanticsAt model /\
    context.ModelMacroscopicBranchPairSetupAt model

/-- The imported paper-local suppression calculation. -/
def CoherenceSuppressionCalculationAt
    (_context :
      MacroscopicCoherenceSuppressionContext
        State Branch Mechanism Regime)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  _context.ModelMacroscopicBranchPairSetupAt model ->
    model.interbranchCoherenceSuppressed
      model.state model.firstBranch model.secondBranch model.regime

/-- The independent bridge from suppressed coherence to unavailable interference. -/
def InterferenceInterpretationAt
    (_context :
      MacroscopicCoherenceSuppressionContext
        State Branch Mechanism Regime)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  _context.ModelMacroscopicBranchPairSetupAt model ->
    model.interbranchCoherenceSuppressed
        model.state model.firstBranch model.secondBranch model.regime ->
      model.interferenceUnavailable
        model.firstBranch model.secondBranch model.regime

def MacroscopicCoherenceSuppressionRouteApplicableAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  context.MacroscopicBranchPairSetupAt model /\
    context.CoherenceSuppressionCalculationAt model /\
      context.InterferenceInterpretationAt model

def EstablishedMacroscopicCoherenceSuppressionAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  context.SelectedMacroscopicCoherenceSuppressionSemanticsAt model /\
    model.NonvacuousMacroscopicCoherenceSuppressionAt

theorem established_suppression_iff_selected_nonvacuous
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime} :
    context.EstablishedMacroscopicCoherenceSuppressionAt model ↔
      context.SelectedMacroscopicCoherenceSuppressionSemanticsAt model /\
        model.NonvacuousMacroscopicCoherenceSuppressionAt :=
  Iff.rfl

def MacroscopicCoherenceSuppressionClaimHoldsAt
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    (claim : MacroscopicCoherenceSuppressionClaim) : Prop :=
  match claim with
  | .selectedMacroscopicCoherenceSuppressionSemantics =>
      context.SelectedMacroscopicCoherenceSuppressionSemanticsAt model
  | .macroscopicBranchPairSetup =>
      context.MacroscopicBranchPairSetupAt model
  | .coherenceSuppressionCalculation =>
      context.CoherenceSuppressionCalculationAt model
  | .interferenceInterpretation =>
      context.InterferenceInterpretationAt model
  | .routeApplicable =>
      context.MacroscopicCoherenceSuppressionRouteApplicableAt model
  | .interbranchCoherenceSuppressed =>
      model.interbranchCoherenceSuppressed
        model.state model.firstBranch model.secondBranch model.regime
  | .interferenceUnavailable =>
      model.interferenceUnavailable
        model.firstBranch model.secondBranch model.regime
  | .establishedCoherenceSuppression =>
      context.EstablishedMacroscopicCoherenceSuppressionAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime) :
    TheoryModelContext
      (MacroscopicCoherenceSuppressionWorld
        World State Branch Mechanism Regime)
      (MacroscopicCoherenceSuppressionTheory
        Theory State Branch Mechanism Regime)
      (MacroscopicCoherenceSuppressionModel State Branch Mechanism Regime)
      MacroscopicCoherenceSuppressionClaim
      Unit where
  modelOf model theory :=
    model = theory.model /\
      context.MacroscopicBranchPairSetupAt model /\
        interpretation.theoryUsesSuppressionModel theory.theory model
  represents model world _scope :=
    model = world.model /\
      context.MacroscopicBranchPairSetupAt model /\
        interpretation.suppressionModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedMacroscopicCoherenceSuppressionSemanticsAt model /\
      context.MacroscopicCoherenceSuppressionClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesSuppressionModel theory.theory theory.model /\
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.suppressionModelRepresentsWorld world.model world.world /\
      interpretation.physicalClaim world.world world.model claim

def suppressionTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) :
    MacroscopicCoherenceSuppressionTheory
      Theory State Branch Mechanism Regime :=
  ⟨theory, model⟩

def suppressionWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) :
    MacroscopicCoherenceSuppressionWorld
      World State Branch Mechanism Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime)
    (theory : Theory)
    (world : World)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (suppressionTheoryAt theory model) () /\
    semantics.ModelConclusionsAreWorldSound
      model (suppressionWorldAt world model) ()

/--
Ground the exact selected branch-pair setup without assuming the suppression
calculation, interpretation bridge, route, or established result.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime)
    {theory : Theory}
    {world : World}
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (selectedSetup :
      context.MacroscopicBranchPairSetupAt model)
    (theoryUse :
      interpretation.theoryUsesSuppressionModel theory model)
    (worldRepresentation :
      interpretation.suppressionModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.MacroscopicCoherenceSuppressionClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.MacroscopicCoherenceSuppressionClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_macroscopic_branch_pair_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime)
    {theory : Theory}
    {world : World}
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.MacroscopicBranchPairSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedMacroscopicCoherenceSuppressionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime)
    (theory : Theory)
    (world : World)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime) : Prop :=
  context.EstablishedMacroscopicCoherenceSuppressionAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_bridge_make_suppression_route_applicable
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (setup : context.MacroscopicBranchPairSetupAt model)
    (calculation : context.CoherenceSuppressionCalculationAt model)
    (bridge : context.InterferenceInterpretationAt model) :
    context.MacroscopicCoherenceSuppressionRouteApplicableAt model :=
  ⟨setup, calculation, bridge⟩

theorem applicable_route_establishes_macroscopic_coherence_suppression
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (route :
      context.MacroscopicCoherenceSuppressionRouteApplicableAt model) :
    context.EstablishedMacroscopicCoherenceSuppressionAt model := by
  have suppressed := route.2.1 route.1.2
  have unavailable := route.2.2 route.1.2 suppressed
  exact
    ⟨route.1.1, route.1.2.1, route.1.2.2.1, route.1.2.2.2.1,
      route.1.2.2.2.2.1, route.1.2.2.2.2.2, suppressed, unavailable⟩

/-- Execute an applicable route directly into its inhabited physical output. -/
theorem applicable_route_exhibits_nonvacuous_macroscopic_coherence_suppression
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (route :
      context.MacroscopicCoherenceSuppressionRouteApplicableAt model) :
    model.NonvacuousMacroscopicCoherenceSuppressionAt := by
  have suppressed := route.2.1 route.1.2
  have unavailable := route.2.2 route.1.2 suppressed
  exact
    ⟨route.1.2.1, route.1.2.2.1, route.1.2.2.2.1,
      route.1.2.2.2.2.1, route.1.2.2.2.2.2, suppressed, unavailable⟩

/-!
A realized paper-local derivation and the complete shared route yield the
source-sensitive mechanism without consuming an established suppression
result or the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_mechanistic_coherence_suppression_explanation
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.MacroscopicCoherenceSuppressionRouteApplicableAt model) :
    model.DirectSourceMechanisticCoherenceSuppressionExplanationAt
      sourceDerivation derivationObtains :=
  model
    |>.source_derivation_and_nonvacuous_suppression_realize_source_mechanistic_explanation
      sourceDerivation derivationObtains sourceRealized
        (context
          |>.applicable_route_exhibits_nonvacuous_macroscopic_coherence_suppression
            route)

theorem
    established_suppression_exhibits_nonvacuous_macroscopic_coherence_suppression
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    model.NonvacuousMacroscopicCoherenceSuppressionAt :=
  established.2

theorem established_suppression_realizes_mechanistic_explanation
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    model.DirectMechanisticCoherenceSuppressionExplanationAt :=
  model.nonvacuous_suppression_realizes_mechanistic_explanation established.2

theorem established_suppression_exposes_selected_semantics
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    context.SelectedMacroscopicCoherenceSuppressionSemanticsAt model :=
  established.1

theorem established_suppression_exposes_complete_setup
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    context.MacroscopicBranchPairSetupAt model := by
  exact
    ⟨established.1, established.2.1, established.2.2.1,
      established.2.2.2.1, established.2.2.2.2.1,
      established.2.2.2.2.2.1⟩

theorem established_suppression_exposes_calculation
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    context.CoherenceSuppressionCalculationAt model := by
  intro _setup
  exact established.2.2.2.2.2.2.1

theorem established_suppression_exposes_interference_bridge
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    context.InterferenceInterpretationAt model := by
  intro _setup _suppressed
  exact established.2.2.2.2.2.2.2

theorem established_suppression_exposes_suppressed_coherence
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    model.interbranchCoherenceSuppressed
      model.state model.firstBranch model.secondBranch model.regime :=
  established.2.2.2.2.2.2.1

theorem established_suppression_exposes_unavailable_interference
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    model.interferenceUnavailable
      model.firstBranch model.secondBranch model.regime :=
  established.2.2.2.2.2.2.2

theorem established_suppression_exposes_complete_route
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    context.MacroscopicCoherenceSuppressionRouteApplicableAt model :=
  ⟨context.established_suppression_exposes_complete_setup established,
    context.established_suppression_exposes_calculation established,
    context.established_suppression_exposes_interference_bridge established⟩

theorem established_suppression_realizes_every_shared_claim
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model) :
    forall claim,
      context.MacroscopicCoherenceSuppressionClaimHoldsAt model claim := by
  intro claim
  have route := context.established_suppression_exposes_complete_route established
  cases claim with
  | selectedMacroscopicCoherenceSuppressionSemantics =>
      exact established.1
  | macroscopicBranchPairSetup => exact route.1
  | coherenceSuppressionCalculation => exact route.2.1
  | interferenceInterpretation => exact route.2.2
  | routeApplicable => exact route
  | interbranchCoherenceSuppressed =>
      exact context.established_suppression_exposes_suppressed_coherence established
  | interferenceUnavailable =>
      exact context.established_suppression_exposes_unavailable_interference established
  | establishedCoherenceSuppression => exact established

theorem established_suppression_and_grounding_establish_grounded_suppression
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime)
    (theory : Theory)
    (world : World)
    (model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime)
    (established :
      context.EstablishedMacroscopicCoherenceSuppressionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_suppression_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime}
    {theory : Theory}
    {world : World}
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (grounded :
      context.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
        interpretation theory world model) :
    context.MacroscopicCoherenceSuppressionRouteApplicableAt model :=
  context.established_suppression_exposes_complete_route grounded.1

theorem grounded_suppression_exposes_macroscopic_branch_pair_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime}
    {theory : Theory}
    {world : World}
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (grounded :
      context.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
        interpretation theory world model) :
    context.MacroscopicBranchPairSetupAt model :=
  context.theory_model_grounding_exposes_macroscopic_branch_pair_setup
    interpretation grounded.2

theorem grounded_suppression_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime}
    {theory : Theory}
    {world : World}
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (grounded :
      context.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_suppression_transfers_all_shared_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      MacroscopicCoherenceSuppressionInterpretation
        Theory World State Branch Mechanism Regime}
    {theory : Theory}
    {world : World}
    {model :
      MacroscopicCoherenceSuppressionModel
        State Branch Mechanism Regime}
    (grounded :
      context.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (suppressionTheoryAt theory model) claim ()) /\
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (suppressionWorldAt world model) claim ()) := by
  intro claim
  have modelClaim :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨context.established_suppression_exposes_selected_semantics grounded.1,
      context.established_suppression_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (suppressionTheoryAt theory model)
        claim () modelClaim grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (suppressionWorldAt world model)
        claim () modelClaim grounded.2.2⟩

namespace Countermodels

inductive TestState where
  | selected
  | other
deriving DecidableEq, Repr

inductive TestMechanism where
  | interaction
  | other
deriving DecidableEq, Repr

inductive TestRegime where
  | macroscopic
  | other
deriving DecidableEq, Repr

def selectedPair : Bool -> Bool -> Prop :=
  fun first second => first = false /\ second = true

def setupWithoutSuppression :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun _ _ _ => True
  macroscopicallyDistinct := fun first second _ =>
    selectedPair first second
  mechanismActsOnPair := fun _ _ first second _ =>
    selectedPair first second
  interbranchCoherenceSuppressed := fun _ _ _ _ => False
  interferenceUnavailable := fun _ _ _ => False

theorem macroscopic_setup_does_not_imply_coherence_suppression :
    setupWithoutSuppression.MacroscopicBranchPairSetupAt
        setupWithoutSuppression.calculationModel /\
      ¬(setupWithoutSuppression.calculationModel
        |>.interbranchCoherenceSuppressed
          .selected false true .macroscopic) := by
  exact
    ⟨⟨rfl,
        by
          exact
            ⟨by decide, trivial, trivial,
              ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩,
      id⟩

def suppressionWithoutInterferenceBridge :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun _ _ _ => True
  macroscopicallyDistinct := fun first second _ =>
    selectedPair first second
  mechanismActsOnPair := fun _ _ first second _ =>
    selectedPair first second
  interbranchCoherenceSuppressed := fun _ _ _ _ => True
  interferenceUnavailable := fun _ _ _ => False

theorem suppressed_coherence_does_not_imply_unavailable_interference :
    (suppressionWithoutInterferenceBridge.calculationModel
      |>.interbranchCoherenceSuppressed
        .selected false true .macroscopic) ∧
      ¬(suppressionWithoutInterferenceBridge.calculationModel
        |>.interferenceUnavailable false true .macroscopic) :=
  ⟨trivial, id⟩

/--
Both shared phenomenological outputs can hold while the selected mechanism
does not act on the branch pair. Suppression plus unavailable interference
therefore does not by itself realize a mechanistic explanation.
-/
def suppressionWithoutMechanism :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun _ _ _ => True
  macroscopicallyDistinct := fun first second _ =>
    selectedPair first second
  mechanismActsOnPair := fun _ _ _ _ _ => False
  interbranchCoherenceSuppressed := fun _ _ _ _ => True
  interferenceUnavailable := fun _ _ _ => True

theorem suppression_outputs_without_mechanism_do_not_realize_mechanistic_explanation :
    (suppressionWithoutMechanism.calculationModel
      |>.interbranchCoherenceSuppressed
        .selected false true .macroscopic) ∧
      (suppressionWithoutMechanism.calculationModel
        |>.interferenceUnavailable false true .macroscopic) ∧
        ¬(suppressionWithoutMechanism.calculationModel
          |>.DirectMechanisticCoherenceSuppressionExplanationAt) := by
  refine ⟨trivial, trivial, ?_⟩
  intro explanation
  rcases explanation.1 with
    ⟨_pair, _mechanism, _organization, _component, activity,
      _organized, _produces⟩
  exact activity.2.2.2

def vacuousCalculationAndBridge :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun _ _ _ => False
  macroscopicallyDistinct := fun _ _ _ => True
  mechanismActsOnPair := fun _ _ _ _ _ => True
  interbranchCoherenceSuppressed := fun _ _ _ _ => False
  interferenceUnavailable := fun _ _ _ => False

theorem implication_valued_calculation_and_bridge_without_setup_are_not_applicable :
    vacuousCalculationAndBridge.CoherenceSuppressionCalculationAt
        vacuousCalculationAndBridge.calculationModel /\
      vacuousCalculationAndBridge.InterferenceInterpretationAt
          vacuousCalculationAndBridge.calculationModel /\
        ¬(vacuousCalculationAndBridge
          |>.MacroscopicCoherenceSuppressionRouteApplicableAt
            vacuousCalculationAndBridge.calculationModel) := by
  have noSetup :
      ¬(vacuousCalculationAndBridge.ModelMacroscopicBranchPairSetupAt
        vacuousCalculationAndBridge.calculationModel) := by
    intro setup
    exact setup.2.1
  constructor
  · intro setup
    exact False.elim (noSetup setup)
  constructor
  · intro setup
    exact False.elim (noSetup setup)
  · intro route
    exact noSetup route.1.2

theorem
    implication_valued_calculation_and_bridge_without_setup_do_not_exhibit_nonvacuous_macroscopic_coherence_suppression :
    vacuousCalculationAndBridge.CoherenceSuppressionCalculationAt
        vacuousCalculationAndBridge.calculationModel /\
      vacuousCalculationAndBridge.InterferenceInterpretationAt
          vacuousCalculationAndBridge.calculationModel /\
        ¬(vacuousCalculationAndBridge.calculationModel
          |>.NonvacuousMacroscopicCoherenceSuppressionAt) := by
  constructor
  · exact
      implication_valued_calculation_and_bridge_without_setup_are_not_applicable.1
  constructor
  · exact
      implication_valued_calculation_and_bridge_without_setup_are_not_applicable.2.1
  · simp [MacroscopicCoherenceSuppressionModel.NonvacuousMacroscopicCoherenceSuppressionAt,
      vacuousCalculationAndBridge, calculationModel, calculationModelAt]

def completedContext :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun _ _ _ => True
  macroscopicallyDistinct := fun first second _ =>
    selectedPair first second
  mechanismActsOnPair := fun _ _ first second _ =>
    selectedPair first second
  interbranchCoherenceSuppressed := fun _ _ _ _ => True
  interferenceUnavailable := fun _ _ _ => True

def completedSuppressionRoute :
    completedContext.MacroscopicCoherenceSuppressionRouteApplicableAt
      completedContext.calculationModel := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · exact
      ⟨by decide, trivial, trivial,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro _setup
    trivial
  · intro _setup _suppressed
    trivial

theorem completed_suppression_result :
    completedContext.EstablishedMacroscopicCoherenceSuppressionAt
      completedContext.calculationModel :=
  completedContext.applicable_route_establishes_macroscopic_coherence_suppression
    completedSuppressionRoute

/-!
The complete common route and its ordinary mechanism do not determine
whether Zeh's environmental-correlation derivation, GRW's stochastic
constituent-localization derivation, or another source route obtained.
-/
theorem
    completed_suppression_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    completedContext.EstablishedMacroscopicCoherenceSuppressionAt
        completedContext.calculationModel ∧
      completedContext.MacroscopicCoherenceSuppressionRouteApplicableAt
          completedContext.calculationModel ∧
        (completedContext.calculationModel
          |>.DirectMechanisticCoherenceSuppressionExplanationAt) ∧
          ¬(completedContext.calculationModel
            |>.DirectSourceMechanisticCoherenceSuppressionExplanationAt
              () (fun _ : Unit => False)) := by
  have nonvacuous :=
    completedContext
      |>.applicable_route_exhibits_nonvacuous_macroscopic_coherence_suppression
        completedSuppressionRoute
  have ordinary :=
    completedContext.calculationModel
      |>.nonvacuous_suppression_realizes_mechanistic_explanation nonvacuous
  refine
    ⟨completed_suppression_result, completedSuppressionRoute, ordinary, ?_⟩
  intro sourced
  exact
    completedContext.calculationModel
      |>.source_mechanistic_coherence_suppression_explanation_exposes_derivation
        sourced

noncomputable def environmentallyDecoupledPureReadout :
    MacroscopicCoherenceBoundaryReadout Bool where
  firstBranch := false
  secondBranch := true
  firstBranchWeight := 1 / 2
  secondBranchWeight := 1 / 2
  interbranchCoherenceMagnitude := 0
  operationalInterferenceThreshold := 1 / 1000
  initialSelectedStatePurity := 1
  finalSelectedStatePurity := 1
  reducedPointerPurity := 1 / 2
  statisticalMixtureTransitionCount := 0
  statisticalMixtureResidual := 0
  selectedBranchCount := 0
  selectedBranch := false
  branchSelectionResidual := 0

noncomputable def localizedStatisticalMixtureReadout :
    MacroscopicCoherenceBoundaryReadout Bool where
  firstBranch := false
  secondBranch := true
  firstBranchWeight := 1 / 2
  secondBranchWeight := 1 / 2
  interbranchCoherenceMagnitude := 0
  operationalInterferenceThreshold := 1 / 1000
  initialSelectedStatePurity := 1
  finalSelectedStatePurity := 1 / 2
  reducedPointerPurity := 1 / 2
  statisticalMixtureTransitionCount := 1
  statisticalMixtureResidual := 0
  selectedBranchCount := 1
  selectedBranch := false
  branchSelectionResidual := 0

noncomputable def statisticalMixtureWithoutSelectedBranch :
    MacroscopicCoherenceBoundaryReadout Bool :=
  { localizedStatisticalMixtureReadout with selectedBranchCount := 0 }

theorem established_suppression_does_not_imply_statistical_mixture :
    completedContext.EstablishedMacroscopicCoherenceSuppressionAt
        completedContext.calculationModel /\
      MacroscopicCoherenceSuppressionModel.MatchesSuppressionModelAt
          environmentallyDecoupledPureReadout
          completedContext.calculationModel /\
        environmentallyDecoupledPureReadout.HasDiagonalReducedPointerDescriptionAt /\
          environmentallyDecoupledPureReadout.HasGloballyPureSelectedStateAt /\
            ¬environmentallyDecoupledPureReadout.HasDynamicallyProducedStatisticalMixtureAt := by
  refine ⟨completed_suppression_result, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [MacroscopicCoherenceSuppressionModel.MatchesSuppressionModelAt,
      MacroscopicCoherenceBoundaryReadout.HasWeightedBranchPairAt,
      MacroscopicCoherenceBoundaryReadout.HasOperationallySuppressedCoherenceAt,
      MacroscopicCoherenceBoundaryReadout.HasDiagonalReducedPointerDescriptionAt,
      MacroscopicCoherenceBoundaryReadout.HasGloballyPureSelectedStateAt,
      MacroscopicCoherenceBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt,
      environmentallyDecoupledPureReadout, completedContext, calculationModel,
      calculationModelAt]

theorem established_suppression_does_not_select_one_branch :
    completedContext.EstablishedMacroscopicCoherenceSuppressionAt
        completedContext.calculationModel /\
      MacroscopicCoherenceSuppressionModel.MatchesSuppressionModelAt
          environmentallyDecoupledPureReadout
          completedContext.calculationModel /\
        environmentallyDecoupledPureReadout.HasDiagonalReducedPointerDescriptionAt /\
          ¬environmentallyDecoupledPureReadout.HasOneActualizedBranchAt := by
  refine ⟨completed_suppression_result, ?_, ?_, ?_⟩
  all_goals
    norm_num [MacroscopicCoherenceSuppressionModel.MatchesSuppressionModelAt,
      MacroscopicCoherenceBoundaryReadout.HasWeightedBranchPairAt,
      MacroscopicCoherenceBoundaryReadout.HasOperationallySuppressedCoherenceAt,
      MacroscopicCoherenceBoundaryReadout.HasDiagonalReducedPointerDescriptionAt,
      MacroscopicCoherenceBoundaryReadout.HasOneActualizedBranchAt,
      environmentallyDecoupledPureReadout, completedContext, calculationModel,
      calculationModelAt]

theorem localization_readout_realizes_mixture_and_selected_branch :
    completedContext.EstablishedMacroscopicCoherenceSuppressionAt
        completedContext.calculationModel /\
      MacroscopicCoherenceSuppressionModel.MatchesSuppressionModelAt
          localizedStatisticalMixtureReadout
          completedContext.calculationModel /\
        localizedStatisticalMixtureReadout.HasDiagonalReducedPointerDescriptionAt /\
          localizedStatisticalMixtureReadout.HasDynamicallyProducedStatisticalMixtureAt /\
            localizedStatisticalMixtureReadout.HasOneActualizedBranchAt := by
  refine ⟨completed_suppression_result, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [MacroscopicCoherenceSuppressionModel.MatchesSuppressionModelAt,
      MacroscopicCoherenceBoundaryReadout.HasWeightedBranchPairAt,
      MacroscopicCoherenceBoundaryReadout.HasOperationallySuppressedCoherenceAt,
      MacroscopicCoherenceBoundaryReadout.HasDiagonalReducedPointerDescriptionAt,
      MacroscopicCoherenceBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt,
      MacroscopicCoherenceBoundaryReadout.HasOneActualizedBranchAt,
      localizedStatisticalMixtureReadout, completedContext, calculationModel,
      calculationModelAt]

theorem dynamically_produced_mixture_does_not_select_one_branch :
    statisticalMixtureWithoutSelectedBranch.HasDynamicallyProducedStatisticalMixtureAt /\
      ¬statisticalMixtureWithoutSelectedBranch.HasOneActualizedBranchAt := by
  norm_num [MacroscopicCoherenceBoundaryReadout.HasWeightedBranchPairAt,
    MacroscopicCoherenceBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt,
    MacroscopicCoherenceBoundaryReadout.HasOneActualizedBranchAt,
    statisticalMixtureWithoutSelectedBranch,
    localizedStatisticalMixtureReadout]

inductive TestTheory where
  | theory

inductive TestWorld where
  | world

def ungroundedInterpretation :
    MacroscopicCoherenceSuppressionInterpretation
      TestTheory TestWorld TestState Bool TestMechanism TestRegime where
  theoryUsesSuppressionModel := fun _ _ => False
  suppressionModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_suppression_does_not_supply_theory_model_grounding :
    completedContext.EstablishedMacroscopicCoherenceSuppressionAt
        completedContext.calculationModel /\
      ¬(completedContext.TheoryModelGroundingAt
        ungroundedInterpretation .theory .world
          completedContext.calculationModel) := by
  constructor
  · exact completed_suppression_result
  · intro grounding
    exact grounding.1.1.2.2

def claimsOnlyInterpretation :
    MacroscopicCoherenceSuppressionInterpretation
      TestTheory TestWorld TestState Bool TestMechanism TestRegime where
  theoryUsesSuppressionModel := fun _ _ => True
  suppressionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithBranchPairSetup :
    setupWithoutSuppression.TheoryModelGroundingAt
      claimsOnlyInterpretation .theory .world
        setupWithoutSuppression.calculationModel := by
  apply setupWithoutSuppression.theory_model_inputs_establish_grounding
      claimsOnlyInterpretation
  · exact macroscopic_setup_does_not_imply_coherence_suppression.1
  · trivial
  · trivial
  · intro _claim _claimHolds
    trivial
  · intro _claim _claimHolds
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    setupWithoutSuppression.TheoryModelGroundingAt
        claimsOnlyInterpretation .theory .world
          setupWithoutSuppression.calculationModel /\
      ¬(setupWithoutSuppression
        |>.MacroscopicCoherenceSuppressionRouteApplicableAt
          setupWithoutSuppression.calculationModel) := by
  refine ⟨groundingWithBranchPairSetup, ?_⟩
  · intro route
    exact route.2.1 route.1.2

theorem branch_pair_setup_can_ground_without_coherence_suppression_output :
    setupWithoutSuppression.TheoryModelGroundingAt
        claimsOnlyInterpretation .theory .world
          setupWithoutSuppression.calculationModel /\
      setupWithoutSuppression.MacroscopicBranchPairSetupAt
          setupWithoutSuppression.calculationModel /\
        ¬(setupWithoutSuppression.calculationModel
          |>.NonvacuousMacroscopicCoherenceSuppressionAt) /\
          ¬(setupWithoutSuppression
            |>.EstablishedMacroscopicCoherenceSuppressionAt
              setupWithoutSuppression.calculationModel) := by
  have selectedSetup :=
    macroscopic_setup_does_not_imply_coherence_suppression.1
  have noOutput :
      ¬(setupWithoutSuppression.calculationModel
        |>.NonvacuousMacroscopicCoherenceSuppressionAt) := by
    intro output
    exact output.2.2.2.2.2.1
  refine ⟨groundingWithBranchPairSetup, selectedSetup, noOutput, ?_⟩
  intro established
  exact noOutput
    (setupWithoutSuppression
      |>.established_suppression_exhibits_nonvacuous_macroscopic_coherence_suppression
        established)

def outputsWithoutBranchPairSetup :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun _ _ _ => False
  macroscopicallyDistinct := fun _ _ _ => True
  mechanismActsOnPair := fun _ _ _ _ _ => True
  interbranchCoherenceSuppressed := fun _ _ _ _ => True
  interferenceUnavailable := fun _ _ _ => True

theorem suppression_outputs_without_branch_pair_setup_cannot_ground :
    outputsWithoutBranchPairSetup.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        outputsWithoutBranchPairSetup.calculationModel /\
      (outputsWithoutBranchPairSetup.calculationModel
          |>.interbranchCoherenceSuppressed
            .selected false true .macroscopic) /\
        (outputsWithoutBranchPairSetup.calculationModel
            |>.interferenceUnavailable false true .macroscopic) /\
          ¬outputsWithoutBranchPairSetup.MacroscopicBranchPairSetupAt
              outputsWithoutBranchPairSetup.calculationModel /\
            ¬outputsWithoutBranchPairSetup.TheoryModelGroundingAt
              claimsOnlyInterpretation .theory .world
                outputsWithoutBranchPairSetup.calculationModel := by
  have noSetup :
      ¬outputsWithoutBranchPairSetup.MacroscopicBranchPairSetupAt
        outputsWithoutBranchPairSetup.calculationModel := by
    intro setup
    exact setup.2.2.1
  refine ⟨rfl, trivial, trivial, noSetup, ?_⟩
  intro grounding
  exact noSetup
    (outputsWithoutBranchPairSetup
      |>.theory_model_grounding_exposes_macroscopic_branch_pair_setup
        claimsOnlyInterpretation grounding)

theorem theory_and_world_claims_do_not_reconstruct_suppression_route :
    (forall claim,
      claimsOnlyInterpretation.theoryClaim
          .theory vacuousCalculationAndBridge.calculationModel claim /\
        claimsOnlyInterpretation.physicalClaim
          .world vacuousCalculationAndBridge.calculationModel claim) /\
      ¬(vacuousCalculationAndBridge
        |>.MacroscopicCoherenceSuppressionRouteApplicableAt
          vacuousCalculationAndBridge.calculationModel) := by
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · intro route
    exact route.1.2.2.1

/-- A context whose ten model components can all be varied observably. -/
def retainedContext :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun _ _ _ => True
  macroscopicallyDistinct := fun _ _ _ => True
  mechanismActsOnPair := fun _ _ _ _ _ => True
  interbranchCoherenceSuppressed := fun _ _ _ _ => True
  interferenceUnavailable := fun _ _ _ => True

def retainedModel := retainedContext.calculationModel

def changedStateModel :=
  { retainedModel with state := TestState.other }

def changedFirstBranchModel :=
  { retainedModel with firstBranch := true }

def changedSecondBranchModel :=
  { retainedModel with secondBranch := false }

def changedMechanismModel :=
  { retainedModel with mechanism := TestMechanism.other }

def changedRegimeModel :=
  { retainedModel with regime := TestRegime.other }

def changedContainsBranchModel :=
  { retainedModel with containsBranch := fun _ _ _ => False }

def changedMacroscopicDistinctnessModel :=
  { retainedModel with macroscopicallyDistinct := fun _ _ _ => False }

def changedMechanismActionModel :=
  { retainedModel with mechanismActsOnPair := fun _ _ _ _ _ => False }

def changedCoherenceSuppressionModel :=
  { retainedModel with
      interbranchCoherenceSuppressed := fun _ _ _ _ => False }

def changedInterferenceAvailabilityModel :=
  { retainedModel with interferenceUnavailable := fun _ _ _ => False }

theorem all_ten_macroscopic_coherence_suppression_model_components_are_observable :
    retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        retainedModel /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedStateModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedFirstBranchModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedSecondBranchModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedMechanismModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedRegimeModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedContainsBranchModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedMacroscopicDistinctnessModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedMechanismActionModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedCoherenceSuppressionModel) /\
      ¬(retainedContext.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        changedInterferenceAvailabilityModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg
      (fun model => model.state) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.firstBranch) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.secondBranch) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.mechanism) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.regime) selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model =>
        model.containsBranch TestState.selected false TestRegime.macroscopic)
          selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.macroscopicallyDistinct false true TestRegime.macroscopic)
          selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.mechanismActsOnPair TestMechanism.interaction
          TestState.selected false true TestRegime.macroscopic) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.interbranchCoherenceSuppressed
          TestState.selected false true TestRegime.macroscopic) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.interferenceUnavailable false true TestRegime.macroscopic)
          selected
    change False = True at changed
    exact Eq.mpr changed trivial

/--
A source-shaped finite witness for the shared route. Each relation is true
only at the selected branch pair, mechanism, state, and regime used by Zeh's
environmental decoupling and GRW's amplified localization routes.
-/
def directActivityContext :
    MacroscopicCoherenceSuppressionContext
      TestState Bool TestMechanism TestRegime where
  selectedState := .selected
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedMechanism := .interaction
  selectedRegime := .macroscopic
  containsBranch := fun state _branch regime =>
    state = .selected /\ regime = .macroscopic
  macroscopicallyDistinct := fun first second regime =>
    first = false /\ second = true /\ regime = .macroscopic
  mechanismActsOnPair := fun mechanism state first second regime =>
    mechanism = .interaction /\ state = .selected /\ first = false /\
      second = true /\ regime = .macroscopic
  interbranchCoherenceSuppressed := fun state first second regime =>
    state = .selected /\ first = false /\ second = true /\
      regime = .macroscopic
  interferenceUnavailable := fun first second regime =>
    first = false /\ second = true /\ regime = .macroscopic

def directActivityModel := directActivityContext.calculationModel

inductive SelectedMacroscopicCoherenceSuppressionIndex where
  | state
  | firstBranch
  | secondBranch
  | mechanism
  | regime
deriving DecidableEq, Repr

def mutateSelectedMacroscopicCoherenceSuppressionIndex :
    SelectedMacroscopicCoherenceSuppressionIndex ->
      MacroscopicCoherenceSuppressionModel
        TestState Bool TestMechanism TestRegime
  | .state => { directActivityModel with state := .other }
  | .firstBranch => { directActivityModel with firstBranch := true }
  | .secondBranch => { directActivityModel with secondBranch := false }
  | .mechanism => { directActivityModel with mechanism := .other }
  | .regime => { directActivityModel with regime := .other }

inductive MacroscopicCoherenceSuppressionRetainedFamily where
  | containsBranch
  | macroscopicallyDistinct
  | mechanismActsOnPair
  | interbranchCoherenceSuppressed
  | interferenceUnavailable
deriving DecidableEq, Repr

def mutateMacroscopicCoherenceSuppressionRetainedFamily :
    MacroscopicCoherenceSuppressionRetainedFamily ->
      MacroscopicCoherenceSuppressionModel
        TestState Bool TestMechanism TestRegime
  | .containsBranch =>
      { directActivityModel with containsBranch := fun _ _ _ => False }
  | .macroscopicallyDistinct =>
      { directActivityModel with
          macroscopicallyDistinct := fun _ _ _ => False }
  | .mechanismActsOnPair =>
      { directActivityModel with
          mechanismActsOnPair := fun _ _ _ _ _ => False }
  | .interbranchCoherenceSuppressed =>
      { directActivityModel with
          interbranchCoherenceSuppressed := fun _ _ _ _ => False }
  | .interferenceUnavailable =>
      { directActivityModel with
          interferenceUnavailable := fun _ _ _ => False }

theorem
    direct_activity_model_has_nonvacuous_macroscopic_coherence_suppression :
    directActivityModel.NonvacuousMacroscopicCoherenceSuppressionAt := by
  simp [MacroscopicCoherenceSuppressionModel.NonvacuousMacroscopicCoherenceSuppressionAt,
    directActivityModel, directActivityContext, calculationModel,
    calculationModelAt]

theorem
    all_five_selected_indices_directly_change_nonvacuous_macroscopic_coherence_suppression :
    forall index : SelectedMacroscopicCoherenceSuppressionIndex,
      directActivityModel.NonvacuousMacroscopicCoherenceSuppressionAt /\
        ¬((mutateSelectedMacroscopicCoherenceSuppressionIndex index)
          |>.NonvacuousMacroscopicCoherenceSuppressionAt) := by
  intro index
  cases index <;>
    simp [MacroscopicCoherenceSuppressionModel.NonvacuousMacroscopicCoherenceSuppressionAt,
      mutateSelectedMacroscopicCoherenceSuppressionIndex,
      directActivityModel, directActivityContext, calculationModel,
      calculationModelAt]

theorem
    all_five_relation_families_directly_change_nonvacuous_macroscopic_coherence_suppression :
    forall family : MacroscopicCoherenceSuppressionRetainedFamily,
      directActivityModel.NonvacuousMacroscopicCoherenceSuppressionAt /\
        ¬((mutateMacroscopicCoherenceSuppressionRetainedFamily family)
          |>.NonvacuousMacroscopicCoherenceSuppressionAt) := by
  intro family
  cases family <;>
    simp [MacroscopicCoherenceSuppressionModel.NonvacuousMacroscopicCoherenceSuppressionAt,
      mutateMacroscopicCoherenceSuppressionRetainedFamily,
      directActivityModel, directActivityContext, calculationModel,
      calculationModelAt]

inductive PhysicalCoherenceState where
  | universallyPureEnvironmentEntangledPointerState
  | environmentalReducedPointerMixtureComparator
  | objectivelyLocalizedNonselectivePointerEnsemble
deriving DecidableEq, Repr

inductive PhysicalCoherenceBranch where
  | environmentCorrelatedFirstPointerBranch
  | environmentCorrelatedSecondPointerBranch
  | stochasticLocalizationFirstPointerBranch
  | stochasticLocalizationSecondPointerBranch
deriving DecidableEq, Repr

inductive PhysicalCoherenceMechanism where
  | universalUnitaryEnvironmentalEntanglement
  | constituentPoissonianSpontaneousLocalization
deriving DecidableEq, Repr

inductive PhysicalCoherenceRegime where
  | denseSpectrumUniversalEnvironmentalBranchDecoupling
  | amplifiedObjectiveMacroscopicLocalization
  | rareObjectiveMicroscopicLocalization
deriving DecidableEq, Repr

inductive PhysicalCoherenceDynamics where
  | universalLinearSchrodingerEvolution
  | stochasticNonHamiltonianLocalizationEvolution
deriving DecidableEq, Repr

inductive PhysicalCoherenceSourceBridge where
  | universalLinearMeasurementCorrelatesPointerBranches
  | denseMacroscopicSpectrumMakesEnvironmentalInteractionEffective
  | equationNineCorrelatesDistinctEnvironmentRecords
  | decayingInterbranchHamiltonianMatrixElement
  | rarePoissonianConstituentLocalization
  | macroscopicPointerSeparationExceedsLocalizationLength
  | constituentCountAmplifiesMacroscopicLocalizationRate
  | tracePreservingNonselectiveLocalizationMasterEquation
  | individualStochasticHistoryRealizesOnePointerOutcome
  | positiveNonHamiltonianLocalizationEnergyIncrease
deriving DecidableEq, Repr

inductive PhysicalCoherenceRate where
  | environmentalBranchDecouplingRate
  | rareElementaryConstituentLocalizationRate
  | amplifiedManyConstituentPointerDecorrelationRate
deriving DecidableEq, Repr

inductive PhysicalCoherenceEnergyStatus where
  | sourceDoesNotAssessEnergyBalance
  | positiveLocalizationHeating
  | exactEnergyConservation
deriving DecidableEq, Repr

inductive PhysicalCoherenceMeasurement where
  | localPointerPositionMeasurement
  | hypotheticalGlobalBranchRecoherenceMeasurement
deriving DecidableEq, Repr

inductive PhysicalCoherenceMeasurementOutcome where
  | firstPointerPosition
  | secondPointerPosition
  | constructiveInterferenceFringe
deriving DecidableEq, Repr

inductive PhysicalCoherenceRealization where
  | universalUncollapsedEnvironmentalHistory
  | nonselectiveStochasticPointerEnsembleHistory
  | firstIndividualLocalizedPointerHistory
  | secondIndividualLocalizedPointerHistory
deriving DecidableEq, Repr

def physicalCoherenceDynamicsAt :
    PhysicalCoherenceMechanism → PhysicalCoherenceDynamics → Prop
  | .universalUnitaryEnvironmentalEntanglement,
      .universalLinearSchrodingerEvolution => True
  | .constituentPoissonianSpontaneousLocalization,
      .stochasticNonHamiltonianLocalizationEvolution => True
  | _, _ => False

def physicalCoherenceSourceBridgeAt :
    PhysicalCoherenceMechanism → PhysicalCoherenceSourceBridge → Prop
  | .universalUnitaryEnvironmentalEntanglement,
      .universalLinearMeasurementCorrelatesPointerBranches => True
  | .universalUnitaryEnvironmentalEntanglement,
      .denseMacroscopicSpectrumMakesEnvironmentalInteractionEffective => True
  | .universalUnitaryEnvironmentalEntanglement,
      .equationNineCorrelatesDistinctEnvironmentRecords => True
  | .universalUnitaryEnvironmentalEntanglement,
      .decayingInterbranchHamiltonianMatrixElement => True
  | .constituentPoissonianSpontaneousLocalization,
      .rarePoissonianConstituentLocalization => True
  | .constituentPoissonianSpontaneousLocalization,
      .macroscopicPointerSeparationExceedsLocalizationLength => True
  | .constituentPoissonianSpontaneousLocalization,
      .constituentCountAmplifiesMacroscopicLocalizationRate => True
  | .constituentPoissonianSpontaneousLocalization,
      .tracePreservingNonselectiveLocalizationMasterEquation => True
  | .constituentPoissonianSpontaneousLocalization,
      .individualStochasticHistoryRealizesOnePointerOutcome => True
  | .constituentPoissonianSpontaneousLocalization,
      .positiveNonHamiltonianLocalizationEnergyIncrease => True
  | _, _ => False

def physicalCoherenceAmplifiedLocalizationRateAt :
    PhysicalCoherenceMechanism → PhysicalCoherenceRate →
      PhysicalCoherenceRate → Prop
  | .constituentPoissonianSpontaneousLocalization,
      .rareElementaryConstituentLocalizationRate,
      .amplifiedManyConstituentPointerDecorrelationRate => True
  | _, _, _ => False

def physicalCoherenceEnergyStatusAt :
    PhysicalCoherenceMechanism → PhysicalCoherenceEnergyStatus
  | .universalUnitaryEnvironmentalEntanglement =>
      .sourceDoesNotAssessEnergyBalance
  | .constituentPoissonianSpontaneousLocalization =>
      .positiveLocalizationHeating

def physicalZehEnvironmentalCoherenceContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime where
  selectedState := .universallyPureEnvironmentEntangledPointerState
  selectedFirstBranch := .environmentCorrelatedFirstPointerBranch
  selectedSecondBranch := .environmentCorrelatedSecondPointerBranch
  selectedMechanism := .universalUnitaryEnvironmentalEntanglement
  selectedRegime := .denseSpectrumUniversalEnvironmentalBranchDecoupling
  containsBranch := fun state branch regime =>
    match state, branch, regime with
    | .universallyPureEnvironmentEntangledPointerState,
        .environmentCorrelatedFirstPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
    | .universallyPureEnvironmentEntangledPointerState,
        .environmentCorrelatedSecondPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
    | .objectivelyLocalizedNonselectivePointerEnsemble,
        .stochasticLocalizationFirstPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization => True
    | .objectivelyLocalizedNonselectivePointerEnsemble,
        .stochasticLocalizationSecondPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization => True
    | _, _, _ => False
  macroscopicallyDistinct := fun first second regime =>
    match first, second, regime with
    | .environmentCorrelatedFirstPointerBranch,
        .environmentCorrelatedSecondPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
    | .stochasticLocalizationFirstPointerBranch,
        .stochasticLocalizationSecondPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization =>
          physicalCoherenceSourceBridgeAt
            .constituentPoissonianSpontaneousLocalization
              .macroscopicPointerSeparationExceedsLocalizationLength
    | _, _, _ => False
  mechanismActsOnPair := fun mechanism state first second regime =>
    match mechanism, state, first, second, regime with
    | .universalUnitaryEnvironmentalEntanglement,
        .universallyPureEnvironmentEntangledPointerState,
        .environmentCorrelatedFirstPointerBranch,
        .environmentCorrelatedSecondPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling =>
          physicalCoherenceSourceBridgeAt mechanism
              .universalLinearMeasurementCorrelatesPointerBranches ∧
            physicalCoherenceSourceBridgeAt mechanism
                .denseMacroscopicSpectrumMakesEnvironmentalInteractionEffective ∧
              physicalCoherenceSourceBridgeAt mechanism
                .equationNineCorrelatesDistinctEnvironmentRecords
    | .constituentPoissonianSpontaneousLocalization,
        .objectivelyLocalizedNonselectivePointerEnsemble,
        .stochasticLocalizationFirstPointerBranch,
        .stochasticLocalizationSecondPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization =>
          physicalCoherenceSourceBridgeAt mechanism
              .rarePoissonianConstituentLocalization ∧
            physicalCoherenceSourceBridgeAt mechanism
                .constituentCountAmplifiesMacroscopicLocalizationRate ∧
              physicalCoherenceAmplifiedLocalizationRateAt mechanism
                .rareElementaryConstituentLocalizationRate
                  .amplifiedManyConstituentPointerDecorrelationRate
    | _, _, _, _, _ => False
  interbranchCoherenceSuppressed := fun state first second regime =>
    match state, first, second, regime with
    | .universallyPureEnvironmentEntangledPointerState,
        .environmentCorrelatedFirstPointerBranch,
        .environmentCorrelatedSecondPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling =>
          physicalCoherenceSourceBridgeAt
              .universalUnitaryEnvironmentalEntanglement
                .decayingInterbranchHamiltonianMatrixElement
    | .objectivelyLocalizedNonselectivePointerEnsemble,
        .stochasticLocalizationFirstPointerBranch,
        .stochasticLocalizationSecondPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization =>
          physicalCoherenceSourceBridgeAt
              .constituentPoissonianSpontaneousLocalization
                .tracePreservingNonselectiveLocalizationMasterEquation ∧
            physicalCoherenceAmplifiedLocalizationRateAt
              .constituentPoissonianSpontaneousLocalization
                .rareElementaryConstituentLocalizationRate
                  .amplifiedManyConstituentPointerDecorrelationRate
    | _, _, _, _ => False
  interferenceUnavailable := fun first second regime =>
    match first, second, regime with
    | .environmentCorrelatedFirstPointerBranch,
        .environmentCorrelatedSecondPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling =>
          physicalCoherenceSourceBridgeAt
              .universalUnitaryEnvironmentalEntanglement
                .equationNineCorrelatesDistinctEnvironmentRecords
    | .stochasticLocalizationFirstPointerBranch,
        .stochasticLocalizationSecondPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization =>
          physicalCoherenceSourceBridgeAt
              .constituentPoissonianSpontaneousLocalization
                .tracePreservingNonselectiveLocalizationMasterEquation
    | _, _, _ => False

def physicalZehEnvironmentalCoherenceModel :=
  physicalZehEnvironmentalCoherenceContext.calculationModel

def physicalZehWithoutDenseMacroscopicSpectrumContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalZehEnvironmentalCoherenceContext with
    mechanismActsOnPair := fun mechanism _state _first _second _regime =>
      physicalCoherenceSourceBridgeAt mechanism
        .constituentCountAmplifiesMacroscopicLocalizationRate }

def physicalZehWithoutDenseMacroscopicSpectrumModel :=
  physicalZehWithoutDenseMacroscopicSpectrumContext.calculationModel

def physicalZehWithoutDistinctEnvironmentRecordsContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalZehEnvironmentalCoherenceContext with
    mechanismActsOnPair := fun mechanism _state _first _second _regime =>
      physicalCoherenceSourceBridgeAt mechanism
        .tracePreservingNonselectiveLocalizationMasterEquation }

def physicalZehWithoutDistinctEnvironmentRecordsModel :=
  physicalZehWithoutDistinctEnvironmentRecordsContext.calculationModel

def physicalZehWithoutInterbranchHamiltonianDecayContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalZehEnvironmentalCoherenceContext with
    interbranchCoherenceSuppressed := fun state _first _second _regime =>
      state = .objectivelyLocalizedNonselectivePointerEnsemble }

def physicalZehWithoutInterbranchHamiltonianDecayModel :=
  physicalZehWithoutInterbranchHamiltonianDecayContext.calculationModel

def physicalZehWithoutOperationalInterferenceBridgeContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalZehEnvironmentalCoherenceContext with
    interferenceUnavailable := fun first _second _regime =>
      first = .stochasticLocalizationFirstPointerBranch }

def physicalZehWithoutOperationalInterferenceBridgeModel :=
  physicalZehWithoutOperationalInterferenceBridgeContext.calculationModel

def physicalZehWithObjectiveLocalizationMechanismContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalZehEnvironmentalCoherenceContext with
    selectedMechanism := .constituentPoissonianSpontaneousLocalization }

def physicalZehWithObjectiveLocalizationMechanismModel :=
  physicalZehWithObjectiveLocalizationMechanismContext.calculationModel

def physicalZehWithCoincidentPointerBranchesContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalZehEnvironmentalCoherenceContext with
    selectedSecondBranch := .environmentCorrelatedFirstPointerBranch }

def physicalZehWithCoincidentPointerBranchesModel :=
  physicalZehWithCoincidentPointerBranchesContext.calculationModel

def physicalGrwObjectiveLocalizationCoherenceContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalZehEnvironmentalCoherenceContext with
    selectedState := .objectivelyLocalizedNonselectivePointerEnsemble
    selectedFirstBranch := .stochasticLocalizationFirstPointerBranch
    selectedSecondBranch := .stochasticLocalizationSecondPointerBranch
    selectedMechanism := .constituentPoissonianSpontaneousLocalization
    selectedRegime := .amplifiedObjectiveMacroscopicLocalization }

def physicalGrwObjectiveLocalizationCoherenceModel :=
  physicalGrwObjectiveLocalizationCoherenceContext.calculationModel

def physicalGrwWithoutConstituentLocalizationContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalGrwObjectiveLocalizationCoherenceContext with
    mechanismActsOnPair := fun mechanism _state _first _second _regime =>
      physicalCoherenceSourceBridgeAt mechanism
        .denseMacroscopicSpectrumMakesEnvironmentalInteractionEffective }

def physicalGrwWithoutConstituentLocalizationModel :=
  physicalGrwWithoutConstituentLocalizationContext.calculationModel

def physicalGrwWithoutConstituentRateAmplificationContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalGrwObjectiveLocalizationCoherenceContext with
    mechanismActsOnPair := fun mechanism _state _first _second _regime =>
      physicalCoherenceAmplifiedLocalizationRateAt mechanism
        .environmentalBranchDecouplingRate
          .amplifiedManyConstituentPointerDecorrelationRate }

def physicalGrwWithoutConstituentRateAmplificationModel :=
  physicalGrwWithoutConstituentRateAmplificationContext.calculationModel

def physicalGrwWithoutMacroscopicBranchSeparationContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalGrwObjectiveLocalizationCoherenceContext with
    macroscopicallyDistinct := fun first second _regime =>
      first = .environmentCorrelatedFirstPointerBranch ∧
        second = .environmentCorrelatedSecondPointerBranch }

def physicalGrwWithoutMacroscopicBranchSeparationModel :=
  physicalGrwWithoutMacroscopicBranchSeparationContext.calculationModel

def physicalGrwWithoutNonselectiveMasterEquationContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalGrwObjectiveLocalizationCoherenceContext with
    interbranchCoherenceSuppressed := fun state _first _second _regime =>
      state = .universallyPureEnvironmentEntangledPointerState }

def physicalGrwWithoutNonselectiveMasterEquationModel :=
  physicalGrwWithoutNonselectiveMasterEquationContext.calculationModel

def physicalGrwWithoutOperationalInterferenceBridgeContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalGrwObjectiveLocalizationCoherenceContext with
    interferenceUnavailable := fun first _second _regime =>
      first = .environmentCorrelatedFirstPointerBranch }

def physicalGrwWithoutOperationalInterferenceBridgeModel :=
  physicalGrwWithoutOperationalInterferenceBridgeContext.calculationModel

def physicalGrwWithEnvironmentalUnitaryMechanismContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalGrwObjectiveLocalizationCoherenceContext with
    selectedMechanism := .universalUnitaryEnvironmentalEntanglement }

def physicalGrwWithEnvironmentalUnitaryMechanismModel :=
  physicalGrwWithEnvironmentalUnitaryMechanismContext.calculationModel

def physicalGrwMicroscopicRateMislabeledMacroscopicContext :
    MacroscopicCoherenceSuppressionContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMechanism PhysicalCoherenceRegime :=
  { physicalGrwObjectiveLocalizationCoherenceContext with
    selectedRegime := .rareObjectiveMicroscopicLocalization }

def physicalGrwMicroscopicRateMislabeledMacroscopicModel :=
  physicalGrwMicroscopicRateMislabeledMacroscopicContext.calculationModel

noncomputable def physicalZehPureEnvironmentalBoundaryReadout :
    MacroscopicCoherenceBoundaryReadout PhysicalCoherenceBranch where
  firstBranch := .environmentCorrelatedFirstPointerBranch
  secondBranch := .environmentCorrelatedSecondPointerBranch
  firstBranchWeight := 1 / 2
  secondBranchWeight := 1 / 2
  interbranchCoherenceMagnitude := 0
  operationalInterferenceThreshold := 1 / 1000
  initialSelectedStatePurity := 1
  finalSelectedStatePurity := 1
  reducedPointerPurity := 1 / 2
  statisticalMixtureTransitionCount := 0
  statisticalMixtureResidual := 0
  selectedBranchCount := 0
  selectedBranch := .environmentCorrelatedFirstPointerBranch
  branchSelectionResidual := 0

noncomputable def physicalGrwNonselectiveLocalizedMixtureReadout :
    MacroscopicCoherenceBoundaryReadout PhysicalCoherenceBranch where
  firstBranch := .stochasticLocalizationFirstPointerBranch
  secondBranch := .stochasticLocalizationSecondPointerBranch
  firstBranchWeight := 1 / 2
  secondBranchWeight := 1 / 2
  interbranchCoherenceMagnitude := 0
  operationalInterferenceThreshold := 1 / 1000
  initialSelectedStatePurity := 1
  finalSelectedStatePurity := 1 / 2
  reducedPointerPurity := 1 / 2
  statisticalMixtureTransitionCount := 1
  statisticalMixtureResidual := 0
  selectedBranchCount := 0
  selectedBranch := .stochasticLocalizationFirstPointerBranch
  branchSelectionResidual := 0

def physicalCoherencePredictionContext :
    CoherenceContext
      PhysicalCoherenceState PhysicalCoherenceBranch
        PhysicalCoherenceMeasurement PhysicalCoherenceMeasurementOutcome
          PhysicalCoherenceRegime where
  predictions :=
    { predicts := fun state measurement outcome regime =>
        match state, measurement, outcome, regime with
        | .universallyPureEnvironmentEntangledPointerState,
            .localPointerPositionMeasurement, .firstPointerPosition,
            .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
        | .universallyPureEnvironmentEntangledPointerState,
            .localPointerPositionMeasurement, .secondPointerPosition,
            .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
        | .environmentalReducedPointerMixtureComparator,
            .localPointerPositionMeasurement, .firstPointerPosition,
            .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
        | .environmentalReducedPointerMixtureComparator,
            .localPointerPositionMeasurement, .secondPointerPosition,
            .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
        | .universallyPureEnvironmentEntangledPointerState,
            .hypotheticalGlobalBranchRecoherenceMeasurement,
            .constructiveInterferenceFringe,
            .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
        | _, _, _, _ => False }
  coherentCombination := fun state first second =>
    state = .universallyPureEnvironmentEntangledPointerState ∧
      first = .environmentCorrelatedFirstPointerBranch ∧
        second = .environmentCorrelatedSecondPointerBranch
  statisticalMixture := fun state first second =>
    state = .environmentalReducedPointerMixtureComparator ∧
      first = .environmentCorrelatedFirstPointerBranch ∧
        second = .environmentCorrelatedSecondPointerBranch

def physicalCoherenceLocalPointerSector : PhysicalCoherenceMeasurement → Prop
  | .localPointerPositionMeasurement => True
  | .hypotheticalGlobalBranchRecoherenceMeasurement => False

def physicalCoherenceGlobalRecoherenceSector :
    PhysicalCoherenceMeasurement → Prop
  | .localPointerPositionMeasurement => False
  | .hypotheticalGlobalBranchRecoherenceMeasurement => True

def physicalCoherenceMeasurementAccessibleAt :
    PhysicalCoherenceMeasurement → PhysicalCoherenceRegime → Prop
  | .localPointerPositionMeasurement,
      .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
  | .localPointerPositionMeasurement,
      .amplifiedObjectiveMacroscopicLocalization => True
  | _, _ => False

def physicalCoherenceOutcomeActualizationContext :
    OutcomeActualizationContext
      PhysicalCoherenceState PhysicalCoherenceBranch PhysicalCoherenceMechanism
        PhysicalCoherenceRealization PhysicalCoherenceRegime where
  possibleOutcome := fun state branch regime =>
    match state, branch, regime with
    | .universallyPureEnvironmentEntangledPointerState,
        .environmentCorrelatedFirstPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
    | .universallyPureEnvironmentEntangledPointerState,
        .environmentCorrelatedSecondPointerBranch,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
    | .objectivelyLocalizedNonselectivePointerEnsemble,
        .stochasticLocalizationFirstPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization => True
    | .objectivelyLocalizedNonselectivePointerEnsemble,
        .stochasticLocalizationSecondPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization => True
    | _, _, _ => False
  realizesMechanism := fun realization state mechanism regime =>
    match realization, state, mechanism, regime with
    | .universalUncollapsedEnvironmentalHistory,
        .universallyPureEnvironmentEntangledPointerState,
        .universalUnitaryEnvironmentalEntanglement,
        .denseSpectrumUniversalEnvironmentalBranchDecoupling => True
    | .nonselectiveStochasticPointerEnsembleHistory,
        .objectivelyLocalizedNonselectivePointerEnsemble,
        .constituentPoissonianSpontaneousLocalization,
        .amplifiedObjectiveMacroscopicLocalization => True
    | .firstIndividualLocalizedPointerHistory,
        .objectivelyLocalizedNonselectivePointerEnsemble,
        .constituentPoissonianSpontaneousLocalization,
        .amplifiedObjectiveMacroscopicLocalization =>
          physicalCoherenceSourceBridgeAt mechanism
            .individualStochasticHistoryRealizesOnePointerOutcome
    | .secondIndividualLocalizedPointerHistory,
        .objectivelyLocalizedNonselectivePointerEnsemble,
        .constituentPoissonianSpontaneousLocalization,
        .amplifiedObjectiveMacroscopicLocalization =>
          physicalCoherenceSourceBridgeAt mechanism
            .individualStochasticHistoryRealizesOnePointerOutcome
    | _, _, _, _ => False
  actualOutcomeIn := fun realization branch regime =>
    match realization, branch, regime with
    | .firstIndividualLocalizedPointerHistory,
        .stochasticLocalizationFirstPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization => True
    | .secondIndividualLocalizedPointerHistory,
        .stochasticLocalizationSecondPointerBranch,
        .amplifiedObjectiveMacroscopicLocalization => True
    | _, _, _ => False

theorem
    local_pointer_equivalence_does_not_erase_global_branch_coherence :
    physicalCoherencePredictionContext.PredictionEquivalentIn
        .universallyPureEnvironmentEntangledPointerState
          .environmentalReducedPointerMixtureComparator
            .denseSpectrumUniversalEnvironmentalBranchDecoupling
              physicalCoherenceLocalPointerSector ∧
      physicalCoherencePredictionContext.InterferenceWitnessAgainst
          .universallyPureEnvironmentEntangledPointerState
            .environmentalReducedPointerMixtureComparator
              .environmentCorrelatedFirstPointerBranch
                .environmentCorrelatedSecondPointerBranch
                  .denseSpectrumUniversalEnvironmentalBranchDecoupling
                    physicalCoherenceGlobalRecoherenceSector ∧
        ¬physicalCoherenceMeasurementAccessibleAt
            .hypotheticalGlobalBranchRecoherenceMeasurement
              .denseSpectrumUniversalEnvironmentalBranchDecoupling := by
  refine ⟨?_, ?_, ?_⟩
  · intro measurement selected outcome
    cases measurement <;> cases outcome <;>
      simp [physicalCoherenceLocalPointerSector,
        physicalCoherencePredictionContext] at selected ⊢
  · exact
      ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
        ⟨.hypotheticalGlobalBranchRecoherenceMeasurement,
          .constructiveInterferenceFringe, trivial,
          Or.inl ⟨trivial, id⟩⟩⟩
  · exact id

theorem
    nonselective_localization_mixture_requires_individual_history_for_actual_outcome :
    ¬physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
        .universallyPureEnvironmentEntangledPointerState
          .universalUnitaryEnvironmentalEntanglement
            .universalUncollapsedEnvironmentalHistory
              .denseSpectrumUniversalEnvironmentalBranchDecoupling ∧
      ¬physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
          .objectivelyLocalizedNonselectivePointerEnsemble
            .constituentPoissonianSpontaneousLocalization
              .nonselectiveStochasticPointerEnsembleHistory
                .amplifiedObjectiveMacroscopicLocalization ∧
        physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
            .objectivelyLocalizedNonselectivePointerEnsemble
              .constituentPoissonianSpontaneousLocalization
                .firstIndividualLocalizedPointerHistory
                  .amplifiedObjectiveMacroscopicLocalization ∧
          physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
              .objectivelyLocalizedNonselectivePointerEnsemble
                .constituentPoissonianSpontaneousLocalization
                  .secondIndividualLocalizedPointerHistory
                    .amplifiedObjectiveMacroscopicLocalization := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_realized, outcome, _possible, actual, _unique⟩
    cases outcome <;> exact actual
  · rintro ⟨_realized, outcome, _possible, actual, _unique⟩
    cases outcome <;> exact actual
  · refine ⟨trivial, .stochasticLocalizationFirstPointerBranch,
      trivial, trivial, ?_⟩
    intro candidate actual
    cases candidate <;>
      simp [physicalCoherenceOutcomeActualizationContext] at actual ⊢
  · refine ⟨trivial, .stochasticLocalizationSecondPointerBranch,
      trivial, trivial, ?_⟩
    intro candidate actual
    cases candidate <;>
      simp [physicalCoherenceOutcomeActualizationContext] at actual ⊢

theorem
    macroscopic_coherence_distinguishes_unitary_environmental_branches_stochastic_localization_and_outcomes :
    physicalZehEnvironmentalCoherenceModel.state ≠
        physicalGrwObjectiveLocalizationCoherenceModel.state ∧
      physicalZehEnvironmentalCoherenceModel.firstBranch ≠
          physicalGrwObjectiveLocalizationCoherenceModel.firstBranch ∧
        physicalZehEnvironmentalCoherenceModel.secondBranch ≠
            physicalGrwObjectiveLocalizationCoherenceModel.secondBranch ∧
          physicalZehEnvironmentalCoherenceModel.mechanism ≠
              physicalGrwObjectiveLocalizationCoherenceModel.mechanism ∧
            physicalZehEnvironmentalCoherenceModel.regime ≠
                physicalGrwObjectiveLocalizationCoherenceModel.regime ∧
              physicalCoherenceDynamicsAt
                  .universalUnitaryEnvironmentalEntanglement
                    .universalLinearSchrodingerEvolution ∧
                ¬physicalCoherenceDynamicsAt
                    .universalUnitaryEnvironmentalEntanglement
                      .stochasticNonHamiltonianLocalizationEvolution ∧
                  physicalCoherenceDynamicsAt
                      .constituentPoissonianSpontaneousLocalization
                        .stochasticNonHamiltonianLocalizationEvolution ∧
                    ¬physicalCoherenceDynamicsAt
                        .constituentPoissonianSpontaneousLocalization
                          .universalLinearSchrodingerEvolution ∧
                      physicalCoherenceSourceBridgeAt
                          .universalUnitaryEnvironmentalEntanglement
                            .denseMacroscopicSpectrumMakesEnvironmentalInteractionEffective ∧
                        physicalCoherenceSourceBridgeAt
                            .universalUnitaryEnvironmentalEntanglement
                              .equationNineCorrelatesDistinctEnvironmentRecords ∧
                          physicalCoherenceSourceBridgeAt
                              .universalUnitaryEnvironmentalEntanglement
                                .decayingInterbranchHamiltonianMatrixElement ∧
                            ¬physicalCoherenceSourceBridgeAt
                                .universalUnitaryEnvironmentalEntanglement
                                  .rarePoissonianConstituentLocalization ∧
                              physicalCoherenceSourceBridgeAt
                                  .constituentPoissonianSpontaneousLocalization
                                    .rarePoissonianConstituentLocalization ∧
                                physicalCoherenceSourceBridgeAt
                                    .constituentPoissonianSpontaneousLocalization
                                      .constituentCountAmplifiesMacroscopicLocalizationRate ∧
                                  physicalCoherenceSourceBridgeAt
                                      .constituentPoissonianSpontaneousLocalization
                                        .tracePreservingNonselectiveLocalizationMasterEquation ∧
                                    physicalCoherenceSourceBridgeAt
                                        .constituentPoissonianSpontaneousLocalization
                                          .individualStochasticHistoryRealizesOnePointerOutcome ∧
                                      physicalCoherenceAmplifiedLocalizationRateAt
                                          .constituentPoissonianSpontaneousLocalization
                                            .rareElementaryConstituentLocalizationRate
                                              .amplifiedManyConstituentPointerDecorrelationRate ∧
                                        ¬physicalCoherenceAmplifiedLocalizationRateAt
                                            .universalUnitaryEnvironmentalEntanglement
                                              .rareElementaryConstituentLocalizationRate
                                                .amplifiedManyConstituentPointerDecorrelationRate ∧
                                          physicalCoherenceEnergyStatusAt
                                              .universalUnitaryEnvironmentalEntanglement =
                                                .sourceDoesNotAssessEnergyBalance ∧
                                            physicalCoherenceEnergyStatusAt
                                                .constituentPoissonianSpontaneousLocalization =
                                                  .positiveLocalizationHeating ∧
                                              physicalCoherenceEnergyStatusAt
                                                  .constituentPoissonianSpontaneousLocalization ≠
                                                    .exactEnergyConservation ∧
                                                ¬physicalZehWithoutDenseMacroscopicSpectrumModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                  ¬physicalZehWithoutDistinctEnvironmentRecordsModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                    ¬physicalZehWithoutInterbranchHamiltonianDecayModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                      ¬physicalZehWithoutOperationalInterferenceBridgeModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                        ¬physicalZehWithObjectiveLocalizationMechanismModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                          ¬physicalZehWithCoincidentPointerBranchesModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                            ¬physicalGrwWithoutConstituentLocalizationModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                              ¬physicalGrwWithoutConstituentRateAmplificationModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                                ¬physicalGrwWithoutMacroscopicBranchSeparationModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                                  ¬physicalGrwWithoutNonselectiveMasterEquationModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                                    ¬physicalGrwWithoutOperationalInterferenceBridgeModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                                      ¬physicalGrwWithEnvironmentalUnitaryMechanismModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                                        ¬physicalGrwMicroscopicRateMislabeledMacroscopicModel.NonvacuousMacroscopicCoherenceSuppressionAt ∧
                                                                          physicalZehEnvironmentalCoherenceContext.EstablishedMacroscopicCoherenceSuppressionAt
                                                                              physicalZehEnvironmentalCoherenceModel ∧
                                                                            physicalGrwObjectiveLocalizationCoherenceContext.EstablishedMacroscopicCoherenceSuppressionAt
                                                                                physicalGrwObjectiveLocalizationCoherenceModel ∧
                                                                              physicalZehPureEnvironmentalBoundaryReadout.HasOperationallySuppressedCoherenceAt ∧
                                                                                physicalZehPureEnvironmentalBoundaryReadout.HasDiagonalReducedPointerDescriptionAt ∧
                                                                                  physicalZehPureEnvironmentalBoundaryReadout.HasGloballyPureSelectedStateAt ∧
                                                                                    ¬physicalZehPureEnvironmentalBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt ∧
                                                                                      ¬physicalZehPureEnvironmentalBoundaryReadout.HasOneActualizedBranchAt ∧
                                                                                        physicalGrwNonselectiveLocalizedMixtureReadout.HasOperationallySuppressedCoherenceAt ∧
                                                                                          physicalGrwNonselectiveLocalizedMixtureReadout.HasDynamicallyProducedStatisticalMixtureAt ∧
                                                                                            ¬physicalGrwNonselectiveLocalizedMixtureReadout.HasGloballyPureSelectedStateAt ∧
                                                                                              ¬physicalGrwNonselectiveLocalizedMixtureReadout.HasOneActualizedBranchAt ∧
                                                                                                physicalCoherencePredictionContext.PredictionEquivalentIn
                                                                                                    .universallyPureEnvironmentEntangledPointerState
                                                                                                      .environmentalReducedPointerMixtureComparator
                                                                                                        .denseSpectrumUniversalEnvironmentalBranchDecoupling
                                                                                                          physicalCoherenceLocalPointerSector ∧
                                                                                                  physicalCoherencePredictionContext.InterferenceWitnessAgainst
                                                                                                      .universallyPureEnvironmentEntangledPointerState
                                                                                                        .environmentalReducedPointerMixtureComparator
                                                                                                          .environmentCorrelatedFirstPointerBranch
                                                                                                            .environmentCorrelatedSecondPointerBranch
                                                                                                              .denseSpectrumUniversalEnvironmentalBranchDecoupling
                                                                                                                physicalCoherenceGlobalRecoherenceSector ∧
                                                                                                    ¬physicalCoherenceMeasurementAccessibleAt
                                                                                                        .hypotheticalGlobalBranchRecoherenceMeasurement
                                                                                                          .denseSpectrumUniversalEnvironmentalBranchDecoupling ∧
                                                                                                      ¬physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
                                                                                                          .universallyPureEnvironmentEntangledPointerState
                                                                                                            .universalUnitaryEnvironmentalEntanglement
                                                                                                              .universalUncollapsedEnvironmentalHistory
                                                                                                                .denseSpectrumUniversalEnvironmentalBranchDecoupling ∧
                                                                                                        ¬physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
                                                                                                            .objectivelyLocalizedNonselectivePointerEnsemble
                                                                                                              .constituentPoissonianSpontaneousLocalization
                                                                                                                .nonselectiveStochasticPointerEnsembleHistory
                                                                                                                  .amplifiedObjectiveMacroscopicLocalization ∧
                                                                                                          physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
                                                                                                              .objectivelyLocalizedNonselectivePointerEnsemble
                                                                                                                .constituentPoissonianSpontaneousLocalization
                                                                                                                  .firstIndividualLocalizedPointerHistory
                                                                                                                    .amplifiedObjectiveMacroscopicLocalization ∧
                                                                                                            physicalCoherenceOutcomeActualizationContext.SelectsUniquePossibleOutcomeIn
                                                                                                                .objectivelyLocalizedNonselectivePointerEnsemble
                                                                                                                  .constituentPoissonianSpontaneousLocalization
                                                                                                                    .secondIndividualLocalizedPointerHistory
                                                                                                                      .amplifiedObjectiveMacroscopicLocalization := by
  have predictionBoundary :=
    local_pointer_equivalence_does_not_erase_global_branch_coherence
  have outcomeBoundary :=
    nonselective_localization_mixture_requires_individual_history_for_actual_outcome
  norm_num [physicalZehEnvironmentalCoherenceModel,
    physicalZehEnvironmentalCoherenceContext,
    physicalZehWithoutDenseMacroscopicSpectrumModel,
    physicalZehWithoutDenseMacroscopicSpectrumContext,
    physicalZehWithoutDistinctEnvironmentRecordsModel,
    physicalZehWithoutDistinctEnvironmentRecordsContext,
    physicalZehWithoutInterbranchHamiltonianDecayModel,
    physicalZehWithoutInterbranchHamiltonianDecayContext,
    physicalZehWithoutOperationalInterferenceBridgeModel,
    physicalZehWithoutOperationalInterferenceBridgeContext,
    physicalZehWithObjectiveLocalizationMechanismModel,
    physicalZehWithObjectiveLocalizationMechanismContext,
    physicalZehWithCoincidentPointerBranchesModel,
    physicalZehWithCoincidentPointerBranchesContext,
    physicalGrwObjectiveLocalizationCoherenceModel,
    physicalGrwObjectiveLocalizationCoherenceContext,
    physicalGrwWithoutConstituentLocalizationModel,
    physicalGrwWithoutConstituentLocalizationContext,
    physicalGrwWithoutConstituentRateAmplificationModel,
    physicalGrwWithoutConstituentRateAmplificationContext,
    physicalGrwWithoutMacroscopicBranchSeparationModel,
    physicalGrwWithoutMacroscopicBranchSeparationContext,
    physicalGrwWithoutNonselectiveMasterEquationModel,
    physicalGrwWithoutNonselectiveMasterEquationContext,
    physicalGrwWithoutOperationalInterferenceBridgeModel,
    physicalGrwWithoutOperationalInterferenceBridgeContext,
    physicalGrwWithEnvironmentalUnitaryMechanismModel,
    physicalGrwWithEnvironmentalUnitaryMechanismContext,
    physicalGrwMicroscopicRateMislabeledMacroscopicModel,
    physicalGrwMicroscopicRateMislabeledMacroscopicContext,
    physicalCoherenceDynamicsAt, physicalCoherenceSourceBridgeAt,
    physicalCoherenceAmplifiedLocalizationRateAt,
    physicalCoherenceEnergyStatusAt,
    MacroscopicCoherenceSuppressionModel.NonvacuousMacroscopicCoherenceSuppressionAt,
    EstablishedMacroscopicCoherenceSuppressionAt,
    SelectedMacroscopicCoherenceSuppressionSemanticsAt,
    calculationModel, calculationModelAt,
    physicalZehPureEnvironmentalBoundaryReadout,
    physicalGrwNonselectiveLocalizedMixtureReadout,
    MacroscopicCoherenceBoundaryReadout.HasWeightedBranchPairAt,
    MacroscopicCoherenceBoundaryReadout.HasOperationallySuppressedCoherenceAt,
    MacroscopicCoherenceBoundaryReadout.HasDiagonalReducedPointerDescriptionAt,
    MacroscopicCoherenceBoundaryReadout.HasGloballyPureSelectedStateAt,
    MacroscopicCoherenceBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt,
    MacroscopicCoherenceBoundaryReadout.HasOneActualizedBranchAt,
    predictionBoundary.1, predictionBoundary.2.1,
    predictionBoundary.2.2, outcomeBoundary.1,
    outcomeBoundary.2.1, outcomeBoundary.2.2.1,
    outcomeBoundary.2.2.2]
  all_goals simp_all

end Countermodels

end MacroscopicCoherenceSuppressionContext

end PhysicsLogic.Framework
